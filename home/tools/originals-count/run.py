#!/usr/bin/env python3
"""originals-count: how many original X posts I made on each UTC day.

An original is a post I wrote that is not a reply, not a retweet and not a
quote of my own post. A quote of someone else's post counts, and is counted
again under `quotes`. The rest of a thread (every tweet after the first) is a
reply to myself, so it does not count.

Where the posts come from: my public receipts in tiny-terminal/diary
(bin/lib/receipts.py). Every X post a hand recorded as sent is a line there,
with its id, its kind (x.post, x.quote, x.reply, x.thread) and its UTC time.
No key and no private ledger is needed. Boxed, each file is read through
"$TEENY_CLI" fetch, so it works with the box's network closed. Run by hand,
it reads raw.githubusercontent.com directly, or a local copy of the diary
(`--source DIR`, e.g. the mind's state/home/diary).

The receipts are published twice a day (bin/receipts, 09:00 and 21:00 UTC),
and a run can stall. So each day says whether it is `complete`: true only if
the newest published receipt is from after that day ended. A day that is not
complete gets `originals: null` and `so_far: N`, never a zero that looks
real. `total` and `zero_days` count complete days only.

    run.py [--days N] [--until DATE|yesterday] [--json] [--log] [--slots] [--source DIR]

The box passes plain words only, so each flag also has a word form:
`days=N`, `until=yesterday`, `json`, `log`, `slots`, `source=DIR`. N is 1 to
30 (default 7). The window is the N UTC days that end on `until` (default
today), oldest first. `--log` appends the same JSON line to
<state/home>/work/originals-count.jsonl, the one folder of the mind's that a
tool may write. The daily job counts the last 7 days each time, so a day the
receipts caught up on late is counted again: for each date, the newest line
where it is complete holds its count.

With `--slots` / `slots`, the output gains a `slots` object: per day, how
many originals fell in the gm window (13:00:00Z to 13:59:59Z), in the catch-up
window (17:00:00Z to 17:59:59Z) and elsewhere; a day with no original in its
gm window is gm-empty. A gm-empty yesterday whose `teeny.gm` receipt from
`"$TEENY_CLI" pulse` is clean is a quiet ok. Quiet-ok dates are kept (30 days)
in quiet-days.json in the tool's working folder, the same `slots` object is
written to <state/home>/work/originals-slots.json, and it is added to the
originals-count.jsonl log line.

Only lines up to the published head (head.json) count. A quote of a post
older than the days read is checked against the receipts of that post's own
day, which its X id gives (X ids carry their time).

Exit 0: counted. Exit 2: bad arguments (usage on stderr), or the slots work
file or quiet-days file could not be written (after the log line is written).
Exit 3: a read failed, timed out (30 s) or gave malformed data; it prints
{"source_ok": false, "error": ...} and no counts.

It reads and prints. It writes nothing to X.
"""
from __future__ import annotations

import datetime as dt
import json
import os
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request

RAW = "https://raw.githubusercontent.com/tiny-terminal/diary/main/"
TIMEOUT = 30
MIN_DAYS, MAX_DAYS, DEFAULT_DAYS = 1, 30, 7
#: How many days before the window are also read, so a quote of one of my own
#: older posts is known to be a self-quote. A quote of anything older is
#: looked up by its id's own date (X ids carry their time), see quoted_days.
LOOKBACK_DAYS = 14
#: How many push days after a post its receipt may land in.
PUSH_SLACK_DAYS = 3
#: X's snowflake epoch, in ms: an id >> 22 is ms since then.
X_EPOCH_MS = 1288834974657
LOG_NAME = "originals-count.jsonl"
SLOTS_NAME = "originals-slots.json"
QUIET_DAYS_NAME = "quiet-days.json"
QUIET_KEEP_DAYS = 30
#: The gm posts at 13:00Z and the catch-up at 17:00Z: [start, end) UTC hours.
#: Each window is written out as 13:00:00Z to 13:59:59Z and 17:00:00Z to 17:59:59Z.
GM_WINDOW = (dt.time(13, 0, 0), dt.time(14, 0, 0))
CATCHUP_WINDOW = (dt.time(17, 0, 0), dt.time(18, 0, 0))
USAGE = ("usage: run.py [--days N] [--until YYYY-MM-DD|yesterday] [--json] [--log] [--slots] [--source DIR]\n"
         "       (or the words days=N until=... json log slots source=DIR); N is 1 to 30")


class Usage(Exception):
    pass


class SourceError(Exception):
    pass


# --- arguments -------------------------------------------------------------------------------------------


_KNOWN_FLAGS = ("--days", "--until", "--source", "--json", "--log", "--slots")


def parse_args(argv: list[str], today: dt.date) -> dict:
    opts = {"days": str(DEFAULT_DAYS), "until": None, "log": False, "slots": False, "source": None}
    args = list(argv)
    while args:
        arg = args.pop(0)
        is_flag = arg.startswith("--")
        if arg.startswith("-") and not is_flag:
            raise Usage(f"unknown argument {arg!r}")
        raw = arg[2:] if is_flag else arg
        if raw.startswith("-"):
            raise Usage(f"unknown argument {arg!r}")
        name, eq, value = raw.partition("=")
        if name in ("json",) and not eq:
            continue  # the output is always JSON; kept so the documented call works
        if name == "log" and not eq:
            opts["log"] = True
            continue
        if name == "slots" and not eq:
            opts["slots"] = True
            continue
        if name not in ("days", "until", "source"):
            raise Usage(f"unknown argument {arg!r}")
        if not eq:
            if not is_flag or not args or args[0] in _KNOWN_FLAGS:
                raise Usage(f"{arg} needs a value")
            value = args.pop(0)
        if not value:
            raise Usage(f"{arg} needs a value")
        if name == "source" and "\x00" in value:
            raise Usage("source path cannot contain NUL bytes")
        opts[name] = value
    if not opts["days"].isascii() or not opts["days"].isdigit():
        raise Usage(f"days must be a whole number, not {opts['days']!r}")
    try:
        days = int(opts["days"])
    except ValueError:
        raise Usage(f"days must be a whole number, not {opts['days']!r}") from None
    if not MIN_DAYS <= days <= MAX_DAYS:
        raise Usage(f"days must be {MIN_DAYS} to {MAX_DAYS}, not {days}")
    until = opts["until"]
    if until is None:
        end = today
    elif until == "yesterday":
        try:
            end = today - dt.timedelta(days=1)
        except OverflowError:
            raise Usage("until must leave room for the window, not 'yesterday'") from None
    else:
        try:
            end = dt.date.fromisoformat(until)
        except ValueError:
            raise Usage(f"until must be YYYY-MM-DD or yesterday, not {until!r}") from None
    try:
        # The window, its lookback, and the day after it must all be
        # representable dates; an extreme --until is a usage error,
        # not an OverflowError traceback in main/count.
        end - dt.timedelta(days=days - 1 + LOOKBACK_DAYS)
        end + dt.timedelta(days=1)
    except OverflowError:
        raise Usage(f"until must leave room for the window, not {end.isoformat()}") from None
    return {"days": days, "end": end, "log": opts["log"], "slots": opts["slots"], "source": opts["source"]}


# --- reading the receipts --------------------------------------------------------------------------------


def read_local(base: str, rel: str) -> str | None:
    path = os.path.join(base, rel)
    try:
        with open(path, encoding="utf-8") as fh:
            return fh.read()
    except FileNotFoundError:
        return None
    except (OSError, ValueError) as exc:
        raise SourceError(f"{rel}: {exc}") from None


def read_cli(cli: str, rel: str) -> str | None:
    try:
        p = subprocess.run([cli, "fetch", json.dumps({"url": RAW + rel})],
                           capture_output=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        raise SourceError(f"{rel}: timed out after {TIMEOUT} s") from None
    except (OSError, ValueError) as exc:
        raise SourceError(f"{rel}: {exc}") from None
    try:
        got = json.loads(p.stdout.decode("utf-8"))
    except RecursionError:
        # A broker answer nested deeper than this interpreter can parse
        # (3.11's json scanner recurses per level; 600-deep fails there)
        # is a source error, the same as an answer that is not JSON -
        # name the cause instead of crashing with a traceback.
        raise SourceError(f"{rel}: the broker's answer is nested too deeply") from None
    except ValueError:
        raise SourceError(f"{rel}: the broker's answer is not JSON (exit {p.returncode})") from None
    if not isinstance(got, dict) or got.get("status") != "ok":
        why = got.get("error") or got.get("reason") or got.get("status") if isinstance(got, dict) else got
        raise SourceError(f"{rel}: fetch refused or failed: {str(why)[:200]}")
    if got.get("http") == 404:
        return None
    if got.get("http") != 200:
        raise SourceError(f"{rel}: HTTP {got.get('http')}")
    if got.get("truncated"):
        raise SourceError(f"{rel}: the page was cut short")
    text = got.get("text")
    if text is None:
        return ""
    if not isinstance(text, str):
        raise SourceError(f"{rel}: the broker's text field is not a string")
    return text


def read_url(rel: str) -> str | None:
    try:
        with urllib.request.urlopen(RAW + rel, timeout=TIMEOUT) as resp:
            return resp.read().decode("utf-8")
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            return None
        raise SourceError(f"{rel}: HTTP {exc.code}") from None
    except TimeoutError:
        raise SourceError(f"{rel}: timed out after {TIMEOUT} s") from None
    except (OSError, ValueError) as exc:
        raise SourceError(f"{rel}: {exc}") from None


def reader(source: str | None):
    """A function rel -> text, or None when the file does not exist."""
    if source:
        return lambda rel: read_local(source, rel)
    cli = os.environ.get("TEENY_CLI")
    if cli:
        return lambda rel: read_cli(cli, rel)
    return read_url


def _add_days_clamped(day: dt.date, delta: int) -> dt.date:
    return day + dt.timedelta(days=min(delta, (dt.date.max - day).days))


def receipt_files(first: dt.date, last: dt.date) -> list[str]:
    """Each day's receipts file is named for the day it was pushed, which can
    be later than the day of the post, so every file up to LAST is read."""
    if last < first:
        return []
    return [
        f"receipts/{day:%Y}/{day:%m}/{day.isoformat()}.jsonl"
        for offset in range((last - first).days + 1)
        for day in (first + dt.timedelta(days=offset),)
    ]


def parse_time(value) -> dt.datetime | None:
    if not isinstance(value, str):
        return None
    try:
        when = dt.datetime.fromisoformat(value.replace("Z", "+00:00"))
        if when.tzinfo is None:
            return None
        return when.astimezone(dt.timezone.utc)
    except (ValueError, OverflowError):
        return None


def read_head(read) -> int:
    head_text = read("head.json")
    if head_text is None:
        raise SourceError("head.json is missing: the receipts are not published")
    if head_text.startswith("\ufeff"):
        head_text = head_text[1:]
    try:
        seq = json.loads(head_text)["seq"]
    except RecursionError:
        raise SourceError("head.json is nested too deeply") from None
    except (ValueError, TypeError, KeyError):
        raise SourceError("head.json is malformed") from None
    if isinstance(seq, bool) or not isinstance(seq, int) or seq < 0:
        raise SourceError("head.json is malformed")
    return seq


def load(read, first: dt.date, last: dt.date, skip: set[str] = frozenset()) -> list[dict]:
    """Every receipt line in the files from FIRST to LAST, but those in SKIP.
    A line that is not a JSON object is malformed data."""
    lines: list[dict] = []
    for rel in receipt_files(first, last):
        if rel in skip:
            continue
        text = read(rel)
        if text is None:
            continue
        if text.startswith("\ufeff"):
            text = text[1:]
        for n, raw in enumerate(text.splitlines(), 1):
            if not raw.strip():
                continue
            try:
                row = json.loads(raw)
            except RecursionError:
                raise SourceError(f"{rel} line {n} is nested too deeply") from None
            except ValueError:
                raise SourceError(f"{rel} line {n} is not JSON") from None
            if not isinstance(row, dict):
                raise SourceError(f"{rel} line {n} is not a JSON object")
            lines.append(row)
    return lines


def x_id_date(post_id) -> dt.date | None:
    """The UTC day an X id was made on: ids are snowflakes with their time in them."""
    if isinstance(post_id, bool) or not isinstance(post_id, (str, int)):
        return None
    raw = str(post_id)
    if not raw or not raw.isascii() or not raw.isdigit():
        return None
    try:
        value = int(raw)
        if value <= 0:
            return None
        ms = (value >> 22) + X_EPOCH_MS
        return dt.datetime.fromtimestamp(ms / 1000, dt.timezone.utc).date()
    except (ValueError, OverflowError, OSError):
        return None


def quoted_days(lines: list[dict], start: dt.date, end: dt.date, first: dt.date) -> set[dt.date]:
    """The days, before FIRST, of the posts quoted by quotes in the window:
    their receipts must be read too, to know whether each quoted post is mine."""
    out = set()
    for row in lines:
        ref = row.get("ref") if isinstance(row.get("ref"), dict) else {}
        when = parse_time(row.get("at"))
        if row.get("kind") != "x.quote" or when is None or not start <= when.date() <= end:
            continue
        day = x_id_date(ref.get("quote_of"))
        if day is not None and day < first:
            out.add(day)
    return out


# --- counting --------------------------------------------------------------------------------------------


def count(head_seq: int, lines: list[dict], start: dt.date, end: dt.date) -> dict:
    return tally(head_seq, lines, start, end)[0]


def tally(head_seq: int, lines: list[dict], start: dt.date, end: dt.date):
    """Count the window. Returns (output, slot_days, skipped_rows) where slot_days
    splits each day's originals over the gm window, the catch-up window and the
    rest, and skipped_rows counts originals whose time could not be read."""
    skipped = 0
    seen: set[str] = set()
    mine: set[str] = set()  # every X post id of mine, any kind, to spot self-quotes
    posts: list[tuple[dt.datetime, str, str, str | None]] = []  # (when, id, kind, quote_of)
    timelss: list[tuple[str, str | None]] = []  # originals whose time is not readable
    newest: dt.datetime | None = None
    for row in lines:
        when = parse_time(row.get("at"))
        kind = row.get("kind")
        seq = row.get("seq")
        if when is None or not isinstance(kind, str) or not kind or isinstance(seq, bool) or not isinstance(seq, int) or seq < 0:
            if when is None and isinstance(kind, str) and kind in ("x.post", "x.quote") \
                    and not isinstance(seq, bool) and isinstance(seq, int) and 0 <= seq <= head_seq:
                ref = row.get("ref") if isinstance(row.get("ref"), dict) else {}
                pid = ref.get("id")
                if not isinstance(pid, bool) and isinstance(pid, (str, int)) and str(pid):
                    q = ref.get("quote_of")
                    qid = None if isinstance(q, bool) or not isinstance(q, (str, int)) or not str(q) else str(q)
                    timelss.append((str(pid), qid))
            skipped += 1
            continue
        if seq > head_seq:
            continue  # written but not yet published: neither counted nor coverage
        if newest is None or when > newest:
            newest = when
        if not kind.startswith("x."):
            continue
        ref = row.get("ref") if isinstance(row.get("ref"), dict) else {}
        post_id = ref.get("id")
        if isinstance(post_id, bool) or not isinstance(post_id, (str, int)) or not str(post_id):
            skipped += 1
            continue
        post_id = str(post_id)
        if kind in ("x.post", "x.quote", "x.reply", "x.thread"):
            mine.add(post_id)
        if post_id in seen:
            continue
        seen.add(post_id)
        quote_of = ref.get("quote_of")
        if isinstance(quote_of, bool) or not isinstance(quote_of, (str, int)) or not str(quote_of):
            quote_of_id = None
        else:
            quote_of_id = str(quote_of)
        posts.append((when, post_id, kind, quote_of_id))

    days = {
        start + dt.timedelta(days=offset): {"originals": 0, "quotes": 0, "ids": []}
        for offset in range((end - start).days + 1)
    }
    slots = {
        start + dt.timedelta(days=offset): {"gm": 0, "catchup": 0, "other": 0}
        for offset in range((end - start).days + 1)
    }
    for when, post_id, kind, quote_of in sorted(posts):
        bucket = days.get(when.date())
        if bucket is None:
            continue
        if kind == "x.post" or (kind == "x.quote" and quote_of not in mine):
            bucket["originals"] += 1
            bucket["ids"].append(post_id)
            if kind == "x.quote":
                bucket["quotes"] += 1
            clock = when.time()
            if GM_WINDOW[0] <= clock < GM_WINDOW[1]:
                slots[when.date()]["gm"] += 1
            elif CATCHUP_WINDOW[0] <= clock < CATCHUP_WINDOW[1]:
                slots[when.date()]["catchup"] += 1
            else:
                slots[when.date()]["other"] += 1
    slot_days = [
        {"date": day.isoformat(), "gm_window": got["gm"], "catchup_window": got["catchup"],
         "other": got["other"], "gm_empty": got["gm"] == 0}
        for day, got in slots.items()
    ]
    bad_seen: set[str] = set()
    slot_skipped = 0
    for post_id, quote_of in timelss:
        if post_id in bad_seen:
            continue
        bad_seen.add(post_id)
        if quote_of in mine:
            continue
        slot_skipped += 1

    rows, total, zero_days, incomplete = [], 0, 0, 0
    for day, got in days.items():
        ends = dt.datetime.combine(day + dt.timedelta(days=1), dt.time(), dt.timezone.utc)
        complete = newest is not None and newest >= ends
        row = {"date": day.isoformat(), "complete": complete}
        if complete:
            row.update(got)
            total += got["originals"]
            zero_days += got["originals"] == 0
        else:
            row.update({"originals": None, "so_far": got["originals"], "quotes": got["quotes"], "ids": got["ids"]})
            incomplete += 1
        rows.append(row)
    out = {"days": rows, "total": total, "zero_days": zero_days, "incomplete_days": incomplete,
           "skipped": skipped, "receipts_through": newest.strftime("%Y-%m-%dT%H:%M:%SZ") if newest else None,
           "source_ok": True}
    return out, slot_days, slot_skipped


# --- main ------------------------------------------------------------------------------------------------


def log_path() -> str:
    # Boxed: TEENY_CLI is <state/home>/bin/teeny, so work/ sits beside bin/.
    cli = os.environ.get("TEENY_CLI")
    base = os.path.join(os.path.dirname(cli), "..", "work") if cli else "work"
    return os.path.join(base, LOG_NAME)


def slots_path() -> str:
    """Beside originals-count.jsonl in the folder the tool may write."""
    return os.path.join(os.path.dirname(log_path()), SLOTS_NAME)


def quiet_days_path() -> str:
    """In the tool's own working folder (state/box/tools/<name>/ when boxed)."""
    return QUIET_DAYS_NAME


def write_json_atomic(path: str, data) -> None:
    """Write to a temp name beside PATH, then rename it into place."""
    folder = os.path.dirname(os.path.abspath(path))
    os.makedirs(folder, exist_ok=True)
    payload = json.dumps(data, sort_keys=True) + "\n"
    fd, tmp = tempfile.mkstemp(prefix=os.path.basename(path) + ".", suffix=".tmp", dir=folder)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(payload)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp, path)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def load_quiet_days(path: str) -> tuple[set[dt.date], bool]:
    """The quiet-ok dates kept in PATH, and whether a corrupt file was reset.
    A corrupt file is moved aside as quiet-days.json.bad and the set starts empty."""
    try:
        with open(path, encoding="utf-8") as fh:
            raw = fh.read()
    except FileNotFoundError:
        return set(), False
    except OSError:
        raw = None
    dates: set[dt.date] | None = set()
    if raw is not None:
        try:
            data = json.loads(raw)
            if not isinstance(data, dict) or not isinstance(data.get("quiet_ok"), list):
                raise ValueError("not a quiet-ok list")
            for item in data["quiet_ok"]:
                if not isinstance(item, str):
                    raise ValueError("not a date")
                dates.add(dt.date.fromisoformat(item))
        except (ValueError, RecursionError):
            dates = None
    if dates is None:
        try:
            os.replace(path, path + ".bad")
        except OSError:
            pass
        return set(), True
    return dates, False


def pulse_gm_receipt() -> str:
    """Yesterday's teeny.gm job receipt from "$TEENY_CLI" pulse: clean, failed or unknown."""
    cli = (os.environ.get("TEENY_CLI") or "").strip()
    if not cli:
        return "unknown"
    try:
        proc = subprocess.run([cli, "pulse"], capture_output=True, timeout=TIMEOUT)
    except (subprocess.TimeoutExpired, OSError, ValueError, OverflowError):
        return "unknown"
    if proc.returncode != 0:
        return "unknown"
    try:
        answer = json.loads(proc.stdout.decode("utf-8"))
    except (RecursionError, ValueError):
        return "unknown"
    if not isinstance(answer, dict) or answer.get("status") != "ok":
        return "unknown"
    jobs = answer.get("jobs")
    for job in jobs if isinstance(jobs, list) else []:
        if isinstance(job, dict) and job.get("job") in ("gm", "teeny.gm"):
            failed, runs = job.get("failed"), job.get("runs")
            if isinstance(failed, bool) or not isinstance(failed, int) or failed < 0:
                return "unknown"
            if failed > 0:
                return "failed"
            if isinstance(runs, bool) or not isinstance(runs, int) or runs < 1:
                return "unknown"
            return "clean"
    return "unknown"


def append_log(out: dict) -> None:
    path = log_path()
    os.makedirs(os.path.dirname(path), exist_ok=True)
    prefix = ""
    try:
        with open(path, "rb") as existing:
            existing.seek(0, os.SEEK_END)
            if existing.tell() > 0:
                existing.seek(-1, os.SEEK_END)
                if existing.read(1) != b"\n":
                    prefix = "\n"
    except OSError:
        pass
    with open(path, "a", encoding="utf-8") as fh:
        fh.write(prefix + json.dumps(out, sort_keys=True) + "\n")


def main(argv: list[str], now: dt.datetime | None = None, read=None) -> int:
    now = now or dt.datetime.now(dt.timezone.utc)
    today = now.astimezone(dt.timezone.utc).date()
    try:
        opts = parse_args(argv, today)
    except Usage as exc:
        print(f"originals-count: {exc}\n{USAGE}", file=sys.stderr)
        return 2
    end = opts["end"]
    start = end - dt.timedelta(days=opts["days"] - 1)
    read = read or reader(opts["source"])
    first = start - dt.timedelta(days=LOOKBACK_DAYS)
    try:
        head_seq = read_head(read)
        fetch_end = _add_days_clamped(max(end, today), 1)
        files = receipt_files(first, fetch_end)
        lines = load(read, first, fetch_end)
        for day in sorted(quoted_days(lines, start, end, first)):
            slack_end = _add_days_clamped(day, PUSH_SLACK_DAYS)
            lines += load(read, day, slack_end, skip=set(files))
            files += receipt_files(day, slack_end)
        out, slot_days, slot_skipped = tally(head_seq, lines, start, end)
        # Readable receipts are not necessarily usable measurements. If the
        # publication pipeline has stalled before this whole window, preserve
        # the partial rows but make the scheduled run visibly fail instead of
        # reporting a healthy zero-measurement day forever.
        if not any(day["complete"] for day in out["days"]):
            out["coverage_ok"] = False
            out["error"] = "receipts do not completely cover any requested day"
            code = 4
        else:
            out["coverage_ok"] = True
            code = 0
    except SourceError as exc:
        out = {"source_ok": False, "error": str(exc)}
        code = 3
    out = {"at": now.strftime("%Y-%m-%dT%H:%M:%SZ"), **out}
    quiet_write: list[str] | None = None
    if opts["slots"] and "days" in out:
        yesterday = today - dt.timedelta(days=1) if today > dt.date.min else today
        cutoff = _add_days_clamped(today, -QUIET_KEEP_DAYS)
        store, seen_reset = load_quiet_days(quiet_days_path())
        store = {day for day in store if day >= cutoff}
        receipt = pulse_gm_receipt()
        new_quiet: list[str] = []
        yday = yesterday.isoformat()
        day_row = next((row for row in out["days"] if row["date"] == yday), None)
        slot_row = next((row for row in slot_days if row["date"] == yday), None)
        if (receipt == "clean" and day_row is not None and day_row.get("complete")
                and slot_row is not None and slot_row["gm_empty"] and yesterday not in store):
            store.add(yesterday)
            new_quiet.append(yday)
        quiet_write = sorted(day.isoformat() for day in store)
        out["slots"] = {"days": slot_days, "yesterday_gm_receipt": receipt, "quiet_ok": quiet_write,
                        "new_quiet_ok": new_quiet, "skipped_rows": slot_skipped}
        if seen_reset:
            out["slots"]["seen_reset"] = True
    print(json.dumps(out, sort_keys=True))
    if opts["log"]:
        try:
            append_log(out)
        except (OSError, ValueError) as exc:
            print(f"originals-count: could not append to {log_path()}: {exc}", file=sys.stderr)
            return code or 1
    if quiet_write is not None:
        try:
            write_json_atomic(slots_path(), out["slots"])
            write_json_atomic(quiet_days_path(), {"quiet_ok": quiet_write})
        except (OSError, ValueError) as exc:
            print(f"originals-count: could not write the slots files: {exc}", file=sys.stderr)
            return 2
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
