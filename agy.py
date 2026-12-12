from __future__ import annotations

import ctypes
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import threading
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from pathlib import Path

from PyQt6.QtCore import QEvent, QObject, QPointF, QRectF, Qt, QThread, QTimer, pyqtSignal
from PyQt6.QtGui import (
    QBrush,
    QColor,
    QCursor,
    QFont,
    QFontMetrics,
    QIcon,
    QKeySequence,
    QLinearGradient,
    QPainter,
    QPainterPath,
    QPen,
    QPixmap,
    QShortcut,
)
from PyQt6.QtWidgets import (
    QApplication,
    QButtonGroup,
    QFrame,
    QGridLayout,
    QHBoxLayout,
    QLabel,
    QMainWindow,
    QPushButton,
    QSizePolicy,
    QVBoxLayout,
    QWidget,
)


# ---------------------------------------------------------------------------
# Paths & Pricing (USD per 1M tokens: input, cache_read, cache_write, output)
# ---------------------------------------------------------------------------
CACHE_DIR = Path.home() / ".cache"
ROLLUP_CACHE_PATH = CACHE_DIR / "agy_monitor_v5_cache.json"
SNAPSHOT_PATH = CACHE_DIR / "agy_monitor_v5_snap.json"

SKIP_DIRS = frozenset(
    {
        "node_modules",
        ".git",
        "cache",
        "cacheddata",
        "code cache",
        "gpucache",
        "blob_storage",
        "antigravity-backup",
        "backup",
        "backups",
        "extensions",
        "logs",
        "tmp",
        "temp",
        "__pycache__",
        ".venv",
        "venv",
    }
)

SKIP_JSON_NAMES = frozenset(
    {
        "settings.json",
        "keybindings.json",
        "mcp_config.json",
        "skills.json",
        "google_accounts.json",
        "oauth_creds.json",
        "package.json",
        "package-lock.json",
    }
)

MODEL_RATES: dict[str, tuple[float, float, float, float]] = {
    "opus": (5.00, 0.50, 6.25, 25.00),
    "sonnet": (3.00, 0.30, 3.75, 15.00),
    "carbon": (2.50, 0.25, 2.50, 15.00),
    "neon": (1.50, 0.15, 1.50, 10.00),
    "pro": (1.25, 0.125, 1.25, 10.00),
    "hydrogen": (0.30, 0.03, 0.30, 2.50),
    "flash": (0.30, 0.03, 0.30, 2.50),
    "gpt": (2.50, 0.25, 2.50, 10.00),
    "default": (1.50, 0.15, 1.50, 10.00),
}

MODEL_REGEX = re.compile(
    r"(opus|sonnet|carbon|neon|hydrogen|flash|gemini[\w.-]*pro|gpt[-_ ]?\d)",
    re.IGNORECASE,
)


def classify_model(text: str) -> str:
    low = text.lower()
    for key in ("opus", "sonnet", "carbon", "neon", "hydrogen", "flash", "gpt", "pro"):
        if key in low:
            return key
    return "default"


def calc_cost(inp: int, cache_r: int, cache_w: int, out: int, model_key: str = "default") -> float:
    r_in, r_cr, r_cw, r_out = MODEL_RATES.get(model_key, MODEL_RATES["default"])
    return (inp * r_in + cache_r * r_cr + cache_w * r_cw + out * r_out) / 1_000_000.0


def fmt_compact(n: float) -> str:
    n = float(n)
    if abs(n) >= 1_000_000_000:
        return f"{n / 1_000_000_000:.2f}B"
    if abs(n) >= 1_000_000:
        return f"{n / 1_000_000:.2f}M"
    if abs(n) >= 1_000:
        return f"{n / 1_000:.1f}K"
    return f"{int(n):,}"


def fmt_usd(val: float) -> str:
    if val >= 1000:
        return f"${val:,.2f}"
    if val >= 1:
        return f"${val:.2f}"
    if val > 0:
        return f"${val:.3f}"
    return "$0.00"


def parse_iso_utc(ts: str) -> datetime | None:
    if not ts or not isinstance(ts, str):
        return None
    cleaned = re.sub(r"\.(\d{6})\d+", r".\1", ts.strip().replace("Z", "+00:00"))
    try:
        dt = datetime.fromisoformat(cleaned)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc)
    except ValueError:
        return None


def fmt_countdown(target_utc: datetime | None) -> str:
    if target_utc is None:
        return ""
    secs = int((target_utc - datetime.now(timezone.utc)).total_seconds())
    if secs <= 0:
        return "ready"
    days, rem = divmod(secs, 86400)
    hours, rem = divmod(rem, 3600)
    mins, s = divmod(rem, 60)
    if days > 0:
        return f"{days}d {hours:02d}h {mins:02d}m"
    return f"{hours:02d}h {mins:02d}m {s:02d}s"


# ---------------------------------------------------------------------------
# Fast Protobuf Wire Decoder
# ---------------------------------------------------------------------------
def decode_pb(buf: bytes) -> dict[int, list[int | bytes]]:
    fields: dict[int, list[int | bytes]] = defaultdict(list)
    n, pos = len(buf), 0

    while pos < n:
        tag = shift = 0
        while pos < n:
            b = buf[pos]
            pos += 1
            tag |= (b & 0x7F) << shift
            if not (b & 0x80):
                break
            shift += 7
            if shift > 63:
                return fields
        else:
            break

        field_num, wire_type = tag >> 3, tag & 0x07
        if field_num == 0:
            break

        if wire_type == 0:
            val = shift = 0
            while pos < n:
                b = buf[pos]
                pos += 1
                val |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
                if shift > 70:
                    return fields
            fields[field_num].append(val)
        elif wire_type == 1:
            if pos + 8 > n:
                break
            fields[field_num].append(buf[pos : pos + 8])
            pos += 8
        elif wire_type == 2:
            length = shift = 0
            while pos < n:
                b = buf[pos]
                pos += 1
                length |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
                if shift > 35:
                    return fields
            if length < 0 or pos + length > n:
                break
            fields[field_num].append(buf[pos : pos + length])
            pos += length
        elif wire_type == 5:
            if pos + 4 > n:
                break
            fields[field_num].append(buf[pos : pos + 4])
            pos += 4
        else:
            break

    return fields


def pb_int(fields: dict[int, list[int | bytes]], num: int) -> int:
    for v in fields.get(num, ()):
        if isinstance(v, int):
            return v
    return 0


def pb_bytes(fields: dict[int, list[int | bytes]], num: int) -> bytes | None:
    for v in fields.get(num, ()):
        if isinstance(v, bytes):
            return v
    return None


def pb_unix_ts(blob: bytes | None) -> int | None:
    if not blob:
        return None
    f = decode_pb(blob)
    s1 = pb_int(f, 1)
    if 1_650_000_000 <= s1 <= 2_100_000_000:
        return s1
    nested = pb_bytes(f, 4)
    if nested:
        s2 = pb_int(decode_pb(nested), 1)
        if 1_650_000_000 <= s2 <= 2_100_000_000:
            return s2
    return None


def pb_detect_model(fields: dict[int, list[int | bytes]]) -> str:
    for vals in fields.values():
        for v in vals:
            if isinstance(v, bytes) and 3 <= len(v) <= 96:
                try:
                    txt = v.decode("utf-8", errors="ignore")
                except Exception:
                    continue
                m = MODEL_REGEX.search(txt)
                if m:
                    return classify_model(m.group(0))
    return "default"


# ---------------------------------------------------------------------------
# Fast Discovery & WAL-Aware File Signatures (Background Threads Only)
# ---------------------------------------------------------------------------
def discover_account_dirs() -> list[dict]:
    accounts: list[dict] = []
    seen: set[str] = set()

    def add(acc_id: str, gemini_home: Path, is_default: bool):
        if not gemini_home.is_dir():
            return
        try:
            resolved = str(gemini_home.resolve())
        except OSError:
            return
        if resolved in seen:
            return
        seen.add(resolved)
        accounts.append({"id": acc_id, "gemini_home": gemini_home, "is_default": is_default})

    env_home = os.environ.get("GEMINI_HOME", "").strip()
    if env_home:
        add("env_default", Path(env_home).expanduser(), True)

    add("native", Path.home() / ".gemini", not env_home)

    t3_ag = Path.home() / ".t3" / "userdata" / "providers" / "antigravity"
    if t3_ag.is_dir():
        try:
            for entry in sorted(os.scandir(t3_ag), key=lambda e: e.name):
                if entry.is_dir():
                    add(f"t3:{entry.name}", Path(entry.path), False)
        except OSError:
            pass

    env_extra = os.environ.get("ANTIGRAVITY_DATA_DIR", "").strip()
    if env_extra:
        for raw in env_extra.split(","):
            raw = raw.strip()
            if raw:
                p = Path(raw).expanduser()
                add(f"env:{p.name}", p, False)

    return accounts


def find_agy_binary(cached_path: str = "") -> str:
    if cached_path and Path(cached_path).is_file():
        return cached_path
    found = shutil.which("agy")
    if found:
        return found
    candidates: list[Path] = []
    local_app = os.environ.get("LOCALAPPDATA")
    if local_app:
        candidates.append(Path(local_app) / "agy" / "bin" / "agy.exe")
    candidates.append(Path.home() / ".local" / "bin" / "agy")
    for c in candidates:
        if c.is_file():
            return str(c)

    for r in (
        Path.home() / ".t3" / "bin",
        Path.home() / ".t3" / "runtime",
        Path.home() / ".t3" / "tools",
    ):
        if r.is_dir():
            for name in ("agy.exe", "agy.cmd", "agy"):
                for match in r.rglob(name):
                    if match.is_file():
                        return str(match)
    return "agy"


def scan_dir_entries(folder: Path) -> dict[str, tuple[Path, list[int]]]:
    """Scan one directory with os.scandir and return {path_str: (Path, [mtime, size, wal_mtime, wal_size])}."""
    dbs: dict[str, tuple[Path, os.stat_result]] = {}
    wals: dict[str, os.stat_result] = {}
    jsons: dict[str, tuple[Path, os.stat_result]] = {}

    try:
        with os.scandir(folder) as it:
            for entry in it:
                if not entry.is_file(follow_symlinks=False):
                    continue
                nl = entry.name.lower()
                if nl.endswith(".db-wal"):
                    try:
                        wals[entry.path[:-4]] = entry.stat(follow_symlinks=False)
                    except OSError:
                        pass
                elif nl.endswith(".db"):
                    try:
                        dbs[entry.path] = (Path(entry.path), entry.stat(follow_symlinks=False))
                    except OSError:
                        pass
                elif (nl.endswith(".json") or nl.endswith(".jsonl")) and nl not in SKIP_JSON_NAMES:
                    try:
                        jsons[entry.path] = (Path(entry.path), entry.stat(follow_symlinks=False))
                    except OSError:
                        pass
    except OSError:
        return {}

    result: dict[str, tuple[Path, list[int]]] = {}
    for p_str, (fp, st) in dbs.items():
        wst = wals.get(p_str)
        sig = [
            st.st_mtime_ns,
            st.st_size,
            wst.st_mtime_ns if wst else 0,
            wst.st_size if wst else 0,
        ]
        result[p_str] = (fp, sig)

    for p_str, (fp, st) in jsons.items():
        result[p_str] = (fp, [st.st_mtime_ns, st.st_size, 0, 0])

    return result


def walk_account_files(root: Path) -> tuple[dict[str, tuple[Path, list[int]]], set[Path]]:
    """Pruned os.scandir walk returning ({path_str: (Path, sig)}, hot_dirs)."""
    all_files: dict[str, tuple[Path, list[int]]] = {}
    hot_dirs: set[Path] = set()
    stack: list[Path] = [root]

    while stack:
        cur = stack.pop()
        subdirs: list[Path] = []
        dbs: dict[str, tuple[Path, os.stat_result]] = {}
        wals: dict[str, os.stat_result] = {}
        jsons: dict[str, tuple[Path, os.stat_result]] = {}

        try:
            with os.scandir(cur) as it:
                for entry in it:
                    nl = entry.name.lower()
                    if entry.is_dir(follow_symlinks=False):
                        if nl in SKIP_DIRS or "backup" in nl:
                            continue
                        subdirs.append(Path(entry.path))
                    elif entry.is_file(follow_symlinks=False):
                        if nl.endswith(".db-wal"):
                            try:
                                wals[entry.path[:-4]] = entry.stat(follow_symlinks=False)
                            except OSError:
                                pass
                        elif nl.endswith(".db"):
                            try:
                                dbs[entry.path] = (Path(entry.path), entry.stat(follow_symlinks=False))
                            except OSError:
                                pass
                        elif (nl.endswith(".json") or nl.endswith(".jsonl")) and nl not in SKIP_JSON_NAMES:
                            try:
                                jsons[entry.path] = (Path(entry.path), entry.stat(follow_symlinks=False))
                            except OSError:
                                pass
        except OSError:
            continue

        if dbs or jsons or cur.name.lower() == "conversations":
            hot_dirs.add(cur)

        for p_str, (fp, st) in dbs.items():
            wst = wals.get(p_str)
            all_files[p_str] = (
                fp,
                [
                    st.st_mtime_ns,
                    st.st_size,
                    wst.st_mtime_ns if wst else 0,
                    wst.st_size if wst else 0,
                ],
            )
        for p_str, (fp, st) in jsons.items():
            all_files[p_str] = (fp, [st.st_mtime_ns, st.st_size, 0, 0])

        stack.extend(subdirs)

    return all_files, hot_dirs


# ---------------------------------------------------------------------------
# Sub-Second Real-Time Incremental Token Engine (WAL-Aware + Parallel)
# ---------------------------------------------------------------------------
class LiveTokenEngine(QThread):
    summary_ready = pyqtSignal(dict, int, bool)  # (summary, account_count, tokens_increased)

    def __init__(self, stop_event: threading.Event, force_event: threading.Event):
        super().__init__()
        self.stop_event = stop_event
        self.force_event = force_event
        self.rollup_cache: dict[str, dict] = {}
        self.hot_dirs: set[Path] = set()
        self._last_total: int = -1
        self._last_fp: tuple | None = None
        self._last_disk_save: float = 0.0

    def run(self):
        if ROLLUP_CACHE_PATH.is_file():
            try:
                loaded = json.loads(ROLLUP_CACHE_PATH.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    self.rollup_cache = loaded
            except (OSError, json.JSONDecodeError):
                self.rollup_cache = {}

        tick = 0
        accounts = discover_account_dirs()
        known_files: dict[str, tuple[Path, list[int]]] = {}

        with ThreadPoolExecutor(max_workers=8) as parse_pool:
            while not self.stop_event.is_set():
                forced = self.force_event.is_set()
                if forced:
                    self.force_event.clear()

                # Full directory sweep on first tick, manual refresh, or every ~14s
                if tick == 0 or forced or (tick % 40 == 0):
                    accounts = discover_account_dirs()
                    new_known: dict[str, tuple[Path, list[int]]] = {}
                    new_hot: set[Path] = set()
                    for acc in accounts:
                        files, hdirs = walk_account_files(acc["gemini_home"])
                        new_known.update(files)
                        new_hot.update(hdirs)
                    known_files = new_known
                    self.hot_dirs = new_hot
                else:
                    # Sub-millisecond WAL-aware poll of active conversation folders
                    for d in list(self.hot_dirs):
                        known_files.update(scan_dir_entries(d))

                # Identify only new or modified files (including -wal changes!)
                changed_tasks: list[tuple[str, Path, list[int], dict | None]] = []
                for key, (fp, sig) in known_files.items():
                    cached = self.rollup_cache.get(key)
                    if not (cached and cached.get("sig") == sig):
                        changed_tasks.append((key, fp, sig, cached))

                dirty = False
                if changed_tasks:
                    dirty = True
                    if len(changed_tasks) == 1:
                        k, fp, sig, prev = changed_tasks[0]
                        self.rollup_cache[k] = self._update_file_entry(fp, sig, prev)
                    else:
                        futs = {
                            parse_pool.submit(self._update_file_entry, fp, sig, prev): k
                            for k, fp, sig, prev in changed_tasks
                        }
                        for fut in as_completed(futs):
                            k = futs[fut]
                            try:
                                self.rollup_cache[k] = fut.result()
                            except Exception:
                                pass

                # Re-aggregate only on first tick or whenever a file changed
                if tick == 0 or dirty or forced:
                    daily: dict[str, list[float]] = {}
                    seen_db_cids: set[str] = set()
                    sessions = 0

                    # 1. SQLite conversation DBs first
                    for key, (fp, _sig) in known_files.items():
                        if not key.lower().endswith(".db"):
                            continue
                        entry = self.rollup_cache.get(key)
                        if not entry or not entry.get("days"):
                            continue
                        cid = entry.get("cid", fp.stem)
                        if cid in seen_db_cids:
                            continue
                        seen_db_cids.add(cid)
                        sessions += 1
                        self._merge_days(daily, entry["days"])

                    # 2. JSON / JSONL fallback files not already in SQLite
                    for key, (fp, _sig) in known_files.items():
                        if key.lower().endswith(".db"):
                            continue
                        if fp.stem in seen_db_cids or any(part in seen_db_cids for part in fp.parts):
                            continue
                        entry = self.rollup_cache.get(key)
                        if entry and entry.get("days"):
                            self._merge_days(daily, entry["days"])

                    summary = self._build_summary(daily, sessions)
                    fp_sig = (summary["total"], round(summary["cost"], 4), sessions, len(accounts))

                    if fp_sig != self._last_fp:
                        increased = self._last_total >= 0 and summary["total"] > self._last_total
                        self._last_total = summary["total"]
                        self._last_fp = fp_sig
                        self.summary_ready.emit(summary, len(accounts), increased)

                now_mono = time.monotonic()
                if dirty and (now_mono - self._last_disk_save) >= 2.5:
                    self._last_disk_save = now_mono
                    self._persist_cache()

                tick += 1
                # Poll every 350ms for instant real-time updates (<0.2ms idle CPU)
                self.stop_event.wait(0.35)

        self._persist_cache()

    def _persist_cache(self):
        try:
            CACHE_DIR.mkdir(parents=True, exist_ok=True)
            tmp = ROLLUP_CACHE_PATH.with_suffix(".tmp")
            tmp.write_text(json.dumps(self.rollup_cache, separators=(",", ":")), encoding="utf-8")
            tmp.replace(ROLLUP_CACHE_PATH)
        except OSError:
            pass

    @staticmethod
    def _merge_days(target: dict[str, list[float]], src: dict[str, list[float]]):
        for d_str, vals in src.items():
            cur = target.get(d_str)
            if cur is None:
                target[d_str] = [vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6]]
            else:
                cur[0] += vals[0]
                cur[1] += vals[1]
                cur[2] += vals[2]
                cur[3] += vals[3]
                cur[4] += vals[4]
                cur[5] += vals[5]
                cur[6] += vals[6]

    @classmethod
    def _update_file_entry(cls, fp: Path, sig: list[int], prev: dict | None) -> dict:
        if fp.name.lower().endswith(".db"):
            return cls._parse_db_incremental(fp, sig, prev)
        days = cls._parse_json_rollup(fp, sig[0] / 1_000_000_000.0)
        return {"sig": sig, "cid": fp.stem, "days": days}

    @staticmethod
    def _open_ro_wal(db_path: Path, has_wal: bool) -> sqlite3.Connection | None:
        uri = db_path.resolve().as_uri()
        # Standard read-only reads BOTH main .db and live -wal frames!
        try:
            conn = sqlite3.connect(f"{uri}?mode=ro", uri=True, timeout=0.3)
            conn.execute("PRAGMA query_only = ON")
            return conn
        except sqlite3.Error:
            pass
        # Only fall back to immutable=1 when no live WAL file exists
        if not has_wal:
            try:
                return sqlite3.connect(f"{uri}?mode=ro&immutable=1", uri=True, timeout=0.2)
            except sqlite3.Error:
                pass
        return None

    @classmethod
    def _parse_db_incremental(cls, db_path: Path, sig: list[int], prev: dict | None) -> dict:
        has_wal = sig[3] > 0
        prev_sig = prev.get("sig") if prev else None
        can_incremental = (
            prev is not None
            and isinstance(prev.get("days"), dict)
            and isinstance(prev.get("last_idx"), int)
            and prev.get("last_idx", -1) >= 0
            and prev_sig is not None
            and sig[1] >= prev_sig[1]  # main db was not truncated/replaced
        )

        days: dict[str, list[float]] = (
            {k: list(v) for k, v in prev["days"].items()} if can_incremental else {}
        )
        last_idx: int = int(prev["last_idx"]) if can_incremental else -1

        conn = cls._open_ro_wal(db_path, has_wal)
        if conn is None:
            # Transient lock while Antigravity commits: keep previous data & retry next 350ms tick
            return prev if prev is not None else {"sig": [0, 0, 0, 0], "cid": db_path.stem, "days": {}, "last_idx": -1}

        try:
            cur = conn.cursor()
            if not can_incremental:
                if not cur.execute(
                    "SELECT 1 FROM sqlite_master WHERE type='table' AND name='gen_metadata'"
                ).fetchone():
                    return {"sig": sig, "cid": db_path.stem, "days": {}, "last_idx": -1}

            step_ts_by_gen: dict[int, int] = {}
            first_step_ts: int | None = None
            if not can_incremental:
                try:
                    for _idx, meta in cur.execute("SELECT idx, metadata FROM steps"):
                        if not isinstance(meta, (bytes, bytearray)):
                            continue
                        sf = decode_pb(bytes(meta))
                        ts = pb_unix_ts(pb_bytes(sf, 1))
                        if ts and first_step_ts is None:
                            first_step_ts = ts
                        f20 = pb_bytes(sf, 20)
                        if ts and f20:
                            gen_idx = pb_int(decode_pb(f20), 3)
                            if gen_idx not in step_ts_by_gen:
                                step_ts_by_gen[gen_idx] = ts
                except sqlite3.Error:
                    pass

            fallback_ts = int(max(sig[0], sig[2]) / 1_000_000_000) or int(time.time())
            seen_rids: set[str] = set()

            rows = (
                cur.execute(
                    "SELECT idx, data FROM gen_metadata WHERE idx > ? ORDER BY idx ASC",
                    (last_idx,),
                ).fetchall()
                if can_incremental
                else cur.execute("SELECT idx, data FROM gen_metadata ORDER BY idx ASC").fetchall()
            )

            for row_idx, blob in rows:
                r_idx = int(row_idx)
                if r_idx > last_idx:
                    last_idx = r_idx
                if not isinstance(blob, (bytes, bytearray)):
                    continue
                chat_b = pb_bytes(decode_pb(bytes(blob)), 1)
                if not chat_b:
                    continue
                chat = decode_pb(chat_b)
                usage_b = pb_bytes(chat, 4)
                if not usage_b:
                    continue
                usage = decode_pb(usage_b)

                inp = pb_int(usage, 2)
                out = pb_int(usage, 3)
                cw = pb_int(usage, 4)
                cr = pb_int(usage, 5)
                th = pb_int(usage, 9)
                resp_out = pb_int(usage, 10)
                if out == 0 and (th or resp_out):
                    out = th + resp_out

                tot = inp + cr + cw + out
                if tot <= 0:
                    continue

                rid_b = pb_bytes(usage, 11)
                rid = rid_b.decode("utf-8", errors="ignore").strip() if rid_b else ""
                if rid:
                    if rid in seen_rids:
                        continue
                    seen_rids.add(rid)

                model_key = pb_detect_model(usage)
                if model_key == "default":
                    model_key = pb_detect_model(chat)

                ts = (
                    pb_unix_ts(pb_bytes(chat, 9))
                    or step_ts_by_gen.get(r_idx)
                    or first_step_ts
                    or fallback_ts
                )
                d_str = datetime.fromtimestamp(ts).astimezone().strftime("%Y-%m-%d")
                cost = calc_cost(inp, cr, cw, out, model_key)

                acc = days.get(d_str)
                if acc is None:
                    days[d_str] = [inp, cr, cw, out, th, tot, round(cost, 6)]
                else:
                    acc[0] += inp
                    acc[1] += cr
                    acc[2] += cw
                    acc[3] += out
                    acc[4] += th
                    acc[5] += tot
                    acc[6] = round(acc[6] + cost, 6)
        except sqlite3.Error:
            return prev if prev is not None else {"sig": [0, 0, 0, 0], "cid": db_path.stem, "days": {}, "last_idx": -1}
        finally:
            try:
                conn.close()
            except sqlite3.Error:
                pass

        return {"sig": sig, "cid": db_path.stem, "days": days, "last_idx": last_idx}

    @classmethod
    def _parse_json_rollup(cls, fp: Path, mtime: float) -> dict[str, list[float]]:
        acc = [0, 0, 0, 0, 0, 0, 0.0]

        def walk(obj, model_hint: str = "default"):
            if isinstance(obj, dict):
                m_str = obj.get("model") or obj.get("modelName") or obj.get("model_id")
                cur_m = classify_model(m_str) if isinstance(m_str, str) else model_hint

                inp = next((obj[k] for k in ("input_tokens", "inputTokens", "promptTokenCount") if isinstance(obj.get(k), int)), 0)
                cr = next((obj[k] for k in ("cache_read_tokens", "cacheReadInputTokens", "cachedContentTokenCount") if isinstance(obj.get(k), int)), 0)
                cw = next((obj[k] for k in ("cache_write_tokens", "cacheCreationInputTokens") if isinstance(obj.get(k), int)), 0)
                out = next((obj[k] for k in ("output_tokens", "outputTokens", "candidatesTokenCount") if isinstance(obj.get(k), int)), 0)
                th = next((obj[k] for k in ("thinking_tokens", "reasoningTokens", "thoughtsTokenCount") if isinstance(obj.get(k), int)), 0)
                tot = next((obj[k] for k in ("total_tokens", "totalTokens", "totalTokenCount") if isinstance(obj.get(k), int)), 0)

                if inp or cr or cw or out or tot:
                    acc[0] += inp
                    acc[1] += cr
                    acc[2] += cw
                    acc[3] += out
                    acc[4] += th
                    acc[5] += max(tot, inp + cr + cw + out)
                    acc[6] += calc_cost(inp, cr, cw, out, cur_m)

                for v in obj.values():
                    walk(v, cur_m)
            elif isinstance(obj, list):
                for item in obj:
                    walk(item, model_hint)

        try:
            text = fp.read_text(encoding="utf-8", errors="ignore")
            if fp.suffix.lower() == ".jsonl":
                for line in text.splitlines():
                    line = line.strip()
                    if line:
                        walk(json.loads(line))
            else:
                walk(json.loads(text))
        except (json.JSONDecodeError, OSError):
            return {}

        if acc[5] <= 0:
            return {}
        d_str = datetime.fromtimestamp(mtime).astimezone().strftime("%Y-%m-%d")
        acc[6] = round(acc[6], 6)
        return {d_str: acc}

    @staticmethod
    def _build_summary(daily: dict[str, list[float]], sessions: int) -> dict:
        timeline = []
        c_in = c_cr = c_cw = c_out = c_th = c_tot = 0
        c_cost = 0.0

        for d_str in sorted(daily.keys()):
            v = daily[d_str]
            d_in, d_cr, d_cw, d_out, d_th, d_tot, d_cost = (
                int(v[0]),
                int(v[1]),
                int(v[2]),
                int(v[3]),
                int(v[4]),
                int(v[5]),
                float(v[6]),
            )
            c_in += d_in
            c_cr += d_cr
            c_cw += d_cw
            c_out += d_out
            c_th += d_th
            c_tot += d_tot
            c_cost += d_cost
            timeline.append(
                {
                    "date": d_str,
                    "daily_input": d_in,
                    "daily_cache_read": d_cr,
                    "daily_cache_write": d_cw,
                    "daily_output": d_out,
                    "daily_total": d_tot,
                    "daily_cost": d_cost,
                    "cum_total": c_tot,
                    "cum_cost": c_cost,
                }
            )

        now_d = datetime.now().astimezone().date()
        today_v = daily.get(now_d.strftime("%Y-%m-%d"))
        today_tok = int(today_v[5]) if today_v else 0
        today_cost = float(today_v[6]) if today_v else 0.0

        last_7d_tok = 0
        last_7d_cost = 0.0
        for d_str, v in daily.items():
            if (now_d - datetime.strptime(d_str, "%Y-%m-%d").date()).days < 7:
                last_7d_tok += int(v[5])
                last_7d_cost += float(v[6])

        return {
            "total": c_tot,
            "input": c_in,
            "cache_read": c_cr,
            "cache_write": c_cw,
            "output": c_out,
            "thinking": c_th,
            "cost": c_cost,
            "today": today_tok,
            "today_cost": today_cost,
            "last_7d": last_7d_tok,
            "last_7d_cost": last_7d_cost,
            "sessions": sessions,
            "timeline": timeline,
        }


# ---------------------------------------------------------------------------
# Activity-Driven Background Live Quota Engine
# ---------------------------------------------------------------------------
class LiveQuotaEngine(QThread):
    quota_updated = pyqtSignal(str, dict)
    bin_resolved = pyqtSignal(str)

    def __init__(self, stop_event: threading.Event, wake_event: threading.Event, cached_bin: str = ""):
        super().__init__()
        self.stop_event = stop_event
        self.wake_event = wake_event
        self.cached_bin = cached_bin

    def run(self):
        agy_bin = find_agy_binary(self.cached_bin)
        if agy_bin and agy_bin != self.cached_bin:
            self.bin_resolved.emit(agy_bin)

        last_fetch_mono = 0.0
        while not self.stop_event.is_set():
            self.wake_event.clear()
            last_fetch_mono = time.monotonic()

            accounts = discover_account_dirs()
            if accounts:
                with ThreadPoolExecutor(max_workers=max(1, min(6, len(accounts)))) as pool:
                    futs = {pool.submit(self._fetch, agy_bin, a): a["id"] for a in accounts}
                    for fut in as_completed(futs):
                        if self.stop_event.is_set():
                            break
                        acc_id = futs[fut]
                        try:
                            payload = fut.result()
                        except Exception as exc:
                            payload = {"error": str(exc)}
                        self.quota_updated.emit(acc_id, payload)

            # Wait up to 10s, or wake early (after 4.5s cooldown) if new tokens arrive
            deadline = time.monotonic() + 10.0
            while not self.stop_event.is_set():
                now = time.monotonic()
                if now >= deadline:
                    break
                if self.wake_event.is_set() and (now - last_fetch_mono) >= 4.5:
                    break
                self.stop_event.wait(0.2)

    @staticmethod
    def _fetch(agy_bin: str, acc: dict) -> dict:
        env = os.environ.copy()
        if not acc["is_default"]:
            env["GEMINI_HOME"] = str(acc["gemini_home"])

        cmd = [agy_bin, "-p", "/usage", "--output-format", "json"]
        if sys.platform == "win32" and agy_bin.lower().endswith((".cmd", ".bat")):
            cmd = ["cmd.exe", "/c"] + cmd

        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        try:
            res = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                check=True,
                timeout=10,
                env=env,
                creationflags=flags,
            )
            raw = res.stdout.strip()
            try:
                return json.loads(raw)
            except json.JSONDecodeError:
                s, e = raw.find("{"), raw.rfind("}")
                if s != -1 and e > s:
                    return json.loads(raw[s : e + 1])
                return {"error": "Invalid JSON"}
        except FileNotFoundError:
            return {"error": "agy not found"}
        except subprocess.CalledProcessError as e:
            return {"error": (e.stderr or e.stdout or "CLI error").strip()[:120]}
        except subprocess.TimeoutExpired:
            return {"error": "Timed out"}


# ---------------------------------------------------------------------------
# Frameless Edge Resizer & Draggable Header
# ---------------------------------------------------------------------------
class FramelessEdgeResizer(QObject):
    MARGIN = 6

    def __init__(self, window: QMainWindow):
        super().__init__(window)
        self.win = window
        self._cursor_active = False

    def _hit_edges(self, local_pos) -> tuple[list[Qt.Edge], Qt.CursorShape | None]:
        r = self.win.rect()
        x, y = int(local_pos.x()), int(local_pos.y())
        m = self.MARGIN

        left = x <= m
        right = x >= r.width() - m
        top = y <= m
        bottom = y >= r.height() - m

        edges: list[Qt.Edge] = []
        if left:
            edges.append(Qt.Edge.LeftEdge)
        elif right:
            edges.append(Qt.Edge.RightEdge)
        if top:
            edges.append(Qt.Edge.TopEdge)
        elif bottom:
            edges.append(Qt.Edge.BottomEdge)

        if (left and top) or (right and bottom):
            return edges, Qt.CursorShape.SizeFDiagCursor
        if (right and top) or (left and bottom):
            return edges, Qt.CursorShape.SizeBDiagCursor
        if left or right:
            return edges, Qt.CursorShape.SizeHorCursor
        if top or bottom:
            return edges, Qt.CursorShape.SizeVerCursor
        return [], None

    def eventFilter(self, obj, event):
        if self.win.isMaximized() or not isinstance(obj, QWidget):
            return False
        if obj.window() is not self.win:
            return False

        etype = event.type()
        if etype == QEvent.Type.MouseMove:
            if event.buttons() == Qt.MouseButton.NoButton:
                local_pt = self.win.mapFromGlobal(QCursor.pos())
                edges, shape = self._hit_edges(local_pt)
                if edges and shape is not None:
                    self.win.setCursor(shape)
                    self._cursor_active = True
                elif self._cursor_active:
                    self.win.unsetCursor()
                    self._cursor_active = False
        elif etype == QEvent.Type.MouseButtonPress and event.button() == Qt.MouseButton.LeftButton:
            local_pt = self.win.mapFromGlobal(QCursor.pos())
            edges, _ = self._hit_edges(local_pt)
            if edges:
                wh = self.win.windowHandle()
                if wh is not None:
                    combined = edges[0]
                    for e in edges[1:]:
                        combined |= e
                    wh.startSystemResize(combined)
                    return True
        return False


class DragHeader(QWidget):
    def __init__(self, window: QMainWindow):
        super().__init__(window)
        self.win = window
        self._drag_offset = None

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            wh = self.win.windowHandle()
            if wh is not None and wh.startSystemMove():
                event.accept()
                return
            self._drag_offset = event.globalPosition().toPoint() - self.win.frameGeometry().topLeft()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if self._drag_offset is not None and (event.buttons() & Qt.MouseButton.LeftButton):
            self.win.move(event.globalPosition().toPoint() - self._drag_offset)
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        self._drag_offset = None
        super().mouseReleaseEvent(event)

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            if self.win.isMaximized():
                self.win.showNormal()
            else:
                self.win.showMaximized()
            event.accept()
            return
        super().mouseDoubleClickEvent(event)


# ---------------------------------------------------------------------------
# Minimal Horizontal Quota Bar & Tile
# ---------------------------------------------------------------------------
class QuotaBarCanvas(QWidget):
    def __init__(self):
        super().__init__()
        self.pct: float = 0.0
        self.disabled: bool = False
        self.setFixedHeight(8)

    def set_value(self, pct: float, disabled: bool = False):
        new_pct = max(0.0, min(100.0, pct))
        if new_pct != self.pct or disabled != self.disabled:
            self.pct = new_pct
            self.disabled = disabled
            self.update()

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)

        rect = QRectF(0, 1, self.width(), self.height() - 2)
        radius = rect.height() / 2.0

        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#1C1C22"))
        p.drawRoundedRect(rect, radius, radius)

        if self.disabled:
            p.end()
            return

        if self.pct > 50:
            col = QColor("#10B981")
        elif self.pct > 20:
            col = QColor("#F59E0B")
        else:
            col = QColor("#EF4444")

        if self.pct > 0:
            fill_w = max(rect.height(), rect.width() * (self.pct / 100.0))
            p.setBrush(col)
            p.drawRoundedRect(QRectF(0, 1, min(rect.width(), fill_w), rect.height()), radius, radius)
        else:
            p.setBrush(QColor(239, 68, 68, 125))
            p.drawRoundedRect(QRectF(0, 1, rect.height(), rect.height()), radius, radius)
        p.end()


class QuotaGroupTile(QFrame):
    def __init__(self, title: str):
        super().__init__()
        self.setObjectName("Panel")
        self.reset_dt: datetime | None = None
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(18, 13, 18, 13)
        lay.setSpacing(8)

        top = QHBoxLayout()
        self.title_lbl = QLabel(title)
        self.title_lbl.setObjectName("CardHeading")
        self.pct_lbl = QLabel("—")
        self.pct_lbl.setObjectName("QuotaPct")
        top.addWidget(self.title_lbl)
        top.addStretch()
        top.addWidget(self.pct_lbl)
        lay.addLayout(top)

        self.weekly_bar = QuotaBarCanvas()
        lay.addWidget(self.weekly_bar)

        meta = QHBoxLayout()
        self.weekly_meta = QLabel("Weekly · syncing...")
        self.weekly_meta.setObjectName("MutedMono")
        self.five_meta = QLabel("5h · —")
        self.five_meta.setObjectName("MutedMono")
        meta.addWidget(self.weekly_meta)
        meta.addStretch()
        meta.addWidget(self.five_meta)
        lay.addLayout(meta)

        self.five_bar = QuotaBarCanvas()
        self.five_bar.setFixedHeight(5)
        lay.addWidget(self.five_bar)

    def set_group_data(
        self,
        weekly_pct: float | None,
        weekly_reset: datetime | None,
        five_pct: float | None,
        five_disabled: bool,
    ):
        self.reset_dt = weekly_reset

        if weekly_pct is None:
            self.pct_lbl.setText("—")
            self.pct_lbl.setStyleSheet("color: #71717A; background: transparent;")
            self.weekly_bar.set_value(0, disabled=True)
            self.weekly_meta.setText("Weekly · unavailable")
        else:
            self.pct_lbl.setText(f"{weekly_pct:.0f}%")
            if weekly_pct > 50:
                c = "#34D399"
            elif weekly_pct > 20:
                c = "#FBBF24"
            else:
                c = "#F87171"
            self.pct_lbl.setStyleSheet(f"color: {c}; background: transparent;")
            self.weekly_bar.set_value(weekly_pct, disabled=False)
            self.tick_countdown()

        if five_disabled:
            self.five_bar.set_value(0, disabled=True)
            self.five_meta.setText("5h · Paused")
        elif five_pct is not None:
            self.five_bar.set_value(five_pct, disabled=False)
            self.five_meta.setText(f"5h · {five_pct:.0f}%")
        else:
            self.five_bar.set_value(0, disabled=True)
            self.five_meta.setText("5h · —")

    def tick_countdown(self):
        if self.reset_dt is not None:
            self.weekly_meta.setText(f"Weekly · resets in {fmt_countdown(self.reset_dt)}")


# ---------------------------------------------------------------------------
# Interactive Lifetime & Daily Token Graph (Real-Time Updates)
# ---------------------------------------------------------------------------
class TokenGraph(QWidget):
    def __init__(self):
        super().__init__()
        self.timeline: list[dict] = []
        self.mode: str = "cumulative"
        self.hover_idx: int | None = None
        self.setMouseTracking(True)
        self.setMinimumHeight(230)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)

        self._pl = 56
        self._pr = 16
        self._pt = 16
        self._pb = 28

    def set_data(self, timeline: list[dict]):
        self.timeline = timeline
        if self.hover_idx is not None and self.hover_idx >= len(timeline):
            self.hover_idx = None
        self.update()

    def set_mode(self, mode: str):
        if mode != self.mode:
            self.mode = mode
            self.update()

    def _rect(self) -> QRectF:
        return QRectF(
            self._pl,
            self._pt,
            max(10, self.width() - self._pl - self._pr),
            max(10, self.height() - self._pt - self._pb),
        )

    def mouseMoveEvent(self, event):
        if not self.timeline:
            return
        r = self._rect()
        x = event.position().x()
        if r.left() - 10 <= x <= r.right() + 10:
            n = len(self.timeline)
            idx = 0 if n == 1 else int(round(max(0.0, min(1.0, (x - r.left()) / r.width())) * (n - 1)))
            if idx != self.hover_idx:
                self.hover_idx = idx
                self.update()
        elif self.hover_idx is not None:
            self.hover_idx = None
            self.update()

    def leaveEvent(self, _event):
        if self.hover_idx is not None:
            self.hover_idx = None
            self.update()

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.TextAntialiasing)

        r = self._rect()
        if not self.timeline:
            p.setPen(QColor("#52525B"))
            p.setFont(QFont("Segoe UI", 9))
            p.drawText(r, Qt.AlignmentFlag.AlignCenter, "Syncing token history...")
            p.end()
            return

        vals = [d["cum_total"] if self.mode == "cumulative" else d["daily_total"] for d in self.timeline]
        y_max = max(1, max(vals)) * 1.12

        axis_font = QFont("Segoe UI", 8)
        p.setFont(axis_font)
        grid_pen = QPen(QColor("#18181D"), 1, Qt.PenStyle.SolidLine)
        for i in range(5):
            frac = i / 4.0
            y = r.bottom() - frac * r.height()
            p.setPen(grid_pen)
            p.drawLine(QPointF(r.left(), y), QPointF(r.right(), y))
            p.setPen(QColor("#52525B"))
            p.drawText(
                QRectF(0, y - 9, self._pl - 10, 18),
                Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter,
                fmt_compact(frac * y_max),
            )

        n = len(self.timeline)
        xs = [r.left() + (r.width() * 0.5 if n == 1 else (i / (n - 1)) * r.width()) for i in range(n)]

        if self.mode == "cumulative":
            pts = [QPointF(xs[i], r.bottom() - (vals[i] / y_max) * r.height()) for i in range(n)]
            if n == 1:
                path = QPainterPath(QPointF(r.left(), pts[0].y()))
                path.lineTo(pts[0])
            else:
                path = QPainterPath(pts[0])
                for i in range(n - 1):
                    p0, p1 = pts[i], pts[i + 1]
                    mx = (p0.x() + p1.x()) / 2.0
                    path.cubicTo(QPointF(mx, p0.y()), QPointF(mx, p1.y()), p1)

            fill = QPainterPath(path)
            fill.lineTo(QPointF(pts[-1].x(), r.bottom()))
            fill.lineTo(QPointF(pts[0].x() if n > 1 else r.left(), r.bottom()))
            fill.closeSubpath()

            grad = QLinearGradient(0, r.top(), 0, r.bottom())
            grad.setColorAt(0.0, QColor(129, 140, 248, 70))
            grad.setColorAt(1.0, QColor(10, 10, 12, 0))
            p.fillPath(fill, QBrush(grad))

            p.setPen(QPen(QColor("#A5B4FC"), 2.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.drawPath(path)

            # Live endpoint indicator dot on the rightmost point
            last_pt = pts[-1]
            p.setBrush(QColor(165, 180, 252, 65))
            p.setPen(Qt.PenStyle.NoPen)
            p.drawEllipse(last_pt, 5.5, 5.5)
            p.setBrush(QColor("#E0E7FF"))
            p.drawEllipse(last_pt, 2.5, 2.5)
        else:
            slot_w = r.width() / max(1, n)
            bar_w = max(3.0, min(22.0, slot_w * 0.62))
            for i, d in enumerate(self.timeline):
                cx = xs[i]
                h_cache = ((d["daily_cache_read"] + d["daily_cache_write"]) / y_max) * r.height()
                h_inp = (d["daily_input"] / y_max) * r.height()
                h_out = (d["daily_output"] / y_max) * r.height()
                alpha = 245 if (self.hover_idx is None or self.hover_idx == i) else 90
                yc = r.bottom()
                for sh, col in (
                    (h_cache, QColor(129, 140, 248, alpha)),
                    (h_inp, QColor(56, 189, 248, alpha)),
                    (h_out, QColor(52, 211, 153, alpha)),
                ):
                    if sh > 0.5:
                        p.setBrush(col)
                        p.setPen(Qt.PenStyle.NoPen)
                        p.drawRoundedRect(QRectF(cx - bar_w / 2, yc - sh, bar_w, sh), 2.0, 2.0)
                        yc -= sh

        p.setPen(QColor("#52525B"))
        p.setFont(axis_font)
        lc = min(6, n)
        idxs = [0] if lc == 1 else sorted({int(round(i * (n - 1) / (lc - 1))) for i in range(lc)})
        for idx in idxs:
            ds = self.timeline[idx]["date"]
            try:
                label = datetime.strptime(ds, "%Y-%m-%d").strftime("%b %d")
            except ValueError:
                label = ds
            p.drawText(QRectF(xs[idx] - 30, r.bottom() + 6, 60, 16), Qt.AlignmentFlag.AlignCenter, label)

        if self.hover_idx is not None and 0 <= self.hover_idx < n:
            d = self.timeline[self.hover_idx]
            hx = xs[self.hover_idx]
            hy = r.bottom() - (vals[self.hover_idx] / y_max) * r.height()

            p.setPen(QPen(QColor(255, 255, 255, 40), 1, Qt.PenStyle.DashLine))
            p.drawLine(QPointF(hx, r.top()), QPointF(hx, r.bottom()))

            if self.mode == "cumulative":
                p.setBrush(QColor("#FAFAFA"))
                p.setPen(QPen(QColor("#818CF8"), 2))
                p.drawEllipse(QPointF(hx, hy), 3.5, 3.5)

            try:
                nd = datetime.strptime(d["date"], "%Y-%m-%d").strftime("%b %d, %Y")
            except ValueError:
                nd = d["date"]

            lines = [
                (nd, QColor("#FAFAFA"), True),
                (f"Lifetime   {fmt_compact(d['cum_total'])}  ({fmt_usd(d['cum_cost'])})", QColor("#E4E4E7"), False),
                (f"Day        +{fmt_compact(d['daily_total'])}  ({fmt_usd(d['daily_cost'])})", QColor("#34D399"), False),
                (f"Cache      {fmt_compact(d['daily_cache_read'] + d['daily_cache_write'])}", QColor("#818CF8"), False),
                (f"In / Out   {fmt_compact(d['daily_input'])} / {fmt_compact(d['daily_output'])}", QColor("#71717A"), False),
            ]

            tf = QFont("Segoe UI", 8)
            tb = QFont("Segoe UI", 8, QFont.Weight.DemiBold)
            fm = QFontMetrics(tf)
            bw = max(fm.horizontalAdvance(t) for t, _, _ in lines) + 24
            bh = len(lines) * 16 + 14

            tx = hx + 12 if hx + 12 + bw < r.right() else hx - bw - 12
            ty = max(r.top() + 4, min(hy - bh / 2, r.bottom() - bh - 4))

            p.setBrush(QColor(17, 17, 20, 242))
            p.setPen(QPen(QColor("#27272A"), 1))
            p.drawRoundedRect(QRectF(tx, ty, bw, bh), 7, 7)

            yc = ty + 7
            for txt, col, bold in lines:
                p.setFont(tb if bold else tf)
                p.setPen(col)
                p.drawText(QRectF(tx + 12, yc, bw - 24, 16), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, txt)
                yc += 16

        p.end()


# ---------------------------------------------------------------------------
# Minimal KPI Cell & Custom Taskbar Icon
# ---------------------------------------------------------------------------
class KpiCell(QFrame):
    def __init__(self, title: str, accent: str = "#FAFAFA"):
        super().__init__()
        self.setObjectName("Panel")
        lay = QVBoxLayout(self)
        lay.setContentsMargins(15, 12, 15, 12)
        lay.setSpacing(2)

        self.t_lbl = QLabel(title.upper())
        self.t_lbl.setObjectName("MicroLabel")
        self.v_lbl = QLabel("—")
        self.v_lbl.setObjectName("KpiValue")
        self.v_lbl.setStyleSheet(f"color: {accent}; background: transparent;")
        self.s_lbl = QLabel(" ")
        self.s_lbl.setObjectName("MutedMono")

        lay.addWidget(self.t_lbl)
        lay.addWidget(self.v_lbl)
        lay.addWidget(self.s_lbl)

    def set_data(self, value: str, sub: str):
        if self.v_lbl.text() != value:
            self.v_lbl.setText(value)
        if self.s_lbl.text() != sub:
            self.s_lbl.setText(sub)


def build_app_icon() -> QIcon:
    pix = QPixmap(64, 64)
    pix.fill(Qt.GlobalColor.transparent)
    p = QPainter(pix)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)

    p.setBrush(QColor("#111114"))
    p.setPen(QPen(QColor("#27272A"), 2))
    p.drawRoundedRect(QRectF(2, 2, 60, 60), 15, 15)

    grad = QLinearGradient(16, 48, 48, 16)
    grad.setColorAt(0.0, QColor("#38BDF8"))
    grad.setColorAt(1.0, QColor("#A855F7"))

    path = QPainterPath()
    path.moveTo(32, 14)
    path.lineTo(48, 48)
    path.lineTo(40, 48)
    path.lineTo(32, 30)
    path.lineTo(24, 48)
    path.lineTo(16, 48)
    path.closeSubpath()

    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(QBrush(grad))
    p.drawPath(path)
    p.end()
    return QIcon(pix)


# ---------------------------------------------------------------------------
# Main Frameless Instant-Start Real-Time Dashboard
# ---------------------------------------------------------------------------
class AntigravityMonitor(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Antigravity")
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.Window)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setMinimumSize(780, 540)
        self.resize(980, 660)

        self.summary: dict | None = None
        self.quotas: dict[str, dict] = {}
        self.account_count: int = 0
        self.cached_agy_bin: str = ""
        self._snap_dirty: bool = False
        self._tick_count: int = 0

        self._stop_event = threading.Event()
        self._tok_force = threading.Event()
        self._quota_wake = threading.Event()
        self._tok_engine: LiveTokenEngine | None = None
        self._quota_engine: LiveQuotaEngine | None = None

        self._build_ui()
        self._apply_styles()
        self._bind_shortcuts()

        # Instant paint from last snapshot (<2ms, zero disk walks on UI thread)
        self._load_snapshot()

        self._resizer = FramelessEdgeResizer(self)
        app = QApplication.instance()
        if app is not None:
            app.installEventFilter(self._resizer)

        # Smooth 1s clock & countdown tick
        self.clock = QTimer(self)
        self.clock.timeout.connect(self._on_second_tick)
        self.clock.start(1000)

        # Launch background engines right after the first frame is visible
        QTimer.singleShot(0, self._start_engines)

    def _start_engines(self):
        self._tok_engine = LiveTokenEngine(self._stop_event, self._tok_force)
        self._tok_engine.summary_ready.connect(self._on_summary_ready)
        self._tok_engine.start()

        self._quota_engine = LiveQuotaEngine(self._stop_event, self._quota_wake, self.cached_agy_bin)
        self._quota_engine.quota_updated.connect(self._on_quota_updated)
        self._quota_engine.bin_resolved.connect(self._on_bin_resolved)
        self._quota_engine.start()

    def _build_ui(self):
        outer = QWidget()
        outer.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setCentralWidget(outer)

        outer_lay = QVBoxLayout(outer)
        outer_lay.setContentsMargins(0, 0, 0, 0)

        self.shell = QFrame()
        self.shell.setObjectName("WindowShell")
        outer_lay.addWidget(self.shell)

        root = QVBoxLayout(self.shell)
        root.setContentsMargins(22, 16, 22, 18)
        root.setSpacing(12)

        # ---- Integrated Draggable Header Bar ----
        self.header = DragHeader(self)
        top = QHBoxLayout(self.header)
        top.setContentsMargins(0, 0, 0, 2)
        top.setSpacing(10)

        self.pulse_dot = QLabel("●")
        self.pulse_dot.setStyleSheet("color: #34D399; font-size: 9px; background: transparent;")
        title = QLabel("Antigravity")
        title.setObjectName("AppTitle")
        self.status_lbl = QLabel("· live")
        self.status_lbl.setObjectName("MutedMono")

        top.addWidget(self.pulse_dot)
        top.addWidget(title)
        top.addWidget(self.status_lbl)
        top.addStretch()

        self.refresh_btn = QPushButton("↻")
        self.refresh_btn.setObjectName("WinBtn")
        self.refresh_btn.setFixedSize(28, 28)
        self.refresh_btn.setToolTip("Force Refresh (F5)")
        self.refresh_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.refresh_btn.clicked.connect(self._force_refresh)
        top.addWidget(self.refresh_btn)

        sep = QFrame()
        sep.setFixedSize(1, 14)
        sep.setStyleSheet("background-color: #222228; border: none;")
        top.addWidget(sep)

        btn_min = QPushButton("–")
        btn_min.setObjectName("WinBtn")
        btn_min.setFixedSize(28, 28)
        btn_min.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_min.clicked.connect(self.showMinimized)

        self.btn_max = QPushButton("□")
        self.btn_max.setObjectName("WinBtn")
        self.btn_max.setFixedSize(28, 28)
        self.btn_max.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_max.clicked.connect(self._toggle_max)

        btn_close = QPushButton("×")
        btn_close.setObjectName("CloseBtn")
        btn_close.setFixedSize(28, 28)
        btn_close.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_close.clicked.connect(self.close)

        top.addWidget(btn_min)
        top.addWidget(self.btn_max)
        top.addWidget(btn_close)
        root.addWidget(self.header)

        # ---- 5 Minimal KPI Cards ----
        kpis = QGridLayout()
        kpis.setSpacing(10)
        self.kpi_total = KpiCell("Lifetime Tokens", "#FAFAFA")
        self.kpi_usd = KpiCell("Est. Value (USD)", "#34D399")
        self.kpi_cache = KpiCell("Cache", "#E4E4E7")
        self.kpi_input = KpiCell("Input", "#E4E4E7")
        self.kpi_output = KpiCell("Output", "#E4E4E7")

        kpis.addWidget(self.kpi_total, 0, 0)
        kpis.addWidget(self.kpi_usd, 0, 1)
        kpis.addWidget(self.kpi_cache, 0, 2)
        kpis.addWidget(self.kpi_input, 0, 3)
        kpis.addWidget(self.kpi_output, 0, 4)
        root.addLayout(kpis)

        # ---- Remaining Quota Bars ----
        q_row = QHBoxLayout()
        q_row.setSpacing(10)
        self.tile_gemini = QuotaGroupTile("Gemini Models")
        self.tile_claude = QuotaGroupTile("Claude & GPT")
        q_row.addWidget(self.tile_gemini, stretch=1)
        q_row.addWidget(self.tile_claude, stretch=1)
        root.addLayout(q_row)

        # ---- Token Usage Graph Panel ----
        graph_panel = QFrame()
        graph_panel.setObjectName("Panel")
        gl = QVBoxLayout(graph_panel)
        gl.setContentsMargins(18, 13, 18, 12)
        gl.setSpacing(8)

        gh = QHBoxLayout()
        g_title = QLabel("Token Usage")
        g_title.setObjectName("CardHeading")
        self.graph_meta = QLabel("")
        self.graph_meta.setObjectName("MutedMono")

        mode_box = QFrame()
        mode_box.setObjectName("Segmented")
        ml = QHBoxLayout(mode_box)
        ml.setContentsMargins(3, 3, 3, 3)
        ml.setSpacing(2)

        self.mode_group = QButtonGroup(self)
        self.mode_group.setExclusive(True)

        self.btn_life = QPushButton("Lifetime")
        self.btn_life.setObjectName("SegBtn")
        self.btn_life.setCheckable(True)
        self.btn_life.setChecked(True)
        self.btn_life.setCursor(Qt.CursorShape.PointingHandCursor)

        self.btn_day = QPushButton("Daily")
        self.btn_day.setObjectName("SegBtn")
        self.btn_day.setCheckable(True)
        self.btn_day.setCursor(Qt.CursorShape.PointingHandCursor)

        self.mode_group.addButton(self.btn_life, 0)
        self.mode_group.addButton(self.btn_day, 1)
        self.mode_group.idClicked.connect(lambda bid: self.graph.set_mode("cumulative" if bid == 0 else "daily"))

        ml.addWidget(self.btn_life)
        ml.addWidget(self.btn_day)

        gh.addWidget(g_title)
        gh.addSpacing(10)
        gh.addWidget(self.graph_meta)
        gh.addStretch()
        gh.addWidget(mode_box)
        gl.addLayout(gh)

        self.graph = TokenGraph()
        gl.addWidget(self.graph, stretch=1)
        root.addWidget(graph_panel, stretch=1)

    def _apply_styles(self, radius: int = 13):
        self.setStyleSheet(
            f"""
            QFrame#WindowShell {{
                background-color: #0A0A0C;
                border: 1px solid #222228;
                border-radius: {radius}px;
                font-family: 'Segoe UI', 'Inter', sans-serif;
                color: #F4F4F5;
            }}
            QLabel {{ background: transparent; border: none; }}
            QLabel#AppTitle {{ font-size: 15px; font-weight: 700; letter-spacing: -0.3px; color: #FAFAFA; }}
            QLabel#CardHeading {{ font-size: 13px; font-weight: 600; color: #E4E4E7; }}
            QLabel#MicroLabel {{ font-size: 9px; font-weight: 600; letter-spacing: 0.9px; color: #71717A; }}
            QLabel#KpiValue {{ font-size: 21px; font-weight: 700; letter-spacing: -0.4px; }}
            QLabel#QuotaPct {{ font-size: 18px; font-weight: 700; font-family: 'Cascadia Code', 'Consolas', monospace; }}
            QLabel#MutedMono {{ font-size: 10px; color: #71717A; font-family: 'Cascadia Code', 'Consolas', monospace; }}

            QFrame#Panel {{
                background-color: #111114;
                border: 1px solid #1E1E22;
                border-radius: 10px;
            }}
            QFrame#Segmented {{
                background-color: #0E0E11;
                border: 1px solid #222228;
                border-radius: 7px;
            }}
            QPushButton#SegBtn {{
                background-color: transparent;
                color: #71717A;
                border: none;
                border-radius: 5px;
                padding: 4px 11px;
                font-size: 11px;
                font-weight: 600;
            }}
            QPushButton#SegBtn:hover {{ color: #D4D4D8; }}
            QPushButton#SegBtn:checked {{
                background-color: #26262C;
                color: #FAFAFA;
            }}

            QPushButton#WinBtn, QPushButton#CloseBtn {{
                background-color: transparent;
                color: #71717A;
                border: none;
                border-radius: 6px;
                font-size: 13px;
                font-weight: 600;
            }}
            QPushButton#WinBtn:hover {{
                background-color: #1C1C22;
                color: #FAFAFA;
            }}
            QPushButton#CloseBtn:hover {{
                background-color: rgba(239, 68, 68, 0.2);
                color: #F87171;
            }}
            """
        )

    def _bind_shortcuts(self):
        QShortcut(QKeySequence("F5"), self, activated=self._force_refresh)
        QShortcut(QKeySequence("Ctrl+R"), self, activated=self._force_refresh)
        QShortcut(QKeySequence("Ctrl+Q"), self, activated=self.close)

    def _toggle_max(self):
        if self.isMaximized():
            self.showNormal()
        else:
            self.showMaximized()

    def changeEvent(self, event):
        if event.type() == QEvent.Type.WindowStateChange:
            maximized = self.isMaximized()
            self.btn_max.setText("❐" if maximized else "□")
            self._apply_styles(radius=0 if maximized else 13)
        super().changeEvent(event)

    def _force_refresh(self):
        self._tok_force.set()
        self._quota_wake.set()

    def _flash_live_dot(self):
        self.pulse_dot.setStyleSheet("color: #A5B4FC; font-size: 9px; background: transparent;")
        QTimer.singleShot(
            450,
            lambda: self.pulse_dot.setStyleSheet("color: #34D399; font-size: 9px; background: transparent;"),
        )

    def _load_snapshot(self):
        if not SNAPSHOT_PATH.is_file():
            return
        try:
            snap = json.loads(SNAPSHOT_PATH.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return

        self.cached_agy_bin = str(snap.get("agy_bin", ""))
        self.account_count = int(snap.get("accounts", 0))
        if isinstance(snap.get("summary"), dict):
            self.summary = snap["summary"]
            self._render_summary()
        if isinstance(snap.get("quotas"), dict):
            self.quotas = snap["quotas"]
            self._render_quotas()
        self._update_status_line()

    def _save_snapshot(self):
        try:
            CACHE_DIR.mkdir(parents=True, exist_ok=True)
            payload = {
                "agy_bin": self.cached_agy_bin,
                "accounts": self.account_count,
                "summary": self.summary,
                "quotas": self.quotas,
            }
            tmp = SNAPSHOT_PATH.with_suffix(".tmp")
            tmp.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
            tmp.replace(SNAPSHOT_PATH)
        except OSError:
            pass

    def _on_bin_resolved(self, path_str: str):
        self.cached_agy_bin = path_str
        self._snap_dirty = True

    def _on_summary_ready(self, summary: dict, account_count: int, increased: bool):
        self.summary = summary
        self.account_count = account_count
        self._render_summary()
        self._update_status_line()
        self._snap_dirty = True
        if increased:
            self._flash_live_dot()
            self._quota_wake.set()

    def _on_quota_updated(self, acc_id: str, payload: dict):
        has_groups = bool(payload.get("command", {}).get("data", {}).get("groups"))
        if has_groups or acc_id not in self.quotas:
            self.quotas[acc_id] = payload
            self._render_quotas()
            self._snap_dirty = True

    def _on_second_tick(self):
        self.tile_gemini.tick_countdown()
        self.tile_claude.tick_countdown()
        self._update_status_line()
        self._tick_count += 1
        if self._snap_dirty and (self._tick_count % 3 == 0):
            self._snap_dirty = False
            self._save_snapshot()

    def _update_status_line(self):
        now = datetime.now().strftime("%H:%M:%S")
        if self.account_count > 0:
            s = "s" if self.account_count != 1 else ""
            self.status_lbl.setText(f"· {self.account_count} account{s} · {now}")
        else:
            self.status_lbl.setText(f"· live · {now}")

    def _render_summary(self):
        s = self.summary
        if not s:
            return
        cache_tot = s["cache_read"] + s["cache_write"]
        prompt_tot = s["input"] + s["cache_read"]
        hit = (s["cache_read"] / prompt_tot * 100.0) if prompt_tot else 0.0

        self.kpi_total.set_data(fmt_compact(s["total"]), f"{s['sessions']:,} sessions")
        self.kpi_usd.set_data(
            fmt_usd(s["cost"]),
            f"7d {fmt_usd(s['last_7d_cost'])} · today {fmt_usd(s['today_cost'])}",
        )
        self.kpi_cache.set_data(fmt_compact(cache_tot), f"{hit:.0f}% hit rate")
        self.kpi_input.set_data(fmt_compact(s["input"]), f"7d · {fmt_compact(s['last_7d'])}")
        self.kpi_output.set_data(fmt_compact(s["output"]), f"today · {fmt_compact(s['today'])}")

        tl = s.get("timeline", [])
        self.graph.set_data(tl)
        self.graph_meta.setText(f"{tl[0]['date']} → {tl[-1]['date']}" if tl else "")

    @staticmethod
    def _aggregate_group(payloads: list[dict], match_key: str) -> tuple[float | None, datetime | None, float | None, bool]:
        weekly_vals: list[float] = []
        weekly_resets: list[datetime] = []
        five_vals: list[float] = []
        five_disabled_flags: list[bool] = []

        for q in payloads:
            groups = q.get("command", {}).get("data", {}).get("groups", [])
            for grp in groups:
                gname = grp.get("name", "").lower()
                is_gemini = "gemini" in gname
                if (match_key == "gemini" and not is_gemini) or (match_key == "claude" and is_gemini):
                    continue
                for b in grp.get("buckets", []):
                    win = b.get("window", "")
                    frac = b.get("remaining_fraction")
                    if not isinstance(frac, (int, float)):
                        continue
                    pct = float(frac) * 100.0 if frac <= 1.0 else float(frac)
                    if win == "weekly":
                        weekly_vals.append(pct)
                        dt = parse_iso_utc(b.get("reset_time", ""))
                        if dt:
                            weekly_resets.append(dt)
                    elif win == "5h":
                        dis = bool(b.get("disabled", False))
                        five_disabled_flags.append(dis)
                        if not dis:
                            five_vals.append(pct)

        w_pct = (sum(weekly_vals) / len(weekly_vals)) if weekly_vals else None
        w_reset = min(weekly_resets) if weekly_resets else None
        f_dis = bool(five_disabled_flags) and all(five_disabled_flags)
        f_pct = (sum(five_vals) / len(five_vals)) if five_vals else None
        return w_pct, w_reset, f_pct, f_dis

    def _render_quotas(self):
        q_list = list(self.quotas.values())
        if not q_list:
            return
        gw, gr, gf, gfd = self._aggregate_group(q_list, "gemini")
        cw, cr, cf, cfd = self._aggregate_group(q_list, "claude")
        self.tile_gemini.set_group_data(gw, gr, gf, gfd)
        self.tile_claude.set_group_data(cw, cr, cf, cfd)

    def closeEvent(self, event):
        self.clock.stop()
        self._stop_event.set()
        if self._snap_dirty:
            self._save_snapshot()
        for t in (self._tok_engine, self._quota_engine):
            if t is not None and t.isRunning():
                t.wait(400)
        event.accept()


def main():
    if sys.platform == "win32":
        try:
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("antigravity.monitor.release")
        except Exception:
            pass

    QApplication.setHighDpiScaleFactorRoundingPolicy(
        Qt.HighDpiScaleFactorRoundingPolicy.PassThrough
    )
    app = QApplication(sys.argv)
    app.setFont(QFont("Segoe UI", 10))
    icon = build_app_icon()
    app.setWindowIcon(icon)

    win = AntigravityMonitor()
    win.setWindowIcon(icon)
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()