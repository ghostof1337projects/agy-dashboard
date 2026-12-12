from __future__ import annotations

import array
import base64
import csv
import ctypes
from ctypes import wintypes
import io
import json
import math
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import wave
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import unquote, urlparse

from PyQt6.QtCore import (
    QEasingCurve,
    QEvent,
    QObject,
    QParallelAnimationGroup,
    QPoint,
    QPointF,
    QPropertyAnimation,
    QRect,
    QRectF,
    Qt,
    QThread,
    QTimer,
    QVariantAnimation,
    pyqtSignal,
)
from PyQt6.QtGui import (
    QAction,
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
    QDialog,
    QFileDialog,
    QFrame,
    QHBoxLayout,
    QLabel,
    QMainWindow,
    QMenu,
    QPushButton,
    QScrollArea,
    QSizePolicy,
    QSystemTrayIcon,
    QVBoxLayout,
    QWidget,
)

# ---------------------------------------------------------------------------
# Configuration, Theme & Pricing
# ---------------------------------------------------------------------------
CACHE_DIR = Path.home() / ".cache"
ROLLUP_CACHE_PATH = CACHE_DIR / "agy_monitor_v15_cache.json"
SNAPSHOT_PATH = CACHE_DIR / "agy_monitor_v15_snap.json"
STARTUP_REG_PATH = r"Software\Microsoft\Windows\CurrentVersion\Run"
STARTUP_REG_NAME = "AntigravityMonitor"

UI_FONT_CSS = "'Segoe UI Variable', 'Segoe UI', 'Inter', sans-serif"
MONO_FONT_CSS = "'Cascadia Mono', 'Cascadia Code', 'Consolas', monospace"

SKIP_DIRS = frozenset(
    {
        "node_modules", ".git", "cache", "cacheddata", "code cache", "gpucache",
        "blob_storage", "antigravity-backup", "backup", "backups", "extensions",
        "logs", "tmp", "temp", "__pycache__", ".venv", "venv",
    }
)
SKIP_JSON_NAMES = frozenset(
    {
        "settings.json", "keybindings.json", "mcp_config.json", "skills.json",
        "google_accounts.json", "oauth_creds.json", "package.json", "package-lock.json",
    }
)

LOW_QUOTA_THRESHOLD: float = 20.0

# USD per 1M tokens: (input, cache_read, cache_write, output)
MODEL_RATES: dict[str, tuple[float, float, float, float]] = {
    "opus": (5.00, 0.50, 6.25, 25.00),
    "sonnet": (3.00, 0.30, 3.75, 15.00),
    "haiku": (0.80, 0.08, 1.00, 4.00),
    "fable": (4.00, 0.40, 5.00, 20.00),
    "carbon": (2.50, 0.25, 2.50, 15.00),
    "neon": (1.50, 0.15, 1.50, 10.00),
    "argon": (1.00, 0.10, 1.00, 6.00),
    "pro": (1.25, 0.125, 1.25, 10.00),
    "hydrogen": (0.30, 0.03, 0.30, 2.50),
    "flash": (0.30, 0.03, 0.30, 2.50),
    "gpt": (2.50, 0.25, 2.50, 10.00),
    "default": (1.50, 0.15, 1.50, 10.00),
}

MODEL_TONES: tuple[str, ...] = (
    "#D8D8E0", "#A4ADC2", "#7E879E", "#C2B8A3", "#A499A8",
    "#7F9997", "#646D82", "#93A08E", "#8C92A8", "#525A6E",
    "#8D899C", "#6D7F92",
)
MODEL_META: dict[str, tuple[str, str]] = {
    "carbon": ("Carbon", "#D4D4DC"),
    "neon": ("Neon", "#A8B1C6"),
    "argon": ("Argon", "#8E97AD"),
    "opus": ("Opus", "#C2B8A3"),
    "sonnet": ("Sonnet", "#A499A8"),
    "haiku": ("Haiku", "#8C8292"),
    "fable": ("Fable", "#B6A5B8"),
    "hydrogen": ("Hydrogen", "#7F9997"),
    "flash": ("Flash", "#7A8FA0"),
    "gpt": ("GPT", "#93A08E"),
    "pro": ("Pro", "#8C92A8"),
    "default": ("Antigravity", "#4A4E59"),
}
MODEL_FULL_NAMES: dict[str, str] = {
    "carbon": "Gemini 4 Carbon",
    "neon": "Gemini 4 Neon",
    "hydrogen": "Gemini 4 Hydrogen",
    "argon": "Gemini 4 Argon",
    "opus": "Claude Opus 5.5",
    "sonnet": "Claude Sonnet 5.5",
    "haiku": "Claude Haiku 5.5",
    "fable": "Claude Fable 5.2",
    "pro": "Gemini 3.1 Pro",
    "flash": "Gemini 3.8 Flash",
    "gpt": "OpenAI GPT",
    "default": "Google Antigravity",
}

# Known Antigravity model catalog (augmented live at runtime via `agy models` & `/usage`)
ANTIGRAVITY_MODELS_LOCK = threading.Lock()
ANTIGRAVITY_MODEL_CATALOG: dict[str, str] = {
    "gemini-4-neon": "Gemini 4 Neon",
    "gemini-4-carbon": "Gemini 4 Carbon",
    "gemini-4-hydrogen": "Gemini 4 Hydrogen",
    "gemini-4-argon": "Gemini 4 Argon",
    "gemini-3.8-flash": "Gemini 3.8 Flash",
    "gemini-3.7-flash": "Gemini 3.7 Flash",
    "gemini-3.6-flash": "Gemini 3.6 Flash",
    "gemini-3.1-pro": "Gemini 3.1 Pro",
    "claude-sonnet-5.5": "Claude Sonnet 5.5",
    "claude-opus-5.5": "Claude Opus 5.5",
    "claude-haiku-5.5": "Claude Haiku 5.5",
    "claude-fable-5.2": "Claude Fable 5.2",
}

_TIER_PAT = r"(?:[-_ (]*(?:extra[-_ ]?high|xhigh|max|high|medium|low|thinking|lite)\)?)?"
MODEL_REGEX = re.compile(
    r"(?:orchestrator[-_ (]*)?"
    r"(?:(?:model[-_ ]+)?(?:anthropic/|google/|openai/|vertex[-_ ]?ai/)?"
    r"(?:gemini[-_ ]?\d+(?:[._-]\d+)?[-_ ]?(?:carbon|neon|hydrogen|argon|pro|flash(?:-lite)?)" + _TIER_PAT +
    r"|claude[-_ ]?(?:opus|sonnet|haiku|fable)(?:[-_ ]?\d+(?:[._-]\d+)?)?" + _TIER_PAT +
    r"|claude[-_ ]?\d+(?:[._-]\d+)?[-_ ]?(?:opus|sonnet|haiku|fable)" + _TIER_PAT +
    r"|gpt[-_ ]?(?:\d+(?:[._-]\d+)?|oss[-_ ]?\d+b)(?:[-_ ]?(?:astra|sol|mini|nano|turbo|codex|pro|high|medium|low))?" +
    r"|(?<![a-z0-9])o[1-9](?:[-_ ]?(?:mini|pro|high))?(?![a-z0-9])" +
    r"|(?<![a-z0-9])(?:opus|sonnet|haiku|fable)[-_ ]+\d+(?:[._-]\d+)?" + _TIER_PAT +
    r"|(?<![a-z0-9])(?:carbon|neon|hydrogen|argon|opus|sonnet|haiku|fable)(?![a-z0-9])))",
    re.IGNORECASE,
)

WIN_PATH_REGEX = re.compile(r"([A-Za-z]:\\(?:[^\\/:*?\"<>|\r\n]+\\){1,6}[^\\/:*?\"<>|\r\n]+)")
UNIX_PATH_REGEX = re.compile(r"(/(?:Users|home|workspace|projects|repos|src)/[^\s\"'<>|]{2,140})")
FILE_URI_REGEX = re.compile(r"file:///[^\s\"'<>|\x00-\x1f]{3,240}", re.IGNORECASE)
UUID_REGEX = re.compile(r"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$")
BASE64_CANDIDATE_RE = re.compile(r"^[A-Za-z0-9+/=_-]{12,}$")

GENERIC_PATH_PARTS = frozenset(
    {
        "users", "home", "desktop", "documents", "downloads", "projects", "repos",
        "code", "dev", "src", "workspace", "workspaces", "appdata", "local", "roaming",
        "temp", "tmp", "x64", "x86", "release", "debug", "build", "dist", "bin", "lib",
        "node_modules", ".gemini", ".t3", "antigravity", "conversations",
    }
)
INTERNAL_PB_WORDS = frozenset(
    {
        "plugin", "goal", "swarm", "agent", "tool", "tools", "task", "tasks",
        "plan", "code", "user", "assistant", "system", "default", "none", "null",
        "true", "false", "text", "file", "files", "chat", "step", "steps",
        "run", "exec", "shell", "bash", "powershell", "cmd", "edit", "read",
        "write", "search", "grep", "list", "view", "create", "update", "delete",
        "error", "success", "pending", "done", "active", "idle", "auto",
        "high", "medium", "low", "extra", "thinking", "output", "input",
        "prompt", "response", "message", "metadata", "context", "workspace",
        "session", "conversation", "thread", "cascade", "orchestrator",
        "executor", "planner", "worker", "main", "master", "root", "index",
    }
)


def _find_latest_cache_file(primary: Path, glob_pat: str, rx_pat: str) -> Path | None:
    if primary.is_file():
        return primary
    if not CACHE_DIR.is_dir():
        return None
    cands: list[tuple[int, Path]] = []
    for p in CACHE_DIR.glob(glob_pat):
        if m := re.search(rx_pat, p.name):
            cands.append((int(m.group(1)), p))
    cands.sort(key=lambda x: x[0], reverse=True)
    return cands[0][1] if cands else None


def find_latest_snapshot_path() -> Path | None:
    return _find_latest_cache_file(SNAPSHOT_PATH, "agy_monitor_v*_snap.json", r"agy_monitor_v(\d+)_snap\.json$")


def find_latest_rollup_cache_path() -> Path | None:
    return ROLLUP_CACHE_PATH if ROLLUP_CACHE_PATH.is_file() else None


# ---------------------------------------------------------------------------
# Formatting, Model Classification & Sanitization
# ---------------------------------------------------------------------------
def classify_model(text: str) -> str:
    low = (text or "").lower()
    for key in ("opus", "sonnet", "haiku", "fable", "carbon", "neon", "hydrogen", "argon", "flash", "gpt", "pro"):
        if key in low:
            return key
    if re.search(r"(?<![a-z0-9])o[1-9](?![a-z0-9])", low):
        return "gpt"
    return "default"


def strip_model_tier(full_name: str) -> str:
    s = re.sub(r"^Orchestrator\s*·\s*", "", full_name or "").strip()
    s = re.sub(r"\s*\((?:Extra High|High|Medium|Low|Max|Thinking)\)\s*$", "", s, flags=re.IGNORECASE).strip()
    return s


def canonical_model_id(full_name: str, fallback_key: str = "default") -> tuple[str, str]:
    """Return (stable_id, clean_display_name) preserving distinct versions like Claude Opus 5.5 vs 4.6."""
    clean = strip_model_tier(full_name)
    if not clean or clean == MODEL_FULL_NAMES["default"]:
        fb = classify_model(fallback_key)
        clean = MODEL_FULL_NAMES.get(fb, MODEL_FULL_NAMES["default"])
    if clean == MODEL_FULL_NAMES["default"]:
        return "default", clean
    slug = re.sub(r"[^a-z0-9.]+", "-", clean.lower()).strip("-")
    return (slug or fallback_key or "default"), clean


def register_antigravity_models(items: list[tuple[str, str]]):
    with ANTIGRAVITY_MODELS_LOCK:
        for raw_id, disp in items:
            cid, cname = canonical_model_id(disp or format_full_model_name(raw_id, classify_model(raw_id)), classify_model(raw_id))
            if cid != "default" and cname:
                ANTIGRAVITY_MODEL_CATALOG[cid] = cname


def get_antigravity_model_catalog() -> dict[str, str]:
    with ANTIGRAVITY_MODELS_LOCK:
        return dict(ANTIGRAVITY_MODEL_CATALOG)


def format_full_model_name(raw: str, model_key: str = "default") -> str:
    if not raw or not isinstance(raw, str):
        return MODEL_FULL_NAMES.get(model_key, MODEL_FULL_NAMES["default"])
    s = raw.strip().strip("()[]\"' ")
    low = re.sub(r"^(?:models/|model[-_ ]+|anthropic/|google/|openai/|vertex[-_ ]?ai/)", "", s.lower()).strip()
    is_orch = "orchestrator" in low

    tier = ""
    for pat, label in (
        (r"extra[-_ ]?high|(?<![a-z0-9])xhigh(?![a-z0-9])", "Extra High"),
        (r"(?<![a-z0-9])max(?![a-z0-9])", "Max"),
        (r"(?<![a-z0-9])high(?![a-z0-9])", "High"),
        (r"(?<![a-z0-9])medium(?![a-z0-9])", "Medium"),
        (r"(?<![a-z0-9])low(?![a-z0-9])", "Low"),
    ):
        if re.search(pat, low):
            tier = label
            break

    def _clean_ver(v: str | None) -> str:
        if not v:
            return ""
        v = re.sub(r"[-_]", ".", v).strip(".")
        if len(v.replace(".", "")) > 4:
            return ""
        return v

    if m := re.search(r"gemini[-_ ]?(\d+(?:[._-]\d+)?)[-_ ]?(carbon|neon|hydrogen|argon|pro|flash(?:-lite)?)", low):
        base = f"Gemini {_clean_ver(m.group(1))} {m.group(2).replace('-', ' ').title()}".replace("  ", " ")
    elif m := re.search(r"claude[-_ ]?(opus|sonnet|haiku|fable)(?:[-_ ]?(\d+(?:[._-]\d+)?))?", low):
        fam = m.group(1).title()
        ver = _clean_ver(m.group(2))
        base = f"Claude {fam} {ver}".strip() if ver else MODEL_FULL_NAMES.get(m.group(1), f"Claude {fam}")
    elif m := re.search(r"claude[-_ ]?(\d+(?:[._-]\d+)?)[-_ ]?(opus|sonnet|haiku|fable)", low):
        ver = _clean_ver(m.group(1))
        fam = m.group(2).title()
        base = f"Claude {fam} {ver}".strip() if ver else MODEL_FULL_NAMES.get(m.group(2), f"Claude {fam}")
    elif m := re.search(r"(?<![a-z0-9])(opus|sonnet|haiku|fable)[-_ ]+(\d+(?:[._-]\d+)?)", low):
        fam = m.group(1).title()
        ver = _clean_ver(m.group(2))
        base = f"Claude {fam} {ver}".strip() if ver else MODEL_FULL_NAMES.get(m.group(1), f"Claude {fam}")
    elif m := re.search(r"gpt[-_ ]?(oss[-_ ]?\d+b|\d+(?:[._-]\d+)?)(?:[-_ ]?(astra|sol|mini|nano|turbo|codex|pro))?", low):
        ver_part = m.group(1).replace("_", "-").upper() if "oss" in m.group(1) else m.group(1).replace("_", ".").replace("-", ".")
        sub = f" {m.group(2).title()}" if m.group(2) else ""
        base = f"GPT-{ver_part}{sub}"
    elif m := re.search(r"(?<![a-z0-9])(o[1-9])(?:[-_ ]?(mini|pro))?(?![a-z0-9])", low):
        sub = f"-{m.group(2)}" if m.group(2) else ""
        base = f"OpenAI {m.group(1)}{sub}"
    else:
        mk = classify_model(low) if model_key == "default" else model_key
        base = MODEL_FULL_NAMES.get(mk, MODEL_FULL_NAMES["default"])

    if tier and tier.lower() not in base.lower():
        base = f"{base} ({tier})"
    if is_orch and not base.lower().startswith("orchestrator"):
        base = f"Orchestrator · {base}"
    return base


def calc_cost(inp: int, cache_r: int, cache_w: int, out: int, model_key: str = "default") -> float:
    fam = model_key if model_key in MODEL_RATES else classify_model(model_key)
    r_in, r_cr, r_cw, r_out = MODEL_RATES.get(fam, MODEL_RATES["default"])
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


def fmt_tick(n: float) -> str:
    n = float(n)
    if abs(n) < 1e-9:
        return "0"
    for thresh, suffix in ((1_000_000_000, "B"), (1_000_000, "M"), (1_000, "K")):
        if abs(n) >= thresh:
            return f"{n / thresh:.2f}".rstrip("0").rstrip(".") + suffix
    return f"{int(round(n)):,}"


def nice_axis_ticks(max_val: float, target_steps: int = 4) -> tuple[float, list[float]]:
    if max_val <= 0:
        return 1.0, [0.0, 1.0]
    raw_step = max_val / max(1, target_steps)
    mag = 10.0 ** math.floor(math.log10(raw_step))
    norm = raw_step / mag
    mult = next((m for m in (1.0, 1.5, 2.0, 2.5, 5.0) if norm <= m), 10.0)
    step = mult * mag
    y_top = math.ceil(max_val / step) * step
    if y_top <= max_val * 1.01:
        y_top += step
    count = int(round(y_top / step))
    return y_top, [round(i * step, 9) for i in range(count + 1)]


def fmt_usd(val: float) -> str:
    if val >= 1000:
        return f"${val:,.2f}"
    if val >= 1:
        return f"${val:.2f}"
    if val > 0:
        return f"${val:.3f}"
    return "$0.00"


def fmt_eta_hours(hours: float) -> str:
    if hours <= 0 or hours > 999:
        return ""
    total_mins = int(round(hours * 60))
    if total_mins < 1:
        return "<1m"
    days, rem_m = divmod(total_mins, 1440)
    hrs, mins = divmod(rem_m, 60)
    if days > 0:
        return f"~{days}d {hrs}h"
    if hrs > 0:
        return f"~{hrs}h {mins:02d}m"
    return f"~{mins}m"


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


def fmt_countdown(target_utc: datetime | None, compact: bool = False) -> str:
    if target_utc is None:
        return ""
    secs = int((target_utc - datetime.now(timezone.utc)).total_seconds())
    if secs <= 0:
        return "ready"
    days, rem = divmod(secs, 86400)
    hours, rem = divmod(rem, 3600)
    mins, s = divmod(rem, 60)
    if compact:
        if days > 0:
            return f"{days}d{hours:02d}h"
        if hours > 0:
            return f"{hours}h{mins:02d}m"
        return f"{mins}m"
    if days > 0:
        return f"{days}d {hours:02d}h {mins:02d}m"
    return f"{hours:02d}h {mins:02d}m {s:02d}s"


def clean_project_name(raw: str) -> str:
    if not raw or not isinstance(raw, str):
        return ""
    chars: list[str] = []
    for ch in raw:
        o = ord(ch)
        if o < 32 or o == 127 or o == 0xFFFD or (0x80 <= o <= 0x9F) or not ch.isprintable():
            break
        chars.append(ch)
    s = re.sub(r"\s+", " ", "".join(chars)).strip(" \t\r\n\"'`.,;:*<>|/")
    while s.endswith(")") and s.count(")") > s.count("("):
        s = s[:-1].rstrip()
    while s.endswith("]") and s.count("]") > s.count("["):
        s = s[:-1].rstrip()
    while s.startswith("(") and s.count("(") > s.count(")"):
        s = s[1:].lstrip()
    if len(s) < 2 or s.lower() in GENERIC_PATH_PARTS:
        return ""
    return s[:42]


def extract_project_from_text(text: str) -> str:
    if not text:
        return ""
    for rx in (WIN_PATH_REGEX, UNIX_PATH_REGEX):
        for m in rx.findall(text):
            parts = [p for p in m.replace("\\", "/").strip("/").split("/") if p]
            if len(parts) < 2:
                continue
            if "." in parts[-1] and not parts[-1].startswith("."):
                parts = parts[:-1]
            for idx, part in enumerate(parts[:-1]):
                if part.lower() in ("projects", "repos", "code", "dev", "workspace", "workspaces", "git"):
                    if cand := clean_project_name(parts[idx + 1]):
                        return cand
            for part in reversed(parts):
                if ":" not in part and (cand := clean_project_name(part)):
                    return cand
    return ""


def uri_to_local_path(uri_or_path: str) -> str:
    if not uri_or_path or not isinstance(uri_or_path, str):
        return ""
    raw = uri_or_path.strip().strip("\"' ")
    if not raw:
        return ""
    if raw.lower().startswith("file://"):
        try:
            parsed = urlparse(raw)
            p = unquote(parsed.path or "")
            if sys.platform == "win32" and len(p) >= 3 and p[0] == "/" and p[2] == ":":
                p = p[1:]
            if parsed.netloc and parsed.netloc.lower() != "localhost":
                p = f"//{parsed.netloc}{p}"
            raw = p
        except ValueError:
            return ""
    try:
        cand = Path(raw)
        if cand.is_file():
            cand = cand.parent
        if cand.is_dir():
            return str(cand)
    except OSError:
        pass
    return ""


def extract_workspace_dir_from_text(text: str) -> str:
    if not text:
        return ""
    for m in FILE_URI_REGEX.findall(text):
        if p := uri_to_local_path(m):
            return p
    for rx in (WIN_PATH_REGEX, UNIX_PATH_REGEX):
        for m in rx.findall(text):
            try:
                cand = Path(m)
                if cand.is_file():
                    cand = cand.parent
                if cand.is_dir():
                    cur = cand
                    for _ in range(5):
                        if any((cur / marker).exists() for marker in (".git", "package.json", "pyproject.toml")):
                            return str(cur)
                        if cur.parent == cur:
                            break
                        cur = cur.parent
                    return str(cand)
            except OSError:
                continue
    return ""


def clean_chat_title(raw: str, require_multi_word: bool = False) -> str:
    if not raw or not isinstance(raw, str):
        return ""
    for ch in raw:
        o = ord(ch)
        if (o < 32 and ch not in "\t\n\r") or o == 127 or o == 0xFFFD:
            return ""
    s = re.sub(r"\s+", " ", raw).strip().strip("\"'`#*-:> ")
    if len(s) < 3:
        return ""
    if len(s) > 90:
        s = s[:87].rstrip() + "…"
    low = s.lower()
    if (
        low in INTERNAL_PB_WORDS
        or UUID_REGEX.match(s)
        or s.startswith(("{", "[", "<", "http://", "https://", "file://", "/", "\\"))
        or re.match(r"^[A-Za-z]:[\\/]", s)
        or "*" in s
        or "\x00" in s
        or MODEL_REGEX.fullmatch(s)
    ):
        return ""
    if any(
        bad in low
        for bad in (
            "type.googleapis.com", "cortex_pb", "antigravity_pb", "agy-customizations",
            "antigravity_guide", "antigravity-guide", "antigravity_", "system instruction",
            "you are ", "application/json", "text/plain", "-----begin", "bearer ",
            ".gemini", ".agent", "skills/", "workflows/",
        )
    ):
        return ""
    if sum(1 for ch in s if ch.isalpha()) < 3 or any(not ch.isprintable() for ch in s):
        return ""
    words = s.split()
    if len(words) == 1:
        if require_multi_word or len(s) > 28 or s.islower() or "_" in s or "-" in s:
            return ""
    else:
        machine_toks = sum(1 for w in words if ("_" in w or re.match(r"^[a-z0-9]+-[a-z0-9-]+$", w)))
        if machine_toks >= max(1, len(words) // 2) and "_" in s:
            return ""
    return s


# ---------------------------------------------------------------------------
# Platform Utilities: Win32 Window/Input Control, Startup & Audio Chimes
# ---------------------------------------------------------------------------
_INPUT_KEYBOARD = 1
_KEYEVENTF_KEYUP = 0x0002
_KEYEVENTF_UNICODE = 0x0004
_VK_CONTROL = 0x11
_VK_BACK = 0x08
_VK_RETURN = 0x0D
_VK_A = 0x41
_VK_K = 0x4B


class _MOUSEINPUT(ctypes.Structure):
    _fields_ = [
        ("dx", ctypes.c_int32), ("dy", ctypes.c_int32),
        ("mouseData", ctypes.c_uint32), ("dwFlags", ctypes.c_uint32),
        ("time", ctypes.c_uint32), ("dwExtraInfo", ctypes.c_size_t),
    ]


class _KEYBDINPUT(ctypes.Structure):
    _fields_ = [
        ("wVk", ctypes.c_uint16), ("wScan", ctypes.c_uint16),
        ("dwFlags", ctypes.c_uint32), ("time", ctypes.c_uint32),
        ("dwExtraInfo", ctypes.c_size_t),
    ]


class _HARDWAREINPUT(ctypes.Structure):
    _fields_ = [("uMsg", ctypes.c_uint32), ("wParamL", ctypes.c_uint16), ("wParamH", ctypes.c_uint16)]


class _INPUT_UNION(ctypes.Union):
    _fields_ = [("mi", _MOUSEINPUT), ("ki", _KEYBDINPUT), ("hi", _HARDWAREINPUT)]


class _INPUT(ctypes.Structure):
    _fields_ = [("type", ctypes.c_uint32), ("union", _INPUT_UNION)]


class _FLASHWINFO(ctypes.Structure):
    _fields_ = [
        ("cbSize", wintypes.UINT), ("hwnd", wintypes.HWND),
        ("dwFlags", wintypes.DWORD), ("uCount", wintypes.UINT), ("dwTimeout", wintypes.DWORD),
    ]


def _win32_set_window_pos(hwnd: int, insert_after: int, flags: int):
    if sys.platform != "win32" or not hwnd:
        return
    try:
        fn = ctypes.windll.user32.SetWindowPos
        fn.argtypes = [
            wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, wintypes.UINT,
        ]
        fn.restype = wintypes.BOOL
        fn(wintypes.HWND(hwnd), wintypes.HWND(insert_after), 0, 0, 0, 0, flags)
    except (OSError, AttributeError, ctypes.ArgumentError):
        pass


def win32_flash_taskbar(hwnd: int, enable: bool):
    if sys.platform != "win32" or not hwnd:
        return
    try:
        info = _FLASHWINFO(ctypes.sizeof(_FLASHWINFO), wintypes.HWND(hwnd), (3 | 12) if enable else 0, 0, 0)
        ctypes.windll.user32.FlashWindowEx(ctypes.byref(info))
    except (OSError, AttributeError):
        pass


def win32_force_foreground(hwnd: int, keep_topmost: bool = True):
    if sys.platform != "win32" or not hwnd:
        return
    try:
        user32, kernel32 = ctypes.windll.user32, ctypes.windll.kernel32
        wh = wintypes.HWND(hwnd)
        user32.ShowWindow(wh, 9 if user32.IsIconic(wh) else 5)
        _win32_set_window_pos(hwnd, -1, 0x0043)
        if not keep_topmost:
            _win32_set_window_pos(hwnd, -2, 0x0043)

        fg_hwnd = user32.GetForegroundWindow()
        cur_tid = kernel32.GetCurrentThreadId()
        fg_tid = user32.GetWindowThreadProcessId(fg_hwnd, None) if fg_hwnd else 0
        attached = bool(fg_tid and fg_tid != cur_tid and user32.AttachThreadInput(fg_tid, cur_tid, True))
        try:
            user32.BringWindowToTop(wh)
            user32.SetForegroundWindow(wh)
        finally:
            if attached:
                user32.AttachThreadInput(fg_tid, cur_tid, False)
    except (OSError, AttributeError):
        pass


def win32_release_topmost(hwnd: int):
    _win32_set_window_pos(hwnd, -2, 0x0013)


def _win32_send_inputs(items: list[_INPUT]) -> bool:
    if sys.platform != "win32" or not items:
        return False
    try:
        arr = (_INPUT * len(items))(*items)
        return ctypes.windll.user32.SendInput(len(items), ctypes.byref(arr), ctypes.sizeof(_INPUT)) == len(items)
    except (OSError, AttributeError):
        return False


def _win32_kb(vk: int = 0, scan: int = 0, flags: int = 0) -> _INPUT:
    inp = _INPUT()
    inp.type = _INPUT_KEYBOARD
    inp.union.ki = _KEYBDINPUT(wVk=vk, wScan=scan, dwFlags=flags, time=0, dwExtraInfo=0)
    return inp


def _win32_send_chord(mod_vk: int, key_vk: int) -> bool:
    return _win32_send_inputs([
        _win32_kb(mod_vk), _win32_kb(key_vk),
        _win32_kb(key_vk, flags=_KEYEVENTF_KEYUP), _win32_kb(mod_vk, flags=_KEYEVENTF_KEYUP),
    ])


def _win32_send_vk(vk: int) -> bool:
    return _win32_send_inputs([_win32_kb(vk), _win32_kb(vk, flags=_KEYEVENTF_KEYUP)])


def _win32_type_unicode(text: str) -> bool:
    if not text:
        return False
    raw_u16 = text.encode("utf-16-le")
    events: list[_INPUT] = []
    for i in range(0, len(raw_u16), 2):
        cu = int.from_bytes(raw_u16[i : i + 2], "little")
        events.append(_win32_kb(0, cu, _KEYEVENTF_UNICODE))
        events.append(_win32_kb(0, cu, _KEYEVENTF_UNICODE | _KEYEVENTF_KEYUP))
    return _win32_send_inputs(events)


def _win32_process_exe_path(pid: int) -> str:
    if sys.platform != "win32" or not pid:
        return ""
    kernel32 = ctypes.windll.kernel32
    handle = kernel32.OpenProcess(0x1000, False, pid)
    if not handle:
        return ""
    try:
        size = wintypes.DWORD(1024)
        buf = ctypes.create_unicode_buffer(1024)
        return buf.value if kernel32.QueryFullProcessImageNameW(handle, 0, buf, ctypes.byref(size)) else ""
    except (OSError, AttributeError):
        return ""
    finally:
        kernel32.CloseHandle(handle)


def is_windows_startup_enabled() -> bool:
    if sys.platform != "win32":
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_PATH, 0, winreg.KEY_READ) as key:
            winreg.QueryValueEx(key, STARTUP_REG_NAME)
            return True
    except OSError:
        return False


def set_windows_startup(enabled: bool) -> bool:
    if sys.platform != "win32":
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_PATH, 0, winreg.KEY_SET_VALUE) as key:
            if enabled:
                if getattr(sys, "frozen", False):
                    cmd = f'"{Path(sys.executable).resolve()}" --minimized'
                else:
                    py_exe = Path(sys.executable)
                    runner = py_exe.with_name("pythonw.exe") if py_exe.with_name("pythonw.exe").is_file() else py_exe
                    cmd = f'"{runner}" "{Path(sys.argv[0]).resolve()}" --minimized'
                winreg.SetValueEx(key, STARTUP_REG_NAME, 0, winreg.REG_SZ, cmd)
            else:
                try:
                    winreg.DeleteValue(key, STARTUP_REG_NAME)
                except FileNotFoundError:
                    pass
        return True
    except OSError:
        return False


_WAV_CACHE: dict[str, bytes] = {}
_WAV_LOCK = threading.Lock()


def _synth_wav(notes: tuple[tuple[float, float, float, float], ...], total_dur: float) -> bytes:
    sr = 22050
    total_samples = int(sr * total_dur)
    mix = [0.0] * total_samples
    for start_s, dur_s, freq, gain in notes:
        i0 = int(start_s * sr)
        n = min(int(dur_s * sr), total_samples - i0)
        attack = max(1, int(0.007 * sr))
        w1 = 2.0 * math.pi * freq / sr
        w2 = 4.0 * math.pi * freq / sr
        for i in range(n):
            env = (i / attack) if i < attack else math.exp(-4.8 * (i / n))
            mix[i0 + i] += (0.80 * math.sin(w1 * i) + 0.20 * math.sin(w2 * i)) * env * gain
    pcm = array.array("h", (max(-32767, min(32767, int(v * 32767))) for v in mix))
    buf = io.BytesIO()
    with wave.open(buf, "wb") as wf:
        wf.setnchannels(1)
        wf.setsampwidth(2)
        wf.setframerate(sr)
        wf.writeframes(pcm.tobytes())
    return buf.getvalue()


def play_chime(kind: str = "reset"):
    def _worker():
        with _WAV_LOCK:
            if kind not in _WAV_CACHE:
                if kind == "warn":
                    _WAV_CACHE[kind] = _synth_wav(((0.0, 0.28, 587.33, 0.24), (0.14, 0.36, 440.0, 0.22)), 0.55)
                else:
                    _WAV_CACHE[kind] = _synth_wav(
                        ((0.0, 0.38, 659.25, 0.36), (0.11, 0.40, 830.61, 0.36), (0.22, 0.56, 1318.51, 0.42)),
                        0.85,
                    )
            wav_bytes = _WAV_CACHE[kind]

        if sys.platform == "win32":
            try:
                import winsound
                winsound.PlaySound(wav_bytes, winsound.SND_MEMORY)
                return
            except (RuntimeError, OSError, ImportError):
                pass
        else:
            tmp_path = ""
            try:
                with tempfile.NamedTemporaryFile(suffix=".wav", delete=False) as tf:
                    tf.write(wav_bytes)
                    tmp_path = tf.name
                player = "afplay" if sys.platform == "darwin" else (shutil.which("paplay") or shutil.which("aplay"))
                if player:
                    subprocess.run([player, tmp_path], check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    return
            except OSError:
                pass
            finally:
                if tmp_path:
                    try:
                        os.unlink(tmp_path)
                    except OSError:
                        pass
        QApplication.beep()

    threading.Thread(target=_worker, daemon=True).start()


# ---------------------------------------------------------------------------
# Antigravity App & CLI Redirection
# ---------------------------------------------------------------------------
def _prepare_chat_search_query(chat_name: str) -> str:
    if not chat_name or not isinstance(chat_name, str):
        return ""
    s = re.sub(r"\s+", " ", chat_name).strip()
    if not s or re.fullmatch(r"Chat\s+[0-9a-fA-F]{6,12}", s):
        return ""
    truncated = s.endswith("…") or s.endswith("...")
    s = s.rstrip("…. ").strip()
    if truncated and " " in s:
        s = s.rsplit(" ", 1)[0].strip()
    if len(s) > 72:
        cut = s[:72]
        s = cut.rsplit(" ", 1)[0].strip() if " " in cut else cut.strip()
    return s


def find_antigravity_app(prefer_ide: bool = False) -> str:
    if sys.platform == "win32":
        localapp = os.environ.get("LOCALAPPDATA", "")
        prog_files = os.environ.get("ProgramFiles", "")
        desktop_cands = [
            *(
                [Path(localapp) / "Programs" / "Antigravity" / "Antigravity.exe",
                 Path(localapp) / "Antigravity" / "Antigravity.exe"]
                if localapp else []
            ),
            *([Path(prog_files) / "Antigravity" / "Antigravity.exe"] if prog_files else []),
        ]
        ide_cands = [
            *([Path(localapp) / "Programs" / "Antigravity IDE" / "Antigravity.exe"] if localapp else []),
            *([Path(prog_files) / "Antigravity IDE" / "Antigravity.exe"] if prog_files else []),
        ]
        reg_exe = ""
        try:
            import winreg
            for hive, subkey in (
                (winreg.HKEY_CURRENT_USER, r"Software\Classes\antigravity\shell\open\command"),
                (winreg.HKEY_CLASSES_ROOT, r"antigravity\shell\open\command"),
            ):
                try:
                    with winreg.OpenKey(hive, subkey, 0, winreg.KEY_READ) as key:
                        val, _ = winreg.QueryValueEx(key, "")
                        if isinstance(val, str):
                            m = re.match(r'^"([^"]+\.exe)"', val.strip(), re.IGNORECASE)
                            exe = m.group(1) if m else val.strip().split()[0].strip('"')
                            if exe and Path(exe).is_file():
                                reg_exe = exe
                                break
                except OSError:
                    continue
        except ImportError:
            pass

        ordered: list[Path] = []
        if prefer_ide:
            ordered.extend(ide_cands)
            if reg_exe:
                ordered.append(Path(reg_exe))
            ordered.extend(desktop_cands)
        else:
            if reg_exe and "antigravity ide" not in reg_exe.lower():
                ordered.append(Path(reg_exe))
            ordered.extend(desktop_cands)
            if reg_exe:
                ordered.append(Path(reg_exe))
            ordered.extend(ide_cands)
        for c in ordered:
            if c.is_file():
                return str(c)

    if found := shutil.which("antigravity"):
        return found
    if sys.platform == "darwin":
        apps = [
            "/Applications/Antigravity.app/Contents/MacOS/Antigravity",
            "/Applications/Antigravity IDE.app/Contents/MacOS/Antigravity",
        ]
        if prefer_ide:
            apps.reverse()
        for app_p in apps:
            if Path(app_p).is_file():
                return app_p
    return ""


def win32_find_antigravity_window(prefer_ide: bool = False, project_hint: str = "") -> tuple[int, bool]:
    if sys.platform != "win32":
        return 0, False
    try:
        user32 = ctypes.windll.user32
        own_pid = os.getpid()
        matches: list[tuple[int, int, bool]] = []
        hint_l = project_hint.strip().lower()

        @ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
        def _enum_cb(hwnd, _lparam):
            if not user32.IsWindowVisible(hwnd):
                return True
            pid = wintypes.DWORD(0)
            user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            if not pid.value or pid.value == own_pid:
                return True
            length = user32.GetWindowTextLengthW(hwnd)
            if length <= 0 or length > 260:
                return True
            buf = ctypes.create_unicode_buffer(length + 1)
            user32.GetWindowTextW(hwnd, buf, length + 1)
            tl = buf.value.lower()
            exe_path = _win32_process_exe_path(pid.value)
            exe_low = exe_path.lower()
            exe_name = Path(exe_path).name.lower() if exe_path else ""
            if not (exe_name in ("antigravity.exe", "antigravity ide.exe") or "\\antigravity" in exe_low):
                return True
            is_ide = ("antigravity ide" in exe_low) or ("antigravity ide" in tl)
            prio = (4 if is_ide != prefer_ide else 0) - (1 if (hint_l and hint_l in tl) else 0)
            matches.append((prio, int(hwnd), is_ide))
            return True

        user32.EnumWindows(_enum_cb, 0)
        if not matches:
            return 0, False
        matches.sort(key=lambda x: x[0])
        return matches[0][1], matches[0][2]
    except (OSError, AttributeError):
        return 0, False


def _win32_navigate_to_chat_worker(
    target_hwnd: int,
    query: str,
    was_fresh_launch: bool,
    prefer_ide: bool,
    project_hint: str,
):
    user32 = ctypes.windll.user32
    hwnd = target_hwnd
    if not hwnd:
        deadline = time.monotonic() + 8.0
        is_ide = False
        while time.monotonic() < deadline:
            hwnd, is_ide = win32_find_antigravity_window(prefer_ide=prefer_ide, project_hint=project_hint)
            if hwnd:
                break
            time.sleep(0.15)
        if not hwnd:
            return
        if is_ide:
            win32_force_foreground(hwnd, keep_topmost=False)
            return
        time.sleep(1.25)

    win32_force_foreground(hwnd, keep_topmost=False)
    fg_deadline = time.monotonic() + 1.5
    while time.monotonic() < fg_deadline and int(user32.GetForegroundWindow()) != hwnd:
        time.sleep(0.05)
    if int(user32.GetForegroundWindow()) != hwnd:
        return

    time.sleep(0.35 if was_fresh_launch else 0.18)
    for _ in range(15):
        if (user32.GetAsyncKeyState(0x01) & 0x8000) == 0 and (user32.GetAsyncKeyState(_VK_CONTROL) & 0x8000) == 0:
            break
        time.sleep(0.03)
    if int(user32.GetForegroundWindow()) != hwnd:
        return

    _win32_send_chord(_VK_CONTROL, _VK_K)
    time.sleep(0.24)
    if int(user32.GetForegroundWindow()) != hwnd:
        return

    _win32_send_chord(_VK_CONTROL, _VK_A)
    time.sleep(0.04)
    _win32_send_vk(_VK_BACK)
    time.sleep(0.05)
    _win32_type_unicode(query)
    time.sleep(0.38)
    if int(user32.GetForegroundWindow()) == hwnd:
        _win32_send_vk(_VK_RETURN)


def open_session_in_cli(session: dict, agy_bin: str) -> bool:
    cid = str(session.get("id", "")).strip()
    if not cid:
        return False
    exe = agy_bin if (agy_bin and Path(agy_bin).is_file()) else find_agy_binary(agy_bin)
    ws = session.get("workspace_path") or ""
    cwd = ws if (ws and Path(ws).is_dir()) else str(Path.home())
    env = os.environ.copy()
    if (acc_home := session.get("account_home") or "") and not session.get("account_is_default", True):
        env["GEMINI_HOME"] = acc_home
    try:
        if sys.platform == "win32":
            if wt := shutil.which("wt"):
                subprocess.Popen([wt, "-d", cwd, exe, "--conversation", cid], env=env)
                return True
            subprocess.Popen(
                ["cmd.exe", "/k", exe, "--conversation", cid],
                cwd=cwd, env=env,
                creationflags=getattr(subprocess, "CREATE_NEW_CONSOLE", 0x00000010),
            )
            return True
        if sys.platform == "darwin":
            subprocess.Popen(["osascript", "-e", f'tell app "Terminal" to do script "cd \\"{cwd}\\" && \\"{exe}\\" --conversation \\"{cid}\\""'], env=env)
            return True
        for term in ("x-terminal-emulator", "gnome-terminal", "konsole", "xterm"):
            if t_bin := shutil.which(term):
                subprocess.Popen([t_bin, "--" if "gnome" in term else "-e", exe, "--conversation", cid], cwd=cwd, env=env)
                return True
    except OSError:
        return False
    return False


def open_session_in_antigravity_app(session: dict, agy_bin: str) -> tuple[bool, str]:
    source_kind = session.get("source_kind", "")
    ws = session.get("workspace_path") or ""
    proj = session.get("project") or ""
    query = _prepare_chat_search_query(session.get("chat_name") or session.get("name") or "")
    has_ws = bool(ws and Path(ws).is_dir())
    prefer_ide = source_kind == "ide"

    if source_kind == "cli":
        ok = open_session_in_cli(session, agy_bin)
        return ok, ("resumed in Antigravity CLI" if ok else "failed to launch agy CLI")

    if sys.platform == "win32":
        hwnd, is_ide = win32_find_antigravity_window(prefer_ide=prefer_ide, project_hint=proj)
        if hwnd:
            if not is_ide and query:
                threading.Thread(
                    target=_win32_navigate_to_chat_worker,
                    args=(hwnd, query, False, prefer_ide, proj),
                    daemon=True,
                ).start()
                return True, "jumping to chat in Antigravity…"
            win32_force_foreground(hwnd, keep_topmost=False)
            return True, "focused Antigravity · name copied"

    if app_exe := find_antigravity_app(prefer_ide=prefer_ide):
        is_ide_exe = "antigravity ide" in app_exe.lower()
        try:
            subprocess.Popen(
                [app_exe, ws] if (is_ide_exe and has_ws) else [app_exe],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
            if sys.platform == "win32" and not is_ide_exe and query:
                threading.Thread(
                    target=_win32_navigate_to_chat_worker,
                    args=(0, query, True, prefer_ide, proj),
                    daemon=True,
                ).start()
                return True, "opening chat in Antigravity…"
            return True, ("opened in Antigravity · name copied" if has_ws else "opened Antigravity · name copied")
        except OSError:
            pass

    if open_session_in_cli(session, agy_bin):
        return True, "resumed in Antigravity CLI"
    return False, "Antigravity app not found"


def open_folder_in_explorer(folder: str) -> bool:
    if not folder or not Path(folder).is_dir():
        return False
    try:
        if sys.platform == "win32":
            os.startfile(folder)
        elif sys.platform == "darwin":
            subprocess.Popen(["open", folder])
        else:
            subprocess.Popen(["xdg-open", folder])
        return True
    except OSError:
        return False


# ---------------------------------------------------------------------------
# Protobuf Wire Decoder & SQLite Helpers
# ---------------------------------------------------------------------------
def open_sqlite_ro(db_path: Path, has_wal: bool = True, timeout: float = 0.35) -> sqlite3.Connection | None:
    if not db_path.is_file():
        return None
    uri = db_path.resolve().as_uri()
    try:
        conn = sqlite3.connect(f"{uri}?mode=ro", uri=True, timeout=timeout)
        conn.execute("PRAGMA query_only = ON")
        return conn
    except sqlite3.Error:
        pass
    if not has_wal:
        try:
            return sqlite3.connect(f"{uri}?mode=ro&immutable=1", uri=True, timeout=0.2)
        except sqlite3.Error:
            pass
    return None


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
    if nested := pb_bytes(f, 4):
        s2 = pb_int(decode_pb(nested), 1)
        if 1_650_000_000 <= s2 <= 2_100_000_000:
            return s2
    return None


def pb_detect_model_info(fields: dict[int, list[int | bytes]], depth: int = 0) -> tuple[str, str]:
    best_key, best_full = "default", ""
    for vals in fields.values():
        for v in vals:
            if not isinstance(v, bytes) or len(v) < 3:
                continue
            if len(v) <= 128:
                txt = v.decode("utf-8", errors="ignore")
                if m := MODEL_REGEX.search(txt):
                    raw = m.group(0)
                    mk = classify_model(raw)
                    full = format_full_model_name(raw, mk)
                    if mk != "default" and len(full) > len(best_full):
                        best_key, best_full = mk, full
            if depth < 2 and 8 <= len(v) <= 8192 and not best_full:
                sub_k, sub_f = pb_detect_model_info(decode_pb(v), depth + 1)
                if sub_k != "default":
                    best_key, best_full = sub_k, sub_f
    if not best_full:
        best_full = MODEL_FULL_NAMES.get(best_key, MODEL_FULL_NAMES["default"])
    return best_key, best_full


def _bytes_has_binary_ctrl(buf: bytes) -> bool:
    return any((b < 32 and b not in (9, 10, 13)) or b == 127 for b in buf)


def _looks_like_pb_submessage(buf: bytes) -> bool:
    n = len(buf)
    if n < 4:
        return False
    pos = field_count = 0
    while pos < n:
        tag = shift = 0
        while pos < n:
            b = buf[pos]
            pos += 1
            tag |= (b & 0x7F) << shift
            if not (b & 0x80):
                break
            shift += 7
            if shift > 35:
                return False
        else:
            return False
        fnum, wtype = tag >> 3, tag & 0x07
        if fnum == 0 or fnum > 10000:
            return False
        if wtype == 0:
            shift = 0
            while pos < n:
                b = buf[pos]
                pos += 1
                if not (b & 0x80):
                    break
                shift += 7
                if shift > 70:
                    return False
            else:
                return False
        elif wtype == 1:
            pos += 8
            if pos > n:
                return False
        elif wtype == 2:
            length = shift = 0
            while pos < n:
                b = buf[pos]
                pos += 1
                length |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
                if shift > 35:
                    return False
            else:
                return False
            if length < 0 or pos + length > n:
                return False
            pos += length
        elif wtype == 5:
            pos += 4
            if pos > n:
                return False
        else:
            return False
        field_count += 1
    return pos == n and field_count >= 1


def pb_extract_chat_title(buf: bytes, depth: int = 0) -> str:
    if not buf or depth > 3:
        return ""
    candidates: list[str] = []
    for vals in decode_pb(buf).values():
        for v in vals:
            if not isinstance(v, bytes) or len(v) < 6:
                continue
            if _bytes_has_binary_ctrl(v) or _looks_like_pb_submessage(v):
                if depth < 3 and len(v) <= 16384:
                    if sub := pb_extract_chat_title(v, depth + 1):
                        candidates.append(sub)
                continue
            if len(v) <= 240:
                try:
                    if cand := clean_chat_title(v.decode("utf-8"), require_multi_word=True):
                        candidates.append(cand)
                except UnicodeDecodeError:
                    pass
    if not candidates:
        return ""
    candidates.sort(key=lambda c: (0 if 8 <= len(c) <= 72 else 1, len(c)))
    return candidates[0]


# ---------------------------------------------------------------------------
# Shared Conversation Turn Extractors (DB Protobuf & JSON/JSONL)
# ---------------------------------------------------------------------------
def extract_pb_turn(raw_blob: bytes) -> dict | None:
    """Decode one gen_metadata protobuf blob into normalized token/model fields."""
    top_pb = decode_pb(raw_blob)
    chat_b = pb_bytes(top_pb, 1)
    if not chat_b:
        return None
    chat = decode_pb(chat_b)
    usage_b = pb_bytes(chat, 4)
    if not usage_b:
        return None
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
        return None

    rid_b = pb_bytes(usage, 11)
    rid = rid_b.decode("utf-8", errors="ignore").strip() if rid_b else ""

    mk, mfull = pb_detect_model_info(usage)
    if mk == "default":
        mk, mfull = pb_detect_model_info(chat)
    if mk == "default":
        mk, mfull = pb_detect_model_info(top_pb)

    return {
        "input": inp,
        "cache_read": cr,
        "cache_write": cw,
        "output": out,
        "thinking": min(th, out),
        "total": tot,
        "rid": rid,
        "model_key": mk,
        "model_full": mfull,
        "ts": pb_unix_ts(pb_bytes(chat, 9)),
    }


def load_db_step_metadata(
    cur: sqlite3.Cursor,
    need_timestamps: bool = True,
    need_proj_ws: bool = False,
) -> tuple[dict[int, int], int | None, str, str, dict[int, tuple[str, str]], tuple[str, str]]:
    step_ts_by_gen: dict[int, int] = {}
    step_model_by_gen: dict[int, tuple[str, str]] = {}
    conv_model: tuple[str, str] = ("default", MODEL_FULL_NAMES["default"])
    first_step_ts: int | None = None
    proj, ws = "", ""
    try:
        for s_i, meta in cur.execute("SELECT idx, metadata FROM steps"):
            if not isinstance(meta, (bytes, bytearray)):
                continue
            raw_b = bytes(meta)
            meta_txt = raw_b.decode("utf-8", errors="ignore") if (need_proj_ws or conv_model[0] == "default" or need_timestamps) else ""
            if need_proj_ws and (not proj or not ws) and int(s_i) < 12:
                if not ws:
                    ws = extract_workspace_dir_from_text(meta_txt)
                if not proj:
                    proj = extract_project_from_text(meta_txt)
            step_m: tuple[str, str] | None = None
            if meta_txt and (m_hit := MODEL_REGEX.search(meta_txt)):
                raw_m = m_hit.group(0)
                mk = classify_model(raw_m)
                if mk != "default":
                    step_m = (mk, format_full_model_name(raw_m, mk))
                    if conv_model[0] == "default":
                        conv_model = step_m
            if need_timestamps:
                sf = decode_pb(raw_b)
                ts = pb_unix_ts(pb_bytes(sf, 1))
                if ts and first_step_ts is None:
                    first_step_ts = ts
                if f20 := pb_bytes(sf, 20):
                    gen_idx = pb_int(decode_pb(f20), 3)
                    if ts:
                        step_ts_by_gen.setdefault(gen_idx, ts)
                    if step_m is not None:
                        step_model_by_gen.setdefault(gen_idx, step_m)
    except sqlite3.Error:
        pass
    return step_ts_by_gen, first_step_ts, proj, ws, step_model_by_gen, conv_model


def parse_json_turns_and_meta(fp: Path) -> tuple[list[dict], str, str, str]:
    """Read a JSON/JSONL session file into (turns, title, proj, ws)."""
    turns: list[dict] = []
    title, proj, ws = "", "", ""

    def walk(obj, m_hint: str = "default", f_hint: str = ""):
        nonlocal title, proj, ws
        if isinstance(obj, dict):
            if not title:
                for tk in ("title", "chatTitle", "chatName", "threadTitle", "summary", "name"):
                    if isinstance(obj.get(tk), str) and (ct := clean_chat_title(obj[tk])):
                        title = ct
                        break
            if not title and obj.get("role") == "user":
                content = obj.get("content") or obj.get("text") or obj.get("message")
                if isinstance(content, str) and (ct := clean_chat_title(content)):
                    title = ct
            if not proj or not ws:
                for pk in ("cwd", "workspace", "projectPath", "project", "rootPath"):
                    pv = obj.get(pk)
                    if isinstance(pv, str) and pv.strip():
                        if not ws:
                            ws = uri_to_local_path(pv) or extract_workspace_dir_from_text(pv)
                        if not proj:
                            proj = extract_project_from_text(pv) or clean_project_name(Path(pv.strip()).name)
                        if proj and ws:
                            break

            m_str = obj.get("model") or obj.get("modelName") or obj.get("model_id")
            if isinstance(m_str, str) and m_str.strip():
                cur_m = classify_model(m_str)
                cur_full = format_full_model_name(m_str, cur_m)
            else:
                cur_m = m_hint
                cur_full = f_hint or MODEL_FULL_NAMES.get(cur_m, MODEL_FULL_NAMES["default"])

            inp = next((obj[k] for k in ("input_tokens", "inputTokens", "promptTokenCount") if isinstance(obj.get(k), int)), 0)
            cr = next((obj[k] for k in ("cache_read_tokens", "cacheReadInputTokens", "cachedContentTokenCount") if isinstance(obj.get(k), int)), 0)
            cw = next((obj[k] for k in ("cache_write_tokens", "cacheCreationInputTokens") if isinstance(obj.get(k), int)), 0)
            out = next((obj[k] for k in ("output_tokens", "outputTokens", "candidatesTokenCount") if isinstance(obj.get(k), int)), 0)
            th = next((obj[k] for k in ("thinking_tokens", "reasoningTokens", "thoughtsTokenCount") if isinstance(obj.get(k), int)), 0)
            tot = next((obj[k] for k in ("total_tokens", "totalTokens", "totalTokenCount") if isinstance(obj.get(k), int)), 0)
            if inp or cr or cw or out or tot:
                turns.append(
                    {
                        "input": inp,
                        "cache_read": cr,
                        "cache_write": cw,
                        "output": out,
                        "thinking": min(th, out),
                        "total": max(tot, inp + cr + cw + out),
                        "model_key": cur_m,
                        "model_full": cur_full,
                    }
                )
            for v in obj.values():
                walk(v, cur_m, cur_full)
        elif isinstance(obj, list):
            for item in obj:
                walk(item, m_hint, f_hint)

    text = fp.read_text(encoding="utf-8", errors="ignore")
    if fp.suffix.lower() == ".jsonl":
        for line in text.splitlines():
            if line := line.strip():
                walk(json.loads(line))
    else:
        walk(json.loads(text))
    return turns, title, proj, ws


# ---------------------------------------------------------------------------
# Account Discovery, External Chat Title Index & File Scanning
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
        if resolved not in seen:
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

    if env_extra := os.environ.get("ANTIGRAVITY_DATA_DIR", "").strip():
        for raw in env_extra.split(","):
            if raw := raw.strip():
                p = Path(raw).expanduser()
                add(f"env:{p.name}", p, False)
    return accounts


def _try_b64_decode(raw: str | bytes) -> bytes | None:
    if isinstance(raw, (bytes, bytearray)):
        if _bytes_has_binary_ctrl(bytes(raw)):
            return None
        try:
            s = bytes(raw).decode("ascii").strip()
        except UnicodeDecodeError:
            return None
    elif isinstance(raw, str):
        s = raw.strip()
    else:
        return None
    if len(s) < 12 or " " in s or not BASE64_CANDIDATE_RE.match(s):
        return None
    pad = "=" * (-len(s) % 4)
    for decoder in (base64.b64decode, base64.urlsafe_b64decode):
        try:
            out = decoder(s + pad)
            if out and len(out) >= 4:
                return out
        except ValueError:
            continue
    return None


def _extract_summary_from_trajectory_pb(buf: bytes, depth: int = 0) -> str:
    if not buf or depth > 3:
        return ""
    fields = decode_pb(buf)
    ordered = [(1, fields.get(1, ()))] + [(k, v) for k, v in fields.items() if k != 1]
    for fnum, vals in ordered:
        for v in vals:
            if not isinstance(v, bytes) or len(v) < 3:
                continue
            b64_inner = _try_b64_decode(v)
            if b64_inner and _looks_like_pb_submessage(b64_inner):
                if sub := _extract_summary_from_trajectory_pb(b64_inner, depth + 1):
                    return sub
            is_pb = _bytes_has_binary_ctrl(v) or _looks_like_pb_submessage(v)
            if not is_pb and len(v) <= 240:
                try:
                    if ct := clean_chat_title(v.decode("utf-8"), require_multi_word=(fnum != 1)):
                        return ct
                except UnicodeDecodeError:
                    pass
            elif fnum == 1 and depth < 3 and len(v) <= 32768 and is_pb:
                if sub := _extract_summary_from_trajectory_pb(v, depth + 1):
                    return sub
    return ""


def _extract_pb_uuid_titles(buf: bytes, titles: dict[str, str], depth: int = 0):
    if not buf or depth > 5:
        return
    fields = decode_pb(buf)
    found_uuid = ""
    other_blobs: list[bytes] = []
    for vals in fields.values():
        for v in vals:
            if not isinstance(v, bytes):
                continue
            if not found_uuid and 32 <= len(v) <= 40 and not _bytes_has_binary_ctrl(v):
                try:
                    txt = v.decode("ascii").strip()
                    if UUID_REGEX.match(txt):
                        found_uuid = txt.lower()
                        continue
                except UnicodeDecodeError:
                    pass
            other_blobs.append(v)

    if found_uuid and found_uuid not in titles:
        for b in other_blobs:
            if b64_b := _try_b64_decode(b):
                if t := _extract_summary_from_trajectory_pb(b64_b):
                    titles[found_uuid] = t
                    return
            if _bytes_has_binary_ctrl(b) or _looks_like_pb_submessage(b):
                if t := _extract_summary_from_trajectory_pb(b):
                    titles[found_uuid] = t
                    return
            elif len(b) <= 240:
                try:
                    if ct := clean_chat_title(b.decode("utf-8")):
                        titles[found_uuid] = ct
                        return
                except UnicodeDecodeError:
                    pass

    if depth >= 5:
        return
    for vals in fields.values():
        for v in vals:
            if not isinstance(v, bytes) or len(v) < 16 or len(v) > 8_000_000:
                continue
            if _bytes_has_binary_ctrl(v) or _looks_like_pb_submessage(v):
                _extract_pb_uuid_titles(v, titles, depth + 1)
            elif (b64_b := _try_b64_decode(v)) and len(b64_b) <= 8_000_000:
                _extract_pb_uuid_titles(b64_b, titles, depth + 1)


def _extract_brain_dir_title(brain_dir: Path) -> str:
    if not brain_dir.is_dir():
        return ""
    try:
        entries = list(os.scandir(brain_dir))
    except OSError:
        return ""
    for entry in entries:
        if entry.is_file(follow_symlinks=False) and entry.name.lower().endswith(".metadata.json"):
            try:
                if entry.stat().st_size <= 262_144:
                    data = json.loads(Path(entry.path).read_text(encoding="utf-8", errors="ignore"))
                    if isinstance(data, dict):
                        for k in ("title", "summary", "chatTitle"):
                            if isinstance(data.get(k), str) and (ct := clean_chat_title(data[k])):
                                return ct
            except (OSError, json.JSONDecodeError):
                continue
    for fname in ("task.md", "implementation_plan.md", "walkthrough.md"):
        fp = brain_dir / fname
        if fp.is_file():
            try:
                with open(fp, "r", encoding="utf-8", errors="ignore") as fh:
                    for _ in range(6):
                        line = fh.readline()
                        if not line:
                            break
                        if (s := line.strip()).startswith("#"):
                            heading = re.sub(
                                r"^(?:Task|Implementation Plan|Walkthrough)\s*[:—-]\s*", "", s.lstrip("#").strip(), flags=re.I
                            )
                            ct = clean_chat_title(heading)
                            if ct and ct.lower() not in ("task", "tasks", "implementation plan", "walkthrough", "overview"):
                                return ct
            except OSError:
                continue
    return ""


def _extract_t3_state_titles(db_path: Path, record_fn):
    conn = open_sqlite_ro(db_path, has_wal=True, timeout=0.4)
    if conn is None:
        return
    try:
        cur = conn.cursor()
        tables = {r[0] for r in cur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
        thread_titles: dict[str, str] = {}

        for t_tbl in ("orchestration_v2_projection_threads", "threads"):
            if t_tbl not in tables:
                continue
            cols = {r[1].lower(): r[1] for r in cur.execute(f'PRAGMA table_info("{t_tbl}")').fetchall()}
            tid_col = cols.get("thread_id") or cols.get("id")
            title_col = cols.get("title") or cols.get("name")
            payload_col = cols.get("payload_json") or cols.get("payload")
            if not tid_col or not (title_col or payload_col):
                continue
            sel = [f'"{tid_col}"'] + ([f'"{title_col}"'] if title_col else []) + ([f'"{payload_col}"'] if payload_col else [])
            try:
                for row in cur.execute(f'SELECT {", ".join(sel)} FROM "{t_tbl}" LIMIT 20000'):
                    tid = row[0]
                    if not isinstance(tid, str) or not tid:
                        continue
                    title_val, idx = "", 1
                    if title_col:
                        if isinstance(row[idx], str) and row[idx].strip():
                            title_val = row[idx].strip()
                        idx += 1
                    if not title_val and payload_col and idx < len(row) and isinstance(row[idx], str):
                        try:
                            pj = json.loads(row[idx])
                            if isinstance(pj, dict):
                                title_val = next((pj[k].strip() for k in ("title", "name", "summary") if isinstance(pj.get(k), str) and pj[k].strip()), "")
                        except json.JSONDecodeError:
                            pass
                    if title_val:
                        thread_titles[tid] = title_val
                        record_fn(tid, title_val)
            except sqlite3.Error:
                pass

        for pt_tbl in ("orchestration_v2_projection_provider_threads", "provider_threads"):
            if pt_tbl not in tables:
                continue
            cols = {r[1].lower(): r[1] for r in cur.execute(f'PRAGMA table_info("{pt_tbl}")').fetchall()}
            tid_col = cols.get("thread_id")
            payload_col = cols.get("payload_json") or cols.get("payload")
            native_col = cols.get("native_thread_id") or cols.get("native_id") or cols.get("provider_session_id")
            if not tid_col or not (payload_col or native_col):
                continue
            sel = [f'"{tid_col}"'] + ([f'"{native_col}"'] if native_col else []) + ([f'"{payload_col}"'] if payload_col else [])
            try:
                for row in cur.execute(f'SELECT {", ".join(sel)} FROM "{pt_tbl}" LIMIT 50000'):
                    tid = row[0]
                    if not isinstance(tid, str) or tid not in thread_titles:
                        continue
                    t_title, idx = thread_titles[tid], 1
                    if native_col:
                        if isinstance(row[idx], str) and len(row[idx]) >= 8:
                            record_fn(row[idx], t_title)
                        idx += 1
                    if payload_col and idx < len(row) and isinstance(row[idx], str):
                        try:
                            pj = json.loads(row[idx])
                        except json.JSONDecodeError:
                            continue
                        if isinstance(pj, dict):
                            ntr = pj.get("nativeThreadRef")
                            cands: list[str] = []
                            if isinstance(ntr, dict):
                                cands.extend(ntr[k] for k in ("nativeId", "id", "sessionId", "conversationId") if isinstance(ntr.get(k), str))
                            elif isinstance(ntr, str):
                                cands.append(ntr)
                            cands.extend(pj[k] for k in ("nativeId", "nativeThreadId", "providerSessionId", "sessionId", "conversationId") if isinstance(pj.get(k), str))
                            for nid in cands:
                                if len(nid) >= 8:
                                    record_fn(nid, t_title)
            except sqlite3.Error:
                pass
    except sqlite3.Error:
        pass
    finally:
        conn.close()


def _extract_transcript_prompt_title(brain_dir: Path) -> str:
    logs_dir = brain_dir / ".system_generated" / "logs"
    if not logs_dir.is_dir():
        return ""
    for fname in ("transcript.jsonl", "transcript_full.jsonl"):
        fp = logs_dir / fname
        if not fp.is_file():
            continue
        try:
            with open(fp, "r", encoding="utf-8", errors="ignore") as fh:
                for _ in range(25):
                    line = fh.readline()
                    if not line:
                        break
                    if not (s := line.strip()):
                        continue
                    try:
                        obj = json.loads(s)
                    except json.JSONDecodeError:
                        continue
                    if not isinstance(obj, dict) or "user" not in str(obj.get("source") or obj.get("role") or obj.get("type") or "").lower():
                        continue
                    content = obj.get("content") or obj.get("text") or obj.get("message")
                    if isinstance(content, str):
                        for para in content.splitlines():
                            if ct := clean_chat_title(para, require_multi_word=True):
                                return ct
        except OSError:
            continue
    return ""


class ExternalTitleCache:
    """Incremental mtime/size-cached loader for external Antigravity/IDE/T3 titles & workspaces."""

    def __init__(self):
        self._file_sigs: dict[str, tuple[int, int, int, int]] = {}
        self._file_titles: dict[str, dict[str, str]] = {}
        self._file_workspaces: dict[str, dict[str, str]] = {}
        self._brain_sigs: dict[str, int] = {}
        self._brain_titles: dict[str, str] = {}
        self.titles: dict[str, str] = {}
        self.workspaces: dict[str, str] = {}

    @staticmethod
    def _file_sig(p: Path) -> tuple[int, int, int, int] | None:
        try:
            st = p.stat()
        except OSError:
            return None
        wal = p.with_name(p.name + "-wal")
        try:
            wst = wal.stat() if p.suffix.lower() in (".db", ".sqlite", ".sqlite3", ".vscdb") else None
        except OSError:
            wst = None
        return (st.st_mtime_ns, st.st_size, wst.st_mtime_ns if wst else 0, wst.st_size if wst else 0)

    def refresh(self, accounts: list[dict]) -> tuple[dict[str, str], dict[str, str]]:
        sources: list[tuple[str, Path]] = []
        seen_paths: set[str] = set()

        def add_src(kind: str, p: Path):
            if p.is_file():
                ps = str(p)
                if ps not in seen_paths:
                    seen_paths.add(ps)
                    sources.append((kind, p))

        # 1. Per-account summary catalogs & protobuf caches
        for acc in accounts:
            root: Path = acc["gemini_home"]
            for rel in (root, root / "antigravity", root / "antigravity-ide", root / "antigravity-cli", root / "antigravity-acp"):
                if not rel.is_dir():
                    continue
                add_src("sqlite", rel / "conversation_summaries.db")
                add_src("pb", rel / "agyhub_summaries_proto.pb")
                for name in ("conversations.json", "sessions.json", "threads.json", "index.json", "history.json", "summaries.json"):
                    add_src("json", rel / name)

        # 2. Antigravity IDE globalStorage & most recent workspaceStorage state.vscdb
        ide_roots: list[Path] = []
        if sys.platform == "win32":
            for base in (os.environ.get("APPDATA"), os.environ.get("LOCALAPPDATA")):
                if base:
                    bp = Path(base)
                    ide_roots.extend([
                        bp / "Antigravity IDE" / "User", bp / "Antigravity" / "User",
                        bp / "Google" / "Antigravity IDE" / "User", bp / "Google" / "Antigravity" / "User",
                    ])
        elif sys.platform == "darwin":
            base = Path.home() / "Library" / "Application Support"
            ide_roots.extend([base / "Antigravity IDE" / "User", base / "Antigravity" / "User"])
        else:
            base = Path.home() / ".config"
            ide_roots.extend([base / "Antigravity IDE" / "User", base / "Antigravity" / "User"])

        for user_root in ide_roots:
            if not user_root.is_dir():
                continue
            add_src("sqlite", user_root / "globalStorage" / "state.vscdb")
            ws_root = user_root / "workspaceStorage"
            if ws_root.is_dir():
                try:
                    ws_dbs: list[tuple[float, Path]] = []
                    for entry in os.scandir(ws_root):
                        if entry.is_dir(follow_symlinks=False):
                            cand = Path(entry.path) / "state.vscdb"
                            if cand.is_file():
                                try:
                                    ws_dbs.append((cand.stat().st_mtime, cand))
                                except OSError:
                                    pass
                    ws_dbs.sort(key=lambda x: x[0], reverse=True)
                    for _mt, wdb in ws_dbs[:10]:
                        add_src("sqlite", wdb)
                except OSError:
                    pass

        # 3. T3 Code userdata stores
        t3_ud = Path.home() / ".t3" / "userdata"
        if t3_ud.is_dir():
            for state_name in ("statev2.sqlite", "state.sqlite"):
                add_src("t3_state", t3_ud / state_name)
            stack: list[tuple[Path, int]] = [(t3_ud, 0)]
            while stack:
                cur_d, depth = stack.pop()
                try:
                    with os.scandir(cur_d) as it:
                        for entry in it:
                            nl = entry.name.lower()
                            if entry.is_dir(follow_symlinks=False):
                                if depth < 2 and nl not in ("providers", "cache", "logs", "tmp"):
                                    stack.append((Path(entry.path), depth + 1))
                            elif entry.is_file(follow_symlinks=False) and nl not in ("statev2.sqlite", "state.sqlite"):
                                if nl.endswith((".db", ".sqlite", ".sqlite3")):
                                    add_src("sqlite", Path(entry.path))
                                elif nl.endswith(".json"):
                                    add_src("json", Path(entry.path))
                except OSError:
                    continue

        any_changed = False
        for kind, fp in sources:
            ps = str(fp)
            sig = self._file_sig(fp)
            if sig is None:
                continue
            if self._file_sigs.get(ps) == sig:
                continue
            any_changed = True
            self._file_sigs[ps] = sig
            ft, fw = _scan_single_external_source(kind, fp)
            self._file_titles[ps] = ft
            self._file_workspaces[ps] = fw

        # Prune deleted source files
        for stale in list(self._file_sigs.keys()):
            if stale not in seen_paths:
                any_changed = True
                self._file_sigs.pop(stale, None)
                self._file_titles.pop(stale, None)
                self._file_workspaces.pop(stale, None)

        if any_changed or not self.titles:
            merged_t: dict[str, str] = {}
            merged_w: dict[str, str] = {}
            for _kind, fp in sources:
                ps = str(fp)
                for k, v in self._file_titles.get(ps, {}).items():
                    merged_t.setdefault(k, v)
                for k, v in self._file_workspaces.get(ps, {}).items():
                    merged_w.setdefault(k, v)
            self.titles = merged_t
            self.workspaces = merged_w

        # 4. Fallback brain/<uuid>/ folders (only inspect folders not yet resolved in primary catalogs & whose mtime changed)
        for acc in accounts:
            root = acc["gemini_home"]
            for rel in (root, root / "antigravity", root / "antigravity-ide", root / "antigravity-cli", root / "antigravity-acp"):
                brain_root = rel / "brain"
                if not brain_root.is_dir():
                    continue
                try:
                    for entry in os.scandir(brain_root):
                        if not entry.is_dir(follow_symlinks=False):
                            continue
                        cid_l = entry.name.strip().lower()
                        if len(cid_l) < 8 or cid_l in self.titles:
                            continue
                        try:
                            mt = entry.stat(follow_symlinks=False).st_mtime_ns
                        except OSError:
                            continue
                        if self._brain_sigs.get(cid_l) != mt:
                            self._brain_sigs[cid_l] = mt
                            bp = Path(entry.path)
                            self._brain_titles[cid_l] = _extract_brain_dir_title(bp) or _extract_transcript_prompt_title(bp)
                        if bt := self._brain_titles.get(cid_l):
                            self.titles[cid_l] = bt
                except OSError:
                    continue

        return self.titles, self.workspaces


def _scan_single_external_source(kind: str, fp: Path) -> tuple[dict[str, str], dict[str, str]]:
    titles: dict[str, str] = {}
    workspaces: dict[str, str] = {}

    def record(cid: str, title_str: str):
        if isinstance(cid, str) and len(cid) >= 8 and (ct := clean_chat_title(title_str)):
            titles.setdefault(cid.strip().lower(), ct)

    def record_ws(cid: str, raw_ws: str):
        if not isinstance(cid, str) or len(cid) < 8 or not isinstance(raw_ws, str) or not raw_ws.strip():
            return
        key = cid.strip().lower()
        if key in workspaces:
            return
        s = raw_ws.strip()
        cands: list[str] = []
        if s.startswith("["):
            try:
                parsed = json.loads(s)
                if isinstance(parsed, list):
                    cands.extend(x for x in parsed if isinstance(x, str))
            except json.JSONDecodeError:
                pass
        else:
            cands.extend(re.split(r"[\r\n,;]+", s))
        for c in cands:
            if local := uri_to_local_path(c):
                workspaces[key] = local
                return

    def walk_json(obj):
        if isinstance(obj, dict):
            for k, v in obj.items():
                if isinstance(k, str) and UUID_REGEX.match(k.strip()):
                    uk = k.strip().lower()
                    if uk not in titles:
                        if isinstance(v, str):
                            if b64_b := _try_b64_decode(v):
                                if t := _extract_summary_from_trajectory_pb(b64_b):
                                    titles[uk] = t
                            else:
                                record(uk, v)
                        elif isinstance(v, dict):
                            for tk in ("title", "summary", "chatTitle", "chatName", "name", "customTitle"):
                                if isinstance(v.get(tk), str):
                                    record(uk, v[tk])
                                    if uk in titles:
                                        break
                            if uk not in titles:
                                for bv in v.values():
                                    if isinstance(bv, str) and (b64_b := _try_b64_decode(bv)):
                                        if t := _extract_summary_from_trajectory_pb(b64_b):
                                            titles[uk] = t
                                            break
            cid = next((obj.get(k) for k in ("cascadeId", "trajectoryId", "conversationId", "conversation_id", "sessionId", "session_id", "threadId", "id") if isinstance(obj.get(k), str)), None)
            raw_t = next((obj.get(k) for k in ("title", "summary", "chatTitle", "chatName", "customTitle", "name") if isinstance(obj.get(k), str)), None)
            if cid and raw_t:
                record(cid, raw_t)
            for v in obj.values():
                if isinstance(v, (dict, list)):
                    walk_json(v)
                elif isinstance(v, str) and len(v) >= 40 and not v.startswith(("{", "[")):
                    if (b64_b := _try_b64_decode(v)) and len(b64_b) <= 4_000_000:
                        _extract_pb_uuid_titles(b64_b, titles)
        elif isinstance(obj, list):
            for item in obj:
                if isinstance(item, (dict, list)):
                    walk_json(item)

    if kind == "t3_state":
        _extract_t3_state_titles(fp, record)
        return titles, workspaces

    if kind == "pb":
        try:
            if 16 <= fp.stat().st_size <= 16_000_000:
                raw_b = fp.read_bytes()
                _extract_pb_uuid_titles(_try_b64_decode(raw_b) or raw_b, titles)
        except OSError:
            pass
        return titles, workspaces

    if kind == "json":
        try:
            if fp.stat().st_size <= 4_000_000:
                walk_json(json.loads(fp.read_text(encoding="utf-8", errors="ignore")))
        except (OSError, json.JSONDecodeError):
            pass
        return titles, workspaces

    # kind == "sqlite"
    conn = open_sqlite_ro(fp, has_wal=True, timeout=0.35)
    if conn is None:
        return titles, workspaces
    try:
        cur = conn.cursor()
        tables = [r[0] for r in cur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()]
        for tbl in tables:
            tl = tbl.lower()
            if tl.endswith(("_data", "_idx", "_docsize", "_config", "_content")) or tl == "sqlite_sequence":
                continue
            if not any(k in tl for k in ("thread", "session", "conv", "chat", "itemtable", "cascade", "trajector", "summar")):
                continue
            cols_l = {r[1].lower(): r[1] for r in cur.execute(f'PRAGMA table_info("{tbl}")').fetchall()}
            id_col = next((cols_l[k] for k in ("conversation_id", "conversationid", "cascade_id", "cascadeid", "trajectory_id", "session_id", "sessionid", "thread_id", "id") if k in cols_l), None)
            title_col = next((cols_l[k] for k in ("title", "summary", "chat_title", "name") if k in cols_l), None)
            ws_col = next((cols_l[k] for k in ("workspace_uris", "workspace_uri", "workspace_path", "cwd", "project_path") if k in cols_l), None)
            if id_col and (title_col or ws_col):
                sel = [f'"{id_col}"'] + ([f'"{title_col}"'] if title_col else []) + ([f'"{ws_col}"'] if ws_col else [])
                try:
                    for row in cur.execute(f'SELECT {", ".join(sel)} FROM "{tbl}" LIMIT 10000'):
                        if not isinstance(row[0], str):
                            continue
                        idx = 1
                        if title_col:
                            if isinstance(row[idx], str) and row[idx].strip():
                                record(row[0], row[idx])
                            idx += 1
                        if ws_col and idx < len(row) and isinstance(row[idx], str) and row[idx].strip():
                            record_ws(row[0], row[idx])
                except sqlite3.Error:
                    pass
            if "key" in cols_l and "value" in cols_l:
                try:
                    rows = cur.execute(
                        f'SELECT "{cols_l["key"]}", "{cols_l["value"]}" FROM "{tbl}" '
                        "WHERE lower(key) LIKE '%trajector%' OR lower(key) LIKE '%summar%' "
                        "OR lower(key) LIKE '%jetski%' OR lower(key) LIKE '%antigravity%' "
                        "OR lower(key) LIKE '%chatsessionstore%' OR lower(key) LIKE '%cascade%' "
                        "OR lower(key) LIKE '%conv%' OR lower(key) LIKE '%thread%' "
                        "OR lower(key) LIKE '%chat%' OR lower(key) LIKE '%history%' LIMIT 300"
                    ).fetchall()
                    rows.sort(key=lambda kv: 0 if "trajectorysummaries" in str(kv[0]).lower() else (1 if any(w in str(kv[0]).lower() for w in ("chatsessionstore", "jetski", "summaries")) else 2))
                    for _k, v in rows:
                        if isinstance(v, (bytes, bytearray)):
                            raw_b = bytes(v)
                            if raw_b.lstrip().startswith((b"{", b"[")):
                                try:
                                    walk_json(json.loads(raw_b.decode("utf-8", errors="ignore")))
                                except json.JSONDecodeError:
                                    pass
                            else:
                                b64_b = _try_b64_decode(raw_b)
                                _extract_pb_uuid_titles(b64_b or raw_b, titles)
                        elif isinstance(v, str) and (s := v.strip()):
                            if s.startswith(("{", "[")):
                                try:
                                    walk_json(json.loads(s))
                                except json.JSONDecodeError:
                                    pass
                            elif b64_b := _try_b64_decode(s):
                                _extract_pb_uuid_titles(b64_b, titles)
                except sqlite3.Error:
                    pass
    except sqlite3.Error:
        pass
    finally:
        conn.close()
    return titles, workspaces


def load_external_chat_titles(accounts: list[dict]) -> tuple[dict[str, str], dict[str, str]]:
    return ExternalTitleCache().refresh(accounts)



def find_agy_binary(cached_path: str = "") -> str:
    if cached_path and Path(cached_path).is_file():
        return cached_path
    if found := shutil.which("agy"):
        return found
    candidates = [Path.home() / ".local" / "bin" / "agy"]
    if local_app := os.environ.get("LOCALAPPDATA"):
        candidates.insert(0, Path(local_app) / "agy" / "bin" / "agy.exe")
    for c in candidates:
        if c.is_file():
            return str(c)
    for r in (Path.home() / ".t3" / "bin", Path.home() / ".t3" / "runtime", Path.home() / ".t3" / "tools"):
        if r.is_dir():
            for name in ("agy.exe", "agy.cmd", "agy"):
                for match in r.rglob(name):
                    if match.is_file():
                        return str(match)
    return "agy"


def _scan_folder_files(folder: Path) -> tuple[dict[str, tuple[Path, list[int]]], list[Path]]:
    dbs: dict[str, tuple[Path, os.stat_result]] = {}
    wals: dict[str, os.stat_result] = {}
    jsons: dict[str, tuple[Path, os.stat_result]] = {}
    subdirs: list[Path] = []
    try:
        with os.scandir(folder) as it:
            for entry in it:
                nl = entry.name.lower()
                if entry.is_dir(follow_symlinks=False):
                    if nl not in SKIP_DIRS and "backup" not in nl:
                        subdirs.append(Path(entry.path))
                elif entry.is_file(follow_symlinks=False):
                    try:
                        if nl.endswith(".db-wal"):
                            wals[entry.path[:-4]] = entry.stat(follow_symlinks=False)
                        elif nl.endswith(".db") and nl != "conversation_summaries.db":
                            dbs[entry.path] = (Path(entry.path), entry.stat(follow_symlinks=False))
                        elif (nl.endswith(".json") or nl.endswith(".jsonl")) and nl not in SKIP_JSON_NAMES:
                            jsons[entry.path] = (Path(entry.path), entry.stat(follow_symlinks=False))
                    except OSError:
                        pass
    except OSError:
        return {}, []

    result: dict[str, tuple[Path, list[int]]] = {}
    for p_str, (fp, st) in dbs.items():
        wst = wals.get(p_str)
        result[p_str] = (fp, [st.st_mtime_ns, st.st_size, wst.st_mtime_ns if wst else 0, wst.st_size if wst else 0])
    for p_str, (fp, st) in jsons.items():
        result[p_str] = (fp, [st.st_mtime_ns, st.st_size, 0, 0])
    return result, subdirs


def scan_dir_entries(folder: Path) -> dict[str, tuple[Path, list[int]]]:
    return _scan_folder_files(folder)[0]


def walk_account_files(root: Path) -> tuple[dict[str, tuple[Path, list[int]]], set[Path]]:
    all_files: dict[str, tuple[Path, list[int]]] = {}
    hot_dirs: set[Path] = set()
    stack: list[Path] = [root]
    while stack:
        cur = stack.pop()
        found, subdirs = _scan_folder_files(cur)
        if found or cur.name.lower() == "conversations":
            hot_dirs.add(cur)
        all_files.update(found)
        stack.extend(subdirs)
    return all_files, hot_dirs


# ---------------------------------------------------------------------------
# On-Demand Session Inspector Parser
# ---------------------------------------------------------------------------
def inspect_session_turns(file_path: str) -> dict:
    res: dict = {
        "turns": [], "total_tokens": 0, "total_cost": 0.0,
        "total_input": 0, "total_cache_read": 0, "total_cache_write": 0,
        "total_output": 0, "total_thinking": 0, "cache_hit_rate": 0.0,
        "peak_turn": None, "peak_cost_turn": None,
        "model_switches": [], "models_used": [], "error": "",
    }
    if not file_path:
        res["error"] = "No source file recorded for this session."
        return res
    fp = Path(file_path)
    if not fp.is_file():
        res["error"] = "Session file is no longer on disk."
        return res

    try:
        fallback_ts = int(fp.stat().st_mtime)
    except OSError:
        fallback_ts = int(time.time())

    turns: list[dict] = []
    if fp.name.lower().endswith(".db"):
        conn = open_sqlite_ro(fp, has_wal=fp.with_name(fp.name + "-wal").is_file(), timeout=0.3)
        if conn is None:
            res["error"] = "Unable to open session database."
            return res
        try:
            cur = conn.cursor()
            if not cur.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='gen_metadata'").fetchone():
                res["error"] = "No generation metadata found in database."
                return res
            step_ts_by_gen, first_step_ts, _, _, step_m_by_gen, conv_m = load_db_step_metadata(cur, need_timestamps=True, need_proj_ws=False)
            seen_rids: set[str] = set()
            last_m = conv_m
            for row_idx, blob in cur.execute("SELECT idx, data FROM gen_metadata ORDER BY idx ASC"):
                if not isinstance(blob, (bytes, bytearray)):
                    continue
                t = extract_pb_turn(bytes(blob))
                if not t:
                    continue
                if t["model_key"] == "default":
                    hint = step_m_by_gen.get(int(row_idx)) or last_m
                    if hint[0] != "default":
                        t["model_key"], t["model_full"] = hint
                else:
                    last_m = (t["model_key"], t["model_full"])
                if t["rid"]:
                    if t["rid"] in seen_rids:
                        continue
                    seen_rids.add(t["rid"])
                t["ts"] = t["ts"] or step_ts_by_gen.get(int(row_idx)) or first_step_ts or fallback_ts
                turns.append(t)
        except sqlite3.Error as exc:
            res["error"] = f"Database read error: {exc}"
            return res
        finally:
            conn.close()
    else:
        try:
            raw_turns, _, _, _ = parse_json_turns_and_meta(fp)
            for t in raw_turns:
                t["ts"] = fallback_ts
                turns.append(t)
        except (OSError, json.JSONDecodeError) as exc:
            res["error"] = f"JSON read error: {exc}"
            return res

    cum_tok = tot_in = tot_cr = tot_cw = tot_out = tot_th = 0
    cum_cost = 0.0
    switches: list[dict] = []
    model_stats: dict[str, list] = {}
    prev_model = ""

    for idx, t in enumerate(turns, start=1):
        cost = calc_cost(t["input"], t["cache_read"], t["cache_write"], t["output"], t["model_key"])
        prompt_t = t["input"] + t["cache_read"]
        cum_tok += t["total"]
        cum_cost += cost
        tot_in += t["input"]
        tot_cr += t["cache_read"]
        tot_cw += t["cache_write"]
        tot_out += t["output"]
        tot_th += t["thinking"]

        mf = t["model_full"]
        is_sw = bool(prev_model and mf != prev_model)
        if is_sw:
            switches.append({"turn": idx, "from": prev_model, "to": mf})
        prev_model = mf

        t.update({
            "turn": idx,
            "cost": cost,
            "hit_rate": (t["cache_read"] / prompt_t * 100.0) if prompt_t > 0 else 0.0,
            "cum_total": cum_tok,
            "cum_cost": cum_cost,
            "is_switch": is_sw,
        })
        if (ms := model_stats.get(mf)) is None:
            model_stats[mf] = [1, t["total"], cost, t["model_key"]]
        else:
            ms[0] += 1
            ms[1] += t["total"]
            ms[2] += cost

    prompt_tot = tot_in + tot_cr
    res.update({
        "turns": turns, "total_tokens": cum_tok, "total_cost": cum_cost,
        "total_input": tot_in, "total_cache_read": tot_cr, "total_cache_write": tot_cw,
        "total_output": tot_out, "total_thinking": tot_th,
        "cache_hit_rate": (tot_cr / prompt_tot * 100.0) if prompt_tot > 0 else 0.0,
        "peak_turn": max(turns, key=lambda x: x["total"]) if turns else None,
        "peak_cost_turn": max(turns, key=lambda x: x["cost"]) if turns else None,
        "model_switches": switches,
        "models_used": [
            {"name": k, "turns": v[0], "tokens": v[1], "cost": v[2], "key": v[3]}
            for k, v in sorted(model_stats.items(), key=lambda kv: kv[1][2], reverse=True)
        ],
    })
    return res


# ---------------------------------------------------------------------------
# Background Telemetry Engines (Tokens & Quotas)
# ---------------------------------------------------------------------------
class LiveTokenEngine(QThread):
    summary_ready = pyqtSignal(dict, int, bool)

    def __init__(self, stop_event: threading.Event, force_event: threading.Event):
        super().__init__()
        self.stop_event = stop_event
        self.force_event = force_event
        self.rollup_cache: dict[str, dict] = {}
        self.hot_dirs: set[Path] = set()
        self.ext_titles: dict[str, str] = {}
        self.ext_workspaces: dict[str, str] = {}
        self._title_cache = ExternalTitleCache()
        self._last_total: int = -1
        self._last_fp: tuple | None = None
        self._last_disk_save: float = 0.0

    def _emit_if_changed(self, known_files: dict[str, tuple[Path, list[int]]], accounts: list[dict]):
        summary = self._aggregate_all(known_files, accounts)
        top_sig = tuple((s["id"], s["chat_name"], s["model_full"], s["tokens"]) for s in summary.get("top_sessions", [])[:25])
        fp_sig = (
            summary["total"], round(summary["cost"], 4), summary["sessions"], len(accounts),
            int(summary["live_tok_per_min"] // 50), int(summary["burn_30m_tok_per_min"] // 50), top_sig,
        )
        if fp_sig != self._last_fp:
            increased = self._last_total >= 0 and summary["total"] > self._last_total
            self._last_total, self._last_fp = summary["total"], fp_sig
            self.summary_ready.emit(summary, len(accounts), increased)

    def run(self):
        if (cache_src := find_latest_rollup_cache_path()) is not None:
            try:
                loaded = json.loads(cache_src.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    self.rollup_cache = loaded
            except (OSError, json.JSONDecodeError):
                self.rollup_cache = {}

        tick = 0
        accounts = discover_account_dirs()
        known_files: dict[str, tuple[Path, list[int]]] = {}
        workers = min(4, max(2, (os.cpu_count() or 4) // 2))

        with ThreadPoolExecutor(max_workers=workers) as parse_pool:
            while not self.stop_event.is_set():
                forced = self.force_event.is_set()
                if forced:
                    self.force_event.clear()

                # Full discovery on tick 0, F5, or every ~45s (60 ticks * 0.75s)
                if tick == 0 or forced or (tick % 60 == 0):
                    accounts = discover_account_dirs()
                    self.ext_titles, self.ext_workspaces = self._title_cache.refresh(accounts)
                    new_known: dict[str, tuple[Path, list[int]]] = {}
                    new_hot: set[Path] = set()
                    for acc in accounts:
                        files, hdirs = walk_account_files(acc["gemini_home"])
                        new_known.update(files)
                        new_hot.update(hdirs)
                    known_files, self.hot_dirs = new_known, new_hot
                else:
                    prev_count = len(known_files)
                    for d in list(self.hot_dirs):
                        known_files.update(scan_dir_entries(d))
                    if len(known_files) != prev_count:
                        self.ext_titles, self.ext_workspaces = self._title_cache.refresh(accounts)

                changed_tasks = [
                    (key, fp, sig, self.rollup_cache.get(key))
                    for key, (fp, sig) in known_files.items()
                    if not ((c := self.rollup_cache.get(key)) and c.get("sig") == sig)
                ]

                dirty = bool(changed_tasks)
                if len(changed_tasks) == 1:
                    k, fp, sig, prev = changed_tasks[0]
                    self.rollup_cache[k] = self._update_file_entry(fp, sig, prev)
                elif changed_tasks:
                    futs = {parse_pool.submit(self._update_file_entry, fp, sig, prev): k for k, fp, sig, prev in changed_tasks}
                    done_n = 0
                    for fut in as_completed(futs):
                        if self.stop_event.is_set():
                            break
                        try:
                            self.rollup_cache[futs[fut]] = fut.result()
                        except (OSError, sqlite3.Error, ValueError):
                            pass
                        done_n += 1
                        if len(changed_tasks) > 16 and done_n % 16 == 0:
                            self._emit_if_changed(known_files, accounts)

                if tick == 0 or dirty or forced or (tick % 20 == 0):
                    self._emit_if_changed(known_files, accounts)

                now_mono = time.monotonic()
                if dirty and (now_mono - self._last_disk_save) >= 4.0:
                    self._last_disk_save = now_mono
                    self._persist_cache()

                tick += 1
                self.stop_event.wait(0.75)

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
    def _build_model_shares(
        m_dict: dict[str, list[float]],
        full_name_counts: dict[str, dict[str, float]] | None = None,
    ) -> list[dict]:
        tot_c = sum(float(v[1]) for v in m_dict.values())
        tot_t = sum(float(v[0]) for v in m_dict.values())
        catalog = get_antigravity_model_catalog()
        out_list = []
        for mk, (mtok, mcost) in sorted(m_dict.items(), key=lambda kv: (kv[1][1], kv[1][0]), reverse=True):
            if mtok <= 0 and mcost <= 0:
                continue
            fam = classify_model(mk)
            short_name, color = MODEL_META.get(fam, MODEL_META["default"])
            best_full = catalog.get(mk) or (
                strip_model_tier(format_full_model_name(mk, fam)) if mk not in MODEL_FULL_NAMES else MODEL_FULL_NAMES[mk]
            )
            if full_name_counts and (cand_map := full_name_counts.get(mk)):
                best_full = max(cand_map.items(), key=lambda kv: kv[1])[0] or best_full
            pct = (float(mcost) / tot_c * 100.0) if tot_c > 0 else ((float(mtok) / tot_t * 100.0) if tot_t > 0 else 0.0)
            out_list.append({
                "key": mk, "family": fam, "name": short_name, "full_name": best_full,
                "color": color, "tokens": int(round(mtok)), "cost": round(float(mcost), 2), "pct": round(pct, 1),
            })
        return out_list

    def _aggregate_all(self, known_files: dict[str, tuple[Path, list[int]]], accounts: list[dict]) -> dict:
        daily: dict[str, list[float]] = {}
        hours = [0] * 24
        models: dict[str, list[float]] = {}
        top_sessions_raw: list[dict] = []
        recent_turns: list[tuple[int, int, float]] = []

        seen_db_cids: set[str] = set()
        sessions = 0
        now_ts = int(time.time())
        cutoff_30m = now_ts - 1800
        now_local_d = datetime.now().astimezone().date()
        range_cutoffs = {
            "7D": (now_local_d - timedelta(days=6)).strftime("%Y-%m-%d"),
            "30D": (now_local_d - timedelta(days=29)).strftime("%Y-%m-%d"),
            "90D": (now_local_d - timedelta(days=89)).strftime("%Y-%m-%d"),
            "ALL": "",
        }
        proj_aggs: dict[str, dict[str, list]] = {rk: {} for rk in range_cutoffs}
        models_by_range_raw: dict[str, dict[str, list[float]]] = {rk: {} for rk in range_cutoffs}
        full_names_by_key: dict[str, dict[str, float]] = defaultdict(dict)

        def add_stat(store: dict[str, list[float]], key: str, tok: float, cost: float):
            if (cur := store.get(key)) is None:
                store[key] = [tok, cost]
            else:
                cur[0] += tok
                cur[1] += cost

        def ingest(entry: dict, fp: Path, sig: list[int], count_session: bool):
            nonlocal sessions
            days_map = entry.get("days")
            if not days_map:
                return
            if count_session:
                sessions += 1
            self._merge_days(daily, days_map)

            e_hours = entry.get("hours")
            if isinstance(e_hours, list) and len(e_hours) == 24:
                for h in range(24):
                    hours[h] += int(e_hours[h])

            m_names = entry.get("model_names")
            entry_full_by_key: dict[str, dict[str, float]] = defaultdict(dict)
            if isinstance(m_names, dict) and m_names:
                model_full = max(m_names.items(), key=lambda kv: kv[1])[0]
                for raw_fn, fn_tok in m_names.items():
                    cid_m, clean_fn = canonical_model_id(raw_fn)
                    if cid_m != "default" and clean_fn:
                        ft = float(fn_tok)
                        full_names_by_key[cid_m][clean_fn] = full_names_by_key[cid_m].get(clean_fn, 0.0) + ft
                        entry_full_by_key[cid_m][clean_fn] = entry_full_by_key[cid_m].get(clean_fn, 0.0) + ft
            else:
                model_full = ""

            # Normalize e_models: reassign any untagged "default" turns to the session's dominant identified model
            raw_em = entry.get("models")
            e_models: dict[str, list[float]] = {}
            if isinstance(raw_em, dict):
                real_keys = [(mk, mv) for mk, mv in raw_em.items() if mk != "default" and (mv[0] > 0 or mv[1] > 0)]
                dom_real = max(real_keys, key=lambda kv: kv[1][0])[0] if real_keys else (
                    canonical_model_id(model_full)[0] if model_full else "default"
                )
                for mk, mv in raw_em.items():
                    raw_target = dom_real if (mk == "default" and dom_real != "default") else mk
                    target_mk = canonical_model_id(raw_target, raw_target)[0] if raw_target != "default" else "default"
                    add_stat(e_models, target_mk, float(mv[0]), float(mv[1]))
            for mk, mv in e_models.items():
                add_stat(models, mk, int(mv[0]), float(mv[1]))

            for r in entry.get("recent", ()):
                if r[0] >= cutoff_30m:
                    recent_turns.append((int(r[0]), int(r[1]), float(r[2])))

            s_tot = sum(int(v[5]) for v in days_map.values())
            s_cost = sum(float(v[6]) for v in days_map.values())
            if s_tot <= 0:
                return

            top_m = max(e_models.items(), key=lambda kv: kv[1][0])[0] if e_models else "default"
            if not model_full:
                model_full = MODEL_FULL_NAMES.get(top_m, MODEL_FULL_NAMES["default"])

            cid = entry.get("cid", fp.stem)
            cid_l = cid.lower()
            ws_path = self.ext_workspaces.get(cid_l) or entry.get("ws") or ""
            raw_proj = entry.get("proj") or (Path(ws_path).name if ws_path else "")
            proj = clean_project_name(raw_proj) if raw_proj else ""
            chat_name = self.ext_titles.get(cid_l) or self.ext_titles.get(cid) or entry.get("title") or proj or f"Chat {cid[:8]}"

            fp_str = str(fp)
            fp_low = fp_str.lower()
            source_kind = "cli" if "antigravity-cli" in fp_low else ("ide" if "antigravity-ide" in fp_low else ("t3" if ".t3" in fp_low else "desktop"))
            acc_home, acc_default = "", True
            for a in accounts:
                gh_str = str(a["gemini_home"])
                if fp_low.startswith(gh_str.lower()):
                    acc_home, acc_default = gh_str, bool(a.get("is_default", True))
                    break

            brain_dir = ""
            try:
                cand_brain = fp.parent.parent / "brain" / cid
                if cand_brain.is_dir():
                    brain_dir = str(cand_brain)
            except OSError:
                pass

            top_sessions_raw.append({
                "id": cid, "name": proj or chat_name, "chat_name": chat_name, "project": proj,
                "workspace_path": ws_path, "file_path": fp_str, "source_kind": source_kind,
                "account_home": acc_home, "account_is_default": acc_default, "brain_dir": brain_dir,
                "model": top_m, "model_full": model_full, "tokens": s_tot,
                "cost": round(s_cost, 4), "date": max(days_map.keys()),
                "last_ts": int(max(sig[0], sig[2]) // 1_000_000_000) if sig else 0,
            })

            p_display = proj or "Unassigned"
            p_key = p_display.lower()
            em_items = [(mk, int(mv[0]), float(mv[1])) for mk, mv in e_models.items() if mv[0] > 0 or mv[1] > 0] if isinstance(e_models, dict) else []
            em_tok_sum = sum(t for _, t, _ in em_items) or s_tot
            em_cost_sum = sum(c for _, _, c in em_items) or s_cost

            for rk, cut in range_cutoffs.items():
                r_tok = sum(int(d_v[5]) for d_k, d_v in days_map.items() if not cut or d_k >= cut)
                r_cost = sum(float(d_v[6]) for d_k, d_v in days_map.items() if not cut or d_k >= cut)
                if r_tok <= 0:
                    continue
                tok_scale = 1.0 if not cut else (r_tok / em_tok_sum if em_tok_sum > 0 else 0.0)
                cost_scale = 1.0 if not cut else (r_cost / em_cost_sum if em_cost_sum > 0 else tok_scale)

                bucket = proj_aggs[rk].setdefault(p_key, [p_display, ws_path, 0, 0.0, 0, {}, {}, defaultdict(dict)])
                if ws_path and not bucket[1]:
                    bucket[1] = ws_path
                bucket[2] += r_tok
                bucket[3] += r_cost
                if count_session:
                    bucket[4] += 1
                bucket[5][model_full] = bucket[5].get(model_full, 0) + r_tok
                for cmk, fn_map in entry_full_by_key.items():
                    pm = bucket[7][cmk]
                    for cfn, ctok in fn_map.items():
                        pm[cfn] = pm.get(cfn, 0.0) + ctok * tok_scale

                items_to_add = [(mk, mt * tok_scale, mc * cost_scale) for mk, mt, mc in em_items] or [(top_m, float(r_tok), float(r_cost))]
                for mk, at, ac in items_to_add:
                    add_stat(bucket[6], mk, at, ac)
                    add_stat(models_by_range_raw[rk], mk, at, ac)

        for key, (fp, sig) in known_files.items():
            if key.lower().endswith(".db") and (entry := self.rollup_cache.get(key)) and entry.get("days"):
                cid = entry.get("cid", fp.stem)
                if cid not in seen_db_cids:
                    seen_db_cids.add(cid)
                    ingest(entry, fp, sig, count_session=True)

        for key, (fp, sig) in known_files.items():
            if not key.lower().endswith(".db") and fp.stem not in seen_db_cids and not any(part in seen_db_cids for part in fp.parts):
                if (entry := self.rollup_cache.get(key)) and entry.get("days"):
                    ingest(entry, fp, sig, count_session=False)

        cutoff_2m = now_ts - 120
        tok_2m = sum(t for ts, t, _ in recent_turns if ts >= cutoff_2m)
        tok_30m = sum(t for _, t, _ in recent_turns)
        cost_30m = sum(c for _, _, c in recent_turns)
        live_tok_per_min = tok_2m / 2.0 if tok_2m > 0 else 0.0
        if recent_turns:
            span_mins = max(2.0, min(30.0, (now_ts - min(ts for ts, _, _ in recent_turns)) / 60.0))
            burn_30m_tok_per_min = tok_30m / span_mins
            burn_30m_usd_per_hr = (cost_30m / span_mins) * 60.0
        else:
            burn_30m_tok_per_min = burn_30m_usd_per_hr = 0.0

        top_sessions_raw.sort(key=lambda x: x["tokens"], reverse=True)
        model_shares = self._build_model_shares(models, full_names_by_key)
        models_by_range = {rk: self._build_model_shares(md, full_names_by_key) for rk, md in models_by_range_raw.items()}
        models_by_range["ALL"] = model_shares

        projects_by_range: dict[str, list[dict]] = {}
        for rk, pmap in proj_aggs.items():
            projects_by_range[rk] = [
                {
                    "name": b[0],
                    "workspace_path": b[1],
                    "tokens": int(b[2]),
                    "cost": round(float(b[3]), 2),
                    "sessions": max(1, int(b[4])),
                    "top_model": max(b[5].items(), key=lambda kv: kv[1])[0] if b[5] else MODEL_FULL_NAMES["default"],
                    "models": self._build_model_shares(b[6], b[7] or full_names_by_key),
                    "model_map": {mk: {"tokens": int(round(mv[0])), "cost": round(float(mv[1]), 4)} for mk, mv in b[6].items() if mv[0] > 0 or mv[1] > 0},
                }
                for _pk, b in sorted(pmap.items(), key=lambda kv: (kv[1][3], kv[1][2]), reverse=True)
            ]

        summary = self._build_summary(daily, sessions)
        summary.update({
            "hours": hours, "models": model_shares, "models_by_range": models_by_range,
            "top_sessions": top_sessions_raw, "projects_by_range": projects_by_range,
            "live_tok_per_min": round(live_tok_per_min, 1),
            "burn_30m_tok_per_min": round(burn_30m_tok_per_min, 1),
            "burn_30m_usd_per_hr": round(burn_30m_usd_per_hr, 2),
            "burn_30m_tokens": tok_30m,
        })
        return summary

    @staticmethod
    def _merge_days(target: dict[str, list[float]], src: dict[str, list[float]]):
        for d_str, vals in src.items():
            if (cur := target.get(d_str)) is None:
                target[d_str] = list(vals)
            else:
                for i in range(7):
                    cur[i] += vals[i]

    @classmethod
    def _update_file_entry(cls, fp: Path, sig: list[int], prev: dict | None) -> dict:
        return cls._parse_db_incremental(fp, sig, prev) if fp.name.lower().endswith(".db") else cls._parse_json_rollup(fp, sig)

    @staticmethod
    def _extract_db_chat_title(cur: sqlite3.Cursor) -> str:
        try:
            tables = [r[0] for r in cur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()]
        except sqlite3.Error:
            return ""
        for tbl in tables:
            if tbl.lower() in ("gen_metadata", "steps", "sqlite_sequence"):
                continue
            try:
                cols_l = {r[1].lower(): r[1] for r in cur.execute(f'PRAGMA table_info("{tbl}")').fetchall()}
                for key_c in ("title", "chat_title", "summary", "name", "topic"):
                    if key_c in cols_l:
                        row = cur.execute(f'SELECT "{cols_l[key_c]}" FROM "{tbl}" LIMIT 1').fetchone()
                        if row and isinstance(row[0], str) and (ct := clean_chat_title(row[0])):
                            return ct
                if "key" in cols_l and "value" in cols_l:
                    for k, v in cur.execute(f'SELECT "{cols_l["key"]}", "{cols_l["value"]}" FROM "{tbl}" LIMIT 50'):
                        if isinstance(k, str) and any(w in k.lower() for w in ("title", "summary", "name", "topic")):
                            raw = v.decode("utf-8", errors="ignore") if isinstance(v, (bytes, bytearray)) else str(v)
                            if ct := clean_chat_title(raw):
                                return ct
                for bc in ("data", "metadata", "info", "value"):
                    if bc in cols_l:
                        row = cur.execute(f'SELECT "{cols_l[bc]}" FROM "{tbl}" LIMIT 1').fetchone()
                        if row and isinstance(row[0], (bytes, bytearray)) and (ct := pb_extract_chat_title(bytes(row[0]))):
                            return ct
            except sqlite3.Error:
                continue

        if "steps" in tables:
            try:
                step_cols = [r[1] for r in cur.execute('PRAGMA table_info("steps")').fetchall()]
                content_cols = [c for c in ("title", "summary", "prompt", "user_input", "content", "data", "step", "payload") if c in step_cols]
                if content_cols:
                    sel = ", ".join(f'"{c}"' for c in content_cols)
                    for row in cur.execute(f"SELECT {sel} FROM steps ORDER BY idx ASC LIMIT 5"):
                        for cell in row:
                            if isinstance(cell, str) and (ct := clean_chat_title(cell, require_multi_word=True)):
                                return ct
                            if isinstance(cell, (bytes, bytearray)) and (ct := pb_extract_chat_title(bytes(cell))):
                                return ct
            except sqlite3.Error:
                pass
        return ""

    @classmethod
    def _parse_db_incremental(cls, db_path: Path, sig: list[int], prev: dict | None) -> dict:
        prev_sig = prev.get("sig") if prev else None
        can_inc = (
            prev is not None
            and isinstance(prev.get("days"), dict)
            and isinstance(prev.get("hours"), list) and len(prev.get("hours", [])) == 24
            and isinstance(prev.get("models"), dict)
            and isinstance(prev.get("model_names"), dict)
            and isinstance(prev.get("last_idx"), int) and prev.get("last_idx", -1) >= 0
            and prev_sig is not None and sig[1] >= prev_sig[1]
        )
        days: dict[str, list[float]] = {k: list(v) for k, v in prev["days"].items()} if can_inc else {}
        hours: list[int] = list(prev["hours"]) if can_inc else [0] * 24
        models: dict[str, list[float]] = {k: [v[0], v[1]] for k, v in prev["models"].items()} if can_inc else {}
        model_names: dict[str, int] = {k: int(v) for k, v in prev["model_names"].items()} if can_inc else {}
        proj = str(prev.get("proj", "")) if can_inc else ""
        ws = str(prev.get("ws", "")) if can_inc else ""
        title = str(prev.get("title", "")) if can_inc else ""
        last_idx = int(prev["last_idx"]) if can_inc else -1
        cutoff_recent = int(time.time()) - 2100
        recent: list[list[float]] = [r for r in prev.get("recent", []) if r[0] >= cutoff_recent] if can_inc else []

        empty = {"sig": [0, 0, 0, 0], "cid": db_path.stem, "proj": "", "ws": "", "title": "", "days": {}, "hours": [0] * 24, "models": {}, "model_names": {}, "recent": [], "last_idx": -1}
        conn = open_sqlite_ro(db_path, has_wal=sig[3] > 0, timeout=0.3)
        if conn is None:
            return prev if prev is not None else empty

        try:
            cur = conn.cursor()
            if not can_inc and not cur.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='gen_metadata'").fetchone():
                empty["sig"] = sig
                return empty
            if not title:
                title = cls._extract_db_chat_title(cur)

            step_ts_by_gen: dict[int, int] = {}
            step_m_by_gen: dict[int, tuple[str, str]] = {}
            conv_m: tuple[str, str] = ("default", MODEL_FULL_NAMES["default"])
            first_step_ts: int | None = None
            if not can_inc or not proj or not ws:
                step_ts_by_gen, first_step_ts, s_proj, s_ws, step_m_by_gen, conv_m = load_db_step_metadata(
                    cur, need_timestamps=not can_inc, need_proj_ws=not (proj and ws)
                )
                proj = proj or s_proj
                ws = ws or s_ws

            fallback_ts = int(max(sig[0], sig[2]) / 1_000_000_000) or int(time.time())
            seen_rids: set[str] = set()
            last_mk = next((k for k in models if k != "default"), conv_m[0])
            last_mfull = next((k for k in model_names if k != MODEL_FULL_NAMES["default"]), conv_m[1])
            rows = (
                cur.execute("SELECT idx, data FROM gen_metadata WHERE idx > ? ORDER BY idx ASC", (last_idx,)).fetchall()
                if can_inc else cur.execute("SELECT idx, data FROM gen_metadata ORDER BY idx ASC").fetchall()
            )
            for row_idx, blob in rows:
                r_idx = int(row_idx)
                if r_idx > last_idx:
                    last_idx = r_idx
                if not isinstance(blob, (bytes, bytearray)):
                    continue
                raw_blob = bytes(blob)
                if not proj and r_idx < 4:
                    proj = extract_project_from_text(raw_blob[:4096].decode("utf-8", errors="ignore"))
                t = extract_pb_turn(raw_blob)
                if not t:
                    continue
                if t["model_key"] == "default":
                    hint = step_m_by_gen.get(r_idx) or (last_mk, last_mfull)
                    if hint[0] != "default":
                        t["model_key"], t["model_full"] = hint
                else:
                    last_mk, last_mfull = t["model_key"], t["model_full"]
                if t["rid"]:
                    if t["rid"] in seen_rids:
                        continue
                    seen_rids.add(t["rid"])

                ts = t["ts"] or step_ts_by_gen.get(r_idx) or first_step_ts or fallback_ts
                local_dt = datetime.fromtimestamp(ts).astimezone()
                d_str = local_dt.strftime("%Y-%m-%d")
                hours[local_dt.hour] += t["total"]
                cost = calc_cost(t["input"], t["cache_read"], t["cache_write"], t["output"], t["model_key"])

                mid, _ = canonical_model_id(t["model_full"], t["model_key"])
                if (m_acc := models.get(mid)) is None:
                    models[mid] = [t["total"], round(cost, 6)]
                else:
                    m_acc[0] += t["total"]
                    m_acc[1] = round(m_acc[1] + cost, 6)
                model_names[t["model_full"]] = model_names.get(t["model_full"], 0) + t["total"]
                if ts >= cutoff_recent:
                    recent.append([ts, t["total"], round(cost, 6)])

                if (acc := days.get(d_str)) is None:
                    days[d_str] = [t["input"], t["cache_read"], t["cache_write"], t["output"], t["thinking"], t["total"], round(cost, 6)]
                else:
                    acc[0] += t["input"]
                    acc[1] += t["cache_read"]
                    acc[2] += t["cache_write"]
                    acc[3] += t["output"]
                    acc[4] += t["thinking"]
                    acc[5] += t["total"]
                    acc[6] = round(acc[6] + cost, 6)
        except sqlite3.Error:
            return prev if prev is not None else empty
        finally:
            conn.close()

        return {
            "sig": sig, "cid": db_path.stem, "proj": proj, "ws": ws, "title": title,
            "days": days, "hours": hours, "models": models, "model_names": model_names,
            "recent": recent[-600:], "last_idx": last_idx,
        }

    @classmethod
    def _parse_json_rollup(cls, fp: Path, sig: list[int]) -> dict:
        empty = {"sig": sig, "cid": fp.stem, "proj": "", "ws": "", "title": "", "days": {}, "hours": [0] * 24, "models": {}, "model_names": {}, "recent": []}
        try:
            turns, title, proj, ws = parse_json_turns_and_meta(fp)
        except (OSError, json.JSONDecodeError):
            return empty
        if not turns:
            return empty

        acc = [0, 0, 0, 0, 0, 0, 0.0]
        models: dict[str, list[float]] = {}
        model_names: dict[str, int] = {}
        for t in turns:
            cost = calc_cost(t["input"], t["cache_read"], t["cache_write"], t["output"], t["model_key"])
            acc[0] += t["input"]
            acc[1] += t["cache_read"]
            acc[2] += t["cache_write"]
            acc[3] += t["output"]
            acc[4] += t["thinking"]
            acc[5] += t["total"]
            acc[6] += cost
            mid, _ = canonical_model_id(t["model_full"], t["model_key"])
            if (m_acc := models.get(mid)) is None:
                models[mid] = [t["total"], round(cost, 6)]
            else:
                m_acc[0] += t["total"]
                m_acc[1] = round(m_acc[1] + cost, 6)
            model_names[t["model_full"]] = model_names.get(t["model_full"], 0) + t["total"]

        if acc[5] <= 0:
            return empty
        mtime = sig[0] / 1_000_000_000.0
        local_dt = datetime.fromtimestamp(mtime).astimezone()
        hours = [0] * 24
        hours[local_dt.hour] = int(acc[5])
        acc[6] = round(acc[6], 6)
        ts_i = int(mtime)
        return {
            "sig": sig, "cid": fp.stem, "proj": proj, "ws": ws, "title": title,
            "days": {local_dt.strftime("%Y-%m-%d"): acc}, "hours": hours,
            "models": models, "model_names": model_names,
            "recent": [[ts_i, int(acc[5]), acc[6]]] if ts_i >= (int(time.time()) - 2100) else [],
        }

    @staticmethod
    def _build_summary(daily: dict[str, list[float]], sessions: int) -> dict:
        timeline = []
        c_in = c_cr = c_cw = c_out = c_th = c_tot = 0
        c_cost = 0.0
        for d_str in sorted(daily.keys()):
            v = daily[d_str]
            d_in, d_cr, d_cw, d_out, d_th, d_tot, d_cost = int(v[0]), int(v[1]), int(v[2]), int(v[3]), int(v[4]), int(v[5]), float(v[6])
            c_in += d_in; c_cr += d_cr; c_cw += d_cw; c_out += d_out; c_th += d_th; c_tot += d_tot; c_cost += d_cost
            timeline.append({
                "date": d_str, "daily_input": d_in, "daily_cache_read": d_cr, "daily_cache_write": d_cw,
                "daily_output": d_out, "daily_thinking": d_th, "daily_total": d_tot, "daily_cost": d_cost,
                "cum_total": c_tot, "cum_cost": c_cost,
            })

        now_d = datetime.now().astimezone().date()
        today_v = daily.get(now_d.strftime("%Y-%m-%d"))
        last_7d_tok = sum(int(v[5]) for d_str, v in daily.items() if (now_d - datetime.strptime(d_str, "%Y-%m-%d").date()).days < 7)
        last_7d_cost = sum(float(v[6]) for d_str, v in daily.items() if (now_d - datetime.strptime(d_str, "%Y-%m-%d").date()).days < 7)
        return {
            "total": c_tot, "input": c_in, "cache_read": c_cr, "cache_write": c_cw,
            "output": c_out, "thinking": c_th, "cost": c_cost,
            "today": int(today_v[5]) if today_v else 0, "today_cost": float(today_v[6]) if today_v else 0.0,
            "last_7d": last_7d_tok, "last_7d_cost": last_7d_cost, "sessions": sessions, "timeline": timeline,
        }


class LiveQuotaEngine(QThread):
    quota_updated = pyqtSignal(str, dict)
    bin_resolved = pyqtSignal(str)
    models_discovered = pyqtSignal(dict)

    def __init__(self, stop_event: threading.Event, wake_event: threading.Event, immediate_event: threading.Event, cached_bin: str = ""):
        super().__init__()
        self.stop_event = stop_event
        self.wake_event = wake_event
        self.immediate_event = immediate_event
        self.cached_bin = cached_bin

    @staticmethod
    def _extract_models_from_obj(obj, out: list[tuple[str, str]]):
        if isinstance(obj, dict):
            slug = next((obj[k] for k in ("id", "model_id", "modelId", "slug", "model") if isinstance(obj.get(k), str) and obj[k].strip()), "")
            disp = next((obj[k] for k in ("display_name", "displayName", "name", "label", "title") if isinstance(obj.get(k), str) and obj[k].strip()), "")
            if slug and MODEL_REGEX.search(slug):
                out.append((slug, disp if (disp and MODEL_REGEX.search(disp)) else format_full_model_name(slug, classify_model(slug))))
            elif disp and MODEL_REGEX.search(disp):
                out.append((disp, format_full_model_name(disp, classify_model(disp))))
            for v in obj.values():
                if isinstance(v, (dict, list)):
                    LiveQuotaEngine._extract_models_from_obj(v, out)
        elif isinstance(obj, list):
            for item in obj:
                if isinstance(item, (dict, list)):
                    LiveQuotaEngine._extract_models_from_obj(item, out)
                elif isinstance(item, str) and (m := MODEL_REGEX.search(item)):
                    raw = m.group(0)
                    out.append((raw, format_full_model_name(raw, classify_model(raw))))

    @classmethod
    def _discover_antigravity_models(cls, agy_bin: str, accounts: list[dict]) -> dict[str, str]:
        found: list[tuple[str, str]] = []
        cflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        # 1. Query `agy models` directly (zero token cost)
        for args in (["models", "--output-format", "json"], ["models"]):
            cmd = [agy_bin] + args
            if sys.platform == "win32" and agy_bin.lower().endswith((".cmd", ".bat")):
                cmd = ["cmd.exe", "/c"] + cmd
            try:
                res = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=8, creationflags=cflags)
                raw = (res.stdout or "").strip()
                if not raw:
                    continue
                parsed = False
                if raw.startswith(("{", "[")):
                    try:
                        cls._extract_models_from_obj(json.loads(raw), found)
                        parsed = True
                    except json.JSONDecodeError:
                        pass
                if not parsed:
                    for line in raw.splitlines():
                        for m in MODEL_REGEX.finditer(line):
                            tok = m.group(0)
                            mk = classify_model(tok)
                            if mk != "default":
                                found.append((tok, format_full_model_name(tok, mk)))
                if found:
                    break
            except (OSError, subprocess.SubprocessError):
                continue

        # 2. Check Antigravity local settings / custom model files
        for acc in accounts:
            gh: Path = acc["gemini_home"]
            for fp in (gh / "antigravity-cli" / "settings.json", gh / "antigravity" / "settings.json", Path.home() / ".free-antigravity" / "models.json"):
                if fp.is_file():
                    try:
                        if fp.stat().st_size <= 512_000:
                            cls._extract_models_from_obj(json.loads(fp.read_text(encoding="utf-8", errors="ignore")), found)
                    except (OSError, json.JSONDecodeError):
                        pass

        if found:
            register_antigravity_models(found)
        return get_antigravity_model_catalog()

    def run(self):
        agy_bin = find_agy_binary(self.cached_bin)
        if agy_bin and agy_bin != self.cached_bin:
            self.bin_resolved.emit(agy_bin)
        models_loaded = False
        while not self.stop_event.is_set():
            self.wake_event.clear()
            self.immediate_event.clear()
            last_fetch_mono = time.monotonic()
            if accounts := discover_account_dirs():
                if not models_loaded:
                    models_loaded = True
                    cat = self._discover_antigravity_models(agy_bin, accounts)
                    self.models_discovered.emit(cat)
                with ThreadPoolExecutor(max_workers=max(1, min(3, len(accounts)))) as pool:
                    futs = {pool.submit(self._fetch, agy_bin, a): a["id"] for a in accounts}
                    for fut in as_completed(futs):
                        if self.stop_event.is_set():
                            break
                        try:
                            payload = fut.result()
                        except (OSError, subprocess.SubprocessError, ValueError) as exc:
                            payload = {"error": str(exc)}
                        # Also harvest any model names present in /usage JSON
                        extra: list[tuple[str, str]] = []
                        self._extract_models_from_obj(payload, extra)
                        if extra:
                            register_antigravity_models(extra)
                        self.quota_updated.emit(futs[fut], payload)
            deadline = time.monotonic() + 10.0
            while not self.stop_event.is_set():
                now = time.monotonic()
                if now >= deadline or self.immediate_event.is_set():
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
        try:
            res = subprocess.run(cmd, capture_output=True, text=True, check=True, timeout=10, env=env, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
            raw = res.stdout.strip()
            try:
                return json.loads(raw)
            except json.JSONDecodeError:
                s, e = raw.find("{"), raw.rfind("}")
                return json.loads(raw[s : e + 1]) if (s != -1 and e > s) else {"error": "Invalid JSON"}
        except FileNotFoundError:
            return {"error": "agy not found"}
        except subprocess.CalledProcessError as e:
            return {"error": (e.stderr or e.stdout or "CLI error").strip()[:120]}
        except subprocess.TimeoutExpired:
            return {"error": "Timed out"}


# ---------------------------------------------------------------------------
# Shared Styles, Vector Icons, Chrome & Drag Helpers
# ---------------------------------------------------------------------------
DARK_MENU_QSS = f"""
QMenu {{
    background-color: #111115; border: 1px solid #262632; border-radius: 8px;
    padding: 5px; color: #E0E0E6; font-family: {UI_FONT_CSS}; font-size: 11px;
    min-width: 176px;
}}
QMenu::item {{
    padding: 6px 26px 6px 24px; border-radius: 5px; background: transparent;
}}
QMenu::item:selected {{ background-color: #1E1E27; color: #FAFAFA; }}
QMenu::item:disabled {{ color: #4E4E58; }}
QMenu::indicator {{ width: 12px; height: 12px; left: 7px; }}
QMenu::indicator:checked {{ background-color: #4EA87E; border: 2px solid #111115; border-radius: 6px; }}
QMenu::right-arrow {{ width: 8px; height: 8px; right: 9px; }}
QMenu::separator {{ height: 1px; background: #1E1E26; margin: 4px 8px; }}
"""

SLIM_SCROLLBAR_QSS = """
QScrollBar:vertical { background: transparent; width: 6px; margin: 2px 0; }
QScrollBar::handle:vertical { background: #24242E; min-height: 24px; border-radius: 3px; }
QScrollBar::handle:vertical:hover { background: #3A3A4A; }
QScrollBar::handle:vertical:pressed { background: #525264; }
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical,
QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical {
    background: transparent; height: 0px; border: none;
}
"""

POPUP_BASE_QSS = f"""
QFrame#PopupShell {{
    background-color: #0B0B0D; border: 1px solid #262630; border-radius: 10px;
    font-family: {UI_FONT_CSS}; color: #F0F0F2;
}}
QLabel {{ background: transparent; border: none; }}
QLabel#PopupTitle {{ font-size: 12.5px; font-weight: 600; color: #F0F0F2; }}
QLabel#FieldLabel {{ font-size: 10.5px; font-weight: 500; color: #6E6E78; }}
QLabel#PaneTitle {{ font-size: 12px; font-weight: 600; color: #E4E4E8; }}
QLabel#KpiValue {{ font-size: 19px; font-weight: 600; letter-spacing: -0.5px; color: #F4F4F6; }}
QLabel#MutedMono {{ font-size: 10px; color: #6E6E7A; font-family: {MONO_FONT_CSS}; }}
QPushButton#SegTabBtn, QPushButton#SegTabSmall {{
    background: transparent; color: #5A5A64; border: none; border-radius: 4px; font-weight: 500;
}}
QPushButton#SegTabBtn {{ padding: 3px 8px; font-size: 10.5px; }}
QPushButton#SegTabSmall {{ padding: 3px 6px; font-size: 10px; font-family: {MONO_FONT_CSS}; }}
QPushButton#SegTabBtn:hover, QPushButton#SegTabSmall:hover {{ color: #C8C8D0; }}
QPushButton#SegTabBtn:checked, QPushButton#SegTabSmall:checked {{ background: transparent; color: #F4F4F6; }}
QPushButton#PopupPrimaryBtn {{
    background-color: #1A1A22; color: #F4F4F6; border: 1px solid #2E2E3B;
    border-radius: 5px; padding: 5px 13px; font-size: 11px; font-weight: 500;
}}
QPushButton#PopupPrimaryBtn:hover {{ background-color: #23232E; border-color: #3E3E4E; }}
QPushButton#PopupSecBtn {{
    background-color: transparent; color: #9A9AA6; border: 1px solid #1E1E26;
    border-radius: 5px; padding: 5px 11px; font-size: 11px; font-weight: 500;
}}
QPushButton#PopupSecBtn:hover {{ background-color: #15151C; color: #E4E4E8; }}
QPushButton#IconAction, QPushButton#IconActionDanger {{ background: transparent; border: none; border-radius: 5px; }}
QPushButton#IconAction:hover {{ background-color: #16161B; }}
QPushButton#IconActionDanger:hover {{ background-color: rgba(201, 104, 112, 0.16); }}
"""


# ---------------------------------------------------------------------------
# Apple-Style Fluid Animation Utilities & Segmented Pill Control
# ---------------------------------------------------------------------------
def lerp_f(a: float, b: float, t: float) -> float:
    return a + (b - a) * t


def lerp_color(c0: QColor, c1: QColor, t: float) -> QColor:
    t = max(0.0, min(1.0, t))
    return QColor(
        int(round(lerp_f(c0.red(), c1.red(), t))),
        int(round(lerp_f(c0.green(), c1.green(), t))),
        int(round(lerp_f(c0.blue(), c1.blue(), t))),
        int(round(lerp_f(c0.alpha(), c1.alpha(), t))),
    )


def make_anim(
    parent: QObject,
    duration: int,
    on_value,
    curve: QEasingCurve.Type = QEasingCurve.Type.OutQuint,
) -> QVariantAnimation:
    anim = QVariantAnimation(parent)
    anim.setDuration(duration)
    anim.setEasingCurve(curve)
    anim.valueChanged.connect(on_value)
    return anim


class AnimatedMenu(QMenu):
    """Dark QMenu with smooth Apple-style fade-in and readable sizing."""

    def __init__(self, title: str = "", parent: QWidget | None = None):
        if title:
            super().__init__(title, parent)
        else:
            super().__init__(parent)
        self.setStyleSheet(DARK_MENU_QSS)

    def addMenu(self, title: str) -> AnimatedMenu:
        sub = AnimatedMenu(title, self)
        super().addMenu(sub)
        return sub

    def showEvent(self, event):
        super().showEvent(event)
        animate_window_fade(self, 0.0, 1.0, duration=120)


class ElidedLabel(QLabel):
    """QLabel that gracefully elides at small widths and exposes full text on hover."""

    def __init__(self, text: str = "", mode: Qt.TextElideMode = Qt.TextElideMode.ElideRight):
        super().__init__(text)
        self._full_text = text
        self._elide_mode = mode
        self.setMinimumWidth(0)
        self.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)

    def text(self) -> str:
        return self._full_text

    def setText(self, text: str):
        if text == self._full_text:
            return
        self._full_text = text
        self._apply_elide()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self._apply_elide()

    def _apply_elide(self):
        w = self.contentsRect().width()
        if w <= 8 or not self._full_text:
            super().setText(self._full_text)
            self.setToolTip("")
            return
        elided = QFontMetrics(self.font()).elidedText(self._full_text, self._elide_mode, w)
        super().setText(elided)
        self.setToolTip(self._full_text if elided != self._full_text else "")


def animate_window_fade(
    widget: QWidget,
    start_opacity: float,
    end_opacity: float,
    duration: int = 230,
    slide_dy: int = 0,
    on_finished=None,
):
    """Smooth Apple-style window opacity fade (+ optional subtle vertical glide)."""
    old_grp = getattr(widget, "_win_fade_anim", None)
    if old_grp is not None:
        old_grp.stop()

    widget.setWindowOpacity(start_opacity)
    grp = QParallelAnimationGroup(widget)

    op = QPropertyAnimation(widget, b"windowOpacity", grp)
    op.setDuration(duration)
    op.setStartValue(start_opacity)
    op.setEndValue(end_opacity)
    op.setEasingCurve(QEasingCurve.Type.OutQuint if end_opacity > start_opacity else QEasingCurve.Type.OutCubic)
    grp.addAnimation(op)

    if slide_dy:
        end_pos = widget.pos()
        start_pos = QPoint(end_pos.x(), end_pos.y() + slide_dy)
        if end_opacity > start_opacity:
            widget.move(start_pos)
            p_from, p_to = start_pos, end_pos
        else:
            p_from, p_to = end_pos, start_pos
        mv = QPropertyAnimation(widget, b"pos", grp)
        mv.setDuration(duration)
        mv.setStartValue(p_from)
        mv.setEndValue(p_to)
        mv.setEasingCurve(QEasingCurve.Type.OutQuint)
        grp.addAnimation(mv)

    if callable(on_finished):
        grp.finished.connect(on_finished)
    widget._win_fade_anim = grp
    grp.start()


class AnimatedSegmentedControl(QWidget):
    """Apple-style segmented tab control with a fluid gliding selection pill."""

    id_clicked = pyqtSignal(int)

    def __init__(self, items: list[tuple[str, str]], default_key: str, small: bool = False):
        super().__init__()
        self._keys: list[str] = []
        self._btns: dict[str, QPushButton] = {}
        self._btn_list: list[QPushButton] = []
        self._pill_rect = QRectF()
        self._pill_from = QRectF()
        self._pill_to = QRectF()
        self._pill_ready = False

        self._anim = make_anim(self, 240, self._on_pill_step, QEasingCurve.Type.OutQuint)

        lay = QHBoxLayout(self)
        lay.setContentsMargins(2, 2, 2, 2)
        lay.setSpacing(2)

        self.group = QButtonGroup(self)
        self.group.setExclusive(True)
        obj_name = "SegTabSmall" if small else "SegTabBtn"
        for idx, (k, lbl) in enumerate(items):
            b = QPushButton(lbl)
            b.setObjectName(obj_name)
            b.setCheckable(True)
            b.setChecked(k == default_key)
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            self.group.addButton(b, idx)
            self._keys.append(k)
            self._btns[k] = b
            self._btn_list.append(b)
            lay.addWidget(b)
        self.group.idClicked.connect(self._on_clicked)

    def button_for(self, key: str) -> QPushButton | None:
        return self._btns.get(key)

    def set_active_key(self, key: str, animate: bool = False):
        if key not in self._btns:
            return
        btn = self._btns[key]
        btn.setChecked(True)
        self._move_pill_to(btn, animate=animate)

    def _on_clicked(self, idx: int):
        if 0 <= idx < len(self._btn_list):
            self._move_pill_to(self._btn_list[idx], animate=True)
        self.id_clicked.emit(idx)

    def _active_button(self) -> QPushButton | None:
        return self.group.checkedButton()

    def _move_pill_to(self, btn: QPushButton | None, animate: bool = True):
        if btn is None:
            return
        geo = btn.geometry()
        if geo.width() <= 0 or geo.height() <= 0:
            return
        target = QRectF(geo)
        if not animate or not self._pill_ready or self._pill_rect.isEmpty():
            self._anim.stop()
            self._pill_rect = target
            self._pill_ready = True
            self.update()
            return
        self._pill_from = QRectF(self._pill_rect)
        self._pill_to = target
        self._anim.stop()
        self._anim.setStartValue(0.0)
        self._anim.setEndValue(1.0)
        self._anim.start()

    def _on_pill_step(self, val):
        t = float(val)
        self._pill_rect = QRectF(
            lerp_f(self._pill_from.x(), self._pill_to.x(), t),
            lerp_f(self._pill_from.y(), self._pill_to.y(), t),
            lerp_f(self._pill_from.width(), self._pill_to.width(), t),
            lerp_f(self._pill_from.height(), self._pill_to.height(), t),
        )
        self.update()

    def showEvent(self, event):
        super().showEvent(event)
        QTimer.singleShot(0, lambda: self._move_pill_to(self._active_button(), animate=False))

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self._move_pill_to(self._active_button(), animate=False)

    def paintEvent(self, _event):
        if not self._pill_ready:
            btn = self._active_button()
            if btn is not None and btn.width() > 0:
                self._pill_rect = QRectF(btn.geometry())
                self._pill_ready = True
        if self._pill_rect.isEmpty():
            return
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setPen(QPen(QColor("#262632"), 1.0))
        p.setBrush(QColor("#18181F"))
        p.drawRoundedRect(self._pill_rect.adjusted(0.5, 0.5, -0.5, -0.5), 4.5, 4.5)
        p.end()


def make_vline(color: str = "#18181D", height: int | None = None) -> QFrame:
    line = QFrame()
    line.setFixedWidth(1)
    if height is not None:
        line.setFixedHeight(height)
    line.setStyleSheet(f"background-color: {color}; border: none;")
    return line


def make_hline(color: str = "#18181D") -> QFrame:
    line = QFrame()
    line.setFixedHeight(1)
    line.setStyleSheet(f"background-color: {color}; border: none;")
    return line


class FramelessDragMixin:
    """Reusable left-button window drag support (optionally restricted to top strip)."""

    _drag_max_y: int | None = None

    def _init_drag(self):
        self._drag_offset = None

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            if self._drag_max_y is None or event.position().y() <= self._drag_max_y:
                self._drag_offset = event.globalPosition().toPoint() - self.frameGeometry().topLeft()
                event.accept()
                return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if self._drag_offset is not None and (event.buttons() & Qt.MouseButton.LeftButton):
            self.move(event.globalPosition().toPoint() - self._drag_offset)
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if self._drag_offset is not None:
            self._drag_offset = None
            on_end = getattr(self, "_on_drag_finished", None)
            if callable(on_end):
                on_end()
        super().mouseReleaseEvent(event)


class BrandMark(QWidget):
    def __init__(self):
        super().__init__()
        self.setFixedSize(14, 14)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        path = QPainterPath()
        for i, (x, y) in enumerate(((7.0, 1.5), (12.5, 12.5), (10.1, 12.5), (7.0, 6.2), (3.9, 12.5), (1.5, 12.5))):
            path.moveTo(x, y) if i == 0 else path.lineTo(x, y)
        path.closeSubpath()
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#E4E4E8"))
        p.drawPath(path)
        p.end()


class VectorIconButton(QPushButton):
    def __init__(self, icon_name: str, tooltip: str = "", checkable: bool = False, danger_hover: bool = False):
        super().__init__()
        self._icon_name = icon_name
        self._danger_hover = danger_hover
        self._hover_t = 0.0
        self._press_t = 0.0
        self._spin_deg = 0.0
        self._mute_t = 0.0 if checkable else 0.0
        self.setCheckable(checkable)
        self.setFixedSize(26, 26)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip(tooltip)
        self.setObjectName("IconActionDanger" if danger_hover else "IconAction")

        self._hover_anim = make_anim(self, 150, self._on_hover_val, QEasingCurve.Type.OutCubic)

        self._press_anim = make_anim(self, 150, self._on_press_val, QEasingCurve.Type.OutBack)

        self._spin_anim = make_anim(self, 520, self._on_spin_val, QEasingCurve.Type.OutQuint)

        self._mute_anim = make_anim(self, 220, self._on_mute_val, QEasingCurve.Type.OutQuint)
        if checkable:
            self.toggled.connect(self._on_checked_anim)

    def _on_hover_val(self, val):
        self._hover_t = float(val)
        self.update()

    def _on_press_val(self, val):
        self._press_t = float(val)
        self.update()

    def _on_mute_val(self, val):
        self._mute_t = float(val)
        self.update()

    def _on_checked_anim(self, checked: bool):
        self._mute_anim.stop()
        self._mute_anim.setStartValue(self._mute_t)
        self._mute_anim.setEndValue(0.0 if checked else 1.0)
        self._mute_anim.start()

    def sync_mute_state(self, checked: bool):
        self._mute_anim.stop()
        self._mute_t = 0.0 if checked else 1.0
        self.update()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self._press_anim.stop()
            self._press_anim.setEasingCurve(QEasingCurve.Type.OutCubic)
            self._press_anim.setDuration(85)
            self._press_anim.setStartValue(self._press_t)
            self._press_anim.setEndValue(1.0)
            self._press_anim.start()
        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        if self._press_t > 0.01:
            self._press_anim.stop()
            self._press_anim.setEasingCurve(QEasingCurve.Type.OutBack)
            self._press_anim.setDuration(190)
            self._press_anim.setStartValue(self._press_t)
            self._press_anim.setEndValue(0.0)
            self._press_anim.start()
        super().mouseReleaseEvent(event)

    def _on_spin_val(self, val):
        self._spin_deg = float(val) % 360.0
        self.update()

    def trigger_spin(self):
        self._spin_anim.stop()
        self._spin_anim.setStartValue(self._spin_deg)
        self._spin_anim.setEndValue(self._spin_deg + 360.0)
        self._spin_anim.start()

    def set_icon_name(self, icon_name: str):
        if icon_name != self._icon_name:
            self._icon_name = icon_name
            self.update()

    def enterEvent(self, event):
        self._hover_anim.stop()
        self._hover_anim.setStartValue(self._hover_t)
        self._hover_anim.setEndValue(1.0)
        self._hover_anim.start()
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._hover_anim.stop()
        self._hover_anim.setStartValue(self._hover_t)
        self._hover_anim.setEndValue(0.0)
        self._hover_anim.start()
        super().leaveEvent(event)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)

        if self._hover_t > 0.01:
            bg = QColor(201, 104, 112, int(44 * self._hover_t)) if self._danger_hover else QColor(28, 28, 36, int(210 * self._hover_t))
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(bg)
            p.drawRoundedRect(QRectF(1.0, 1.0, self.width() - 2.0, self.height() - 2.0), 5.0, 5.0)

        if self._icon_name == "bell":
            base_c, hov_c = (QColor("#8A8A96"), QColor("#F4F4F6")) if self.isChecked() else (QColor("#44444D"), QColor("#71717A"))
        elif self._danger_hover:
            base_c, hov_c = QColor("#63636D"), QColor("#E06C75")
        else:
            base_c, hov_c = QColor("#63636D"), QColor("#F4F4F6")
        col = lerp_color(base_c, hov_c, self._hover_t)

        if self._press_t > 0.005:
            sc = 1.0 - 0.13 * self._press_t
            p.translate(13.0, 13.0)
            p.scale(sc, sc)
            p.translate(-13.0, -13.0)

        p.setPen(QPen(col, 1.3, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.setBrush(Qt.BrushStyle.NoBrush)

        kind = self._icon_name
        if kind == "hud":
            p.drawRoundedRect(QRectF(7.2, 8.2, 11.6, 9.6), 1.8, 1.8)
            p.setBrush(col); p.setPen(Qt.PenStyle.NoPen)
            p.drawRoundedRect(QRectF(12.4, 12.8, 4.4, 3.0), 0.9, 0.9)
        elif kind == "export":
            p.drawLine(QPointF(13.0, 14.2), QPointF(13.0, 8.0))
            p.drawLine(QPointF(10.5, 10.4), QPointF(13.0, 7.9))
            p.drawLine(QPointF(15.5, 10.4), QPointF(13.0, 7.9))
            path = QPainterPath(QPointF(8.5, 14.0))
            path.lineTo(8.5, 17.2); path.lineTo(17.5, 17.2); path.lineTo(17.5, 14.0)
            p.drawPath(path)
        elif kind == "bell":
            path = QPainterPath(QPointF(9.0, 15.4))
            path.lineTo(17.0, 15.4); path.lineTo(16.0, 14.0); path.lineTo(16.0, 11.5)
            path.arcTo(QRectF(10.0, 8.4, 6.0, 6.0), 0, 180)
            path.lineTo(10.0, 14.0); path.closeSubpath()
            p.drawPath(path)
            p.drawArc(QRectF(11.8, 15.1, 2.4, 2.2), 180 * 16, 180 * 16)
            slash_t = self._mute_t if self._mute_anim.state() == QVariantAnimation.State.Running else (0.0 if self.isChecked() else 1.0)
            if slash_t > 0.02:
                p.setPen(QPen(QColor(99, 99, 109, int(255 * slash_t)), 1.3, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
                p.drawLine(QPointF(8.2, 18.0), QPointF(lerp_f(8.2, 17.8, slash_t), lerp_f(18.0, 8.4, slash_t)))
        elif kind == "refresh":
            if self._spin_deg:
                p.save()
                p.translate(13.0, 13.0)
                p.rotate(self._spin_deg)
                p.translate(-13.0, -13.0)
            p.drawArc(QRectF(8.4, 8.4, 9.2, 9.2), 35 * 16, 285 * 16)
            p.drawLine(QPointF(17.4, 8.6), QPointF(17.2, 11.5))
            p.drawLine(QPointF(14.5, 11.3), QPointF(17.2, 11.5))
            if self._spin_deg:
                p.restore()
        elif kind == "min":
            p.drawLine(QPointF(9.2, 13.5), QPointF(16.8, 13.5))
        elif kind == "max":
            p.drawRoundedRect(QRectF(9.0, 9.0, 8.0, 8.0), 1.2, 1.2)
        elif kind == "restore":
            p.drawRoundedRect(QRectF(8.8, 10.6, 6.6, 6.6), 1.0, 1.0)
            path = QPainterPath(QPointF(10.8, 10.6))
            path.lineTo(10.8, 8.8); path.lineTo(17.4, 8.8); path.lineTo(17.4, 15.4); path.lineTo(15.4, 15.4)
            p.drawPath(path)
        elif kind == "close":
            p.drawLine(QPointF(9.4, 9.4), QPointF(16.6, 16.6))
            p.drawLine(QPointF(16.6, 9.4), QPointF(9.4, 16.6))
        elif kind == "expand":
            p.drawLine(QPointF(8.8, 17.2), QPointF(17.2, 8.8))
            p.drawLine(QPointF(13.2, 8.8), QPointF(17.2, 8.8))
            p.drawLine(QPointF(17.2, 12.8), QPointF(17.2, 8.8))
            p.drawLine(QPointF(8.8, 13.2), QPointF(8.8, 17.2))
            p.drawLine(QPointF(12.8, 17.2), QPointF(8.8, 17.2))
        p.end()


# ---------------------------------------------------------------------------
# Shared Chart Painter Primitives
# ---------------------------------------------------------------------------
_CHART_FONTS: dict[str, QFont] = {}


def _chart_font(key: str) -> QFont:
    f = _CHART_FONTS.get(key)
    if f is None:
        if key == "mono8":
            f = QFont("Cascadia Mono", 8)
        elif key == "ui8b":
            f = QFont("Segoe UI", 8, QFont.Weight.DemiBold)
        else:
            f = QFont("Segoe UI", 9)
        _CHART_FONTS[key] = f
    return f


def draw_chart_grid(p: QPainter, r: QRectF, y_max: float, ticks: list[float], pl: float):
    p.setFont(_chart_font("mono8"))
    grid_pen = QPen(QColor("#15151A"), 1, Qt.PenStyle.SolidLine)
    for tv in ticks:
        y = r.bottom() - (tv / y_max) * r.height()
        p.setPen(grid_pen)
        p.drawLine(QPointF(r.left(), y), QPointF(r.right(), y))
        p.setPen(QColor("#52525C"))
        p.drawText(QRectF(0, y - 9, pl - 8, 18), Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, fmt_tick(tv))


def draw_smooth_area(p: QPainter, r: QRectF, pts: list[QPointF], draw_end_dot: bool = False):
    if not pts:
        return
    if len(pts) == 1:
        path = QPainterPath(QPointF(r.left(), pts[0].y()))
        path.lineTo(pts[0])
    else:
        path = QPainterPath(pts[0])
        for i in range(len(pts) - 1):
            p0, p1 = pts[i], pts[i + 1]
            mx = (p0.x() + p1.x()) / 2.0
            path.cubicTo(QPointF(mx, p0.y()), QPointF(mx, p1.y()), p1)

    fill = QPainterPath(path)
    fill.lineTo(QPointF(pts[-1].x(), r.bottom()))
    fill.lineTo(QPointF(pts[0].x() if len(pts) > 1 else r.left(), r.bottom()))
    fill.closeSubpath()

    grad = QLinearGradient(0, r.top(), 0, r.bottom())
    grad.setColorAt(0.0, QColor(228, 228, 234, 22))
    grad.setColorAt(1.0, QColor(11, 11, 13, 0))
    p.fillPath(fill, QBrush(grad))
    p.setPen(QPen(QColor("#D8D8E0"), 1.6, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
    p.drawPath(path)

    if draw_end_dot:
        p.setBrush(QColor("#F4F4F6"))
        p.setPen(Qt.PenStyle.NoPen)
        p.drawEllipse(pts[-1], 2.4, 2.4)


def draw_stacked_bar(p: QPainter, cx: float, bottom_y: float, bar_w: float, segments: tuple[tuple[float, QColor], ...], radius: float = 1.5):
    yc = bottom_y
    p.setPen(Qt.PenStyle.NoPen)
    for sh, col in segments:
        if sh > 0.45:
            p.setBrush(col)
            p.drawRoundedRect(QRectF(cx - bar_w / 2.0, yc - sh, bar_w, sh), radius, radius)
            yc -= sh


def draw_edge_safe_x_labels(p: QPainter, r: QRectF, items: list[tuple[float, str]], slot_w: float = 60.0):
    p.setPen(QColor("#52525C"))
    p.setFont(_chart_font("mono8"))
    half = slot_w * 0.45
    for pos_i, (cx, label) in enumerate(items):
        if cx < r.left() - 6 or cx > r.right() + 6:
            continue
        if pos_i == 0 and cx - half < r.left():
            p.drawText(QRectF(r.left(), r.bottom() + 6, slot_w, 16), Qt.AlignmentFlag.AlignLeft, label)
        elif pos_i == len(items) - 1 and cx + half > r.right():
            p.drawText(QRectF(r.right() - slot_w, r.bottom() + 6, slot_w, 16), Qt.AlignmentFlag.AlignRight, label)
        else:
            p.drawText(QRectF(cx - slot_w / 2.0, r.bottom() + 6, slot_w, 16), Qt.AlignmentFlag.AlignCenter, label)


def draw_chart_tooltip(p: QPainter, r: QRectF, hx: float, hy: float, lines: list[tuple[str, QColor, bool]], opacity: float = 1.0):
    if opacity <= 0.01:
        return
    p.save()
    if opacity < 0.999:
        p.setOpacity(max(0.0, min(1.0, opacity)))
    tf = _chart_font("mono8")
    tb = _chart_font("ui8b")
    fm = QFontMetrics(tf)
    bw = max(fm.horizontalAdvance(t) for t, _, _ in lines) + 24
    bh = len(lines) * 16 + 14
    tx = hx + 12 if hx + 12 + bw < r.right() else hx - bw - 12
    tx = max(r.left() + 4.0, min(tx, r.right() - bw - 4.0))
    ty = max(r.top() + 4.0, min(hy - bh / 2.0, r.bottom() - bh - 4.0))
    p.setBrush(QColor(15, 15, 19, 248))
    p.setPen(QPen(QColor("#262630"), 1))
    p.drawRoundedRect(QRectF(tx, ty, bw, bh), 7, 7)
    yc = ty + 7
    for txt, col, bold in lines:
        p.setFont(tb if bold else tf)
        p.setPen(col)
        p.drawText(QRectF(tx + 12, yc, bw - 24, 16), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, txt)
        yc += 16
    p.restore()


# ---------------------------------------------------------------------------
# Floating Mini HUD, Frameless Resizer & Header
# ---------------------------------------------------------------------------
class HudCell(QWidget):
    def __init__(self, label: str = ""):
        super().__init__()
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        lay = QHBoxLayout(self)
        lay.setContentsMargins(10, 0, 10, 0)
        lay.setSpacing(6)
        self.k_lbl = QLabel(label)
        self.k_lbl.setObjectName("HudKey")
        self.k_lbl.setVisible(bool(label))
        self.v_lbl = QLabel("—")
        self.v_lbl.setObjectName("HudVal")
        self.s_lbl = QLabel("")
        self.s_lbl.setObjectName("HudSub")
        self.s_lbl.setVisible(False)
        lay.addWidget(self.k_lbl)
        lay.addWidget(self.v_lbl)
        lay.addWidget(self.s_lbl)

    def set_cell(self, value: str, sub: str = "", val_color: str = "#E4E4E8"):
        if self.v_lbl.text() != value:
            self.v_lbl.setText(value)
        self.v_lbl.setStyleSheet(f"color: {val_color}; background: transparent;")
        self.s_lbl.setVisible(bool(sub))
        if sub and self.s_lbl.text() != sub:
            self.s_lbl.setText(sub)


class FloatingHud(FramelessDragMixin, QFrame):
    expand_requested = pyqtSignal()
    hide_requested = pyqtSignal()
    refresh_requested = pyqtSignal()
    quit_requested = pyqtSignal()
    position_changed = pyqtSignal(int, int)

    def __init__(self):
        super().__init__(
            None,
            Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.Tool,
        )
        self._init_drag()
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

        outer = QHBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        self.bar = QFrame()
        self.bar.setObjectName("HudBar")
        self.bar.setFixedHeight(30)
        outer.addWidget(self.bar)

        lay = QHBoxLayout(self.bar)
        lay.setContentsMargins(0, 0, 3, 0)
        lay.setSpacing(0)

        brand_wrap = QWidget()
        brand_wrap.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        bw = QHBoxLayout(brand_wrap)
        bw.setContentsMargins(10, 0, 10, 0)
        mark = BrandMark()
        mark.setFixedSize(12, 12)
        bw.addWidget(mark)

        self.cell_gemini = HudCell("G")
        self.cell_claude = HudCell("C")
        self.cell_usd = HudCell("")
        self.sep_speed = make_vline("#1A1A20")
        self.cell_speed = HudCell("")
        self.sep_speed.setVisible(False)
        self.cell_speed.setVisible(False)

        self.expand_btn = VectorIconButton("expand", "Open Dashboard (Ctrl+H)")
        self.expand_btn.setFixedSize(24, 24)
        self.expand_btn.clicked.connect(self.expand_requested.emit)
        self.close_btn = VectorIconButton("close", "Hide to System Tray", danger_hover=True)
        self.close_btn.setFixedSize(24, 24)
        self.close_btn.clicked.connect(self.hide_requested.emit)

        for w in (
            brand_wrap, make_vline("#1A1A20"), self.cell_gemini, make_vline("#1A1A20"),
            self.cell_claude, make_vline("#1A1A20"), self.cell_usd, self.sep_speed,
            self.cell_speed, make_vline("#1A1A20"),
        ):
            lay.addWidget(w)
        lay.addSpacing(3)
        lay.addWidget(self.expand_btn)
        lay.addWidget(self.close_btn)

        self.setStyleSheet(
            f"""
            QFrame#HudBar {{ background-color: #0B0B0D; border: 1px solid #222229; border-radius: 6px; }}
            QLabel {{ background: transparent; border: none; }}
            QLabel#HudKey {{ color: #63636D; font-family: {UI_FONT_CSS}; font-size: 10.5px; font-weight: 600; }}
            QLabel#HudVal {{ color: #E4E4E8; font-family: {MONO_FONT_CSS}; font-size: 10.5px; font-weight: 600; }}
            QLabel#HudSub {{ color: #5A5A64; font-family: {MONO_FONT_CSS}; font-size: 10px; }}
            QPushButton#IconAction, QPushButton#IconActionDanger {{ background: transparent; border: none; border-radius: 4px; }}
            QPushButton#IconAction:hover {{ background-color: #17171D; }}
            QPushButton#IconActionDanger:hover {{ background-color: rgba(201, 104, 112, 0.16); }}
            """
        )

    def _on_drag_finished(self):
        pos = self.pos()
        self.position_changed.emit(pos.x(), pos.y())

    @staticmethod
    def _quota_color(pct: float | None) -> str:
        return "#63636D" if pct is None else ("#E4E4E8" if pct > 50 else ("#D49B54" if pct > LOW_QUOTA_THRESHOLD else "#C96870"))

    def update_hud_metrics(self, gw: float | None, g_cd: str, cw: float | None, c_cd: str, today_usd: float, speed: float):
        self.cell_gemini.set_cell(f"{gw:.0f}%" if gw is not None else "—", g_cd if (gw is not None and gw <= LOW_QUOTA_THRESHOLD) else "", self._quota_color(gw))
        self.cell_claude.set_cell(f"{cw:.0f}%" if cw is not None else "—", c_cd if (cw is not None and cw <= LOW_QUOTA_THRESHOLD) else "", self._quota_color(cw))
        self.cell_usd.set_cell(fmt_usd(today_usd), "", "#C8C8D0")
        show_speed = speed >= 100.0
        self.sep_speed.setVisible(show_speed)
        self.cell_speed.setVisible(show_speed)
        if show_speed:
            self.cell_speed.set_cell(f"{fmt_compact(speed)}/m", "", "#A8B1C6")
        self.adjustSize()

    def contextMenuEvent(self, event):
        menu = AnimatedMenu(parent=self)
        a_open = menu.addAction("Open Dashboard")
        a_ref = menu.addAction("Refresh")
        menu.addSeparator()
        a_hide = menu.addAction("Hide to Tray")
        a_quit = menu.addAction("Quit")
        chosen = menu.exec(event.globalPos())
        if chosen == a_open:
            self.expand_requested.emit()
        elif chosen == a_ref:
            self.refresh_requested.emit()
        elif chosen == a_hide:
            self.hide_requested.emit()
        elif chosen == a_quit:
            self.quit_requested.emit()

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.expand_requested.emit()
            event.accept()
            return
        super().mouseDoubleClickEvent(event)


class FramelessEdgeResizer(QObject):
    MARGIN = 6

    def __init__(self, window: QMainWindow):
        super().__init__(window)
        self.win = window
        self._cursor_active = False

    def _hit_edges(self, local_pos) -> tuple[list[Qt.Edge], Qt.CursorShape | None]:
        r = self.win.rect()
        x, y, m = int(local_pos.x()), int(local_pos.y()), self.MARGIN
        left, right, top, bottom = x <= m, x >= r.width() - m, y <= m, y >= r.height() - m
        edges = ([Qt.Edge.LeftEdge] if left else ([Qt.Edge.RightEdge] if right else [])) + (
            [Qt.Edge.TopEdge] if top else ([Qt.Edge.BottomEdge] if bottom else [])
        )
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
        etype = event.type()
        if etype != QEvent.Type.MouseMove and etype != QEvent.Type.MouseButtonPress:
            return False
        if self.win.isMaximized() or not isinstance(obj, QWidget) or obj.window() is not self.win:
            return False
        if etype == QEvent.Type.MouseMove and event.buttons() == Qt.MouseButton.NoButton:
            edges, shape = self._hit_edges(self.win.mapFromGlobal(event.globalPosition().toPoint()))
            if edges and shape is not None:
                self.win.setCursor(shape)
                self._cursor_active = True
            elif self._cursor_active:
                self.win.unsetCursor()
                self._cursor_active = False
        elif etype == QEvent.Type.MouseButtonPress and event.button() == Qt.MouseButton.LeftButton:
            edges, _ = self._hit_edges(self.win.mapFromGlobal(event.globalPosition().toPoint()))
            if edges and (wh := self.win.windowHandle()) is not None:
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
            if (wh := self.win.windowHandle()) is not None and wh.startSystemMove():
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
            self.win.showNormal() if self.win.isMaximized() else self.win.showMaximized()
            event.accept()
            return
        super().mouseDoubleClickEvent(event)


# ---------------------------------------------------------------------------
# KPI, Quota & Breakdown Panes
# ---------------------------------------------------------------------------
class KpiColumn(QWidget):
    def __init__(self, title: str):
        super().__init__()
        self.setMinimumWidth(0)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(16, 13, 16, 13)
        lay.setSpacing(3)
        self.t_lbl = ElidedLabel(title); self.t_lbl.setObjectName("FieldLabel"); self.t_lbl.setMinimumHeight(15)
        self.v_lbl = ElidedLabel("—"); self.v_lbl.setObjectName("KpiValue"); self.v_lbl.setMinimumHeight(28)
        self.s_lbl = ElidedLabel(" "); self.s_lbl.setObjectName("MutedMono"); self.s_lbl.setMinimumHeight(14)
        self._pulse_anim = make_anim(
            self, 340,
            lambda v: self.v_lbl.setStyleSheet(f"color: {lerp_color(QColor('#FFFFFF'), QColor('#F4F4F6'), float(v)).name()}; background: transparent;") if float(v) < 0.99 else self.v_lbl.setStyleSheet(""),
            QEasingCurve.Type.OutCubic,
        )
        for w in (self.t_lbl, self.v_lbl, self.s_lbl):
            lay.addWidget(w)

    def set_data(self, value: str, sub: str):
        changed = self.v_lbl.text() != value
        if changed:
            had_val = self.v_lbl.text() != "—"
            self.v_lbl.setText(value)
            if had_val:
                self._pulse_anim.stop(); self._pulse_anim.setStartValue(0.0); self._pulse_anim.setEndValue(1.0); self._pulse_anim.start()
        if self.s_lbl.text() != sub:
            self.s_lbl.setText(sub)


class HairlineBar(QWidget):
    def __init__(self, height: int = 3, fixed_color: str | None = None):
        super().__init__()
        self.pct = self._disp_pct = 0.0
        self.disabled = False
        self.fixed_color = fixed_color
        self._disp_color = QColor(fixed_color or "#4EA87E")
        self._from_pct = 0.0
        self._from_color = QColor(self._disp_color)
        self._target_color = QColor(self._disp_color)
        self.setFixedHeight(height)

        self._anim = make_anim(self, 420, self._on_anim_step, QEasingCurve.Type.OutQuint)

    def _resolve_color(self, pct: float) -> QColor:
        return QColor(self.fixed_color or ("#4EA87E" if pct > 50 else ("#D49B54" if pct > LOW_QUOTA_THRESHOLD else "#C96870")))

    def _on_anim_step(self, val):
        t = float(val)
        self._disp_pct = lerp_f(self._from_pct, 0.0 if self.disabled else self.pct, t)
        self._disp_color = lerp_color(self._from_color, self._target_color, t)
        self.update()

    def set_value(self, pct: float, disabled: bool = False, color: str | None = None):
        new_pct = max(0.0, min(100.0, pct))
        if color is not None:
            self.fixed_color = color
        new_col = self._resolve_color(new_pct)
        if abs(new_pct - self.pct) < 1e-4 and disabled == self.disabled and new_col == self._target_color:
            return
        self.pct, self.disabled = new_pct, disabled
        self._from_pct = self._disp_pct
        self._from_color = QColor(self._disp_color)
        self._target_color = new_col
        self._anim.stop()
        self._anim.setStartValue(0.0)
        self._anim.setEndValue(1.0)
        self._anim.start()

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect = QRectF(0, 0, self.width(), self.height())
        rad = rect.height() / 2.0
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#19191F"))
        p.drawRoundedRect(rect, rad, rad)
        if self._disp_pct > 0.05:
            fill_w = min(rect.width(), max(rect.height(), rect.width() * (self._disp_pct / 100.0)))
            p.setBrush(self._disp_color)
            p.drawRoundedRect(QRectF(0, 0, fill_w, rect.height()), rad, rad)
        p.end()


class SegmentedShareBar(QWidget):
    segment_clicked = pyqtSignal(str)

    def __init__(self, clickable: bool = False):
        super().__init__()
        self.segments: list[tuple] = []
        self._rects: list[tuple[QRectF, str, str]] = []
        self._clickable = clickable
        self._selected_key = ""
        self._disp_pcts: dict[str, float] = {}
        self._from_pcts: dict[str, float] = {}
        self._target_pcts: dict[str, float] = {}
        self._disp_alphas: dict[str, float] = {}
        self._from_alphas: dict[str, float] = {}
        self._target_alphas: dict[str, float] = {}
        self.setFixedHeight(5 if clickable else 4)
        self.setMouseTracking(True)
        if clickable:
            self.setCursor(Qt.CursorShape.PointingHandCursor)

        self._anim = make_anim(self, 360, self._on_anim_step, QEasingCurve.Type.OutQuint)

    @staticmethod
    def _seg_id(seg: tuple, idx: int) -> str:
        return str(seg[4]) if (len(seg) > 4 and seg[4]) else f"{seg[0]}:{idx}"

    def _on_anim_step(self, val):
        t = float(val)
        for k, target in self._target_pcts.items():
            self._disp_pcts[k] = lerp_f(self._from_pcts.get(k, 0.0), target, t)
        for k, target_a in self._target_alphas.items():
            self._disp_alphas[k] = lerp_f(self._from_alphas.get(k, 255.0), target_a, t)
        self.update()

    def set_segments(self, segments: list[tuple], selected_key: str = ""):
        self.segments, self._selected_key = segments, selected_key
        new_targets: dict[str, float] = {}
        new_alphas: dict[str, float] = {}
        for idx, seg in enumerate(segments):
            sid = self._seg_id(seg, idx)
            new_targets[sid] = float(seg[1])
            seg_key = seg[4] if len(seg) > 4 else ""
            new_alphas[sid] = 65.0 if (selected_key and seg_key and seg_key != selected_key) else 255.0

        self._from_pcts = {k: self._disp_pcts.get(k, 0.0) for k in new_targets}
        self._from_alphas = {k: self._disp_alphas.get(k, 255.0) for k in new_alphas}
        self._target_pcts = new_targets
        self._target_alphas = new_alphas

        if not new_targets:
            self._anim.stop()
            self._disp_pcts.clear()
            self._disp_alphas.clear()
            self.update()
            return
        self._anim.stop()
        self._anim.setStartValue(0.0)
        self._anim.setEndValue(1.0)
        self._anim.start()

    def mouseMoveEvent(self, event):
        pos = event.position()
        self.setToolTip(next((tip for r, tip, _ in self._rects if r.contains(pos)), ""))

    def mouseReleaseEvent(self, event):
        if self._clickable and event.button() == Qt.MouseButton.LeftButton:
            pos = event.position()
            for r, _tip, key in self._rects:
                if r.contains(pos) and key:
                    self.segment_clicked.emit(key)
                    event.accept()
                    return
        super().mouseReleaseEvent(event)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        self._rects = []
        w, h = float(self.width()), float(self.height())
        track = QRectF(0, 0, w, h)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#19191F"))
        p.drawRoundedRect(track, h / 2.0, h / 2.0)

        active = []
        for idx, seg in enumerate(self.segments):
            sid = self._seg_id(seg, idx)
            dpct = self._disp_pcts.get(sid, float(seg[1]))
            if dpct > 0.15:
                active.append((sid, seg, dpct))

        if active:
            clip = QPainterPath()
            clip.addRoundedRect(track, h / 2.0, h / 2.0)
            p.setClipPath(clip)
            total_pct = sum(dp for _, _, dp in active) or 100.0
            gap = 2.0 if len(active) > 1 else 0.0
            usable_w = max(1.0, w - gap * (len(active) - 1))
            x = 0.0
            for idx, (sid, seg, dpct) in enumerate(active):
                col_hex, tip = seg[2], seg[3]
                seg_key = seg[4] if len(seg) > 4 else ""
                seg_w = max(0.0, w - x) if idx == len(active) - 1 else (dpct / total_pct) * usable_w
                r = QRectF(x, 0, max(1.5, seg_w), h)
                col = QColor(col_hex)
                col.setAlpha(int(round(self._disp_alphas.get(sid, 255.0))))
                p.setBrush(col)
                p.drawRect(r)
                self._rects.append((r, tip, seg_key))
                x += seg_w + gap
        p.end()


class QuotaPane(QWidget):
    countdown_reached = pyqtSignal()

    def __init__(self, title: str):
        super().__init__()
        self.reset_dt: datetime | None = None
        self._zero_fired = False
        self._weekly_eta_str = ""
        self._disp_pct: float | None = None
        self._pct_anim = make_anim(self, 380, self._on_pct_step, QEasingCurve.Type.OutQuint)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(18, 13, 18, 13)
        lay.setSpacing(7)

        top = QHBoxLayout()
        self.title_lbl = QLabel(title); self.title_lbl.setObjectName("PaneTitle"); self.title_lbl.setMinimumHeight(18)
        self.pct_lbl = QLabel("—"); self.pct_lbl.setObjectName("QuotaPct"); self.pct_lbl.setMinimumHeight(18)
        top.addWidget(self.title_lbl); top.addStretch(); top.addWidget(self.pct_lbl)
        lay.addLayout(top)

        self.weekly_bar = HairlineBar(height=3)
        lay.addWidget(self.weekly_bar)

        meta = QHBoxLayout()
        meta.setSpacing(10)
        self.weekly_meta = ElidedLabel("Weekly · syncing"); self.weekly_meta.setObjectName("MutedMono"); self.weekly_meta.setMinimumHeight(14)
        self.five_meta = QLabel("5h · —"); self.five_meta.setObjectName("MutedMono"); self.five_meta.setMinimumHeight(14)
        meta.addWidget(self.weekly_meta, stretch=1); meta.addWidget(self.five_meta)
        lay.addLayout(meta)

        self.five_bar = HairlineBar(height=2)
        self.five_bar.setVisible(False)
        lay.addWidget(self.five_bar)

    def _on_pct_step(self, val):
        self._disp_pct = float(val)
        self.pct_lbl.setText(f"{self._disp_pct:.0f}%")

    def flash_title(self, color: str = "#4EA87E"):
        anim = getattr(self, "_flash_anim", None)
        if anim is None:
            anim = QVariantAnimation(self)
            anim.setDuration(4200)
            anim.valueChanged.connect(self._on_flash_step)
            self._flash_anim = anim
        self._flash_col = QColor(color)
        anim.stop()
        anim.setStartValue(0.0)
        anim.setEndValue(1.0)
        anim.start()

    def _on_flash_step(self, val):
        t = float(val)
        if t < 0.12:
            mix = t / 0.12
        elif t < 0.72:
            mix = 1.0
        else:
            mix = max(0.0, 1.0 - (t - 0.72) / 0.28)
        if mix <= 0.01:
            self.title_lbl.setStyleSheet("")
        else:
            c = lerp_color(QColor("#E4E4E8"), self._flash_col, mix)
            self.title_lbl.setStyleSheet(f"color: {c.name()}; background: transparent;")

    def set_group_data(self, weekly_pct: float | None, weekly_reset: datetime | None, five_pct: float | None, five_disabled: bool, weekly_eta: str = "", five_eta: str = ""):
        if weekly_reset != self.reset_dt:
            self.reset_dt, self._zero_fired = weekly_reset, False
        self._weekly_eta_str = weekly_eta

        if weekly_pct is None:
            self._pct_anim.stop(); self._disp_pct = None
            self.pct_lbl.setText("—")
            self.pct_lbl.setStyleSheet("color: #63636D; background: transparent;")
            self.weekly_bar.set_value(0, disabled=True)
            self.weekly_meta.setText("Weekly · unavailable")
        else:
            c = "#D4D4DC" if weekly_pct > 50 else ("#D49B54" if weekly_pct > LOW_QUOTA_THRESHOLD else "#C96870")
            self.pct_lbl.setStyleSheet(f"color: {c}; background: transparent;")
            start_v = self._disp_pct if self._disp_pct is not None else weekly_pct
            if abs(weekly_pct - start_v) >= 0.4:
                self._pct_anim.stop(); self._pct_anim.setStartValue(start_v); self._pct_anim.setEndValue(weekly_pct); self._pct_anim.start()
            else:
                self._disp_pct = weekly_pct
                self.pct_lbl.setText(f"{weekly_pct:.0f}%")
            self.weekly_bar.set_value(weekly_pct, disabled=False)
            self.tick_countdown()

        if five_disabled:
            self.five_bar.setVisible(False)
            self.five_meta.setText("5h paused")
        elif five_pct is not None:
            self.five_bar.setVisible(True)
            self.five_bar.set_value(five_pct, disabled=False)
            self.five_meta.setText(f"5h {five_pct:.0f}%" + (f" · {five_eta}" if five_eta else ""))
        else:
            self.five_bar.setVisible(False)
            self.five_meta.setText("5h —")

    def tick_countdown(self):
        eta_part = f" · {self._weekly_eta_str} ETA" if self._weekly_eta_str else ""
        if self.reset_dt is not None:
            secs = int((self.reset_dt - datetime.now(timezone.utc)).total_seconds())
            self.weekly_meta.setText(f"Resets in {fmt_countdown(self.reset_dt)}{eta_part}")
            if secs <= 0 and not self._zero_fired:
                self._zero_fired = True
                self.countdown_reached.emit()
        elif eta_part:
            self.weekly_meta.setText(f"Weekly{eta_part}")


class ModelSharePane(QWidget):
    model_clicked = pyqtSignal(str, list)
    scope_clear_requested = pyqtSignal()

    def __init__(self):
        super().__init__()
        self._selected_model = ""
        self._group_keys_map: dict[str, list[str]] = {}
        self._tone_map: dict[str, str] = {}
        self._label_map: dict[str, str] = {}

        lay = QVBoxLayout(self)
        lay.setContentsMargins(20, 12, 20, 12)
        lay.setSpacing(7)

        top = QHBoxLayout()
        top.setSpacing(6)
        self.title_lbl = QLabel("Model spend"); self.title_lbl.setObjectName("FieldLabel"); self.title_lbl.setMinimumHeight(15)
        self.scope_lbl = ElidedLabel(""); self.scope_lbl.setObjectName("ScopeTag"); self.scope_lbl.setMinimumHeight(15); self.scope_lbl.setVisible(False)
        self.clear_btn = QPushButton("×"); self.clear_btn.setObjectName("ScopeClearBtn"); self.clear_btn.setFixedSize(16, 16)
        self.clear_btn.setCursor(Qt.CursorShape.PointingHandCursor); self.clear_btn.setToolTip("Reset sync / filter"); self.clear_btn.setVisible(False)
        self.clear_btn.clicked.connect(self.scope_clear_requested.emit)
        self.burn_lbl = QLabel("30m idle"); self.burn_lbl.setObjectName("MutedMono"); self.burn_lbl.setMinimumHeight(15)
        top.addWidget(self.title_lbl); top.addWidget(self.scope_lbl, stretch=1); top.addWidget(self.clear_btn); top.addSpacing(4); top.addWidget(self.burn_lbl)
        lay.addLayout(top)

        self.bar = SegmentedShareBar(clickable=True)
        self.bar.segment_clicked.connect(self._on_model_activated)
        lay.addWidget(self.bar)

        self.legend_lbl = QLabel("—")
        self.legend_lbl.setObjectName("MutedMono"); self.legend_lbl.setMinimumHeight(15)
        self.legend_lbl.setWordWrap(True)
        self.legend_lbl.setTextFormat(Qt.TextFormat.RichText)
        self.legend_lbl.setOpenExternalLinks(False)
        self.legend_lbl.setTextInteractionFlags(Qt.TextInteractionFlag.LinksAccessibleByMouse)
        self.legend_lbl.linkActivated.connect(lambda href: self._on_model_activated(href[6:]) if href.startswith("model:") else None)
        lay.addWidget(self.legend_lbl)

    def tone_map(self) -> dict[str, str]:
        return dict(self._tone_map)

    def label_for(self, key: str) -> str:
        return self._label_map.get(key) or MODEL_FULL_NAMES.get(key) or MODEL_META.get(key, (key.title(), ""))[0]

    def _flash_scope_tag(self):
        anim = getattr(self, "_scope_anim", None)
        if anim is None:
            anim = QVariantAnimation(self)
            anim.setDuration(320)
            anim.setEasingCurve(QEasingCurve.Type.OutCubic)
            anim.valueChanged.connect(lambda v: self.scope_lbl.setStyleSheet(f"color: {lerp_color(QColor('#FAFAFA'), QColor('#C8C8D2'), float(v)).name()}; background: transparent;"))
            self._scope_anim = anim
        anim.stop()
        anim.setStartValue(0.0)
        anim.setEndValue(1.0)
        anim.start()

    def _on_model_activated(self, key: str):
        if not key:
            return
        if key == self._selected_model:
            self._selected_model = ""
            self.model_clicked.emit("", [])
        else:
            self._selected_model = key
            self.model_clicked.emit(key, list(self._group_keys_map.get(key, [key])))

    def set_data(self, models: list[dict], burn_tok_min: float, burn_usd_hr: float, scope_label: str = "", show_clear: bool = False, selected_model: str = "", right_override: str = ""):
        self._selected_model = selected_model
        prev_scope = self.scope_lbl.text() if self.scope_lbl.isVisible() else ""
        new_scope = f"· {scope_label}" if scope_label else ""
        self.scope_lbl.setVisible(bool(scope_label))
        if scope_label:
            self.scope_lbl.setText(new_scope)
            if new_scope != prev_scope:
                self._flash_scope_tag()
        self.clear_btn.setVisible(bool(show_clear))
        self.burn_lbl.setText(right_override or (f"30m · {fmt_compact(burn_tok_min)}/m · {fmt_usd(burn_usd_hr)}/h" if burn_tok_min > 0 else "30m idle"))

        valid = [m for m in (models or []) if float(m.get("cost", 0.0)) > 0 or int(m.get("tokens", 0)) > 0]
        if not valid:
            self._group_keys_map, self._tone_map, self._label_map = {}, {}, {}
            self.bar.set_segments([], selected_key="")
            self.legend_lbl.setText("No model breakdown yet")
            return

        # Display every AI model used on the project / range with its full name (zero "Other" bucket)
        self._group_keys_map, self._tone_map, self._label_map = {}, {}, {}
        segs, chips = [], []
        for idx, m in enumerate(valid):
            tone = MODEL_TONES[idx % len(MODEL_TONES)]
            mk = str(m["key"])
            display_name = m.get("full_name") or MODEL_FULL_NAMES.get(mk) or m["name"]
            self._group_keys_map[mk] = [mk]
            self._label_map[mk] = display_name
            self._tone_map[mk] = tone

            pct_val = float(m.get("pct", 0.0))
            pct_str = "<1%" if 0.0 < pct_val < 0.5 else f"{pct_val:.0f}%"
            is_sel = bool(selected_model and mk == selected_model)
            is_dim = bool(selected_model and mk != selected_model)
            name_col = "#F4F4F6" if is_sel else ("#60606B" if is_dim else "#C8C8D0")
            pct_col = "#A8B1C6" if is_sel else ("#3F3F48" if is_dim else "#5A5A64")
            tip = f"{display_name}  ·  {pct_val:.1f}%  ·  {fmt_usd(m['cost'])}  ({fmt_compact(m['tokens'])} tok)  ·  Click to filter Projects"
            segs.append((display_name, max(pct_val, 0.35), tone, tip, mk))
            chips.append(
                f"<span style='white-space:nowrap;'>"
                f"<a href='model:{mk}' style='text-decoration:none;'>"
                f"<span style='color:{'#F4F4F6' if is_sel else tone};'>▪</span>&nbsp;"
                f"<span style='color:{name_col};font-weight:{'600' if is_sel else '400'};'>{display_name}</span>&nbsp;"
                f"<span style='color:{pct_col};'>{pct_str}</span></a></span>"
            )
        self.bar.set_segments(segs, selected_key=selected_model)
        self.legend_lbl.setText(" &nbsp;&nbsp; ".join(chips))


class ThinkingSplitPane(QWidget):
    def __init__(self):
        super().__init__()
        lay = QVBoxLayout(self)
        lay.setContentsMargins(20, 12, 20, 12)
        lay.setSpacing(7)
        top = QHBoxLayout()
        lbl = QLabel("Reasoning"); lbl.setObjectName("FieldLabel"); lbl.setMinimumHeight(15)
        self.ratio_lbl = QLabel("—"); self.ratio_lbl.setObjectName("MutedMono"); self.ratio_lbl.setMinimumHeight(15)
        top.addWidget(lbl); top.addStretch(); top.addWidget(self.ratio_lbl)
        lay.addLayout(top)
        self.bar = SegmentedShareBar()
        lay.addWidget(self.bar)
        self.legend_lbl = QLabel("—"); self.legend_lbl.setObjectName("MutedMono"); self.legend_lbl.setMinimumHeight(15)
        self.legend_lbl.setWordWrap(True); self.legend_lbl.setTextFormat(Qt.TextFormat.RichText)
        lay.addWidget(self.legend_lbl)

    def set_data(self, output_tokens: int, thinking_tokens: int):
        if output_tokens <= 0:
            self.ratio_lbl.setText("—")
            self.bar.set_segments([])
            self.legend_lbl.setText("No output tokens yet")
            return
        th = min(thinking_tokens, output_tokens)
        code_out = max(0, output_tokens - th)
        th_pct = (th / output_tokens) * 100.0
        self.ratio_lbl.setText(f"{th_pct:.0f}% thinking")
        self.bar.set_segments([
            ("Thinking", th_pct, "#B8B8C4", f"Hidden reasoning: {fmt_compact(th)} ({th_pct:.1f}%)"),
            ("Output", 100.0 - th_pct, "#383842", f"Final output: {fmt_compact(code_out)} ({100.0 - th_pct:.1f}%)"),
        ])
        self.legend_lbl.setText(
            f"<span style='color:#B8B8C4;'>▪</span> <span style='color:#C8C8D0;'>Think</span> "
            f"<span style='color:#5A5A64;'>{fmt_compact(th)}</span>   "
            f"<span style='color:#4A4A56;'>▪</span> <span style='color:#C8C8D0;'>Output</span> "
            f"<span style='color:#5A5A64;'>{fmt_compact(code_out)}</span>"
        )


# ---------------------------------------------------------------------------
# Top Sessions Panel (Scrollable, Paginated, Filterable, Sortable, Pinnable)
# ---------------------------------------------------------------------------
class PinMark(QWidget):
    def __init__(self):
        super().__init__()
        self.setFixedSize(10, 12)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        col = QColor("#A8B1C6")
        p.setPen(QPen(col, 1.15, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.setBrush(col)
        path = QPainterPath()
        for i, (x, y) in enumerate(((3.2, 2.2), (7.4, 2.2), (6.6, 5.4), (8.0, 6.7), (2.6, 6.7), (4.0, 5.4))):
            path.moveTo(x, y) if i == 0 else path.lineTo(x, y)
        path.closeSubpath()
        p.drawPath(path)
        p.drawLine(QPointF(5.3, 6.8), QPointF(5.3, 10.6))
        p.end()


class SessionRowWidget(QFrame):
    clicked = pyqtSignal(dict)
    inspect_requested = pyqtSignal(dict)
    pin_toggle_requested = pyqtSignal(dict)
    resume_cli_requested = pyqtSignal(dict)
    open_workspace_requested = pyqtSignal(dict)
    open_brain_requested = pyqtSignal(dict)
    copy_text_requested = pyqtSignal(str, str)

    def __init__(self):
        super().__init__()
        self.setObjectName("SessionRow")
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.session: dict = {}
        self.is_pinned = False
        self._hover_t = 0.0
        self._flash_t = 0.0
        self._hover_anim = make_anim(self, 150, self._on_hover_val, QEasingCurve.Type.OutCubic)
        self._flash_anim = make_anim(self, 420, self._on_flash_val, QEasingCurve.Type.OutQuint)

        rl = QVBoxLayout(self)
        rl.setContentsMargins(6, 8, 6, 8)
        rl.setSpacing(4)

        top = QHBoxLayout(); top.setSpacing(6)
        self.pin_mark = PinMark(); self.pin_mark.setVisible(False)
        self.chat_lbl = QLabel("—"); self.chat_lbl.setObjectName("SessionName"); self.chat_lbl.setMinimumHeight(17)
        self.val_lbl = QLabel(""); self.val_lbl.setObjectName("SessionVal"); self.val_lbl.setMinimumHeight(17)
        top.addWidget(self.pin_mark); top.addWidget(self.chat_lbl, stretch=1); top.addWidget(self.val_lbl)

        mid = QHBoxLayout(); mid.setSpacing(8)
        self.ai_lbl = QLabel(""); self.ai_lbl.setObjectName("SessionAi"); self.ai_lbl.setMinimumHeight(15)
        self.meta_lbl = QLabel(""); self.meta_lbl.setObjectName("SessionMeta"); self.meta_lbl.setMinimumHeight(15)
        mid.addWidget(self.ai_lbl, stretch=1); mid.addWidget(self.meta_lbl)

        self.bar = HairlineBar(height=2, fixed_color="#484854")
        for w in (self.chat_lbl, self.val_lbl, self.ai_lbl, self.meta_lbl, self.bar):
            w.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        rl.addLayout(top); rl.addLayout(mid); rl.addWidget(self.bar)

    def _on_hover_val(self, val):
        self._hover_t = float(val)
        self.update()

    def enterEvent(self, event):
        self._hover_anim.stop()
        self._hover_anim.setStartValue(self._hover_t)
        self._hover_anim.setEndValue(1.0)
        self._hover_anim.start()
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._hover_anim.stop()
        self._hover_anim.setStartValue(self._hover_t)
        self._hover_anim.setEndValue(0.0)
        self._hover_anim.start()
        super().leaveEvent(event)

    def _on_flash_val(self, val):
        self._flash_t = float(val)
        self.update()

    def trigger_highlight(self):
        self._flash_anim.stop()
        self._flash_t = 1.0
        self._flash_anim.setStartValue(1.0)
        self._flash_anim.setEndValue(0.0)
        self._flash_anim.start()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.trigger_highlight()
        super().mousePressEvent(event)

    def paintEvent(self, _event):
        if self._hover_t > 0.01 or self._flash_t > 0.01:
            p = QPainter(self)
            p.setRenderHint(QPainter.RenderHint.Antialiasing)
            p.setPen(Qt.PenStyle.NoPen)
            if self._hover_t > 0.01:
                p.setBrush(QColor(21, 21, 28, int(215 * self._hover_t)))
                p.drawRoundedRect(QRectF(0.5, 0.5, self.width() - 1.0, self.height() - 1.0), 5.0, 5.0)
            if self._flash_t > 0.01:
                p.setBrush(QColor(168, 177, 198, int(34 * self._flash_t)))
                p.drawRoundedRect(QRectF(0.5, 0.5, self.width() - 1.0, self.height() - 1.0), 5.0, 5.0)
            p.end()

    def set_pinned(self, pinned: bool):
        self.is_pinned = pinned
        self.pin_mark.setVisible(pinned)

    def mouseReleaseEvent(self, event):
        if self.session and self.rect().contains(event.position().toPoint()):
            if event.button() == Qt.MouseButton.LeftButton:
                self.clicked.emit(self.session)
                event.accept()
                return
            if event.button() == Qt.MouseButton.MiddleButton:
                self.inspect_requested.emit(self.session)
                event.accept()
                return
        super().mouseReleaseEvent(event)

    def contextMenuEvent(self, event):
        if not self.session:
            return
        s = self.session
        menu = AnimatedMenu(parent=self)
        a_open = menu.addAction("Open in Antigravity")
        a_inspect = menu.addAction("Inspect Session…")
        a_pin = menu.addAction("Unpin from Top" if self.is_pinned else "Pin to Top")
        a_cli = menu.addAction("Resume in Antigravity CLI (agy -c)")
        menu.addSeparator()
        ws = s.get("workspace_path") or ""
        a_ws = menu.addAction("Open Project Folder") if (ws and Path(ws).is_dir()) else None
        brain = s.get("brain_dir") or ""
        a_brain = menu.addAction("Open Artifacts Folder") if (brain and Path(brain).is_dir()) else None
        if a_ws or a_brain:
            menu.addSeparator()
        a_copy_name = menu.addAction("Copy Chat Name")
        a_copy_id = menu.addAction("Copy Conversation ID")

        chosen = menu.exec(event.globalPos())
        if chosen == a_open:
            self.clicked.emit(s)
        elif chosen == a_inspect:
            self.inspect_requested.emit(s)
        elif chosen == a_pin:
            self.pin_toggle_requested.emit(s)
        elif chosen == a_cli:
            self.resume_cli_requested.emit(s)
        elif a_ws and chosen == a_ws:
            self.open_workspace_requested.emit(s)
        elif a_brain and chosen == a_brain:
            self.open_brain_requested.emit(s)
        elif chosen == a_copy_name:
            self.copy_text_requested.emit(s.get("chat_name") or s.get("name") or "", "chat name copied")
        elif chosen == a_copy_id:
            self.copy_text_requested.emit(s.get("id") or "", "session ID copied")


class TopSessionsPanel(QWidget):
    INITIAL_LIMIT = 5
    LOAD_STEP = 20
    SORT_OPTIONS: tuple[tuple[str, str, str], ...] = (
        ("tokens_desc", "Tokens ↓", "Tokens: Highest first"),
        ("tokens_asc", "Tokens ↑", "Tokens: Lowest first"),
        ("cost_desc", "Price ↓", "Price: Highest first"),
        ("cost_asc", "Price ↑", "Price: Lowest first"),
        ("date_desc", "Newest", "Date: Newest first"),
        ("date_asc", "Oldest", "Date: Oldest first"),
        ("name_asc", "A–Z", "Name: A → Z"),
        ("name_desc", "Z–A", "Name: Z → A"),
    )
    VALID_SORTS = frozenset(k for k, _, _ in SORT_OPTIONS)

    session_clicked = pyqtSignal(dict)
    session_inspect_requested = pyqtSignal(dict)
    session_cli_requested = pyqtSignal(dict)
    session_workspace_requested = pyqtSignal(dict)
    session_brain_requested = pyqtSignal(dict)
    copy_text_requested = pyqtSignal(str, str)
    view_state_changed = pyqtSignal()

    def __init__(self):
        super().__init__()
        self.setMinimumWidth(290)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        self._sessions: list[dict] = []
        self._view_sessions: list[dict] = []
        self._visible_limit = self.INITIAL_LIMIT
        self._sort_key = "tokens_desc"
        self._filter_key = "all"
        self._pinned_ids: list[str] = []
        self._rows: list[tuple[SessionRowWidget, QFrame]] = []

        lay = QVBoxLayout(self)
        lay.setContentsMargins(14, 15, 6, 12)
        lay.setSpacing(0)

        head = QHBoxLayout()
        head.setContentsMargins(6, 0, 12, 10)
        head.setSpacing(6)
        title = QLabel("Top sessions"); title.setObjectName("PaneTitle"); title.setMinimumHeight(18)
        self.sub = QLabel(""); self.sub.setObjectName("MutedMono"); self.sub.setMinimumHeight(16)
        self.filter_btn = QPushButton("Filter ▾"); self.filter_btn.setObjectName("SessionCtrlBtn")
        self.filter_btn.setCursor(Qt.CursorShape.PointingHandCursor); self.filter_btn.setToolTip("Filter sessions")
        self.filter_btn.clicked.connect(self._show_filter_menu)
        self.sort_btn = QPushButton("Tokens ↓ ▾"); self.sort_btn.setObjectName("SessionCtrlBtn")
        self.sort_btn.setCursor(Qt.CursorShape.PointingHandCursor); self.sort_btn.setToolTip("Sort sessions")
        self.sort_btn.clicked.connect(self._show_sort_menu)
        head.addWidget(title); head.addWidget(self.sub); head.addStretch(); head.addWidget(self.filter_btn); head.addWidget(self.sort_btn)
        lay.addLayout(head)

        self.scroll = QScrollArea()
        self.scroll.setObjectName("SessionsScroll")
        self.scroll.setWidgetResizable(True)
        self.scroll.setFrameShape(QFrame.Shape.NoFrame)
        self.scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.scroll.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        self.scroll.setMinimumHeight(0)
        self.scroll.verticalScrollBar().setSingleStep(18)
        self.scroll.viewport().installEventFilter(self)

        self.list_container = QWidget(); self.list_container.setObjectName("SessionsContainer")
        self.list_lay = QVBoxLayout(self.list_container)
        self.list_lay.setContentsMargins(0, 0, 8, 0); self.list_lay.setSpacing(0)
        self.rows_lay = QVBoxLayout(); self.rows_lay.setContentsMargins(0, 0, 0, 0); self.rows_lay.setSpacing(0)
        self.list_lay.addLayout(self.rows_lay)

        self.empty_wrap = QWidget()
        em_lay = QVBoxLayout(self.empty_wrap); em_lay.setContentsMargins(6, 22, 6, 12); em_lay.setSpacing(8)
        self.empty_lbl = QLabel("No sessions match this filter"); self.empty_lbl.setObjectName("MutedMono"); self.empty_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.clear_filter_btn = QPushButton("Clear filter"); self.clear_filter_btn.setObjectName("LoadMoreBtn")
        self.clear_filter_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.clear_filter_btn.clicked.connect(lambda: self.set_filter("all"))
        em_lay.addWidget(self.empty_lbl); em_lay.addWidget(self.clear_filter_btn, alignment=Qt.AlignmentFlag.AlignCenter)
        self.empty_wrap.setVisible(False)
        self.list_lay.addWidget(self.empty_wrap)

        self.load_more_wrap = QWidget()
        lm_lay = QHBoxLayout(self.load_more_wrap); lm_lay.setContentsMargins(6, 10, 6, 4)
        self.load_more_btn = QPushButton("Load more"); self.load_more_btn.setObjectName("LoadMoreBtn")
        self.load_more_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.load_more_btn.clicked.connect(self._on_load_more)
        lm_lay.addWidget(self.load_more_btn)
        self.load_more_wrap.setVisible(False)
        self.list_lay.addWidget(self.load_more_wrap)
        self.list_lay.addStretch(1)

        self.scroll.setWidget(self.list_container)
        lay.addWidget(self.scroll, stretch=1)
        self._resize_timer = QTimer(self)
        self._resize_timer.setSingleShot(True)
        self._resize_timer.setInterval(35)
        self._resize_timer.timeout.connect(self._render_rows)
        self._scroll_target = 0
        self._scroll_anim = QVariantAnimation(self)
        self._scroll_anim.setDuration(170)
        self._scroll_anim.setEasingCurve(QEasingCurve.Type.OutCubic)
        self._scroll_anim.valueChanged.connect(lambda v: self.scroll.verticalScrollBar().setValue(int(round(float(v)))))

    @property
    def sort_key(self) -> str:
        return self._sort_key

    @property
    def filter_key(self) -> str:
        return self._filter_key

    @property
    def pinned_ids(self) -> list[str]:
        return list(self._pinned_ids)

    def set_pinned_ids(self, ids: list[str], emit_change: bool = True):
        cleaned = list(dict.fromkeys(r.strip().lower() for r in (ids or []) if isinstance(r, str) and r.strip()))
        if cleaned != self._pinned_ids:
            self._pinned_ids = cleaned
            self._rebuild_view()
            if emit_change:
                self.view_state_changed.emit()

    def toggle_pin(self, session: dict) -> bool:
        cid = str(session.get("id", "")).strip().lower()
        if not cid:
            return False
        if cid in self._pinned_ids:
            self._pinned_ids.remove(cid)
            pinned = False
        else:
            self._pinned_ids.insert(0, cid)
            pinned = True
        self._rebuild_view()
        if pinned and self._rows:
            self._rows[0][0].trigger_highlight()
        self.view_state_changed.emit()
        return pinned

    def set_sort(self, key: str, emit_change: bool = True):
        if key not in self.VALID_SORTS:
            return
        changed = key != self._sort_key
        self._sort_key = key
        self._update_ctrl_labels()
        if changed:
            self._smooth_scroll_to(0)
            self._rebuild_view()
            if emit_change:
                self.view_state_changed.emit()

    def set_filter(self, key: str, emit_change: bool = True):
        key = key if (isinstance(key, str) and key) else "all"
        changed = key != self._filter_key
        self._filter_key = key
        self._update_ctrl_labels()
        if changed:
            self._visible_limit = self.INITIAL_LIMIT
            self._smooth_scroll_to(0)
            self._rebuild_view()
            if emit_change:
                self.view_state_changed.emit()

    def set_sessions(self, sessions: list[dict]):
        self._sessions = sessions or []
        self._rebuild_view()

    def _filter_button_label(self) -> str:
        fk = self._filter_key
        if fk == "all":
            return "Filter"
        if fk.startswith("fam:"):
            return {"gemini": "Gemini", "claude": "Claude", "gpt": "GPT"}.get(fk[4:], fk[4:].title())
        if fk.startswith("model:"):
            mk = fk[6:]
            lbl = get_antigravity_model_catalog().get(mk) or MODEL_FULL_NAMES.get(mk) or strip_model_tier(format_full_model_name(mk, classify_model(mk)))
            return lbl if len(lbl) <= 15 else f"{lbl[:14]}…"
        return {
            "price_ge_10": "≥$10", "price_ge_1": "≥$1", "price_lt_1": "<$1",
            "tok_ge_100m": "≥100M", "tok_ge_10m": "≥10M", "tok_lt_1m": "<1M",
            "time_1d": "Today", "time_7d": "7d", "time_30d": "30d",
        }.get(fk, "Filter")

    def _update_ctrl_labels(self):
        sort_lbl = next((b for k, b, _ in self.SORT_OPTIONS if k == self._sort_key), "Tokens ↓")
        self.sort_btn.setText(f"{sort_lbl} ▾")
        self.filter_btn.setText(f"{self._filter_button_label()} ▾")
        self.filter_btn.setObjectName("SessionCtrlBtnActive" if self._filter_key != "all" else "SessionCtrlBtn")
        if (st := self.filter_btn.style()) is not None:
            st.unpolish(self.filter_btn)
            st.polish(self.filter_btn)

    @staticmethod
    def _session_family(s: dict) -> str:
        mk, mf = str(s.get("model", "default")).lower(), str(s.get("model_full", "")).lower()
        if mk in ("opus", "sonnet") or "claude" in mf:
            return "claude"
        if mk == "gpt" or "gpt" in mf or "openai" in mf:
            return "gpt"
        if mk in ("carbon", "neon", "hydrogen", "argon", "pro", "flash") or "gemini" in mf:
            return "gemini"
        return "other"

    def _matches_filter(self, s: dict, fk: str, today_str: str, cut_7d: str, cut_30d: str) -> bool:
        if fk == "all":
            return True
        if fk.startswith("fam:"):
            return self._session_family(s) == fk[4:]
        if fk.startswith("model:"):
            target = fk[6:]
            sm_id = canonical_model_id(str(s.get("model_full", "")), str(s.get("model", "default")))[0]
            return sm_id == target or str(s.get("model", "default")).lower() == target or classify_model(sm_id) == target
        cost, tok, d = float(s.get("cost", 0.0)), int(s.get("tokens", 0)), str(s.get("date", ""))
        return {
            "price_ge_10": cost >= 10.0, "price_ge_1": cost >= 1.0, "price_lt_1": cost < 1.0,
            "tok_ge_100m": tok >= 100_000_000, "tok_ge_10m": tok >= 10_000_000, "tok_lt_1m": tok < 1_000_000,
            "time_1d": d == today_str, "time_7d": d >= cut_7d, "time_30d": d >= cut_30d,
        }.get(fk, True)

    def _filtered_and_sorted(self) -> list[dict]:
        if not self._sessions:
            return []
        now_d = datetime.now().astimezone().date()
        today_str = now_d.strftime("%Y-%m-%d")
        cut_7d = (now_d - timedelta(days=6)).strftime("%Y-%m-%d")
        cut_30d = (now_d - timedelta(days=29)).strftime("%Y-%m-%d")
        items = [s for s in self._sessions if self._matches_filter(s, self._filter_key, today_str, cut_7d, cut_30d)]

        sk = self._sort_key
        key_fns = {
            "tokens_desc": (lambda s: (int(s.get("tokens", 0)), float(s.get("cost", 0.0))), True),
            "tokens_asc": (lambda s: (int(s.get("tokens", 0)), float(s.get("cost", 0.0))), False),
            "cost_desc": (lambda s: (float(s.get("cost", 0.0)), int(s.get("tokens", 0))), True),
            "cost_asc": (lambda s: (float(s.get("cost", 0.0)), int(s.get("tokens", 0))), False),
            "date_desc": (lambda s: (str(s.get("date", "")), int(s.get("last_ts", 0)), int(s.get("tokens", 0))), True),
            "date_asc": (lambda s: (str(s.get("date", "")), int(s.get("last_ts", 0)), int(s.get("tokens", 0))), False),
            "name_asc": (lambda s: (str(s.get("chat_name") or s.get("name") or "").lower(), -int(s.get("tokens", 0))), False),
            "name_desc": (lambda s: str(s.get("chat_name") or s.get("name") or "").lower(), True),
        }
        kfn, rev = key_fns.get(sk, key_fns["tokens_desc"])
        items.sort(key=kfn, reverse=rev)

        if self._pinned_ids:
            pin_set = set(self._pinned_ids)
            return [s for s in items if str(s.get("id", "")).strip().lower() in pin_set] + [
                s for s in items if str(s.get("id", "")).strip().lower() not in pin_set
            ]
        return items

    def _rebuild_view(self):
        self._view_sessions = self._filtered_and_sorted()
        self._render_rows()

    def _show_sort_menu(self):
        menu = AnimatedMenu(parent=self)
        actions: dict[QAction, str] = {}
        for idx, (key, _, label) in enumerate(self.SORT_OPTIONS):
            if idx in (2, 4, 6):
                menu.addSeparator()
            act = menu.addAction(label); act.setCheckable(True); act.setChecked(key == self._sort_key)
            actions[act] = key
        if (chosen := menu.exec(self.sort_btn.mapToGlobal(self.sort_btn.rect().bottomLeft()))) in actions:
            self.set_sort(actions[chosen])

    def _show_filter_menu(self):
        menu = AnimatedMenu(parent=self)
        actions: dict[QAction, str] = {}

        def add_opt(target: QMenu, key: str, label: str):
            act = target.addAction(label); act.setCheckable(True); act.setChecked(key == self._filter_key)
            actions[act] = key

        add_opt(menu, "all", f"All sessions ({len(self._sessions)})")
        menu.addSeparator()
        fam_counts: dict[str, int] = defaultdict(int)
        mod_counts: dict[str, int] = defaultdict(int)
        mod_labels: dict[str, str] = {}
        for s in self._sessions:
            fam_counts[self._session_family(s)] += 1
            mid, mdisp = canonical_model_id(str(s.get("model_full", "")), str(s.get("model", "default")))
            mod_counts[mid] += 1
            mod_labels[mid] = mdisp

        # Also include every Antigravity catalog model so none are hidden
        for cid_m, cname in get_antigravity_model_catalog().items():
            mod_labels.setdefault(cid_m, cname)

        model_sub = menu.addMenu("Model")
        for fam, fname in (("gemini", "All Gemini"), ("claude", "All Claude"), ("gpt", "All GPT")):
            if fam_counts[fam]:
                add_opt(model_sub, f"fam:{fam}", f"{fname} ({fam_counts[fam]})")
        if any(fam_counts[f] for f in ("gemini", "claude", "gpt")):
            model_sub.addSeparator()
        for mk, cnt in sorted(mod_counts.items(), key=lambda kv: kv[1], reverse=True):
            add_opt(model_sub, f"model:{mk}", f"{mod_labels.get(mk, mk)} ({cnt})")
        unused_cat = [(k, v) for k, v in mod_labels.items() if k not in mod_counts and k != "default"]
        if unused_cat:
            if mod_counts:
                model_sub.addSeparator()
            for mk, mlbl in sorted(unused_cat, key=lambda kv: kv[1]):
                add_opt(model_sub, f"model:{mk}", f"{mlbl} (0)")

        for title, opts in (
            ("Price", (("price_ge_10", "≥ $10"), ("price_ge_1", "≥ $1"), ("price_lt_1", "Under $1"))),
            ("Tokens", (("tok_ge_100m", "≥ 100M"), ("tok_ge_10m", "≥ 10M"), ("tok_lt_1m", "Under 1M"))),
            ("Date", (("time_1d", "Today"), ("time_7d", "Last 7 days"), ("time_30d", "Last 30 days"))),
        ):
            sub = menu.addMenu(title)
            for k, lbl in opts:
                add_opt(sub, k, lbl)

        if (chosen := menu.exec(self.filter_btn.mapToGlobal(self.filter_btn.rect().bottomLeft()))) in actions:
            self.set_filter(actions[chosen])

    def _ensure_rows(self, count: int):
        while len(self._rows) < count:
            sep = make_hline("#15151A"); sep.setVisible(False)
            self.rows_lay.addWidget(sep)
            row_w = SessionRowWidget()
            row_w.clicked.connect(self.session_clicked.emit)
            row_w.inspect_requested.connect(self.session_inspect_requested.emit)
            row_w.pin_toggle_requested.connect(self.toggle_pin)
            row_w.resume_cli_requested.connect(self.session_cli_requested.emit)
            row_w.open_workspace_requested.connect(self.session_workspace_requested.emit)
            row_w.open_brain_requested.connect(self.session_brain_requested.emit)
            row_w.copy_text_requested.connect(self.copy_text_requested.emit)
            row_w.setVisible(False)
            self.rows_lay.addWidget(row_w)
            self._rows.append((row_w, sep))

    def _smooth_scroll_to(self, target: int):
        sb = self.scroll.verticalScrollBar()
        cur = sb.value()
        if cur == target:
            return
        self._scroll_target = target
        self._scroll_anim.stop(); self._scroll_anim.setStartValue(float(cur)); self._scroll_anim.setEndValue(float(target)); self._scroll_anim.start()

    def _on_load_more(self):
        self._visible_limit += self.LOAD_STEP
        self._render_rows()

    def eventFilter(self, obj, event):
        if obj is self.scroll.viewport():
            et = event.type()
            if et == QEvent.Type.Resize and self._view_sessions:
                self._resize_timer.start()
            elif et == QEvent.Type.Wheel:
                dy = event.angleDelta().y()
                sb = self.scroll.verticalScrollBar()
                if dy != 0 and sb.maximum() > 0:
                    cur = sb.value()
                    base = self._scroll_target if self._scroll_anim.state() == QVariantAnimation.State.Running else cur
                    self._scroll_target = max(0, min(sb.maximum(), base - int(round(dy * 0.55))))
                    self._scroll_anim.stop()
                    self._scroll_anim.setStartValue(float(cur))
                    self._scroll_anim.setEndValue(float(self._scroll_target))
                    self._scroll_anim.start()
                    return True
        return super().eventFilter(obj, event)

    def _render_rows(self):
        sessions = self._view_sessions
        total, all_total = len(sessions), len(self._sessions)
        shown = min(total, self._visible_limit)
        self.sub.setText(f"{shown}/{total}" if all_total > 0 else "")
        self.empty_wrap.setVisible(total == 0 and all_total > 0)
        self._ensure_rows(shown)

        by_price = self._sort_key in ("cost_desc", "cost_asc")
        max_tok = max((int(s.get("tokens", 0)) for s in sessions), default=1) or 1
        max_cost = max((float(s.get("cost", 0.0)) for s in sessions), default=0.01) or 0.01
        vp_w = self.scroll.viewport().width()
        avail_w = max(180, (vp_w if vp_w > 40 else (self.width() - 30)) - 22)
        pin_set = set(self._pinned_ids)
        fm_val = QFontMetrics(self._rows[0][0].val_lbl.font()) if self._rows else None
        fm_chat = QFontMetrics(self._rows[0][0].chat_lbl.font()) if self._rows else None
        fm_meta = QFontMetrics(self._rows[0][0].meta_lbl.font()) if self._rows else None
        fm_ai = QFontMetrics(self._rows[0][0].ai_lbl.font()) if self._rows else None

        for i, (row_w, sep) in enumerate(self._rows):
            if i >= shown:
                row_w.session = {}
                row_w.setVisible(False)
                sep.setVisible(False)
                continue
            s = sessions[i]
            is_pin = str(s.get("id", "")).strip().lower() in pin_set
            row_w.session = s
            row_w.set_pinned(is_pin)
            row_w.setVisible(True)
            sep.setVisible(i > 0)

            full_ai = s.get("model_full") or MODEL_FULL_NAMES.get(s.get("model", "default"), MODEL_FULL_NAMES["default"])
            chat_name = s.get("chat_name") or s.get("name") or f"Chat {s['id'][:8]}"
            proj = s.get("project", "")
            tok_str, usd_str = fmt_compact(s["tokens"]), fmt_usd(float(s.get("cost", 0.0)))
            primary_str, secondary_str = (usd_str, tok_str) if by_price else (tok_str, usd_str)

            row_w.val_lbl.setText(primary_str)
            val_w = fm_val.horizontalAdvance(primary_str) + (30 if is_pin else 14)
            row_w.chat_lbl.setText(fm_chat.elidedText(chat_name, Qt.TextElideMode.ElideRight, max(90, avail_w - val_w)))

            right_parts = ([proj if len(proj) <= 13 else f"{proj[:11]}…"] if (proj and proj.lower() != chat_name.lower()) else []) + [
                secondary_str, s["date"][5:] if len(s["date"]) == 10 else s["date"],
            ]
            right_str = " · ".join(right_parts)
            row_w.meta_lbl.setText(right_str)
            right_w = fm_meta.horizontalAdvance(right_str) + 14
            row_w.ai_lbl.setText(fm_ai.elidedText(full_ai, Qt.TextElideMode.ElideRight, max(95, avail_w - right_w)))

            tip = [f"Chat: {chat_name}", f"Model: {full_ai}"]
            if proj:
                tip.append(f"Project: {proj}")
            tip.extend([f"Usage: {s['tokens']:,} tokens ({usd_str})", "Click to open · Middle-click to inspect · Right-click for options"])
            row_w.setToolTip("\n".join(tip))

            ratio = (float(s.get("cost", 0.0)) / max_cost) if by_price else (int(s.get("tokens", 0)) / max_tok)
            row_w.bar.set_value(ratio * 100.0, disabled=False, color="#8F97AC" if is_pin else ("#6E6E7C" if i == 0 else "#42424D"))

        remaining = total - shown
        if remaining > 0:
            self.load_more_btn.setText(f"Load {min(self.LOAD_STEP, remaining)} more · {remaining} left")
            self.load_more_wrap.setVisible(True)
        else:
            self.load_more_wrap.setVisible(False)


# ---------------------------------------------------------------------------
# Interactive Usage Graph (Lifetime, Daily, Hours, Projects)
# ---------------------------------------------------------------------------
class TokenGraph(QWidget):
    viewport_changed = pyqtSignal()
    project_selected = pyqtSignal(object)

    def __init__(self):
        super().__init__()
        self.full_timeline: list[dict] = []
        self.timeline: list[dict] = []
        self.hours: list[int] = [0] * 24
        self.projects_by_range: dict[str, list[dict]] = {}
        self.projects: list[dict] = []
        self._proj_scroll_f = 0.0
        self._proj_scroll_target = 0.0
        self._proj_row_rects: list[tuple[QRectF, int]] = []
        self._selected_project_key = ""
        self._model_filter_key = ""
        self._model_filter_keys: list[str] = []
        self._model_filter_label = ""
        self._model_tone_map: dict[str, str] = {}
        self.mode, self.range_key = "cumulative", "ALL"
        self.hover_idx: int | None = None
        self.view_start = self.view_end = 0.0
        self._target_start = self._target_end = 0.0
        self._is_zoomed = self._panning = False
        self._pan_anchor_x = self._pan_start_v0 = self._pan_start_v1 = 0.0
        self._last_mouse_x: float | None = None
        self._pl, self._pr, self._pt, self._pb = 46, 18, 12, 28

        self._reveal_t = 1.0
        self._reveal_anim = make_anim(self, 360, self._on_reveal_val, QEasingCurve.Type.OutQuint)

        self._zoom_from = (0.0, 0.0)
        self._zoom_to = (0.0, 0.0)
        self._zoom_anim = make_anim(self, 210, self._on_zoom_val, QEasingCurve.Type.OutQuint)

        self._proj_scroll_anim = make_anim(self, 180, self._on_proj_scroll_val, QEasingCurve.Type.OutCubic)

        self._disp_ymax: float | None = None
        self._target_ymax: float = 1.0
        self._ymax_timer = QTimer(self)
        self._ymax_timer.setInterval(16)
        self._ymax_timer.timeout.connect(self._on_ymax_tick)

        self._tip_alpha = 0.0
        self._tip_anim = make_anim(self, 150, self._on_tip_val, QEasingCurve.Type.OutCubic)
        self._last_hover_idx: int | None = None
        self._smooth_hx: float | None = None
        self._glide_timer = QTimer(self)
        self._glide_timer.setInterval(16)
        self._glide_timer.timeout.connect(self._on_glide_tick)

        self.setMouseTracking(True)
        self.setMinimumHeight(210)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)

    def _on_reveal_val(self, val):
        self._reveal_t = float(val)
        self.update()

    def _trigger_reveal(self):
        self._disp_ymax = None
        self._ymax_timer.stop()
        self._reveal_anim.stop()
        self._reveal_t = 0.0
        self._reveal_anim.setStartValue(0.0)
        self._reveal_anim.setEndValue(1.0)
        self._reveal_anim.start()

    def _on_proj_scroll_val(self, val):
        self._proj_scroll_f = float(val)
        self.update()

    def _on_ymax_tick(self):
        if self._disp_ymax is None or self._target_ymax <= 0:
            self._ymax_timer.stop()
            return
        diff = self._target_ymax - self._disp_ymax
        if abs(diff) <= self._target_ymax * 0.004:
            self._disp_ymax = self._target_ymax
            self._ymax_timer.stop()
        else:
            self._disp_ymax += diff * 0.28
        self.update()

    def _smooth_ymax(self, raw_max: float) -> tuple[float, list[float]]:
        ceil_val, target_ticks = nice_axis_ticks(raw_max, target_steps=4)
        self._target_ymax = ceil_val
        if self._disp_ymax is None or self._reveal_t < 0.99:
            self._disp_ymax = ceil_val
            return ceil_val, target_ticks
        if abs(self._disp_ymax - ceil_val) > ceil_val * 0.008:
            if not self._ymax_timer.isActive():
                self._ymax_timer.start()
            y_cur = max(1e-6, self._disp_ymax)
            step = target_ticks[1] - target_ticks[0] if len(target_ticks) > 1 else y_cur
            # Keep every grid tick strictly within [0, y_cur] so ticks never pop outside the chart
            vis_ticks = [round(k * step, 9) for k in range(int(y_cur / max(1e-9, step)) + 1) if k * step <= y_cur * 1.001]
            return y_cur, (vis_ticks if len(vis_ticks) >= 2 else [0.0, y_cur])
        self._disp_ymax = ceil_val
        return ceil_val, target_ticks

    def _on_zoom_val(self, val):
        t = float(val)
        n = self._data_len()
        if n <= 1:
            self._zoom_anim.stop()
            return
        max_idx = float(n - 1)
        vs = lerp_f(self._zoom_from[0], self._zoom_to[0], t)
        ve = lerp_f(self._zoom_from[1], self._zoom_to[1], t)
        span = max(1e-4, ve - vs)
        vs = max(0.0, min(max_idx - span, vs))
        ve = min(max_idx, vs + span)
        self.view_start, self.view_end = vs, ve
        self._is_zoomed = (ve - vs) < (max_idx - 1e-3)
        self._update_cursor()
        # Keep hover crosshair & tooltip accurately locked to mouse cursor during zoom
        if self._last_mouse_x is not None and self.hover_idx is not None and not self._panning:
            r = self._rect()
            if r.left() - 10 <= self._last_mouse_x <= r.right() + 10:
                new_idx = int(round(max(0.0, min(max_idx, self._x_to_index(self._last_mouse_x, r, n)))))
                self.hover_idx = new_idx
                self._last_hover_idx = new_idx
                self._smooth_hx = self._index_to_x(float(new_idx), r, n)
        self.viewport_changed.emit()
        self.update()

    def _animate_viewport_to(self, t0: float, t1: float, duration: int = 210):
        n = self._data_len()
        if n <= 1:
            return
        max_idx = float(n - 1)
        min_span = min(max_idx, 3.0 if self.mode == "hours" else 1.5)
        span = max(min_span, min(max_idx, t1 - t0))
        if span >= max_idx - 1e-3:
            t0, t1 = 0.0, max_idx
        else:
            t0 = max(0.0, min(max_idx - span, t0))
            t1 = t0 + span
        cur_s, cur_e = (self._target_start, self._target_end) if self._zoom_anim.state() == QVariantAnimation.State.Running else (self.view_start, self.view_end)
        if abs(t0 - cur_s) < 1e-4 and abs(t1 - cur_e) < 1e-4:
            return
        self._zoom_from = (self.view_start, self.view_end)
        self._zoom_to = (t0, t1)
        self._target_start, self._target_end = t0, t1
        self._zoom_anim.stop()
        self._zoom_anim.setDuration(duration)
        self._zoom_anim.setStartValue(0.0)
        self._zoom_anim.setEndValue(1.0)
        self._zoom_anim.start()

    def _on_tip_val(self, val):
        self._tip_alpha = float(val)
        if self._tip_alpha <= 0.01 and self.hover_idx is None:
            self._last_hover_idx = None
            self._smooth_hx = None
        self.update()

    def _set_hover_idx(self, idx: int | None):
        if idx == self.hover_idx:
            return
        was_none = self.hover_idx is None
        self.hover_idx = idx
        if idx is not None:
            self._last_hover_idx = idx
            if was_none:
                self._tip_anim.stop()
                self._tip_anim.setStartValue(self._tip_alpha)
                self._tip_anim.setEndValue(1.0)
                self._tip_anim.start()
            if not self._glide_timer.isActive() and self.mode != "projects":
                self._glide_timer.start()
        else:
            self._tip_anim.stop()
            self._tip_anim.setStartValue(self._tip_alpha)
            self._tip_anim.setEndValue(0.0)
            self._tip_anim.start()
        self.update()

    def _on_glide_tick(self):
        if self.hover_idx is None or self.mode == "projects" or self._panning:
            self._glide_timer.stop()
            return
        n = self._data_len()
        if n <= 0:
            self._glide_timer.stop()
            return
        target_x = self._index_to_x(float(min(n - 1, self.hover_idx)), self._rect(), n)
        if self._smooth_hx is None or abs(target_x - self._smooth_hx) < 0.45:
            self._smooth_hx = target_x
            self._glide_timer.stop()
        else:
            self._smooth_hx += (target_x - self._smooth_hx) * 0.34
        self.update()

    def _data_len(self) -> int:
        return 24 if self.mode == "hours" else (len(self.projects) if self.mode == "projects" else len(self.timeline))

    def _reset_viewport(self):
        self._zoom_anim.stop()
        max_idx = float(max(0, self._data_len() - 1))
        self.view_start = self._target_start = 0.0
        self.view_end = self._target_end = max_idx
        self._is_zoomed = False
        self._update_cursor()

    def reset_zoom_animated(self):
        if not self._is_zoomed and self._zoom_anim.state() != QVariantAnimation.State.Running:
            return
        max_idx = float(max(0, self._data_len() - 1))
        self._animate_viewport_to(0.0, max_idx, duration=260)

    def _clamp_viewport(self):
        n = self._data_len()
        if n <= 1:
            self.view_start = self.view_end = self._target_start = self._target_end = 0.0
            self._is_zoomed = False
            self._update_cursor()
            return
        max_idx = float(n - 1)
        min_span = min(max_idx, 3.0 if self.mode == "hours" else 1.5)
        span = self.view_end - self.view_start
        if span >= max_idx - 1e-4:
            self.view_start, self.view_end, self._is_zoomed = 0.0, max_idx, False
        else:
            span = max(min_span, min(max_idx, span))
            v0 = max(0.0, min(max_idx - span, self.view_start))
            self.view_start, self.view_end, self._is_zoomed = v0, v0 + span, (span < max_idx - 1e-3)
        self._target_start, self._target_end = self.view_start, self.view_end
        self._update_cursor()

    def _update_cursor(self):
        if self._panning:
            self.setCursor(Qt.CursorShape.ClosedHandCursor)
        elif self._is_zoomed:
            self.setCursor(Qt.CursorShape.OpenHandCursor)
        else:
            self.unsetCursor()

    def zoom_factor(self) -> float:
        n = self._data_len()
        return ((n - 1) / max(1e-6, self.view_end - self.view_start)) if (n > 1 and self._is_zoomed) else 1.0

    def zoom_by(self, factor: float, anchor_ratio: float = 0.5):
        n = self._data_len()
        if n <= 2 or self.mode == "projects":
            return
        max_idx = float(n - 1)
        min_span = min(max_idx, 3.0 if self.mode == "hours" else 1.5)
        base_s, base_e = (
            (self._target_start, self._target_end)
            if self._zoom_anim.state() == QVariantAnimation.State.Running
            else (self.view_start, self.view_end)
        )
        cur_span = max(min_span, base_e - base_s)
        ar = max(0.0, min(1.0, anchor_ratio))
        anchor = base_s + ar * cur_span
        new_span = max(min_span, min(max_idx, cur_span * factor))
        t0 = max(0.0, min(max_idx - new_span, anchor - ar * new_span))
        self._animate_viewport_to(t0, t0 + new_span, duration=200)

    def pan_by_index_delta(self, delta_indices: float):
        if not self._is_zoomed and self._zoom_anim.state() != QVariantAnimation.State.Running:
            return
        base_s, base_e = (
            (self._target_start, self._target_end)
            if self._zoom_anim.state() == QVariantAnimation.State.Running
            else (self.view_start, self.view_end)
        )
        self._animate_viewport_to(base_s + delta_indices, base_e + delta_indices, duration=160)

    def set_data(self, timeline: list[dict], hours: list[int], projects_by_range: dict[str, list[dict]] | None = None):
        self.full_timeline = timeline
        self.hours = hours if len(hours) == 24 else [0] * 24
        if isinstance(projects_by_range, dict):
            self.projects_by_range = projects_by_range
        keep = self._is_zoomed or (self._zoom_anim.state() == QVariantAnimation.State.Running)
        self._apply_range(preserve_zoom=keep)

    def set_model_tone_map(self, tone_map: dict[str, str]):
        if tone_map != self._model_tone_map:
            self._model_tone_map = dict(tone_map)
            if self.mode == "projects":
                self.update()

    def set_model_filter(self, key: str, member_keys: list[str] | None = None, label: str = ""):
        self._model_filter_key = key or ""
        self._model_filter_keys = list(member_keys) if member_keys else ([key] if key else [])
        self._model_filter_label = label or (MODEL_FULL_NAMES.get(key) or MODEL_META.get(key, (key.title(), ""))[0] if key else "")
        self._proj_scroll_anim.stop()
        self._proj_scroll_f = self._proj_scroll_target = 0.0
        self._set_hover_idx(None)
        self._rebuild_projects_view()
        self.viewport_changed.emit()
        self._trigger_reveal()

    def clear_project_selection(self):
        if self._selected_project_key:
            self._selected_project_key = ""
            self.update()

    def selected_project(self) -> dict | None:
        return next((pr for pr in self.projects if pr["name"].lower() == self._selected_project_key), None) if self._selected_project_key else None

    def _rebuild_projects_view(self):
        raw = list(self.projects_by_range.get(self.range_key) or self.projects_by_range.get("ALL") or [])
        if self._model_filter_key and self._model_filter_keys:
            mset = set(self._model_filter_keys)
            filtered = []
            for pr in raw:
                mmap = pr.get("model_map") or {}
                m_tok = sum(int(v["tokens"]) for mk, v in mmap.items() if mk in mset)
                m_cost = sum(float(v["cost"]) for mk, v in mmap.items() if mk in mset)
                if m_tok > 0 or m_cost > 0:
                    filtered.append({**pr, "view_tokens": m_tok, "view_cost": round(m_cost, 2)})
            filtered.sort(key=lambda x: (x["view_cost"], x["view_tokens"]), reverse=True)
            self.projects = filtered
        else:
            self.projects = raw
        max_sc = float(max(0, len(self.projects) - 1))
        self._proj_scroll_f = max(0.0, min(self._proj_scroll_f, max_sc))
        self._proj_scroll_target = max(0.0, min(self._proj_scroll_target, max_sc))

    def set_mode(self, mode: str):
        if mode != self.mode:
            self._zoom_anim.stop()
            self._proj_scroll_anim.stop()
            self.mode = mode
            self._proj_scroll_f = self._proj_scroll_target = 0.0
            self._smooth_hx = None
            self._set_hover_idx(None)
            if mode != "projects":
                self._selected_project_key = ""
            self._reset_viewport()
            self.viewport_changed.emit()
            self._trigger_reveal()

    def set_range(self, range_key: str):
        if range_key != self.range_key or self._is_zoomed:
            self._zoom_anim.stop()
            self.range_key = range_key
            self._apply_range(preserve_zoom=False)
            self._trigger_reveal()

    def _apply_range(self, preserve_zoom: bool = False):
        if self.range_key == "ALL" or not self.full_timeline:
            self.timeline = self.full_timeline
        else:
            days_n = {"7D": 7, "30D": 30, "90D": 90}.get(self.range_key, 9999)
            cutoff = (datetime.now().astimezone().date() - timedelta(days=days_n - 1)).strftime("%Y-%m-%d")
            filtered = [d for d in self.full_timeline if d["date"] >= cutoff]
            self.timeline = filtered or self.full_timeline[-min(len(self.full_timeline), days_n) :]
        self._rebuild_projects_view()
        if preserve_zoom and self.mode != "projects":
            if self._zoom_anim.state() == QVariantAnimation.State.Running:
                max_idx = float(max(0, self._data_len() - 1))
                self._zoom_to = (max(0.0, min(max_idx, self._zoom_to[0])), max(0.0, min(max_idx, self._zoom_to[1])))
                self._target_start, self._target_end = self._zoom_to
            else:
                self._clamp_viewport()
        else:
            self._reset_viewport()
        if self.hover_idx is not None and self.hover_idx >= self._data_len():
            self.hover_idx = None
        self.viewport_changed.emit()
        self.update()

    def active_span_text(self) -> str:
        zoom_tag = f" · {self.zoom_factor():.1f}×" if self._is_zoomed else ""
        if self.mode == "projects":
            if not self.projects:
                return f"no repos ({self._model_filter_label})" if self._model_filter_key else "no workspaces"
            tot_usd = sum(float(pr.get("view_cost", pr.get("cost", 0.0))) for pr in self.projects)
            unit = "repo" if len(self.projects) == 1 else "repos"
            mid = f" · {self._model_filter_label}" if self._model_filter_key else ""
            return f"{len(self.projects)} {unit}{mid} · {fmt_usd(tot_usd)}"
        if self.mode == "hours":
            if sum(self.hours) <= 0:
                return "24h"
            if self._is_zoomed:
                return f"{max(0, min(23, int(round(self.view_start)))):02d}:00–{max(0, min(23, int(round(self.view_end)))):02d}:59{zoom_tag}"
            peak_h = max(range(24), key=lambda h: self.hours[h])
            return f"peak {peak_h:02d}:00–{(peak_h + 1) % 24:02d}:00"
        if not self.timeline:
            return ""
        i0, i1 = max(0, min(len(self.timeline) - 1, int(round(self.view_start)))), max(0, min(len(self.timeline) - 1, int(round(self.view_end))))
        return f"{self.timeline[i0]['date']} — {self.timeline[i1]['date']}{zoom_tag}"

    def _rect(self) -> QRectF:
        return QRectF(self._pl, self._pt, max(10, self.width() - self._pl - self._pr), max(10, self.height() - self._pt - self._pb))

    def _index_to_x(self, idx: float, r: QRectF, n: int) -> float:
        return r.left() + r.width() * 0.5 if n <= 1 else r.left() + ((idx - self.view_start) / max(1e-6, self.view_end - self.view_start)) * r.width()

    def _x_to_index(self, x: float, r: QRectF, n: int) -> float:
        return 0.0 if n <= 1 else self.view_start + ((x - r.left()) / r.width()) * max(1e-6, self.view_end - self.view_start)

    def wheelEvent(self, event):
        delta = event.angleDelta()
        dy, dx = delta.y(), delta.x()
        if dy == 0 and dx == 0:
            pdelta = event.pixelDelta()
            dy, dx = pdelta.y() * 3, pdelta.x() * 3

        if self.mode == "projects":
            if dy and self.projects:
                max_vis = max(1, int((self.height() - 18) // 30))
                max_off = float(max(0, len(self.projects) - max_vis))
                if max_off > 0:
                    base = self._proj_scroll_target if self._proj_scroll_anim.state() == QVariantAnimation.State.Running else self._proj_scroll_f
                    step = max(-3.0, min(3.0, -dy / 90.0))
                    self._proj_scroll_target = max(0.0, min(max_off, base + step))
                    self._proj_scroll_anim.stop()
                    self._proj_scroll_anim.setStartValue(self._proj_scroll_f)
                    self._proj_scroll_anim.setEndValue(self._proj_scroll_target)
                    self._proj_scroll_anim.start()
            event.accept()
            return

        n = self._data_len()
        if n <= 2:
            event.ignore()
            return

        r = self._rect()
        # Horizontal wheel / Shift+Wheel pans smoothly
        if (event.modifiers() & Qt.KeyboardModifier.ShiftModifier) or (abs(dx) > abs(dy) * 1.35 and dx != 0):
            if self._is_zoomed:
                step = max(-3.0, min(3.0, -(dx if abs(dx) >= abs(dy) else dy) / 120.0))
                span = max(1.0, self.view_end - self.view_start)
                self.pan_by_index_delta(step * span * 0.22)
            event.accept()
            return

        if dy != 0:
            x = event.position().x()
            self._last_mouse_x = x
            steps = max(-2.5, min(2.5, dy / 120.0))
            anchor_ratio = max(0.0, min(1.0, (x - r.left()) / max(1.0, r.width())))
            self.zoom_by(math.pow(0.80, steps), anchor_ratio)
            event.accept()
            return
        super().wheelEvent(event)

    def mousePressEvent(self, event):
        if self.mode == "projects" and event.button() == Qt.MouseButton.LeftButton:
            pos = event.position()
            for rect, idx in self._proj_row_rects:
                if rect.contains(pos) and 0 <= idx < len(self.projects):
                    pr = self.projects[idx]
                    pk = pr["name"].lower()
                    self._selected_project_key = "" if self._selected_project_key == pk else pk
                    self.project_selected.emit(pr if self._selected_project_key else None)
                    self.update()
                    event.accept()
                    return
            if self._selected_project_key:
                self._selected_project_key = ""
                self.project_selected.emit(None)
                self.update()
            event.accept()
            return
        if event.button() == Qt.MouseButton.LeftButton and self._is_zoomed and self._rect().contains(event.position()):
            self._zoom_anim.stop()
            self._glide_timer.stop()
            self._panning = True
            self._pan_anchor_x = event.position().x()
            self._pan_start_v0, self._pan_start_v1 = self.view_start, self.view_end
            self._update_cursor()
            self.update()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if self.mode == "projects":
            pos = event.position()
            found_i = next((idx for rect, idx in self._proj_row_rects if rect.contains(pos)), None)
            self.setCursor(Qt.CursorShape.PointingHandCursor) if found_i is not None else self.unsetCursor()
            self._set_hover_idx(found_i)
            return
        n = self._data_len()
        if n <= 0:
            return
        r, x = self._rect(), event.position().x()
        self._last_mouse_x = x
        if self._panning:
            delta_idx = -((x - self._pan_anchor_x) / max(1.0, r.width())) * (self._pan_start_v1 - self._pan_start_v0)
            self.view_start, self.view_end = self._pan_start_v0 + delta_idx, self._pan_start_v1 + delta_idx
            self._clamp_viewport()
            self.viewport_changed.emit()
            self.update()
            event.accept()
            return
        if r.left() - 10 <= x <= r.right() + 10:
            idx = int(round(max(0.0, min(float(n - 1), self._x_to_index(x, r, n)))))
            self._set_hover_idx(idx)
        elif self.hover_idx is not None:
            self._set_hover_idx(None)

    def mouseReleaseEvent(self, event):
        if self._panning and event.button() == Qt.MouseButton.LeftButton:
            self._panning = False
            self._update_cursor()
            event.accept()
            return
        super().mouseReleaseEvent(event)

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self.mode != "projects" and self._is_zoomed:
            self.reset_zoom_animated()
            event.accept()
            return
        super().mouseDoubleClickEvent(event)

    def leaveEvent(self, _event):
        self._last_mouse_x = None
        if self.mode == "projects":
            self.unsetCursor()
        if not self._panning and self.hover_idx is not None:
            self._set_hover_idx(None)

    def _draw_scrollbar_indicator(self, p: QPainter, r: QRectF, n: int):
        if not self._is_zoomed or n <= 1:
            return
        max_idx = float(n - 1)
        y = self.height() - 3.0
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#17171C"))
        p.drawRoundedRect(QRectF(r.left(), y, r.width(), 2.0), 1.0, 1.0)
        t0, t1 = max(0.0, self.view_start / max_idx), min(1.0, self.view_end / max_idx)
        tw = max(24.0, (t1 - t0) * r.width())
        p.setBrush(QColor("#52525E"))
        p.drawRoundedRect(QRectF(min(r.right() - tw, r.left() + t0 * r.width()), y, tw, 2.0), 1.0, 1.0)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.TextAntialiasing)
        r = self._rect()

        if self.mode == "projects":
            self._paint_projects(p)
            p.end()
            return
        if self.mode == "hours":
            self._paint_peak_hours(p, r)
            self._draw_scrollbar_indicator(p, r, 24)
            p.end()
            return
        if not self.timeline:
            p.setPen(QColor("#52525B")); p.setFont(_chart_font("ui9"))
            p.drawText(r, Qt.AlignmentFlag.AlignCenter, "Syncing history…")
            p.end()
            return

        n = len(self.timeline)
        vis_i0, vis_i1 = max(0, int(math.floor(self.view_start))), min(n - 1, int(math.ceil(self.view_end)))
        draw_i0, draw_i1 = max(0, vis_i0 - 1), min(n - 1, vis_i1 + 1)
        vals = [d["cum_total"] if self.mode == "cumulative" else d["daily_total"] for d in self.timeline]
        # Keep cumulative Y-axis stable during pan; smoothly damp daily Y-axis on strictly visible bars
        if self.mode == "cumulative":
            y_src_max = max(vals) if vals else 1
        else:
            in_i0 = max(0, int(round(self.view_start)))
            in_i1 = min(n - 1, int(round(self.view_end)))
            y_src_max = max(vals[in_i0 : in_i1 + 1] or vals)
        y_max, ticks = self._smooth_ymax(y_src_max)
        draw_chart_grid(p, r, y_max, ticks, self._pl)
        xs = [self._index_to_x(float(i), r, n) for i in range(n)]

        moving = self._panning or (self._zoom_anim.state() == QVariantAnimation.State.Running)
        p.save()
        rt = self._reveal_t
        if self.mode == "cumulative":
            clip_w = (r.width() + 4.0) * max(0.02, rt)
            p.setClipRect(QRectF(r.left(), r.top() - 6, clip_w, r.height() + 8))
            pts = [QPointF(xs[i], r.bottom() - (vals[i] / y_max) * r.height()) for i in range(draw_i0, draw_i1 + 1)]
            draw_smooth_area(p, r, pts, draw_end_dot=(draw_i1 == n - 1 and rt >= 0.96))
        else:
            p.setClipRect(QRectF(r.left(), r.top() - 6, r.width() + 2, r.height() + 8))
            bar_w = max(3.0, min(24.0, (r.width() / max(1.0, self.view_end - self.view_start + 1.0)) * 0.58))
            vis_n = max(1, draw_i1 - draw_i0)
            for i in range(draw_i0, draw_i1 + 1):
                d = self.timeline[i]
                frac_pos = (i - draw_i0) / vis_n
                bt = max(0.0, min(1.0, (rt - frac_pos * 0.22) / 0.78)) if rt < 0.999 else 1.0
                alpha = 235 if (moving or self.hover_idx is None or self.hover_idx == i) else 75
                draw_stacked_bar(p, xs[i], r.bottom(), bar_w, (
                    (((d["daily_cache_read"] + d["daily_cache_write"]) / y_max) * r.height() * bt, QColor(148, 156, 178, alpha)),
                    ((d["daily_input"] / y_max) * r.height() * bt, QColor(98, 108, 132, alpha)),
                    ((d["daily_output"] / y_max) * r.height() * bt, QColor(216, 216, 224, alpha)),
                ))
        p.restore()

        # Fixed-stride X labels anchored to absolute data indices -> zero label jumping while panning!
        vis_span = max(1.0, self.view_end - self.view_start)
        max_labels = max(2, min(6, int(r.width() // 78)))
        raw_stride = max(1.0, vis_span / max(1, max_labels - 1))
        stride = next((s for s in (1, 2, 3, 5, 7, 10, 14, 21, 30, 60, 90) if s >= raw_stride), int(math.ceil(raw_stride)))
        first_idx = int(math.ceil(self.view_start / stride)) * stride
        idxs = [i for i in range(max(0, first_idx), min(n, vis_i1 + 1), stride)]
        if not idxs:
            idxs = [max(0, min(n - 1, int(round(self.view_start))))]
        x_labels = []
        for idx in idxs:
            ds = self.timeline[idx]["date"]
            try:
                lbl = datetime.strptime(ds, "%Y-%m-%d").strftime("%b %d")
            except ValueError:
                lbl = ds
            x_labels.append((xs[idx], lbl))
        draw_edge_safe_x_labels(p, r, x_labels, slot_w=62.0)

        tip_idx = self.hover_idx if self.hover_idx is not None else self._last_hover_idx
        if not moving and self._tip_alpha > 0.02 and tip_idx is not None and vis_i0 <= tip_idx <= vis_i1:
            d = self.timeline[tip_idx]
            hx = self._smooth_hx if (self._smooth_hx is not None and self.hover_idx is not None) else xs[tip_idx]
            if r.left() - 2 <= hx <= r.right() + 2:
                hy = r.bottom() - (vals[tip_idx] / y_max) * r.height()
                p.setPen(QPen(QColor(255, 255, 255, int(30 * self._tip_alpha)), 1, Qt.PenStyle.DashLine))
                p.drawLine(QPointF(hx, r.top()), QPointF(hx, r.bottom()))
                if self.mode == "cumulative":
                    p.save(); p.setOpacity(self._tip_alpha)
                    p.setBrush(QColor("#FAFAFA")); p.setPen(QPen(QColor("#2E2E36"), 1.5))
                    p.drawEllipse(QPointF(hx, hy), 3.2, 3.2)
                    p.restore()
                try:
                    nd = datetime.strptime(d["date"], "%Y-%m-%d").strftime("%b %d, %Y")
                except ValueError:
                    nd = d["date"]
                draw_chart_tooltip(p, r, hx, hy, [
                    (nd, QColor("#F4F4F6"), True),
                    (f"Lifetime  {fmt_compact(d['cum_total'])}  ({fmt_usd(d['cum_cost'])})", QColor("#D4D4DC"), False),
                    (f"Day       +{fmt_compact(d['daily_total'])}  ({fmt_usd(d['daily_cost'])})", QColor("#A8B1C6"), False),
                    (f"Cache     {fmt_compact(d['daily_cache_read'] + d['daily_cache_write'])}", QColor("#8A8A96"), False),
                    (f"In / Out  {fmt_compact(d['daily_input'])} / {fmt_compact(d['daily_output'])}", QColor("#63636D"), False),
                ], opacity=self._tip_alpha)

        self._draw_scrollbar_indicator(p, r, n)
        p.end()

    def _paint_projects(self, p: QPainter):
        self._proj_row_rects = []
        area = QRectF(4.0, 4.0, max(40.0, self.width() - 12.0), max(40.0, self.height() - 10.0))
        if not self.projects:
            p.setPen(QColor("#52525B")); p.setFont(_chart_font("ui9"))
            msg = f"No repos used {self._model_filter_label} in this range" if self._model_filter_key else "No workspace usage in this range"
            p.drawText(area, Qt.AlignmentFlag.AlignCenter, msg)
            return

        row_h = 30.0
        max_vis = max(1, int(area.height() // row_h))
        total_n = len(self.projects)
        max_scroll = float(max(0, total_n - max_vis))
        self._proj_scroll_f = max(0.0, min(self._proj_scroll_f, max_scroll))
        scroll_px = self._proj_scroll_f * row_h

        vals = [float(pr.get("view_cost", pr.get("cost", 0.0))) for pr in self.projects]
        max_val, sum_val = max(vals, default=0.01) or 0.01, sum(vals) or 0.01

        name_font, val_font = _chart_font("ui9"), _chart_font("mono8")
        fm_name, fm_val = QFontMetrics(name_font), QFontMetrics(val_font)
        name_col_w = max(105.0, min(175.0, area.width() * 0.29))
        val_col_w = 132.0
        sb_pad = 10.0 if total_n > max_vis else 0.0
        bar_left = area.left() + name_col_w + 10.0
        bar_right = area.right() - val_col_w - 10.0 - sb_pad
        bar_max_w = max(40.0, bar_right - bar_left)

        hovered_proj: tuple[dict, QRectF] | None = None
        sel_filter_tone = self._model_tone_map.get(self._model_filter_key, "#D4D4DC")
        i_start = max(0, int(math.floor(self._proj_scroll_f)))
        i_end = min(total_n, i_start + max_vis + 2)

        p.save()
        p.setClipRect(area)
        for idx in range(i_start, i_end):
            pr = self.projects[idx]
            offset = idx - i_start
            y = area.top() + idx * row_h - scroll_px
            if y + row_h < area.top() or y > area.bottom():
                continue
            row_rect = QRectF(area.left(), y, area.width() - sb_pad, row_h - 2.0)
            self._proj_row_rects.append((row_rect, idx))

            is_hov = self.hover_idx == idx
            is_sel = bool(self._selected_project_key and pr["name"].lower() == self._selected_project_key)
            if is_sel:
                p.setPen(QPen(QColor("#2E2E3B"), 1)); p.setBrush(QColor("#15151D"))
                p.drawRoundedRect(row_rect, 4.0, 4.0)
            elif is_hov:
                p.setPen(Qt.PenStyle.NoPen); p.setBrush(QColor(20, 20, 27, int(220 * max(0.25, self._tip_alpha))))
                p.drawRoundedRect(row_rect, 4.0, 4.0)
            if is_hov:
                hovered_proj = (pr, row_rect)

            p.setFont(name_font)
            p.setPen(QColor("#FAFAFA") if (is_sel or is_hov) else QColor("#D4D4DC"))
            p.drawText(QRectF(area.left() + 6.0, y, name_col_w - 4.0, row_h - 2.0), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, fm_name.elidedText(pr["name"], Qt.TextElideMode.ElideRight, int(name_col_w)))

            bar_y = y + (row_h - 2.0) * 0.5 - 3.0
            p.setPen(Qt.PenStyle.NoPen); p.setBrush(QColor("#17171D"))
            p.drawRoundedRect(QRectF(bar_left, bar_y, bar_max_w, 6.0), 3.0, 3.0)

            v_cost = float(pr.get("view_cost", pr.get("cost", 0.0)))
            v_tok = int(pr.get("view_tokens", pr.get("tokens", 0)))
            rt = self._reveal_t
            stagger = max(0.0, min(1.0, (rt - min(offset, 8) * 0.035) / 0.72)) if rt < 0.999 else 1.0
            fill_w = min(bar_max_w, max(6.0, (v_cost / max_val) * bar_max_w)) * stagger
            fill_rect = QRectF(bar_left, bar_y, max(2.0, fill_w), 6.0)
            dimmed = bool(self._selected_project_key and not (is_hov or is_sel))

            p_models = pr.get("models") or []
            if self._model_filter_key or not p_models:
                col = QColor(sel_filter_tone if self._model_filter_key else MODEL_TONES[idx % len(MODEL_TONES)])
                if dimmed:
                    col.setAlpha(115)
                p.setBrush(col)
                p.drawRoundedRect(fill_rect, 3.0, 3.0)
            else:
                p.save()
                clip = QPainterPath(); clip.addRoundedRect(fill_rect, 3.0, 3.0); p.setClipPath(clip)
                active_m = [m for m in p_models if float(m.get("pct", 0.0)) > 0.2]
                tot_pct = sum(float(m["pct"]) for m in active_m) or 100.0
                sx = bar_left
                for m_i, m in enumerate(active_m):
                    sw = max(0.0, (bar_left + fill_w) - sx) if m_i == len(active_m) - 1 else (float(m["pct"]) / tot_pct) * fill_w
                    col = QColor(self._model_tone_map.get(str(m["key"]), MODEL_TONES[m_i % len(MODEL_TONES)]))
                    if dimmed:
                        col.setAlpha(110)
                    p.setBrush(col); p.drawRect(QRectF(sx, bar_y, max(1.0, sw), 6.0))
                    sx += sw
                p.restore()

            p.setFont(val_font)
            p.setPen(QColor("#ECECF2") if (is_sel or is_hov) else QColor("#8A8A96"))
            p.drawText(QRectF(bar_right + 8.0, y, val_col_w, row_h - 2.0), Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, fm_val.elidedText(f"{fmt_compact(v_tok)} · {fmt_usd(v_cost)}", Qt.TextElideMode.ElideLeft, int(val_col_w)))
        p.restore()

        if total_n > max_vis:
            sb_x = area.right() - 4.0
            p.setPen(Qt.PenStyle.NoPen); p.setBrush(QColor("#16161C"))
            p.drawRoundedRect(QRectF(sb_x, area.top() + 2.0, 3.0, area.height() - 4.0), 1.5, 1.5)
            th = max(20.0, (max_vis / total_n) * (area.height() - 4.0))
            ty = area.top() + 2.0 + (self._proj_scroll_f / max(1.0, max_scroll)) * ((area.height() - 4.0) - th)
            p.setBrush(QColor("#444452"))
            p.drawRoundedRect(QRectF(sb_x, ty, 3.0, th), 1.5, 1.5)

        if hovered_proj is not None and self._tip_alpha > 0.02:
            pr, r_rect = hovered_proj
            v_tok, v_cost = int(pr.get("view_tokens", pr.get("tokens", 0))), float(pr.get("view_cost", pr.get("cost", 0.0)))
            lines = [
                (f"{pr['name']} ({self._model_filter_label})" if self._model_filter_key else pr["name"], QColor("#F4F4F6"), True),
                (f"Spend     {fmt_usd(v_cost)} ({(v_cost / sum_val) * 100.0:.1f}% of view)", QColor("#D4D4DC"), False),
                (f"Tokens    {fmt_compact(v_tok)} · {pr['sessions']} sessions", QColor("#A8B1C6"), False),
            ]
            if (p_models := pr.get("models") or []) and not self._model_filter_key:
                for m_i, m in enumerate(p_models):
                    mpct = float(m.get("pct", 0.0))
                    pstr = "<1%" if 0.0 < mpct < 0.5 else f"{mpct:.0f}%"
                    prefix = "Models    " if m_i == 0 else "          "
                    lines.append((f"{prefix}{m.get('full_name') or m['name']}  {pstr}", QColor("#8A8A96"), False))
            lines.append(("Click to view Model spend for this repo", QColor("#63636D"), False))
            draw_chart_tooltip(p, area, bar_left + bar_max_w * 0.45, r_rect.center().y(), lines, opacity=self._tip_alpha)

    def _paint_peak_hours(self, p: QPainter, r: QRectF):
        tot = sum(self.hours)
        if tot <= 0:
            p.setPen(QColor("#52525B")); p.setFont(_chart_font("ui9"))
            p.drawText(r, Qt.AlignmentFlag.AlignCenter, "No hourly data yet")
            return
        vis_h0, vis_h1 = max(0, int(math.floor(self.view_start))), min(23, int(math.ceil(self.view_end)))
        draw_h0, draw_h1 = max(0, vis_h0 - 1), min(23, vis_h1 + 1)
        in_h0, in_h1 = max(0, int(round(self.view_start))), min(23, int(round(self.view_end)))
        y_max, ticks = self._smooth_ymax(max(self.hours[in_h0 : in_h1 + 1] or [1]))
        peak_h, now_h = max(range(24), key=lambda h: self.hours[h]), datetime.now().astimezone().hour
        draw_chart_grid(p, r, y_max, ticks, self._pl)

        xs = [self._index_to_x(float(h), r, 24) for h in range(24)]
        vis_span = max(1.0, self.view_end - self.view_start + 1.0)
        bar_w = max(5.0, min(24.0, (r.width() / vis_span) * 0.58))
        moving = self._panning or (self._zoom_anim.state() == QVariantAnimation.State.Running)

        p.save()
        p.setClipRect(QRectF(r.left(), r.top() - 4, r.width() + 2, r.height() + 6))
        p.setPen(Qt.PenStyle.NoPen)
        rt = self._reveal_t
        vis_hn = max(1, draw_h1 - draw_h0)
        for h in range(draw_h0, draw_h1 + 1):
            bt = max(0.0, min(1.0, (rt - ((h - draw_h0) / vis_hn) * 0.22) / 0.78)) if rt < 0.999 else 1.0
            bh = (self.hours[h] / y_max) * r.height() * bt
            if bh > 0.5:
                alpha = 235 if (moving or self.hover_idx is None or self.hover_idx == h) else 75
                col = QColor(216, 216, 224, alpha) if h == peak_h else (QColor(78, 168, 126, alpha) if h == now_h else QColor(94, 98, 114, int(alpha * 0.72)))
                p.setBrush(col)
                p.drawRoundedRect(QRectF(xs[h] - bar_w / 2.0, r.bottom() - bh, bar_w, bh), 1.6, 1.6)
        p.restore()

        step = 1 if vis_span <= 8 else (2 if vis_span <= 14 else 4)
        draw_edge_safe_x_labels(p, r, [(xs[h], f"{h:02d}h") for h in range(vis_h0, vis_h1 + 1) if h % step == 0], slot_w=36.0)

        tip_h = self.hover_idx if self.hover_idx is not None else self._last_hover_idx
        if not moving and self._tip_alpha > 0.02 and tip_h is not None and vis_h0 <= tip_h <= vis_h1:
            hx = self._smooth_hx if (self._smooth_hx is not None and self.hover_idx is not None) else xs[tip_h]
            if r.left() - 2 <= hx <= r.right() + 2:
                val = self.hours[tip_h]
                tag = "  (Peak)" if tip_h == peak_h else ("  (Now)" if tip_h == now_h else "")
                draw_chart_tooltip(p, r, hx, r.bottom() - (val / y_max) * r.height(), [
                    (f"{tip_h:02d}:00–{(tip_h + 1) % 24:02d}:00{tag}", QColor("#F4F4F6"), True),
                    (f"Tokens  {fmt_compact(val)}", QColor("#D4D4DC"), False),
                    (f"Share   {(val / tot) * 100.0:.1f}% of lifetime", QColor("#8A8A96"), False),
                ], opacity=self._tip_alpha)


# ---------------------------------------------------------------------------
# Session Inspector Popup & Turn Growth Chart
# ---------------------------------------------------------------------------
class _SessionInspectLoader(QThread):
    loaded = pyqtSignal(dict)

    def __init__(self, file_path: str, parent: QObject | None = None):
        super().__init__(parent)
        self.file_path = file_path

    def run(self):
        self.loaded.emit(inspect_session_turns(self.file_path))


class TurnGrowthChart(QWidget):
    def __init__(self):
        super().__init__()
        self.turns: list[dict] = []
        self.mode = "turn"
        self.hover_idx: int | None = None
        self._last_hover_idx: int | None = None
        self._smooth_hx: float | None = None
        self._pl, self._pr, self._pt, self._pb = 46, 16, 14, 26
        self._reveal_t = 1.0
        self._tip_alpha = 0.0
        self._reveal_anim = make_anim(self, 360, self._on_reveal_val, QEasingCurve.Type.OutQuint)
        self._tip_anim = make_anim(self, 140, self._on_tip_val, QEasingCurve.Type.OutCubic)
        self._glide_timer = QTimer(self); self._glide_timer.setInterval(16); self._glide_timer.timeout.connect(self._on_glide_tick)
        self.setMouseTracking(True)
        self.setMinimumHeight(200)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)

    def _on_reveal_val(self, val):
        self._reveal_t = float(val); self.update()

    def _on_tip_val(self, val):
        self._tip_alpha = float(val)
        if self._tip_alpha <= 0.01 and self.hover_idx is None:
            self._last_hover_idx = None; self._smooth_hx = None
        self.update()

    def _on_glide_tick(self):
        n = len(self.turns)
        if self.hover_idx is None or n <= 0:
            self._glide_timer.stop(); return
        r = self._rect()
        tx = r.left() + r.width() * 0.5 if n == 1 else r.left() + (self.hover_idx / (n - 1)) * r.width()
        if self._smooth_hx is None or abs(tx - self._smooth_hx) < 0.45:
            self._smooth_hx = tx; self._glide_timer.stop()
        else:
            self._smooth_hx += (tx - self._smooth_hx) * 0.34
        self.update()

    def _set_hover(self, idx: int | None):
        if idx == self.hover_idx:
            return
        was_none = self.hover_idx is None
        self.hover_idx = idx
        if idx is not None:
            self._last_hover_idx = idx
            if was_none:
                self._tip_anim.stop(); self._tip_anim.setStartValue(self._tip_alpha); self._tip_anim.setEndValue(1.0); self._tip_anim.start()
            if not self._glide_timer.isActive():
                self._glide_timer.start()
        else:
            self._tip_anim.stop(); self._tip_anim.setStartValue(self._tip_alpha); self._tip_anim.setEndValue(0.0); self._tip_anim.start()
        self.update()

    def _trigger_reveal(self):
        self._reveal_anim.stop(); self._reveal_t = 0.0
        self._reveal_anim.setStartValue(0.0); self._reveal_anim.setEndValue(1.0); self._reveal_anim.start()

    def set_turns(self, turns: list[dict]):
        self.turns = turns; self._set_hover(None); self._trigger_reveal()

    def set_mode(self, mode: str):
        if mode != self.mode:
            self.mode = mode; self._trigger_reveal()

    def _rect(self) -> QRectF:
        return QRectF(self._pl, self._pt, max(10.0, self.width() - self._pl - self._pr), max(10.0, self.height() - self._pt - self._pb))

    def mouseMoveEvent(self, event):
        n = len(self.turns)
        if n <= 0:
            return
        r, x = self._rect(), event.position().x()
        if r.left() - 6 <= x <= r.right() + 6:
            idx = 0 if n == 1 else max(0, min(n - 1, int(round(((x - r.left()) / max(1.0, r.width())) * (n - 1)))))
            self._set_hover(idx)
        elif self.hover_idx is not None:
            self._set_hover(None)

    def leaveEvent(self, _event):
        if self.hover_idx is not None:
            self._set_hover(None)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.TextAntialiasing)
        r = self._rect()
        if not self.turns:
            p.setPen(QColor("#52525B")); p.setFont(_chart_font("ui9"))
            p.drawText(r, Qt.AlignmentFlag.AlignCenter, "No turn data available")
            p.end()
            return

        n = len(self.turns)
        vals = [t["total"] if self.mode == "turn" else t["cum_total"] for t in self.turns]
        y_max, ticks = nice_axis_ticks(max(vals) or 1, target_steps=4)
        peak_i = max(range(n), key=lambda i: self.turns[i]["cost"])
        draw_chart_grid(p, r, y_max, ticks, self._pl)

        xs = [r.left() + r.width() * 0.5 if n == 1 else r.left() + (i / (n - 1)) * r.width() for i in range(n)]
        sw_pen = QPen(QColor(212, 155, 84, 85), 1, Qt.PenStyle.DotLine)
        for i, t in enumerate(self.turns):
            if t.get("is_switch"):
                p.setPen(sw_pen); p.drawLine(QPointF(xs[i], r.top()), QPointF(xs[i], r.bottom()))

        rt = self._reveal_t
        if self.mode == "cumulative":
            p.save()
            p.setClipRect(QRectF(r.left(), r.top() - 6, (r.width() + 4.0) * max(0.02, rt), r.height() + 8))
            draw_smooth_area(p, r, [QPointF(xs[i], r.bottom() - (vals[i] / y_max) * r.height()) for i in range(n)])
            p.restore()
        else:
            bar_w = max(2.0, min(18.0, (r.width() / max(1, n)) * 0.62))
            denom = max(1, n - 1)
            for i, t in enumerate(self.turns):
                bt = max(0.0, min(1.0, (rt - (i / denom) * 0.22) / 0.78)) if rt < 0.999 else 1.0
                alpha = 240 if (self.hover_idx is None or self.hover_idx == i) else 70
                is_peak = i == peak_i and n > 2
                draw_stacked_bar(p, xs[i], r.bottom(), bar_w, (
                    (((t["cache_read"] + t["cache_write"]) / y_max) * r.height() * bt, QColor(212, 155, 84, alpha) if is_peak else QColor(148, 156, 178, alpha)),
                    ((t["input"] / y_max) * r.height() * bt, QColor(186, 128, 66, alpha) if is_peak else QColor(98, 108, 132, alpha)),
                    ((t["output"] / y_max) * r.height() * bt, QColor(242, 206, 150, alpha) if is_peak else QColor(216, 216, 224, alpha)),
                ), radius=1.2)

        lc = min(6, n)
        idxs = [0] if lc == 1 else sorted({int(round(i * (n - 1) / (lc - 1))) for i in range(lc)})
        draw_edge_safe_x_labels(p, r, [(xs[i], f"T{i + 1}") for i in idxs], slot_w=40.0)

        tip_i = self.hover_idx if self.hover_idx is not None else self._last_hover_idx
        if self._tip_alpha > 0.02 and tip_i is not None and 0 <= tip_i < n:
            t = self.turns[tip_i]
            hx = self._smooth_hx if (self._smooth_hx is not None and self.hover_idx is not None) else xs[tip_i]
            hy = r.bottom() - (vals[tip_i] / y_max) * r.height()
            p.setPen(QPen(QColor(255, 255, 255, int(34 * self._tip_alpha)), 1, Qt.PenStyle.DashLine))
            p.drawLine(QPointF(hx, r.top()), QPointF(hx, r.bottom()))
            ts_str = datetime.fromtimestamp(t["ts"]).astimezone().strftime("%m-%d %H:%M") if t.get("ts") else ""
            tag = (" · Peak" if tip_i == peak_i else "") + (" · Switch" if t.get("is_switch") else "")
            draw_chart_tooltip(p, r, hx, hy, [
                (f"Turn {t['turn']}{tag}  ({ts_str})", QColor("#F4F4F6"), True),
                (f"Model     {t['model_full']}", QColor("#C8C8D0"), False),
                (f"Turn      +{fmt_compact(t['total'])}  ({fmt_usd(t['cost'])})", QColor("#D49B54" if tip_i == peak_i else "#A8B1C6"), False),
                (f"Cumul.    {fmt_compact(t['cum_total'])}  ({fmt_usd(t['cum_cost'])})", QColor("#8A8A96"), False),
                (f"Cache     {fmt_compact(t['cache_read'] + t['cache_write'])} ({t['hit_rate']:.0f}% hit)", QColor("#8A8A96"), False),
                (f"In/Out/Th {fmt_compact(t['input'])} / {fmt_compact(t['output'])} / {fmt_compact(t['thinking'])}", QColor("#63636D"), False),
            ], opacity=self._tip_alpha)
        p.end()


class SessionInspectorDialog(FramelessDragMixin, QDialog):
    _drag_max_y = 44
    open_app_requested = pyqtSignal(dict)
    resume_cli_requested = pyqtSignal(dict)
    copy_id_requested = pyqtSignal(str, str)

    def __init__(self, session: dict, parent: QWidget | None = None):
        super().__init__(parent)
        self._init_drag()
        self.session = session
        self._closing_anim = False
        self._loader: _SessionInspectLoader | None = None
        self.setWindowFlags(Qt.WindowType.Dialog | Qt.WindowType.FramelessWindowHint)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setMinimumSize(620, 470)
        self.resize(680, 510)

        outer = QVBoxLayout(self); outer.setContentsMargins(0, 0, 0, 0)
        self.shell = QFrame(); self.shell.setObjectName("PopupShell")
        outer.addWidget(self.shell)
        lay = QVBoxLayout(self.shell); lay.setContentsMargins(0, 0, 0, 0); lay.setSpacing(0)

        hdr = QWidget(); hdr.setFixedHeight(42)
        hl = QHBoxLayout(hdr); hl.setContentsMargins(18, 0, 10, 0); hl.setSpacing(8)
        self.title_lbl = ElidedLabel(session.get("chat_name") or session.get("name") or f"Chat {session.get('id', '')[:8]}")
        self.title_lbl.setObjectName("PopupTitle")
        self.sub_lbl = QLabel(session.get("project") or session.get("id", "")[:8])
        self.sub_lbl.setObjectName("MutedMono")
        btn_close = VectorIconButton("close", "Close (Esc)", danger_hover=True); btn_close.clicked.connect(self.close)
        hl.addWidget(self.title_lbl, stretch=1); hl.addWidget(self.sub_lbl); hl.addWidget(btn_close)
        lay.addWidget(hdr); lay.addWidget(make_hline("#18181D"))

        k_row = QHBoxLayout(); k_row.setContentsMargins(0, 0, 0, 0); k_row.setSpacing(0)
        self.k_turns, self.k_peak, self.k_hit, self.k_models = KpiColumn("Turns"), KpiColumn("Peak turn"), KpiColumn("Cache hit"), KpiColumn("Models")
        for idx, c in enumerate((self.k_turns, self.k_peak, self.k_hit, self.k_models)):
            if idx:
                k_row.addWidget(make_vline("#18181D"))
            k_row.addWidget(c, stretch=1)
        lay.addLayout(k_row); lay.addWidget(make_hline("#18181D"))

        chart_wrap = QWidget()
        cl = QVBoxLayout(chart_wrap); cl.setContentsMargins(18, 12, 18, 10); cl.setSpacing(8)
        ch = QHBoxLayout()
        c_title = QLabel("Turn-by-turn growth"); c_title.setObjectName("PaneTitle")
        self.chart_hint = QLabel("loading…"); self.chart_hint.setObjectName("MutedMono")
        self.mode_seg = AnimatedSegmentedControl([("turn", "Per Turn"), ("cumulative", "Cumulative")], default_key="turn")
        self.mode_seg.id_clicked.connect(lambda i: self.chart.set_mode("turn" if i == 0 else "cumulative"))
        ch.addWidget(c_title); ch.addWidget(self.chart_hint); ch.addStretch(); ch.addWidget(self.mode_seg)
        cl.addLayout(ch)
        self.chart = TurnGrowthChart(); cl.addWidget(self.chart, stretch=1)
        lay.addWidget(chart_wrap, stretch=1); lay.addWidget(make_hline("#18181D"))

        meta_wrap = QWidget(); ml = QVBoxLayout(meta_wrap); ml.setContentsMargins(18, 10, 18, 10); ml.setSpacing(5)
        self.models_line = QLabel("Models: —"); self.models_line.setObjectName("MutedMono"); self.models_line.setWordWrap(True)
        self.switches_line = QLabel("Switches: none"); self.switches_line.setObjectName("MutedMono"); self.switches_line.setWordWrap(True)
        ml.addWidget(self.models_line); ml.addWidget(self.switches_line)
        lay.addWidget(meta_wrap); lay.addWidget(make_hline("#18181D"))

        foot = QWidget(); fl = QHBoxLayout(foot); fl.setContentsMargins(18, 9, 18, 10); fl.setSpacing(8)
        b_open = QPushButton("Open in Antigravity"); b_open.setObjectName("PopupPrimaryBtn"); b_open.setCursor(Qt.CursorShape.PointingHandCursor)
        b_open.clicked.connect(lambda: (self.open_app_requested.emit(self.session), self.close()))
        b_cli = QPushButton("Resume in CLI"); b_cli.setObjectName("PopupSecBtn"); b_cli.setCursor(Qt.CursorShape.PointingHandCursor)
        b_cli.clicked.connect(lambda: (self.resume_cli_requested.emit(self.session), self.close()))
        b_copy = QPushButton("Copy ID"); b_copy.setObjectName("PopupSecBtn"); b_copy.setCursor(Qt.CursorShape.PointingHandCursor)
        b_copy.clicked.connect(lambda: self.copy_id_requested.emit(self.session.get("id", ""), "session ID copied"))
        fl.addWidget(b_open); fl.addWidget(b_cli); fl.addStretch(); fl.addWidget(b_copy)
        lay.addWidget(foot)

        self.setStyleSheet(POPUP_BASE_QSS)
        self._loader = _SessionInspectLoader(str(session.get("file_path") or ""), self)
        self._loader.loaded.connect(self._on_loaded)
        self._loader.start()

    def _on_loaded(self, data: dict):
        if data.get("error"):
            self.chart_hint.setText(data["error"])
            return
        turns = data.get("turns", [])
        n, tot, cost = len(turns), data["total_tokens"], data["total_cost"]
        self.k_turns.set_data(f"{n:,}", f"avg {fmt_compact(tot / n if n else 0)}/turn")
        if peak_c := data.get("peak_cost_turn"):
            self.k_peak.set_data(f"T{peak_c['turn']} · {fmt_usd(peak_c['cost'])}", f"{fmt_compact(peak_c['total'])} tok")
        else:
            self.k_peak.set_data("—", "")
        self.k_hit.set_data(f"{data['cache_hit_rate']:.0f}%", f"{fmt_compact(data['total_cache_read'])} read")
        m_used, sw = data.get("models_used", []), data.get("model_switches", [])
        self.k_models.set_data(f"{len(m_used)}", f"{len(sw)} switch{'es' if len(sw) != 1 else ''}")
        self.chart_hint.setText(f"{fmt_compact(tot)} · {fmt_usd(cost)} · amber = peak cost")
        self.chart.set_turns(turns)
        self.models_line.setText("Models: " + ("  ·  ".join(f"{m['name']} ({m['turns']}t · {fmt_usd(m['cost'])})" for m in m_used[:4]) if m_used else "—"))
        if sw:
            more = f" (+{len(sw) - 4} more)" if len(sw) > 4 else ""
            self.switches_line.setText("Switches: " + "  ·  ".join(f"T{x['turn']}: {x['from']} → {x['to']}" for x in sw[:4]) + more)
        else:
            self.switches_line.setText("Switches: single model throughout")

    def closeEvent(self, event):
        if self.isVisible() and not self._closing_anim and self.windowOpacity() > 0.05:
            self._closing_anim = True
            event.ignore()
            animate_window_fade(self, self.windowOpacity(), 0.0, duration=170, slide_dy=10, on_finished=self.close)
            return
        if self._loader is not None and self._loader.isRunning():
            try:
                self._loader.loaded.disconnect(self._on_loaded)
            except TypeError:
                pass
            self._loader.wait(500)
        super().closeEvent(event)


# ---------------------------------------------------------------------------
# App Icon & Main Dashboard Window
# ---------------------------------------------------------------------------
def build_app_icon() -> QIcon:
    pix = QPixmap(64, 64)
    pix.fill(Qt.GlobalColor.transparent)
    p = QPainter(pix)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setBrush(QColor("#0B0B0D")); p.setPen(QPen(QColor("#24242C"), 2))
    p.drawRoundedRect(QRectF(2, 2, 60, 60), 14, 14)
    path = QPainterPath()
    for i, (x, y) in enumerate(((32, 14), (48, 48), (40, 48), (32, 30), (24, 48), (16, 48))):
        path.moveTo(x, y) if i == 0 else path.lineTo(x, y)
    path.closeSubpath()
    p.setPen(Qt.PenStyle.NoPen); p.setBrush(QColor("#F0F0F2"))
    p.drawPath(path)
    p.end()
    return QIcon(pix)


class AntigravityMonitor(QMainWindow):
    def __init__(self, app_icon: QIcon, start_minimized: bool = False):
        super().__init__()
        self.app_icon = app_icon
        self._start_minimized = start_minimized
        self._really_quitting = self._tray_tip_shown = False

        self.setWindowTitle("Antigravity")
        self.setWindowIcon(app_icon)
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.Window)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setMinimumSize(820, 560)
        self.resize(1100, 700)

        self.summary: dict | None = None
        self.quotas: dict[str, dict] = {}
        self.account_count = 0
        self.cached_agy_bin = ""
        self._snap_dirty = False
        self._tick_count = 0
        self._hud_pos: tuple[int, int] | None = None

        self._bucket_baseline: dict[tuple[str, str, str], tuple[float, bool]] = {}
        self._low_warned: set[tuple[str, str, str]] = set()
        self._quota_history: dict[tuple[str, str], list[tuple[float, float]]] = defaultdict(list)
        self._last_alert_mono = self._reset_banner_until = self._status_flash_until = 0.0
        self._status_flash_text = ""
        self._pulse_active = self._pulse_phase = self._is_temp_topmost = False
        self._pulse_color = "#4EA87E"
        self._repeat_chimes_left = 0

        self._inspector_dlg: SessionInspectorDialog | None = None
        self._selected_project: dict | None = None
        self._selected_model_key = ""
        self._selected_model_members: list[str] = []
        self._snap_save_lock = threading.Lock()
        self._snap_saving = False

        self._stop_event = threading.Event()
        self._tok_force = threading.Event()
        self._quota_wake = threading.Event()
        self._quota_now = threading.Event()
        self._tok_engine: LiveTokenEngine | None = None
        self._quota_engine: LiveQuotaEngine | None = None
        self._hud: FloatingHud | None = None

        self._build_ui()
        self._setup_tray()
        self._apply_base_styles()
        self._apply_shell_frame()
        self._bind_shortcuts()
        self._load_snapshot()

        self._resizer = FramelessEdgeResizer(self)
        if (app := QApplication.instance()) is not None:
            app.installEventFilter(self._resizer)

        self.clock = QTimer(self); self.clock.timeout.connect(self._on_second_tick); self.clock.start(1000)
        self._pulse_anim = QVariantAnimation(self)
        self._pulse_anim.setDuration(1100)
        self._pulse_anim.setStartValue(0.0)
        self._pulse_anim.setEndValue(2.0 * math.pi)
        self._pulse_anim.setLoopCount(-1)
        self._pulse_anim.valueChanged.connect(self._on_pulse_step)
        self._banner_anim = QPropertyAnimation(self.alert_banner, b"maximumHeight", self)
        self._chime_repeat_timer = QTimer(self); self._chime_repeat_timer.timeout.connect(self._on_repeat_chime)
        # Let the main window complete its first paint frame before starting background I/O & CLI polling
        QTimer.singleShot(120, self._start_token_engine)
        QTimer.singleShot(350, self._start_quota_engine)

    def _setup_tray(self):
        self.tray = QSystemTrayIcon(self.app_icon, self)
        self.tray.setToolTip("Antigravity")
        menu = AnimatedMenu()
        for label, cb in (("Open Dashboard", self._bring_to_front), ("Floating Mini HUD", self._enter_hud_mode)):
            act = QAction(label, self); act.triggered.connect(cb); menu.addAction(act)
        menu.addSeparator()
        if sys.platform == "win32":
            self.act_startup = QAction("Launch on Windows Startup", self)
            self.act_startup.setCheckable(True); self.act_startup.setChecked(is_windows_startup_enabled())
            self.act_startup.toggled.connect(self._on_startup_toggled)
            menu.addAction(self.act_startup)
        for label, cb in (("Export CSV…", self._export_csv), ("Export JSON…", self._export_json)):
            act = QAction(label, self); act.triggered.connect(cb); menu.addAction(act)
        menu.addSeparator()
        act_quit = QAction("Quit", self); act_quit.triggered.connect(self._quit_app); menu.addAction(act_quit)
        self.tray.setContextMenu(menu)
        self.tray.activated.connect(lambda r: self._bring_to_front() if r in (QSystemTrayIcon.ActivationReason.Trigger, QSystemTrayIcon.ActivationReason.DoubleClick) else None)
        self.tray.messageClicked.connect(self._bring_to_front)
        self.tray.show()

    def _on_startup_toggled(self, checked: bool):
        if not set_windows_startup(checked) and hasattr(self, "act_startup"):
            self.act_startup.blockSignals(True); self.act_startup.setChecked(is_windows_startup_enabled()); self.act_startup.blockSignals(False)

    def _ensure_hud(self) -> FloatingHud:
        if self._hud is None:
            self._hud = FloatingHud()
            self._hud.expand_requested.connect(self._exit_hud_mode)
            self._hud.hide_requested.connect(self._hide_hud_animated)
            self._hud.refresh_requested.connect(self._force_refresh)
            self._hud.quit_requested.connect(self._quit_app)
            self._hud.position_changed.connect(self._on_hud_moved)
        return self._hud

    def _start_token_engine(self):
        if self._stop_event.is_set() or self._tok_engine is not None:
            return
        self._tok_engine = LiveTokenEngine(self._stop_event, self._tok_force)
        self._tok_engine.summary_ready.connect(self._on_summary_ready)
        self._tok_engine.start(QThread.Priority.LowPriority)

    def _start_quota_engine(self):
        if self._stop_event.is_set() or self._quota_engine is not None:
            return
        self._quota_engine = LiveQuotaEngine(self._stop_event, self._quota_wake, self._quota_now, self.cached_agy_bin)
        self._quota_engine.quota_updated.connect(self._on_quota_updated)
        self._quota_engine.bin_resolved.connect(self._on_bin_resolved)
        self._quota_engine.models_discovered.connect(self._on_models_discovered)
        self._quota_engine.start(QThread.Priority.LowPriority)

    def _build_ui(self):
        outer = QWidget(); outer.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setCentralWidget(outer)
        outer_lay = QVBoxLayout(outer); outer_lay.setContentsMargins(0, 0, 0, 0)
        self.shell = QFrame(); self.shell.setObjectName("WindowShell")
        outer_lay.addWidget(self.shell)
        shell_lay = QVBoxLayout(self.shell); shell_lay.setContentsMargins(0, 0, 0, 0); shell_lay.setSpacing(0)

        # Title bar
        self.header = DragHeader(self); self.header.setFixedHeight(42)
        top = QHBoxLayout(self.header); top.setContentsMargins(18, 0, 10, 0); top.setSpacing(8)
        title = QLabel("Antigravity"); title.setObjectName("AppTitle")
        self.status_lbl = ElidedLabel(""); self.status_lbl.setObjectName("HeaderClock")
        self.speed_lbl = QLabel(""); self.speed_lbl.setObjectName("SpeedText"); self.speed_lbl.setVisible(False)
        top.addWidget(BrandMark()); top.addWidget(title); top.addSpacing(4); top.addWidget(self.status_lbl, stretch=1); top.addWidget(self.speed_lbl)

        self.hud_btn = VectorIconButton("hud", "Floating Mini HUD (Ctrl+H)"); self.hud_btn.clicked.connect(self._enter_hud_mode)
        self.export_btn = VectorIconButton("export", "Export CSV / JSON (Ctrl+E)"); self.export_btn.clicked.connect(self._show_export_menu)
        self.bell_btn = VectorIconButton("bell", "Quota alert sounds: ON (Ctrl+M)", checkable=True); self.bell_btn.setChecked(True); self.bell_btn.toggled.connect(self._on_alert_toggled)
        self.refresh_btn = VectorIconButton("refresh", "Refresh (F5)"); self.refresh_btn.clicked.connect(self._force_refresh)
        btn_min = VectorIconButton("min", "Minimize"); btn_min.clicked.connect(self._minimize_animated)
        self.btn_max = VectorIconButton("max", "Maximize"); self.btn_max.clicked.connect(self._toggle_max)
        btn_close = VectorIconButton("close", "Hide to System Tray (Ctrl+Q to quit)", danger_hover=True); btn_close.clicked.connect(self.close)

        for w in (self.hud_btn, self.export_btn, self.bell_btn, self.refresh_btn):
            top.addWidget(w)
        top.addSpacing(4); top.addWidget(make_vline("#1C1C22", height=13)); top.addSpacing(4)
        for w in (btn_min, self.btn_max, btn_close):
            top.addWidget(w)
        shell_lay.addWidget(self.header); shell_lay.addWidget(make_hline("#18181D"))

        # Inline alert banner
        self.alert_banner = QFrame(); self.alert_banner.setObjectName("AlertBanner"); self.alert_banner.setVisible(False)
        ab_lay = QHBoxLayout(self.alert_banner); ab_lay.setContentsMargins(20, 8, 16, 8); ab_lay.setSpacing(10)
        self.ab_dot = QFrame(); self.ab_dot.setFixedSize(5, 5); self.ab_dot.setStyleSheet("background-color: #4EA87E; border-radius: 2px; border: none;")
        self.alert_banner_lbl = QLabel(""); self.alert_banner_lbl.setObjectName("AlertBannerText")
        ab_dismiss = QPushButton("Dismiss"); ab_dismiss.setObjectName("AlertDismissBtn"); ab_dismiss.setCursor(Qt.CursorShape.PointingHandCursor); ab_dismiss.clicked.connect(self._dismiss_alert)
        ab_lay.addWidget(self.ab_dot); ab_lay.addWidget(self.alert_banner_lbl, stretch=1); ab_lay.addWidget(ab_dismiss)
        shell_lay.addWidget(self.alert_banner)

        # KPI strip
        kpi_row = QHBoxLayout(); kpi_row.setContentsMargins(0, 0, 0, 0); kpi_row.setSpacing(0)
        self.kpi_total, self.kpi_usd, self.kpi_cache, self.kpi_input, self.kpi_output = (
            KpiColumn("Lifetime tokens"), KpiColumn("Estimated value"), KpiColumn("Cache"), KpiColumn("Input"), KpiColumn("Output"),
        )
        for idx, col in enumerate((self.kpi_total, self.kpi_usd, self.kpi_cache, self.kpi_input, self.kpi_output)):
            if idx:
                kpi_row.addWidget(make_vline("#18181D"))
            kpi_row.addWidget(col, stretch=1)
        shell_lay.addLayout(kpi_row); shell_lay.addWidget(make_hline("#18181D"))

        # Quota strip
        q_row = QHBoxLayout(); q_row.setContentsMargins(0, 0, 0, 0); q_row.setSpacing(0)
        self.tile_gemini, self.tile_claude = QuotaPane("Gemini"), QuotaPane("Claude & GPT")
        self.tile_gemini.countdown_reached.connect(self._on_countdown_reached)
        self.tile_claude.countdown_reached.connect(self._on_countdown_reached)
        q_row.addWidget(self.tile_gemini, stretch=1); q_row.addWidget(make_vline("#18181D")); q_row.addWidget(self.tile_claude, stretch=1)
        shell_lay.addLayout(q_row); shell_lay.addWidget(make_hline("#18181D"))

        # Breakdown strip
        b_row = QHBoxLayout(); b_row.setContentsMargins(0, 0, 0, 0); b_row.setSpacing(0)
        self.model_share_card = ModelSharePane()
        self.model_share_card.model_clicked.connect(self._on_model_spend_clicked)
        self.model_share_card.scope_clear_requested.connect(self._on_model_scope_cleared)
        self.thinking_card = ThinkingSplitPane()
        b_row.addWidget(self.model_share_card, stretch=13); b_row.addWidget(make_vline("#18181D")); b_row.addWidget(self.thinking_card, stretch=7)
        shell_lay.addLayout(b_row); shell_lay.addWidget(make_hline("#18181D"))

        # Split workspace (Usage graph | Top sessions)
        bottom = QHBoxLayout(); bottom.setContentsMargins(0, 0, 0, 0); bottom.setSpacing(0)
        graph_pane = QWidget()
        gl = QVBoxLayout(graph_pane); gl.setContentsMargins(20, 15, 18, 14); gl.setSpacing(10)
        gh = QHBoxLayout(); gh.setSpacing(10)
        g_title = QLabel("Usage"); g_title.setObjectName("PaneTitle"); g_title.setMinimumHeight(18)
        self.graph_meta = ElidedLabel(""); self.graph_meta.setObjectName("MutedMono"); self.graph_meta.setMinimumHeight(16)

        self.range_box = AnimatedSegmentedControl([("7D", "7D"), ("30D", "30D"), ("90D", "90D"), ("ALL", "ALL")], default_key="ALL", small=True)
        self.range_box.id_clicked.connect(self._on_range_clicked)

        self.mode_box = AnimatedSegmentedControl(
            [("cumulative", "Lifetime"), ("daily", "Daily"), ("hours", "Hours"), ("projects", "Projects")],
            default_key="cumulative",
            small=False,
        )
        self.mode_box.id_clicked.connect(self._on_mode_clicked)

        gh.addWidget(g_title); gh.addWidget(self.graph_meta, stretch=1); gh.addWidget(self.range_box); gh.addWidget(make_vline("#1C1C22", height=11)); gh.addWidget(self.mode_box)
        gl.addLayout(gh)

        self.graph = TokenGraph()
        self.graph.viewport_changed.connect(self._on_graph_viewport_changed)
        self.graph.project_selected.connect(self._on_project_selected)
        gl.addWidget(self.graph, stretch=1)

        self.top_sessions_card = TopSessionsPanel()
        self.top_sessions_card.session_clicked.connect(self._on_session_clicked)
        self.top_sessions_card.session_inspect_requested.connect(self._on_session_inspect_requested)
        self.top_sessions_card.session_cli_requested.connect(self._on_session_cli_requested)
        self.top_sessions_card.session_workspace_requested.connect(self._on_session_workspace_requested)
        self.top_sessions_card.session_brain_requested.connect(self._on_session_brain_requested)
        self.top_sessions_card.copy_text_requested.connect(self._on_copy_text)
        self.top_sessions_card.view_state_changed.connect(self._on_sessions_view_changed)

        bottom.addWidget(graph_pane, stretch=13); bottom.addWidget(make_vline("#18181D")); bottom.addWidget(self.top_sessions_card, stretch=7)
        shell_lay.addLayout(bottom, stretch=1)

    def _apply_base_styles(self):
        self.setStyleSheet(
            f"""
            QWidget {{ font-family: {UI_FONT_CSS}; color: #F0F0F2; }}
            QLabel {{ background: transparent; border: none; }}
            QLabel#AppTitle {{ font-size: 12.5px; font-weight: 600; letter-spacing: -0.1px; color: #EBEBF0; }}
            QLabel#HeaderClock {{ font-size: 10.5px; color: #52525C; font-family: {MONO_FONT_CSS}; }}
            QLabel#SpeedText {{ font-size: 10px; color: #A8B1C6; font-family: {MONO_FONT_CSS}; }}
            QLabel#FieldLabel {{ font-size: 11px; font-weight: 500; color: #6E6E78; }}
            QLabel#ScopeTag {{ font-size: 10.5px; font-weight: 500; color: #D4D4DC; }}
            QPushButton#ScopeClearBtn {{ background: transparent; color: #63636D; border: 1px solid #22222B; border-radius: 4px; font-size: 10px; padding: 0px; }}
            QPushButton#ScopeClearBtn:hover {{ background-color: #1A1A22; color: #F4F4F6; border-color: #363646; }}
            QLabel#PaneTitle {{ font-size: 12.5px; font-weight: 600; color: #E4E4E8; }}
            QLabel#KpiValue {{ font-size: 22px; font-weight: 600; letter-spacing: -0.6px; color: #F4F4F6; }}
            QLabel#QuotaPct {{ font-size: 14px; font-weight: 600; font-family: {MONO_FONT_CSS}; }}
            QLabel#MutedMono {{ font-size: 10px; color: #5A5A64; font-family: {MONO_FONT_CSS}; }}
            QLabel#SessionName {{ font-size: 11.5px; font-weight: 500; color: #E4E4E8; }}
            QLabel#SessionVal {{ font-size: 10.5px; font-weight: 500; color: #C8C8D0; font-family: {MONO_FONT_CSS}; }}
            QLabel#SessionAi {{ font-size: 10px; color: #7C7C88; }}
            QLabel#SessionMeta {{ font-size: 9.5px; color: #555560; font-family: {MONO_FONT_CSS}; }}
            QFrame#SessionRow {{ background-color: transparent; border: none; border-radius: 5px; }}
            QScrollArea#SessionsScroll, QWidget#SessionsContainer {{ background: transparent; border: none; }}
            QPushButton#LoadMoreBtn {{ background-color: #101014; color: #8A8A96; border: 1px solid #1C1C23; border-radius: 5px; padding: 5px 10px; font-family: {MONO_FONT_CSS}; font-size: 10px; font-weight: 500; }}
            QPushButton#LoadMoreBtn:hover {{ background-color: #16161C; border-color: #2A2A35; color: #E4E4E8; }}
            QPushButton#LoadMoreBtn:pressed {{ background-color: #1B1B23; }}
            QPushButton#SessionCtrlBtn {{ background: transparent; color: #6E6E7A; border: 1px solid #1C1C23; border-radius: 4px; padding: 2px 7px; font-family: {MONO_FONT_CSS}; font-size: 9.5px; font-weight: 500; }}
            QPushButton#SessionCtrlBtn:hover {{ background-color: #15151B; border-color: #2A2A35; color: #D4D4DC; }}
            QPushButton#SessionCtrlBtnActive {{ background-color: #17171F; color: #EBEBF0; border: 1px solid #343442; border-radius: 4px; padding: 2px 7px; font-family: {MONO_FONT_CSS}; font-size: 9.5px; font-weight: 500; }}
            QPushButton#SessionCtrlBtnActive:hover {{ background-color: #1E1E28; border-color: #464658; }}
            QFrame#AlertBanner {{ background-color: #101915; border-bottom: 1px solid #1E352B; }}
            QLabel#AlertBannerText {{ font-size: 11.5px; font-weight: 500; color: #C6EBD8; }}
            QPushButton#AlertDismissBtn {{ background: transparent; color: #A1A1AA; border: 1px solid #2A2A32; border-radius: 4px; padding: 2px 9px; font-size: 10px; font-weight: 500; }}
            QPushButton#AlertDismissBtn:hover {{ background-color: #1A1A20; color: #F4F4F6; }}
            QPushButton#SegTabBtn, QPushButton#SegTabSmall {{ background: transparent; color: #5A5A64; border: none; border-radius: 4px; font-weight: 500; }}
            QPushButton#SegTabBtn {{ padding: 3px 7px; font-size: 10.5px; }}
            QPushButton#SegTabSmall {{ padding: 3px 5px; font-size: 9.5px; font-family: {MONO_FONT_CSS}; }}
            QPushButton#SegTabBtn:hover, QPushButton#SegTabSmall:hover {{ color: #C8C8D0; }}
            QPushButton#SegTabBtn:checked, QPushButton#SegTabSmall:checked {{ background: transparent; color: #F4F4F6; }}
            QPushButton#IconAction, QPushButton#IconActionDanger {{ background: transparent; border: none; border-radius: 5px; }}
            QPushButton#IconAction:hover {{ background-color: #16161B; }}
            QPushButton#IconActionDanger:hover {{ background-color: rgba(201, 104, 112, 0.16); }}
            """ + SLIM_SCROLLBAR_QSS
        )

    def _apply_shell_frame(self, border_col: str | None = None):
        rad = 0 if self.isMaximized() else 10
        col = border_col or "#202026"
        self.shell.setStyleSheet(f"QFrame#WindowShell {{ background-color: #0B0B0D; border: 1px solid {col}; border-radius: {rad}px; }}")

    def _bind_shortcuts(self):
        for seq, cb in (
            ("F5", self._force_refresh), ("Ctrl+R", self._force_refresh), ("Ctrl+M", self.bell_btn.toggle),
            ("Ctrl+H", self._toggle_hud_mode), ("Ctrl+E", self._show_export_menu), ("Ctrl+0", self._reset_graph_zoom),
            ("Escape", self._dismiss_alert), ("Ctrl+Q", self._quit_app),
        ):
            QShortcut(QKeySequence(seq), self, activated=cb)

    # ---- Graph & Sync Handlers ----
    def _on_graph_viewport_changed(self):
        txt = self.graph.active_span_text()
        if txt != self.graph_meta.text():
            self.graph_meta.setText(txt)

    def _reset_graph_zoom(self):
        self.graph.reset_zoom_animated()

    def _on_mode_clicked(self, idx: int):
        mode = ("cumulative", "daily", "hours", "projects")[idx]
        if mode != "projects":
            self._selected_project = None
            self._selected_model_key, self._selected_model_members = "", []
            self.graph.set_model_filter("", [])
        self.graph.set_mode(mode)
        self.range_box.setVisible(mode != "hours")
        self.graph_meta.setText(self.graph.active_span_text())
        self._sync_model_spend_view()
        self._snap_dirty = True

    def _on_sessions_view_changed(self):
        self._snap_dirty = True

    def _on_range_clicked(self, idx: int):
        rk = ("7D", "30D", "90D", "ALL")[idx]
        self.graph.set_range(rk)
        if self._selected_project is not None:
            self._selected_project = self.graph.selected_project()
        self.graph_meta.setText(self.graph.active_span_text())
        self._sync_model_spend_view()
        self._snap_dirty = True

    def _on_project_selected(self, proj: dict | None):
        self._selected_project = proj
        self._sync_model_spend_view()

    def _on_model_spend_clicked(self, key: str, member_keys: list):
        self._selected_model_key, self._selected_model_members = key, list(member_keys)
        if key:
            if self.graph.mode != "projects":
                self.mode_box.set_active_key("projects", animate=True)
                self.graph.set_mode("projects")
                self.range_box.setVisible(True)
            self.graph.set_model_filter(key, member_keys, self.model_share_card.label_for(key))
        else:
            self.graph.set_model_filter("", [])
        self.graph_meta.setText(self.graph.active_span_text())
        self._sync_model_spend_view()

    def _on_model_scope_cleared(self):
        self._selected_project = None
        self._selected_model_key, self._selected_model_members = "", []
        self.graph.clear_project_selection()
        self.graph.set_model_filter("", [])
        self.graph_meta.setText(self.graph.active_span_text())
        self._sync_model_spend_view()

    def _sync_model_spend_view(self):
        s = self.summary
        if not s:
            return
        burn_tok, burn_usd = float(s.get("burn_30m_tok_per_min", 0.0)), float(s.get("burn_30m_usd_per_hr", 0.0))
        rk = self.graph.range_key
        by_range = s.get("models_by_range") or {}
        base_models = by_range.get(rk) if (self.graph.mode != "hours" and rk in by_range) else s.get("models", [])
        active_proj = self._selected_project if self.graph.mode == "projects" else None

        if active_proj is not None:
            p_name = active_proj.get("name", "")
            self.model_share_card.set_data(
                active_proj.get("models") or [], burn_tok, burn_usd,
                scope_label=f"{p_name} ({rk})" if rk != "ALL" else p_name,
                show_clear=bool(self._selected_project is not None or self._selected_model_key),
                selected_model=self._selected_model_key,
                right_override=f"{fmt_compact(int(active_proj.get('tokens', 0)))} · {fmt_usd(float(active_proj.get('cost', 0.0)))}",
            )
        else:
            scope_parts = ([rk] if (rk != "ALL" and self.graph.mode != "hours") else []) + (
                [self.model_share_card.label_for(self._selected_model_key)] if self._selected_model_key else []
            )
            self.model_share_card.set_data(
                base_models or [], burn_tok, burn_usd,
                scope_label=" · ".join(scope_parts), show_clear=bool(self._selected_model_key),
                selected_model=self._selected_model_key, right_override="",
            )
            self.graph.set_model_tone_map(self.model_share_card.tone_map())

    # ---- HUD & Export ----
    def _toggle_hud_mode(self):
        if self._hud is not None and self._hud.isVisible():
            self._exit_hud_mode()
        else:
            self._enter_hud_mode()

    def _hide_hud_animated(self, on_done=None):
        hud = self._hud
        if hud is None or not hud.isVisible():
            if callable(on_done):
                on_done()
            return
        orig_pos = hud.pos()

        def _finish():
            hud.hide()
            hud.move(orig_pos)
            hud.setWindowOpacity(1.0)
            if callable(on_done):
                on_done()

        animate_window_fade(hud, hud.windowOpacity(), 0.0, duration=165, slide_dy=8, on_finished=_finish)

    def _enter_hud_mode(self):
        hud = self._ensure_hud()
        self._update_hud_text(force=True)
        hud.adjustSize()
        if self._hud_pos is not None and self._is_point_on_screen(*self._hud_pos):
            hud.move(*self._hud_pos)
        elif (screen := QApplication.primaryScreen()) is not None:
            ag = screen.availableGeometry()
            hud.move(ag.right() - hud.width() - 18, ag.bottom() - hud.height() - 18)

        if self.isVisible():
            orig_pos = self.pos()

            def _after_main_out():
                self.hide()
                self.move(orig_pos)
                self.setWindowOpacity(1.0)

            animate_window_fade(self, self.windowOpacity(), 0.0, duration=170, slide_dy=8, on_finished=_after_main_out)

        hud.show()
        hud.raise_()
        animate_window_fade(hud, 0.0, 1.0, duration=220, slide_dy=8)

    def _exit_hud_mode(self):
        self._hide_hud_animated()
        self._bring_to_front()

    def _on_hud_moved(self, x: int, y: int):
        self._hud_pos = (x, y)
        self._snap_dirty = True

    def _update_hud_text(self, force: bool = False):
        if self._hud is None or (not force and not self._hud.isVisible()):
            return
        q_list = list(self.quotas.values())
        gw, gr, _, _ = self._aggregate_group(q_list, "gemini") if q_list else (None, None, None, False)
        cw, cr, _, _ = self._aggregate_group(q_list, "claude") if q_list else (None, None, None, False)
        self._hud.update_hud_metrics(
            gw, fmt_countdown(gr, compact=True) if gr else "",
            cw, fmt_countdown(cr, compact=True) if cr else "",
            self.summary.get("today_cost", 0.0) if self.summary else 0.0,
            float(self.summary.get("live_tok_per_min", 0.0)) if self.summary else 0.0,
        )

    def _show_export_menu(self):
        menu = AnimatedMenu(parent=self)
        act_csv = menu.addAction("Export Daily History (.csv)")
        act_json = menu.addAction("Export Full Report (.json)")
        chosen = menu.exec(self.export_btn.mapToGlobal(self.export_btn.rect().bottomLeft()))
        if chosen == act_csv:
            self._export_csv()
        elif chosen == act_json:
            self._export_json()

    def _export_csv(self):
        if not self.summary or not self.summary.get("timeline"):
            return
        path, _ = QFileDialog.getSaveFileName(self, "Export Daily Usage CSV", str(Path.home() / f"antigravity_usage_{datetime.now():%Y-%m-%d}.csv"), "CSV Files (*.csv)")
        if not path:
            return
        try:
            with open(path, "w", newline="", encoding="utf-8") as fh:
                writer = csv.writer(fh)
                writer.writerow(["date", "daily_tokens", "cumulative_tokens", "input_tokens", "cache_read_tokens", "cache_write_tokens", "output_tokens", "thinking_tokens", "daily_usd", "cumulative_usd"])
                for r in self.summary["timeline"]:
                    writer.writerow([r["date"], r["daily_total"], r["cum_total"], r["daily_input"], r["daily_cache_read"], r["daily_cache_write"], r["daily_output"], r.get("daily_thinking", 0), f"{r['daily_cost']:.4f}", f"{r['cum_cost']:.4f}"])
            self._send_windows_notification("Export Complete", f"Saved CSV to {Path(path).name}")
        except OSError:
            pass

    def _export_json(self):
        if not self.summary:
            return
        path, _ = QFileDialog.getSaveFileName(self, "Export Full Usage Report JSON", str(Path.home() / f"antigravity_report_{datetime.now():%Y-%m-%d}.json"), "JSON Files (*.json)")
        if not path:
            return
        try:
            Path(path).write_text(json.dumps({"exported_at": datetime.now(timezone.utc).isoformat(), "accounts": self.account_count, "summary": self.summary}, indent=2), encoding="utf-8")
            self._send_windows_notification("Export Complete", f"Saved JSON report to {Path(path).name}")
        except OSError:
            pass

    # ---- Window State & Alerts ----
    @staticmethod
    def _is_point_on_screen(x: int, y: int) -> bool:
        return any(scr.availableGeometry().adjusted(-40, -40, 40, 40).contains(x, y) for scr in QApplication.screens())

    def _restore_geometry(self, geom: list):
        if not isinstance(geom, list) or len(geom) < 5:
            return
        try:
            x, y, w, h, is_max = int(geom[0]), int(geom[1]), int(geom[2]), int(geom[3]), bool(geom[4])
        except (TypeError, ValueError):
            return
        w, h = max(self.minimumWidth(), min(w, 3840)), max(self.minimumHeight(), min(h, 2160))
        target = QRect(x, y, w, h)
        if any(scr.availableGeometry().intersects(target) for scr in QApplication.screens()):
            self.setGeometry(target)
        else:
            self.resize(w, h)
        if is_max and not self._start_minimized:
            self.showMaximized()

    def _minimize_animated(self):
        if self.isMinimized() or not self.isVisible():
            return

        def _do_min():
            self.showMinimized()
            self.setWindowOpacity(1.0)

        animate_window_fade(self, self.windowOpacity(), 0.0, duration=145, on_finished=_do_min)

    def _toggle_max(self):
        self.showNormal() if self.isMaximized() else self.showMaximized()
        animate_window_fade(self, 0.86, 1.0, duration=180)

    def moveEvent(self, event):
        self._snap_dirty = True
        super().moveEvent(event)

    def resizeEvent(self, event):
        self._snap_dirty = True
        super().resizeEvent(event)

    def changeEvent(self, event):
        etype = event.type()
        if etype == QEvent.Type.WindowStateChange:
            maximized = self.isMaximized()
            self.btn_max.set_icon_name("restore" if maximized else "max")
            self.btn_max.setToolTip("Restore" if maximized else "Maximize")
            self._apply_shell_frame(self._pulse_color if (self._pulse_active and self._pulse_phase) else None)
            self._snap_dirty = True
        elif etype == QEvent.Type.ActivationChange and self.isActiveWindow():
            win32_flash_taskbar(int(self.winId()), False)
            self._chime_repeat_timer.stop()
            self._repeat_chimes_left = 0
            if self._is_temp_topmost:
                self._is_temp_topmost = False
                win32_release_topmost(int(self.winId()))
        super().changeEvent(event)

    def _force_refresh(self):
        self.refresh_btn.trigger_spin()
        self._tok_force.set(); self._quota_now.set()

    def _on_countdown_reached(self):
        self._quota_now.set()

    def _on_alert_toggled(self, checked: bool):
        self.bell_btn.setToolTip(f"Quota alert sounds: {'ON' if checked else 'OFF'} (Ctrl+M)")
        self._snap_dirty = True
        self._update_status_line()

    def _bring_to_front(self):
        if self._hud is not None and self._hud.isVisible():
            self._hide_hud_animated()
        was_hidden = not self.isVisible()
        was_min = self.isMinimized()
        if was_hidden:
            self.setWindowOpacity(0.0)
            self.show()
        if was_min:
            self.setWindowState((self.windowState() & ~Qt.WindowState.WindowMinimized) | Qt.WindowState.WindowActive)
            self.showNormal()
        self.raise_(); self.activateWindow()
        if was_hidden or was_min:
            animate_window_fade(self, 0.0, 1.0, duration=220, slide_dy=0 if self.isMaximized() else 10)
        self._is_temp_topmost = True
        win32_force_foreground(int(self.winId()), keep_topmost=True)
        QTimer.singleShot(6000, self._release_temp_topmost)

    def _release_temp_topmost(self):
        if self._is_temp_topmost:
            self._is_temp_topmost = False
            win32_release_topmost(int(self.winId()))

    def _send_windows_notification(self, title: str, message: str):
        if self.tray.isVisible():
            self.tray.showMessage(title, message, self.app_icon, 8000)

    def _start_visual_pulse(self, color: str = "#4EA87E"):
        self._pulse_color, self._pulse_active = color, True
        self._pulse_anim.stop()
        self._pulse_anim.start()

    def _stop_visual_pulse(self):
        self._pulse_active = False
        self._pulse_anim.stop()
        self._apply_shell_frame(None)

    def _on_pulse_step(self, val):
        if not self._pulse_active:
            self._pulse_anim.stop()
            return
        t = 0.5 - 0.5 * math.cos(float(val))
        hi = QColor(self._pulse_color)
        lo = QColor("#223A2F" if self._pulse_color == "#4EA87E" else "#4D371D")
        self._apply_shell_frame(lerp_color(lo, hi, t).name())

    def _on_repeat_chime(self):
        if self._repeat_chimes_left <= 0 or not self.bell_btn.isChecked() or self.isActiveWindow():
            self._chime_repeat_timer.stop()
            self._repeat_chimes_left = 0
            return
        self._repeat_chimes_left -= 1
        play_chime("reset")

    def _dismiss_alert(self):
        if self.alert_banner.isVisible():
            self._banner_anim.stop()
            try:
                self._banner_anim.finished.disconnect()
            except TypeError:
                pass
            self._banner_anim.setDuration(190)
            self._banner_anim.setEasingCurve(QEasingCurve.Type.OutCubic)
            self._banner_anim.setStartValue(self.alert_banner.height())
            self._banner_anim.setEndValue(0)
            self._banner_anim.finished.connect(lambda: self.alert_banner.setVisible(False))
            self._banner_anim.start()
        self._stop_visual_pulse()
        self._chime_repeat_timer.stop()
        self._repeat_chimes_left = 0
        win32_flash_taskbar(int(self.winId()), False)
        self._release_temp_topmost()

    def _show_banner(self, text: str, kind: str = "reset"):
        if kind == "warn":
            self.alert_banner.setStyleSheet("QFrame#AlertBanner { background-color: #19150E; border-bottom: 1px solid #3B2F1B; }")
            self.ab_dot.setStyleSheet("background-color: #D49B54; border-radius: 2px; border: none;")
            self.alert_banner_lbl.setStyleSheet("color: #F3DEC0; font-size: 11.5px; font-weight: 500;")
        else:
            self.alert_banner.setStyleSheet("")
            self.ab_dot.setStyleSheet("background-color: #4EA87E; border-radius: 2px; border: none;")
            self.alert_banner_lbl.setStyleSheet("")
        self.alert_banner_lbl.setText(text)
        self._banner_anim.stop()
        try:
            self._banner_anim.finished.disconnect()
        except TypeError:
            pass
        if not self.alert_banner.isVisible():
            self.alert_banner.setMaximumHeight(0)
            self.alert_banner.setVisible(True)
        self._banner_anim.setDuration(260)
        self._banner_anim.setEasingCurve(QEasingCurve.Type.OutQuint)
        self._banner_anim.setStartValue(self.alert_banner.maximumHeight())
        self._banner_anim.setEndValue(36)
        self._banner_anim.start()

    def _fire_reset_alert(self, reset_groups: set[str]):
        unfocused = (not self.isActiveWindow()) or self.isMinimized() or (not self.isVisible())
        group_str = " & ".join([n for k, n in (("gemini", "Gemini"), ("claude", "Claude & GPT")) if k in reset_groups]) or "Antigravity"
        self._send_windows_notification("Antigravity Quota Reset", f"{group_str} token limits have refreshed and are ready to use.")
        self._show_banner(f"{group_str} quota reset — fresh tokens available", kind="reset")
        self._start_visual_pulse("#4EA87E")
        if unfocused:
            self._bring_to_front()
            QApplication.alert(self, 0)
            win32_flash_taskbar(int(self.winId()), True)
        if self.bell_btn.isChecked():
            play_chime("reset")
            if unfocused:
                self._repeat_chimes_left = 2
                self._chime_repeat_timer.start(4000)
        QTimer.singleShot(12000, self._stop_visual_pulse)

    def _fire_low_quota_warning(self, low_items: list[tuple[str, str, float]]):
        parts = []
        for gkey, win, pct in low_items:
            parts.append(f"{'Gemini' if gkey == 'gemini' else 'Claude & GPT'} {'Weekly' if win == 'weekly' else '5h'} at {pct:.0f}%")
            (self.tile_gemini if gkey == "gemini" else self.tile_claude).flash_title("#D49B54")
        msg = f"{', '.join(parts)} — consider switching to a lighter model."
        self._send_windows_notification(f"Antigravity Low Quota (<{LOW_QUOTA_THRESHOLD:.0f}%)", msg)
        self._show_banner(f"Low quota: {msg}", kind="warn")
        self._start_visual_pulse("#D49B54")
        if self.bell_btn.isChecked():
            play_chime("warn")
        QTimer.singleShot(8000, self._stop_visual_pulse)

    def _trigger_reset_alert(self, reset_groups: set[str]):
        if "gemini" in reset_groups:
            self.tile_gemini.flash_title("#4EA87E")
        if "claude" in reset_groups:
            self.tile_claude.flash_title("#4EA87E")
        self._reset_banner_until = time.monotonic() + 10.0
        self._update_status_line()
        now_m = time.monotonic()
        if (now_m - self._last_alert_mono) >= 3.0:
            self._last_alert_mono = now_m
            self._fire_reset_alert(reset_groups)

    # ---- Snapshot Load / Async Save ----
    def _load_snapshot(self):
        snap_src = find_latest_snapshot_path()
        if snap_src is None:
            return
        try:
            snap = json.loads(snap_src.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return

        self.cached_agy_bin = str(snap.get("agy_bin", ""))
        self.account_count = int(snap.get("accounts", 0))
        self._tray_tip_shown = bool(snap.get("tray_tip_shown", False))
        if isinstance(snap.get("alerts_enabled"), bool):
            self.bell_btn.blockSignals(True); self.bell_btn.setChecked(snap["alerts_enabled"]); self.bell_btn.blockSignals(False); self.bell_btn.sync_mute_state(snap["alerts_enabled"])
            self.bell_btn.setToolTip(f"Quota alert sounds: {'ON' if snap['alerts_enabled'] else 'OFF'} (Ctrl+M)")
        if (saved_mode := snap.get("graph_mode", "cumulative")) and self.mode_box.button_for(saved_mode):
            self.mode_box.set_active_key(saved_mode, animate=False); self.graph.set_mode(saved_mode); self.range_box.setVisible(saved_mode != "hours")
        if (saved_range := snap.get("graph_range", "ALL")) and self.range_box.button_for(saved_range):
            self.range_box.set_active_key(saved_range, animate=False); self.graph.set_range(saved_range)
        if isinstance(snap.get("sessions_sort"), str):
            self.top_sessions_card.set_sort(snap["sessions_sort"], emit_change=False)
        if isinstance(snap.get("sessions_filter"), str):
            self.top_sessions_card.set_filter(snap["sessions_filter"], emit_change=False)
        if isinstance(snap.get("pinned_sessions"), list):
            self.top_sessions_card.set_pinned_ids(snap["pinned_sessions"], emit_change=False)
        if isinstance(snap.get("geometry"), list):
            self._restore_geometry(snap["geometry"])
        if isinstance(snap.get("hud_pos"), list) and len(snap["hud_pos"]) == 2:
            self._hud_pos = (int(snap["hud_pos"][0]), int(snap["hud_pos"][1]))
        if isinstance(snap.get("summary"), dict):
            self.summary = snap["summary"]; self._render_summary()
        if isinstance(snap.get("quotas"), dict):
            self.quotas = snap["quotas"]; self._render_quotas()
        self._update_status_line()

    def _build_snapshot_payload(self) -> dict:
        g = self.normalGeometry() if self.isMaximized() else self.geometry()
        compact_summary = None
        if isinstance(self.summary, dict):
            compact_summary = dict(self.summary)
            # Keep boot snapshot light & fast; full list is populated live by LiveTokenEngine
            if isinstance(compact_summary.get("top_sessions"), list) and len(compact_summary["top_sessions"]) > 40:
                pin_set = set(self.top_sessions_card.pinned_ids)
                pinned = [s for s in compact_summary["top_sessions"] if str(s.get("id", "")).strip().lower() in pin_set]
                rest = [s for s in compact_summary["top_sessions"] if str(s.get("id", "")).strip().lower() not in pin_set][:40]
                compact_summary["top_sessions"] = pinned + rest
        return {
            "agy_bin": self.cached_agy_bin, "accounts": self.account_count,
            "alerts_enabled": self.bell_btn.isChecked(), "tray_tip_shown": self._tray_tip_shown,
            "graph_mode": self.graph.mode, "graph_range": self.graph.range_key,
            "sessions_sort": self.top_sessions_card.sort_key, "sessions_filter": self.top_sessions_card.filter_key,
            "pinned_sessions": self.top_sessions_card.pinned_ids,
            "geometry": [g.x(), g.y(), g.width(), g.height(), self.isMaximized()],
            "hud_pos": list(self._hud_pos) if self._hud_pos else None,
            "summary": compact_summary, "quotas": dict(self.quotas),
        }

    @staticmethod
    def _write_snapshot_file(payload: dict):
        try:
            CACHE_DIR.mkdir(parents=True, exist_ok=True)
            tmp = SNAPSHOT_PATH.with_suffix(".tmp")
            tmp.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
            tmp.replace(SNAPSHOT_PATH)
        except OSError:
            pass

    def _save_snapshot(self, sync: bool = False):
        payload = self._build_snapshot_payload()
        if sync:
            with self._snap_save_lock:
                self._write_snapshot_file(payload)
            return
        if self._snap_saving:
            self._snap_dirty = True
            return
        self._snap_saving = True

        def _bg():
            try:
                with self._snap_save_lock:
                    self._write_snapshot_file(payload)
            finally:
                self._snap_saving = False

        threading.Thread(target=_bg, daemon=True).start()

    # ---- Live Engine Slots & Inspector ----
    def _on_bin_resolved(self, path_str: str):
        self.cached_agy_bin = path_str; self._snap_dirty = True

    def _on_models_discovered(self, _catalog: dict):
        if self.summary:
            self._sync_model_spend_view()

    def _on_summary_ready(self, summary: dict, account_count: int, increased: bool):
        self.summary, self.account_count = summary, account_count
        self._render_summary(); self._update_status_line(); self._update_hud_text()
        self._snap_dirty = True
        if increased:
            self._quota_wake.set()

    def _on_session_inspect_requested(self, session: dict):
        if self._inspector_dlg is not None:
            self._inspector_dlg.close()
        dlg = SessionInspectorDialog(session, self)
        dlg.open_app_requested.connect(self._on_session_clicked)
        dlg.resume_cli_requested.connect(self._on_session_cli_requested)
        dlg.copy_id_requested.connect(self._on_copy_text)
        geo = self.frameGeometry()
        dlg.move(geo.center().x() - dlg.width() // 2, geo.center().y() - dlg.height() // 2)
        self._inspector_dlg = dlg
        dlg.show()
        animate_window_fade(dlg, 0.0, 1.0, duration=240, slide_dy=12)

    def _inspect_quota_events(self, acc_id: str, payload: dict) -> tuple[set[str], list[tuple[str, str, float]]]:
        reset_groups: set[str] = set()
        low_warnings: list[tuple[str, str, float]] = []
        th = LOW_QUOTA_THRESHOLD
        for grp in payload.get("command", {}).get("data", {}).get("groups", []):
            gkey = "gemini" if "gemini" in grp.get("name", "").lower() else "claude"
            for b in grp.get("buckets", []):
                win, frac = b.get("window", ""), b.get("remaining_fraction")
                if not win or not isinstance(frac, (int, float)):
                    continue
                pct = float(frac) * 100.0 if frac <= 1.0 else float(frac)
                dis = bool(b.get("disabled", False))
                skey = (acc_id, gkey, win)
                prev = self._bucket_baseline.get(skey)
                self._bucket_baseline[skey] = (pct, dis)
                if th > 0.0 and pct >= th + 5.0:
                    self._low_warned.discard(skey)
                if prev is not None:
                    prev_pct, prev_dis = prev
                    if (not dis and pct >= prev_pct + 10.0) or (prev_dis and not dis and pct > 0.0):
                        reset_groups.add(gkey); self._low_warned.discard(skey)
                    elif th > 0.0 and not dis and 0.0 < pct < th and prev_pct >= th and skey not in self._low_warned:
                        self._low_warned.add(skey); low_warnings.append((gkey, win, pct))
        return reset_groups, low_warnings

    def _record_quota_sample(self, gkey: str, win: str, pct: float | None):
        if pct is None:
            return
        now_m = time.monotonic()
        hist = self._quota_history[(gkey, win)]
        if hist and pct > hist[-1][1] + 5.0:
            hist.clear()
        if not hist or (now_m - hist[-1][0]) >= 15.0 or abs(pct - hist[-1][1]) >= 0.5:
            hist.append((now_m, pct))
        while len(hist) > 2 and hist[0][0] < now_m - 2700.0:
            hist.pop(0)

    def _compute_eta_str(self, gkey: str, win: str, cur_pct: float | None) -> str:
        if cur_pct is None or cur_pct <= 0.0:
            return ""
        hist = self._quota_history.get((gkey, win), [])
        if len(hist) < 2:
            return ""
        dt_sec, dpct = hist[-1][0] - hist[0][0], hist[0][1] - hist[-1][1]
        if dt_sec < 30.0 or dpct <= 0.25:
            return ""
        pct_per_hr = (dpct / dt_sec) * 3600.0
        return fmt_eta_hours(cur_pct / pct_per_hr) if pct_per_hr > 0.01 else ""

    def _on_quota_updated(self, acc_id: str, payload: dict):
        has_groups = bool(payload.get("command", {}).get("data", {}).get("groups"))
        if has_groups:
            reset_groups, low_warnings = self._inspect_quota_events(acc_id, payload)
            if reset_groups:
                self._trigger_reset_alert(reset_groups)
            elif low_warnings:
                self._fire_low_quota_warning(low_warnings)
        if has_groups or acc_id not in self.quotas:
            self.quotas[acc_id] = payload
            self._render_quotas(); self._update_hud_text(); self._snap_dirty = True

    def _on_second_tick(self):
        self.tile_gemini.tick_countdown(); self.tile_claude.tick_countdown(); self._update_status_line()
        if self._hud is not None and self._hud.isVisible():
            self._update_hud_text()
        self._tick_count += 1
        if self._snap_dirty and (self._tick_count % 5 == 0):
            self._snap_dirty = False
            self._save_snapshot()

    def _flash_status(self, text: str, duration: float = 3.5):
        self._status_flash_text, self._status_flash_until = text, time.monotonic() + duration
        self._update_status_line()
        anim = getattr(self, "_status_anim", None)
        if anim is None:
            anim = QVariantAnimation(self)
            anim.setDuration(260)
            anim.setEasingCurve(QEasingCurve.Type.OutCubic)
            anim.valueChanged.connect(lambda v: self.status_lbl.setStyleSheet(f"color: {lerp_color(QColor('#F4F4F6'), QColor('#A8B1C6'), float(v)).name()}; background: transparent;") if time.monotonic() < self._status_flash_until else None)
            self._status_anim = anim
        anim.stop()
        anim.setStartValue(0.0)
        anim.setEndValue(1.0)
        anim.start()

    def _on_copy_text(self, text: str, msg: str):
        if text and (cb := QApplication.clipboard()) is not None:
            cb.setText(text)
            self._flash_status(msg, 2.5)

    def _on_session_clicked(self, session: dict):
        if (chat_name := session.get("chat_name") or session.get("name") or session.get("id", "")) and (cb := QApplication.clipboard()) is not None:
            cb.setText(chat_name)
        _, msg = open_session_in_antigravity_app(session, self.cached_agy_bin)
        self._flash_status(msg, 3.5)

    def _on_session_cli_requested(self, session: dict):
        self._flash_status("resumed in Antigravity CLI" if open_session_in_cli(session, self.cached_agy_bin) else "failed to launch agy CLI", 3.5)

    def _on_session_workspace_requested(self, session: dict):
        if open_folder_in_explorer(session.get("workspace_path") or ""):
            self._flash_status("opened project folder", 2.5)

    def _on_session_brain_requested(self, session: dict):
        if open_folder_in_explorer(session.get("brain_dir") or ""):
            self._flash_status("opened artifacts folder", 2.5)

    def _update_status_line(self):
        now_m = time.monotonic()
        if now_m < self._reset_banner_until:
            self.status_lbl.setStyleSheet("color: #4EA87E; background: transparent;")
            self.status_lbl.setText("quota reset")
        elif now_m < self._status_flash_until and self._status_flash_text:
            self.status_lbl.setStyleSheet("color: #A8B1C6; background: transparent;")
            self.status_lbl.setText(self._status_flash_text)
        else:
            self.status_lbl.setStyleSheet("")
            self.status_lbl.setText(datetime.now().strftime("%H:%M:%S"))

    def _render_summary(self):
        if not (s := self.summary):
            return
        cache_tot = s["cache_read"] + s["cache_write"]
        prompt_tot = s["input"] + s["cache_read"]
        hit = (s["cache_read"] / prompt_tot * 100.0) if prompt_tot else 0.0
        out_tot = s["output"]
        th_tot = min(s.get("thinking", 0), out_tot)
        th_pct = (th_tot / out_tot * 100.0) if out_tot else 0.0

        self.kpi_total.set_data(fmt_compact(s["total"]), f"{s['sessions']:,} sessions")
        usd_sub = f"7d {fmt_usd(s['last_7d_cost'])} · today {fmt_usd(s['today_cost'])}"
        self.kpi_usd.set_data(fmt_usd(s["cost"]), usd_sub)
        self.kpi_cache.set_data(fmt_compact(cache_tot), f"{hit:.0f}% hit rate")
        self.kpi_input.set_data(fmt_compact(s["input"]), f"7d {fmt_compact(s['last_7d'])}")
        self.kpi_output.set_data(fmt_compact(out_tot), f"think {th_pct:.0f}% · today {fmt_compact(s['today'])}")

        speed = float(s.get("live_tok_per_min", 0.0))
        self.speed_lbl.setVisible(speed >= 100.0)
        if speed >= 100.0:
            self.speed_lbl.setText(f"· {fmt_compact(speed)}/m")

        self.thinking_card.set_data(out_tot, th_tot)
        self.graph.set_data(s.get("timeline", []), s.get("hours", [0] * 24), s.get("projects_by_range", {}))
        if self._selected_project is not None:
            self._selected_project = self.graph.selected_project()
        self._sync_model_spend_view()
        self.graph_meta.setText(self.graph.active_span_text())
        self.top_sessions_card.set_sessions(s.get("top_sessions", []))

    @staticmethod
    def _aggregate_group(payloads: list[dict], match_key: str) -> tuple[float | None, datetime | None, float | None, bool]:
        weekly_vals, weekly_resets, five_vals, five_dis_flags = [], [], [], []
        for q in payloads:
            for grp in q.get("command", {}).get("data", {}).get("groups", []):
                is_gemini = "gemini" in grp.get("name", "").lower()
                if (match_key == "gemini") != is_gemini:
                    continue
                for b in grp.get("buckets", []):
                    win, frac = b.get("window", ""), b.get("remaining_fraction")
                    if not isinstance(frac, (int, float)):
                        continue
                    pct = float(frac) * 100.0 if frac <= 1.0 else float(frac)
                    if win == "weekly":
                        weekly_vals.append(pct)
                        if dt := parse_iso_utc(b.get("reset_time", "")):
                            weekly_resets.append(dt)
                    elif win == "5h":
                        dis = bool(b.get("disabled", False))
                        five_dis_flags.append(dis)
                        if not dis:
                            five_vals.append(pct)
        return (
            (sum(weekly_vals) / len(weekly_vals)) if weekly_vals else None,
            min(weekly_resets) if weekly_resets else None,
            (sum(five_vals) / len(five_vals)) if five_vals else None,
            bool(five_dis_flags) and all(five_dis_flags),
        )

    def _render_quotas(self):
        q_list = list(self.quotas.values())
        if not q_list:
            self.tile_gemini.set_group_data(None, None, None, False)
            self.tile_claude.set_group_data(None, None, None, False)
            return
        for key, tile in (("gemini", self.tile_gemini), ("claude", self.tile_claude)):
            w, r, f, fd = self._aggregate_group(q_list, key)
            self._record_quota_sample(key, "weekly", w)
            self._record_quota_sample(key, "5h", None if fd else f)
            tile.set_group_data(w, r, f, fd, weekly_eta=self._compute_eta_str(key, "weekly", w), five_eta="" if fd else self._compute_eta_str(key, "5h", f))

    def _quit_app(self):
        self._really_quitting = True
        self.close()

    def closeEvent(self, event):
        if not self._really_quitting and self.tray.isVisible():
            event.ignore()
            if self.isVisible() and self.windowOpacity() > 0.05:
                orig_pos = self.pos()

                def _hide_done():
                    self.hide()
                    self.move(orig_pos)
                    self.setWindowOpacity(1.0)

                animate_window_fade(self, self.windowOpacity(), 0.0, duration=170, slide_dy=0 if self.isMaximized() else 8, on_finished=_hide_done)
            else:
                self.hide()
            self._save_snapshot()
            if not self._tray_tip_shown:
                self._tray_tip_shown = True
                self._save_snapshot()
                self._send_windows_notification("Antigravity", "Running quietly in the system tray for quota alerts. Right-click the tray icon to Quit.")
            return
        self.clock.stop(); self._pulse_anim.stop(); self._chime_repeat_timer.stop(); self._stop_event.set()
        win32_flash_taskbar(int(self.winId()), False)
        if self._inspector_dlg is not None:
            self._inspector_dlg.close()
        if self._hud is not None:
            self._hud.hide()
        self.tray.hide(); self._save_snapshot(sync=True)
        for t in (self._tok_engine, self._quota_engine):
            if t is not None and t.isRunning():
                t.wait(400)
        event.accept()


def main():
    if sys.platform == "win32":
        try:
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("antigravity.monitor.release")
        except (OSError, AttributeError):
            pass
    start_minimized = "--minimized" in sys.argv[1:]
    QApplication.setHighDpiScaleFactorRoundingPolicy(Qt.HighDpiScaleFactorRoundingPolicy.PassThrough)
    app = QApplication(sys.argv)
    app.setQuitOnLastWindowClosed(False)
    app.setFont(QFont("Segoe UI", 10))
    icon = build_app_icon()
    app.setWindowIcon(icon)
    win = AntigravityMonitor(icon, start_minimized=start_minimized)
    if not start_minimized:
        win.show()
        animate_window_fade(win, 0.0, 1.0, duration=230)
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
