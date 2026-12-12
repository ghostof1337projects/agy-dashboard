from __future__ import annotations

import array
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

from PyQt6.QtCore import QEvent, QObject, QPointF, QRect, QRectF, Qt, QThread, QTimer, pyqtSignal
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
    QFileDialog,
    QFrame,
    QHBoxLayout,
    QLabel,
    QMainWindow,
    QMenu,
    QPushButton,
    QSizePolicy,
    QSystemTrayIcon,
    QVBoxLayout,
    QWidget,
)


# ---------------------------------------------------------------------------
# Paths, Startup Registry & Pricing
# ---------------------------------------------------------------------------
CACHE_DIR = Path.home() / ".cache"
ROLLUP_CACHE_PATH = CACHE_DIR / "agy_monitor_v7_cache.json"
SNAPSHOT_PATH = CACHE_DIR / "agy_monitor_v7_snap.json"
PREV_SNAPSHOT_PATH = CACHE_DIR / "agy_monitor_v6_snap.json"
STARTUP_REG_PATH = r"Software\Microsoft\Windows\CurrentVersion\Run"
STARTUP_REG_NAME = "AntigravityMonitor"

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

# USD per 1M tokens: (input, cache_read, cache_write, output)
MODEL_RATES: dict[str, tuple[float, float, float, float]] = {
    "opus": (5.00, 0.50, 6.25, 25.00),
    "sonnet": (3.00, 0.30, 3.75, 15.00),
    "carbon": (2.50, 0.25, 2.50, 15.00),
    "neon": (1.50, 0.15, 1.50, 10.00),
    "argon": (1.00, 0.10, 1.00, 6.00),
    "pro": (1.25, 0.125, 1.25, 10.00),
    "hydrogen": (0.30, 0.03, 0.30, 2.50),
    "flash": (0.30, 0.03, 0.30, 2.50),
    "gpt": (2.50, 0.25, 2.50, 10.00),
    "default": (1.50, 0.15, 1.50, 10.00),
}

# Restrained, desaturated architectural accents per model family
MODEL_META: dict[str, tuple[str, str]] = {
    "carbon": ("Carbon", "#A78BFA"),
    "neon": ("Neon", "#60A5FA"),
    "argon": ("Argon", "#7DD3FC"),
    "opus": ("Opus", "#E5A95C"),
    "sonnet": ("Sonnet", "#E0829D"),
    "hydrogen": ("Hydrogen", "#5EEAD4"),
    "flash": ("Flash", "#67E8F9"),
    "gpt": ("GPT", "#A3BE8C"),
    "pro": ("Pro", "#818CF8"),
    "default": ("Other", "#646470"),
}

MODEL_FULL_NAMES: dict[str, str] = {
    "carbon": "Gemini 4 Carbon",
    "neon": "Gemini 4 Neon",
    "hydrogen": "Gemini 4 Hydrogen",
    "argon": "Gemini 4 Argon",
    "opus": "Claude Opus 5.5",
    "sonnet": "Claude Sonnet 5.5",
    "pro": "Gemini Pro",
    "flash": "Gemini Flash",
    "gpt": "OpenAI GPT",
    "default": "Google Antigravity",
}

MODEL_REGEX = re.compile(
    r"(?:orchestrator[-_ (]*)?"
    r"(?:gemini[-_ ]?\d+(?:[.-]\d+)?[-_ ]?(?:carbon|neon|hydrogen|argon|pro|flash)(?:[-_ ]?(?:extra[-_ ]?high|high|medium|low|thinking|lite))?"
    r"|claude[-_ ]?(?:opus|sonnet|haiku)(?:[-_ ]?\d+(?:[.-]\d+)?)?(?:[-_ ]?(?:extra[-_ ]?high|high|medium|low|thinking))?"
    r"|gpt[-_ ]?\d+(?:[.-]\d+)?(?:[-_ ]?(?:mini|nano|turbo|codex|pro|high|medium|low))?"
    r"|o\d(?:[-_ ]?(?:mini|pro|high))?"
    r"|\b(?:carbon|neon|hydrogen|argon|opus|sonnet)\b)",
    re.IGNORECASE,
)

WIN_PATH_REGEX = re.compile(r"([A-Za-z]:\\(?:[^\\/:*?\"<>|\r\n]+\\){1,6}[^\\/:*?\"<>|\r\n]+)")
UNIX_PATH_REGEX = re.compile(r"(/(?:Users|home|workspace|projects|repos|src)/[^\s\"'<>|]{2,140})")
UUID_REGEX = re.compile(r"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$")

GENERIC_PATH_PARTS = frozenset(
    {
        "users",
        "home",
        "desktop",
        "documents",
        "downloads",
        "projects",
        "repos",
        "code",
        "dev",
        "src",
        "workspace",
        "workspaces",
        "appdata",
        "local",
        "roaming",
        "temp",
        "tmp",
        "x64",
        "x86",
        "release",
        "debug",
        "build",
        "dist",
        "bin",
        "lib",
        "node_modules",
        ".gemini",
        ".t3",
        "antigravity",
        "conversations",
    }
)


def classify_model(text: str) -> str:
    low = text.lower()
    for key in ("opus", "sonnet", "carbon", "neon", "hydrogen", "argon", "flash", "gpt", "pro"):
        if key in low:
            return key
    return "default"


def format_full_model_name(raw: str, model_key: str = "default") -> str:
    if not raw or not isinstance(raw, str):
        return MODEL_FULL_NAMES.get(model_key, MODEL_FULL_NAMES["default"])

    txt = raw.strip().strip("()[]\"' ")
    low = txt.lower()
    is_orch = "orchestrator" in low

    tier = ""
    if re.search(r"extra[-_ ]?high", low):
        tier = "Extra High"
    elif re.search(r"\bhigh\b|[-_]high\b", low):
        tier = "High"
    elif re.search(r"\bmedium\b|[-_]medium\b", low):
        tier = "Medium"
    elif re.search(r"\blow\b|[-_]low\b", low):
        tier = "Low"

    base = ""
    m_gem = re.search(
        r"gemini[-_ ]?(\d+(?:[.-]\d+)?)[-_ ]?(carbon|neon|hydrogen|argon|pro|flash(?:-lite)?)",
        low,
    )
    if m_gem:
        ver = m_gem.group(1).replace("-", ".")
        fam = m_gem.group(2).replace("-", " ").title()
        base = f"Gemini {ver} {fam}"
    else:
        m_cl = re.search(r"claude[-_ ]?(opus|sonnet|haiku)(?:[-_ ]?(\d+(?:[.-]\d+)?))?", low)
        if m_cl:
            fam = m_cl.group(1).title()
            ver = m_cl.group(2).replace("-", ".") if m_cl.group(2) else ""
            if ver and len(ver.replace(".", "")) > 4:
                ver = ""
            base = f"Claude {fam} {ver}".strip() if ver else MODEL_FULL_NAMES.get(model_key, f"Claude {fam}")
        else:
            m_gpt = re.search(r"gpt[-_ ]?(\d+(?:[.-]\d+)?)(?:[-_ ]?(mini|nano|turbo|codex|pro))?", low)
            if m_gpt:
                ver = m_gpt.group(1).replace("-", ".")
                sub = f" {m_gpt.group(2).title()}" if m_gpt.group(2) else ""
                base = f"GPT-{ver}{sub}"
            else:
                base = MODEL_FULL_NAMES.get(model_key, MODEL_FULL_NAMES["default"])

    if tier and tier.lower() not in base.lower():
        base = f"{base} ({tier})"
    if is_orch and not base.lower().startswith("orchestrator"):
        base = f"Orchestrator · {base}"
    return base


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


def extract_project_from_text(text: str) -> str:
    if not text:
        return ""
    for rx in (WIN_PATH_REGEX, UNIX_PATH_REGEX):
        for m in rx.findall(text):
            cleaned = m.replace("\\", "/").strip("/")
            parts = [p for p in cleaned.split("/") if p]
            if len(parts) < 2:
                continue
            if "." in parts[-1] and not parts[-1].startswith("."):
                parts = parts[:-1]
            for idx, part in enumerate(parts[:-1]):
                if part.lower() in ("projects", "repos", "code", "dev", "workspace", "workspaces", "git"):
                    cand = parts[idx + 1]
                    if cand.lower() not in GENERIC_PATH_PARTS and 2 <= len(cand) <= 42:
                        return cand
            for part in reversed(parts):
                pl = part.lower()
                if pl not in GENERIC_PATH_PARTS and ":" not in part and 2 <= len(part) <= 42:
                    return part
    return ""


def clean_chat_title(raw: str) -> str:
    if not raw or not isinstance(raw, str):
        return ""
    s = re.sub(r"\s+", " ", raw).strip().strip("\"'`#*-:> ")
    if len(s) < 3:
        return ""
    if len(s) > 90:
        s = s[:87].rstrip() + "…"
    low = s.lower()
    if UUID_REGEX.match(s):
        return ""
    if s.startswith(("{", "[", "<", "http://", "https://", "file://", "/", "\\")):
        return ""
    if re.match(r"^[A-Za-z]:[\\/]", s):
        return ""
    if any(
        bad in low
        for bad in (
            "type.googleapis.com",
            "cortex_pb",
            "antigravity_pb",
            "you are ",
            "system instruction",
            "application/json",
            "text/plain",
            "-----begin",
            "bearer ",
        )
    ):
        return ""
    if MODEL_REGEX.fullmatch(s):
        return ""
    alpha = sum(1 for ch in s if ch.isalpha())
    printable = sum(1 for ch in s if ch.isprintable())
    if alpha < 3 or printable < len(s) * 0.95:
        return ""
    if "/" not in s and "\\" not in s and " " not in s and len(s) > 28:
        return ""
    return s


# ---------------------------------------------------------------------------
# Windows Startup Registry & Native Window Attention Helpers
# ---------------------------------------------------------------------------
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
        with winreg.OpenKey(
            winreg.HKEY_CURRENT_USER,
            STARTUP_REG_PATH,
            0,
            winreg.KEY_SET_VALUE,
        ) as key:
            if enabled:
                if getattr(sys, "frozen", False):
                    cmd = f'"{Path(sys.executable).resolve()}" --minimized'
                else:
                    py_exe = Path(sys.executable)
                    pyw = py_exe.with_name("pythonw.exe")
                    runner = pyw if pyw.is_file() else py_exe
                    script = Path(sys.argv[0]).resolve()
                    cmd = f'"{runner}" "{script}" --minimized'
                winreg.SetValueEx(key, STARTUP_REG_NAME, 0, winreg.REG_SZ, cmd)
            else:
                try:
                    winreg.DeleteValue(key, STARTUP_REG_NAME)
                except FileNotFoundError:
                    pass
        return True
    except OSError:
        return False


class _FLASHWINFO(ctypes.Structure):
    _fields_ = [
        ("cbSize", wintypes.UINT),
        ("hwnd", wintypes.HWND),
        ("dwFlags", wintypes.DWORD),
        ("uCount", wintypes.UINT),
        ("dwTimeout", wintypes.DWORD),
    ]


def win32_flash_taskbar(hwnd: int, enable: bool):
    if sys.platform != "win32" or not hwnd:
        return
    try:
        user32 = ctypes.windll.user32
        info = _FLASHWINFO()
        info.cbSize = ctypes.sizeof(_FLASHWINFO)
        info.hwnd = wintypes.HWND(hwnd)
        info.dwFlags = (3 | 12) if enable else 0
        info.uCount = 0
        info.dwTimeout = 0
        user32.FlashWindowEx(ctypes.byref(info))
    except Exception:
        pass


def win32_force_foreground(hwnd: int, keep_topmost: bool = True):
    if sys.platform != "win32" or not hwnd:
        return
    try:
        user32 = ctypes.windll.user32
        kernel32 = ctypes.windll.kernel32

        SW_RESTORE, SW_SHOW = 9, 5
        HWND_TOPMOST = wintypes.HWND(-1)
        HWND_NOTOPMOST = wintypes.HWND(-2)
        SWP_NOMOVE, SWP_NOSIZE, SWP_SHOWWINDOW = 0x0002, 0x0001, 0x0040

        set_win_pos = user32.SetWindowPos
        set_win_pos.argtypes = [
            wintypes.HWND,
            wintypes.HWND,
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_int,
            wintypes.UINT,
        ]
        set_win_pos.restype = wintypes.BOOL

        if user32.IsIconic(wintypes.HWND(hwnd)):
            user32.ShowWindow(wintypes.HWND(hwnd), SW_RESTORE)
        else:
            user32.ShowWindow(wintypes.HWND(hwnd), SW_SHOW)

        set_win_pos(wintypes.HWND(hwnd), HWND_TOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_SHOWWINDOW)
        if not keep_topmost:
            set_win_pos(wintypes.HWND(hwnd), HWND_NOTOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_SHOWWINDOW)

        fg_hwnd = user32.GetForegroundWindow()
        cur_tid = kernel32.GetCurrentThreadId()
        fg_tid = user32.GetWindowThreadProcessId(fg_hwnd, None) if fg_hwnd else 0

        attached = False
        if fg_tid and fg_tid != cur_tid:
            attached = bool(user32.AttachThreadInput(fg_tid, cur_tid, True))
        try:
            user32.BringWindowToTop(wintypes.HWND(hwnd))
            user32.SetForegroundWindow(wintypes.HWND(hwnd))
        finally:
            if attached:
                user32.AttachThreadInput(fg_tid, cur_tid, False)
    except Exception:
        pass


def win32_release_topmost(hwnd: int):
    if sys.platform != "win32" or not hwnd:
        return
    try:
        user32 = ctypes.windll.user32
        set_win_pos = user32.SetWindowPos
        set_win_pos.argtypes = [
            wintypes.HWND,
            wintypes.HWND,
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_int,
            wintypes.UINT,
        ]
        set_win_pos.restype = wintypes.BOOL
        set_win_pos(wintypes.HWND(hwnd), wintypes.HWND(-2), 0, 0, 0, 0, 0x0002 | 0x0001 | 0x0010)
    except Exception:
        pass


# ---------------------------------------------------------------------------
# Synthesized Chimes (Reset = 3-Note Ascending, Low-Quota = Subtle 2-Note)
# ---------------------------------------------------------------------------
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
            t_norm = i / n
            env = (i / attack) if i < attack else math.exp(-4.8 * t_norm)
            sample = (0.80 * math.sin(w1 * i) + 0.20 * math.sin(w2 * i)) * env * gain
            mix[i0 + i] += sample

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
                    _WAV_CACHE[kind] = _synth_wav(
                        ((0.00, 0.28, 587.33, 0.24), (0.14, 0.36, 440.00, 0.22)),
                        0.55,
                    )
                else:
                    _WAV_CACHE[kind] = _synth_wav(
                        (
                            (0.00, 0.38, 659.25, 0.36),
                            (0.11, 0.40, 830.61, 0.36),
                            (0.22, 0.56, 1318.51, 0.42),
                        ),
                        0.85,
                    )
            wav_bytes = _WAV_CACHE[kind]

        if sys.platform == "win32":
            try:
                import winsound
                winsound.PlaySound(wav_bytes, winsound.SND_MEMORY)
                return
            except Exception:
                try:
                    import winsound
                    winsound.MessageBeep(winsound.MB_ICONASTERISK)
                    return
                except Exception:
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
            except Exception:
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
# Fast Protobuf Wire Decoder & Field Extractors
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


def pb_detect_model_info(fields: dict[int, list[int | bytes]], depth: int = 0) -> tuple[str, str]:
    best_key = "default"
    best_full = ""
    for vals in fields.values():
        for v in vals:
            if not isinstance(v, bytes) or len(v) < 3:
                continue
            if len(v) <= 128:
                try:
                    txt = v.decode("utf-8", errors="ignore")
                except Exception:
                    txt = ""
                m = MODEL_REGEX.search(txt)
                if m:
                    raw = m.group(0)
                    mk = classify_model(raw)
                    full = format_full_model_name(raw, mk)
                    if mk != "default" and len(full) > len(best_full):
                        best_key = mk
                        best_full = full
            if depth < 1 and 8 <= len(v) <= 4096 and not best_full:
                sub_k, sub_f = pb_detect_model_info(decode_pb(v), depth + 1)
                if sub_k != "default":
                    best_key = sub_k
                    best_full = sub_f
    if not best_full:
        best_full = MODEL_FULL_NAMES.get(best_key, MODEL_FULL_NAMES["default"])
    return best_key, best_full


def pb_extract_chat_title(buf: bytes, depth: int = 0) -> str:
    if not buf or depth > 3:
        return ""
    fields = decode_pb(buf)
    candidates: list[str] = []
    for vals in fields.values():
        for v in vals:
            if not isinstance(v, bytes) or len(v) < 4:
                continue
            if len(v) <= 400:
                try:
                    txt = v.decode("utf-8")
                    cand = clean_chat_title(txt)
                    if cand:
                        candidates.append(cand)
                        continue
                except UnicodeDecodeError:
                    pass
            if depth < 3 and len(v) <= 16384:
                sub = pb_extract_chat_title(v, depth + 1)
                if sub:
                    candidates.append(sub)
    if not candidates:
        return ""
    candidates.sort(key=lambda c: (0 if (" " in c and 6 <= len(c) <= 72) else 1, len(c)))
    return candidates[0]


# ---------------------------------------------------------------------------
# Fast Discovery, External Chat Title Index & WAL-Aware File Signatures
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


def load_external_chat_titles(accounts: list[dict]) -> dict[str, str]:
    titles: dict[str, str] = {}

    def walk_json_titles(obj):
        if isinstance(obj, dict):
            cid = (
                obj.get("conversationId")
                or obj.get("conversation_id")
                or obj.get("sessionId")
                or obj.get("session_id")
                or obj.get("threadId")
                or obj.get("cascadeId")
                or obj.get("id")
            )
            raw_t = (
                obj.get("title")
                or obj.get("chatTitle")
                or obj.get("chatName")
                or obj.get("summary")
                or obj.get("name")
            )
            if isinstance(cid, str) and isinstance(raw_t, str):
                ct = clean_chat_title(raw_t)
                if ct and len(cid) >= 8:
                    titles.setdefault(cid, ct)
            for v in obj.values():
                walk_json_titles(v)
        elif isinstance(obj, list):
            for item in obj:
                walk_json_titles(item)

    def scan_sqlite_titles(db_path: Path):
        if not db_path.is_file():
            return
        try:
            conn = sqlite3.connect(f"{db_path.resolve().as_uri()}?mode=ro", uri=True, timeout=0.25)
            conn.execute("PRAGMA query_only = ON")
        except sqlite3.Error:
            return
        try:
            cur = conn.cursor()
            tables = [r[0] for r in cur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()]
            for tbl in tables:
                tl = tbl.lower()
                if not any(k in tl for k in ("thread", "session", "conv", "chat", "itemtable", "cascade")):
                    continue
                cols = [r[1] for r in cur.execute(f'PRAGMA table_info("{tbl}")').fetchall()]
                cols_l = {c.lower(): c for c in cols}

                id_col = next(
                    (cols_l[k] for k in ("conversation_id", "conversationid", "session_id", "sessionid", "thread_id", "id") if k in cols_l),
                    None,
                )
                title_col = next(
                    (cols_l[k] for k in ("title", "chat_title", "summary", "name") if k in cols_l),
                    None,
                )
                if id_col and title_col:
                    try:
                        for rid, rtitle in cur.execute(f'SELECT "{id_col}", "{title_col}" FROM "{tbl}" LIMIT 2000'):
                            if isinstance(rid, str) and isinstance(rtitle, str):
                                ct = clean_chat_title(rtitle)
                                if ct and len(rid) >= 8:
                                    titles.setdefault(rid, ct)
                    except sqlite3.Error:
                        pass

                if "key" in cols_l and "value" in cols_l:
                    try:
                        for k, v in cur.execute(
                            f'SELECT "{cols_l["key"]}", "{cols_l["value"]}" FROM "{tbl}" '
                            "WHERE lower(key) LIKE '%conv%' OR lower(key) LIKE '%cascade%' "
                            "   OR lower(key) LIKE '%thread%' OR lower(key) LIKE '%chat%' LIMIT 200"
                        ):
                            txt = v.decode("utf-8", errors="ignore") if isinstance(v, (bytes, bytearray)) else str(v)
                            if txt.lstrip().startswith(("{", "[")):
                                try:
                                    walk_json_titles(json.loads(txt))
                                except json.JSONDecodeError:
                                    pass
                    except sqlite3.Error:
                        pass
        except sqlite3.Error:
            pass
        finally:
            try:
                conn.close()
            except sqlite3.Error:
                pass

    t3_ud = Path.home() / ".t3" / "userdata"
    if t3_ud.is_dir():
        try:
            for entry in os.scandir(t3_ud):
                if not entry.is_file(follow_symlinks=False):
                    continue
                nl = entry.name.lower()
                if nl.endswith((".db", ".sqlite", ".sqlite3")):
                    scan_sqlite_titles(Path(entry.path))
                elif nl.endswith(".json") and entry.stat().st_size <= 4_000_000:
                    try:
                        walk_json_titles(json.loads(Path(entry.path).read_text(encoding="utf-8", errors="ignore")))
                    except (OSError, json.JSONDecodeError):
                        pass
        except OSError:
            pass

    if sys.platform == "win32":
        appdata = os.environ.get("APPDATA")
        if appdata:
            scan_sqlite_titles(Path(appdata) / "Antigravity" / "User" / "globalStorage" / "state.vscdb")
    elif sys.platform == "darwin":
        scan_sqlite_titles(
            Path.home() / "Library" / "Application Support" / "Antigravity" / "User" / "globalStorage" / "state.vscdb"
        )
    else:
        scan_sqlite_titles(Path.home() / ".config" / "Antigravity" / "User" / "globalStorage" / "state.vscdb")

    for acc in accounts:
        root: Path = acc["gemini_home"]
        for rel in (root, root / "antigravity", root / "antigravity-cli", root / "antigravity-ide"):
            if not rel.is_dir():
                continue
            for name in ("conversations.json", "sessions.json", "threads.json", "index.json", "history.json"):
                fp = rel / name
                if fp.is_file():
                    try:
                        if fp.stat().st_size <= 4_000_000:
                            walk_json_titles(json.loads(fp.read_text(encoding="utf-8", errors="ignore")))
                    except (OSError, json.JSONDecodeError):
                        pass

    return titles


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
        result[p_str] = (
            fp,
            [
                st.st_mtime_ns,
                st.st_size,
                wst.st_mtime_ns if wst else 0,
                wst.st_size if wst else 0,
            ],
        )

    for p_str, (fp, st) in jsons.items():
        result[p_str] = (fp, [st.st_mtime_ns, st.st_size, 0, 0])

    return result


def walk_account_files(root: Path) -> tuple[dict[str, tuple[Path, list[int]]], set[Path]]:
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
# Sub-Second Real-Time Incremental Token Engine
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

                if tick == 0 or forced or (tick % 40 == 0):
                    accounts = discover_account_dirs()
                    self.ext_titles = load_external_chat_titles(accounts)
                    new_known: dict[str, tuple[Path, list[int]]] = {}
                    new_hot: set[Path] = set()
                    for acc in accounts:
                        files, hdirs = walk_account_files(acc["gemini_home"])
                        new_known.update(files)
                        new_hot.update(hdirs)
                    known_files = new_known
                    self.hot_dirs = new_hot
                else:
                    for d in list(self.hot_dirs):
                        known_files.update(scan_dir_entries(d))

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

                if tick == 0 or dirty or forced or (tick % 28 == 0):
                    summary = self._aggregate_all(known_files)
                    top_sig = tuple(
                        (s["id"], s["chat_name"], s["model_full"], s["tokens"])
                        for s in summary.get("top_sessions", [])
                    )
                    fp_sig = (
                        summary["total"],
                        round(summary["cost"], 4),
                        summary["sessions"],
                        len(accounts),
                        int(summary["live_tok_per_min"] // 50),
                        int(summary["burn_30m_tok_per_min"] // 50),
                        top_sig,
                    )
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

    def _aggregate_all(self, known_files: dict[str, tuple[Path, list[int]]]) -> dict:
        daily: dict[str, list[float]] = {}
        hours = [0] * 24
        models: dict[str, list[float]] = {}
        top_sessions_raw: list[dict] = []
        recent_turns: list[tuple[int, int, float]] = []

        seen_db_cids: set[str] = set()
        sessions = 0
        now_ts = int(time.time())
        cutoff_30m = now_ts - 1800

        def ingest(entry: dict, fp: Path, count_session: bool):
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

            e_models = entry.get("models")
            if isinstance(e_models, dict):
                for mk, mv in e_models.items():
                    cur = models.get(mk)
                    if cur is None:
                        models[mk] = [int(mv[0]), float(mv[1])]
                    else:
                        cur[0] += int(mv[0])
                        cur[1] += float(mv[1])

            for r in entry.get("recent", ()):
                if r[0] >= cutoff_30m:
                    recent_turns.append((int(r[0]), int(r[1]), float(r[2])))

            s_tot = sum(int(v[5]) for v in days_map.values())
            s_cost = sum(float(v[6]) for v in days_map.values())
            if s_tot > 0:
                top_m = "default"
                if isinstance(e_models, dict) and e_models:
                    top_m = max(e_models.items(), key=lambda kv: kv[1][0])[0]

                m_names = entry.get("model_names")
                model_full = ""
                if isinstance(m_names, dict) and m_names:
                    model_full = max(m_names.items(), key=lambda kv: kv[1])[0]
                if not model_full:
                    model_full = MODEL_FULL_NAMES.get(top_m, MODEL_FULL_NAMES["default"])

                cid = entry.get("cid", fp.stem)
                proj = entry.get("proj") or ""
                chat_name = self.ext_titles.get(cid) or entry.get("title") or ""
                if not chat_name:
                    chat_name = proj if proj else f"Chat {cid[:8]}"

                last_date = max(days_map.keys())
                top_sessions_raw.append(
                    {
                        "id": cid,
                        "name": proj or chat_name,
                        "chat_name": chat_name,
                        "project": proj,
                        "model": top_m,
                        "model_full": model_full,
                        "tokens": s_tot,
                        "cost": round(s_cost, 2),
                        "date": last_date,
                    }
                )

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
            ingest(entry, fp, count_session=True)

        for key, (fp, _sig) in known_files.items():
            if key.lower().endswith(".db"):
                continue
            if fp.stem in seen_db_cids or any(part in seen_db_cids for part in fp.parts):
                continue
            entry = self.rollup_cache.get(key)
            if entry and entry.get("days"):
                ingest(entry, fp, count_session=False)

        cutoff_2m = now_ts - 120
        tok_2m = sum(t for ts, t, _c in recent_turns if ts >= cutoff_2m)
        tok_30m = sum(t for _ts, t, _c in recent_turns)
        cost_30m = sum(c for _ts, _t, c in recent_turns)

        live_tok_per_min = tok_2m / 2.0 if tok_2m > 0 else 0.0
        if recent_turns:
            oldest_30 = min(ts for ts, _t, _c in recent_turns)
            span_mins = max(2.0, min(30.0, (now_ts - oldest_30) / 60.0))
            burn_30m_tok_per_min = tok_30m / span_mins
            burn_30m_usd_per_hr = (cost_30m / span_mins) * 60.0
        else:
            burn_30m_tok_per_min = 0.0
            burn_30m_usd_per_hr = 0.0

        top_sessions_raw.sort(key=lambda x: x["tokens"], reverse=True)
        top_sessions = top_sessions_raw[:5]

        total_model_cost = sum(v[1] for v in models.values())
        model_shares = []
        for mk, (mtok, mcost) in sorted(models.items(), key=lambda kv: kv[1][1], reverse=True):
            if mtok <= 0 and mcost <= 0:
                continue
            name, color = MODEL_META.get(mk, MODEL_META["default"])
            pct = (mcost / total_model_cost * 100.0) if total_model_cost > 0 else 0.0
            model_shares.append(
                {
                    "key": mk,
                    "name": name,
                    "full_name": MODEL_FULL_NAMES.get(mk, name),
                    "color": color,
                    "tokens": int(mtok),
                    "cost": round(mcost, 2),
                    "pct": round(pct, 1),
                }
            )

        summary = self._build_summary(daily, sessions)
        summary["hours"] = hours
        summary["models"] = model_shares
        summary["top_sessions"] = top_sessions
        summary["live_tok_per_min"] = round(live_tok_per_min, 1)
        summary["burn_30m_tok_per_min"] = round(burn_30m_tok_per_min, 1)
        summary["burn_30m_usd_per_hr"] = round(burn_30m_usd_per_hr, 2)
        summary["burn_30m_tokens"] = tok_30m
        return summary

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
        return cls._parse_json_rollup(fp, sig)

    @staticmethod
    def _open_ro_wal(db_path: Path, has_wal: bool) -> sqlite3.Connection | None:
        uri = db_path.resolve().as_uri()
        try:
            conn = sqlite3.connect(f"{uri}?mode=ro", uri=True, timeout=0.3)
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

    @staticmethod
    def _extract_db_chat_title(cur: sqlite3.Cursor) -> str:
        try:
            tables = [r[0] for r in cur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()]
        except sqlite3.Error:
            return ""

        for tbl in tables:
            tl = tbl.lower()
            if tl in ("gen_metadata", "steps", "sqlite_sequence"):
                continue
            try:
                cols = [r[1] for r in cur.execute(f'PRAGMA table_info("{tbl}")').fetchall()]
                cols_l = {c.lower(): c for c in cols}
                for key_c in ("title", "chat_title", "summary", "name", "topic"):
                    if key_c in cols_l:
                        row = cur.execute(f'SELECT "{cols_l[key_c]}" FROM "{tbl}" LIMIT 1').fetchone()
                        if row and isinstance(row[0], str):
                            ct = clean_chat_title(row[0])
                            if ct:
                                return ct
                if "key" in cols_l and "value" in cols_l:
                    for k, v in cur.execute(f'SELECT "{cols_l["key"]}", "{cols_l["value"]}" FROM "{tbl}" LIMIT 50'):
                        if isinstance(k, str) and any(w in k.lower() for w in ("title", "summary", "name", "topic")):
                            raw = v.decode("utf-8", errors="ignore") if isinstance(v, (bytes, bytearray)) else str(v)
                            ct = clean_chat_title(raw)
                            if ct:
                                return ct
                for bc in ("data", "metadata", "info", "value"):
                    if bc in cols_l:
                        row = cur.execute(f'SELECT "{cols_l[bc]}" FROM "{tbl}" LIMIT 1').fetchone()
                        if row and isinstance(row[0], (bytes, bytearray)):
                            ct = pb_extract_chat_title(bytes(row[0]))
                            if ct:
                                return ct
            except sqlite3.Error:
                continue

        if "steps" in tables:
            try:
                step_cols = [r[1] for r in cur.execute('PRAGMA table_info("steps")').fetchall()]
                blob_cols = [c for c in ("data", "payload", "content", "step", "metadata") if c in step_cols]
                if blob_cols:
                    sel = ", ".join(f'"{c}"' for c in blob_cols)
                    for row in cur.execute(f"SELECT {sel} FROM steps ORDER BY idx ASC LIMIT 8"):
                        for cell in row:
                            if isinstance(cell, str):
                                ct = clean_chat_title(cell)
                                if ct:
                                    return ct
                            elif isinstance(cell, (bytes, bytearray)):
                                ct = pb_extract_chat_title(bytes(cell))
                                if ct:
                                    return ct
            except sqlite3.Error:
                pass

        return ""

    @classmethod
    def _parse_db_incremental(cls, db_path: Path, sig: list[int], prev: dict | None) -> dict:
        has_wal = sig[3] > 0
        prev_sig = prev.get("sig") if prev else None
        can_incremental = (
            prev is not None
            and isinstance(prev.get("days"), dict)
            and isinstance(prev.get("hours"), list)
            and len(prev.get("hours", [])) == 24
            and isinstance(prev.get("models"), dict)
            and isinstance(prev.get("model_names"), dict)
            and isinstance(prev.get("last_idx"), int)
            and prev.get("last_idx", -1) >= 0
            and prev_sig is not None
            and sig[1] >= prev_sig[1]
        )

        days: dict[str, list[float]] = (
            {k: list(v) for k, v in prev["days"].items()} if can_incremental else {}
        )
        hours: list[int] = list(prev["hours"]) if can_incremental else [0] * 24
        models: dict[str, list[float]] = (
            {k: [v[0], v[1]] for k, v in prev["models"].items()} if can_incremental else {}
        )
        model_names: dict[str, int] = (
            {k: int(v) for k, v in prev["model_names"].items()} if can_incremental else {}
        )
        proj: str = str(prev.get("proj", "")) if can_incremental else ""
        title: str = str(prev.get("title", "")) if can_incremental else ""
        last_idx: int = int(prev["last_idx"]) if can_incremental else -1
        cutoff_recent = int(time.time()) - 2100
        recent: list[list[float]] = (
            [r for r in prev.get("recent", []) if r[0] >= cutoff_recent] if can_incremental else []
        )

        empty_entry = {
            "sig": [0, 0, 0, 0],
            "cid": db_path.stem,
            "proj": "",
            "title": "",
            "days": {},
            "hours": [0] * 24,
            "models": {},
            "model_names": {},
            "recent": [],
            "last_idx": -1,
        }

        conn = cls._open_ro_wal(db_path, has_wal)
        if conn is None:
            return prev if prev is not None else empty_entry

        try:
            cur = conn.cursor()
            if not can_incremental:
                if not cur.execute(
                    "SELECT 1 FROM sqlite_master WHERE type='table' AND name='gen_metadata'"
                ).fetchone():
                    empty_entry["sig"] = sig
                    return empty_entry

            if not title:
                title = cls._extract_db_chat_title(cur)

            step_ts_by_gen: dict[int, int] = {}
            first_step_ts: int | None = None
            if not can_incremental or not proj:
                try:
                    for s_i, meta in cur.execute("SELECT idx, metadata FROM steps"):
                        if not isinstance(meta, (bytes, bytearray)):
                            continue
                        raw_b = bytes(meta)
                        if not proj and int(s_i) < 12:
                            proj = extract_project_from_text(raw_b.decode("utf-8", errors="ignore"))
                        if not can_incremental:
                            sf = decode_pb(raw_b)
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
                raw_blob = bytes(blob)
                if not proj and r_idx < 4:
                    proj = extract_project_from_text(raw_blob[:4096].decode("utf-8", errors="ignore"))

                top_pb = decode_pb(raw_blob)
                chat_b = pb_bytes(top_pb, 1)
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

                model_key, model_full = pb_detect_model_info(usage)
                if model_key == "default":
                    model_key, model_full = pb_detect_model_info(chat)
                if model_key == "default":
                    model_key, model_full = pb_detect_model_info(top_pb)

                ts = (
                    pb_unix_ts(pb_bytes(chat, 9))
                    or step_ts_by_gen.get(r_idx)
                    or first_step_ts
                    or fallback_ts
                )
                local_dt = datetime.fromtimestamp(ts).astimezone()
                d_str = local_dt.strftime("%Y-%m-%d")
                hours[local_dt.hour] += tot
                cost = calc_cost(inp, cr, cw, out, model_key)

                m_acc = models.get(model_key)
                if m_acc is None:
                    models[model_key] = [tot, round(cost, 6)]
                else:
                    m_acc[0] += tot
                    m_acc[1] = round(m_acc[1] + cost, 6)

                model_names[model_full] = model_names.get(model_full, 0) + tot

                if ts >= cutoff_recent:
                    recent.append([ts, tot, round(cost, 6)])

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
            return prev if prev is not None else empty_entry
        finally:
            try:
                conn.close()
            except sqlite3.Error:
                pass

        return {
            "sig": sig,
            "cid": db_path.stem,
            "proj": proj,
            "title": title,
            "days": days,
            "hours": hours,
            "models": models,
            "model_names": model_names,
            "recent": recent[-600:],
            "last_idx": last_idx,
        }

    @classmethod
    def _parse_json_rollup(cls, fp: Path, sig: list[int]) -> dict:
        mtime = sig[0] / 1_000_000_000.0
        acc = [0, 0, 0, 0, 0, 0, 0.0]
        models: dict[str, list[float]] = {}
        model_names: dict[str, int] = {}
        proj = ""
        title = ""

        def walk(obj, model_hint: str = "default", full_hint: str = ""):
            nonlocal proj, title
            if isinstance(obj, dict):
                if not title:
                    for tk in ("title", "chatTitle", "chatName", "threadTitle", "summary", "name"):
                        tv = obj.get(tk)
                        if isinstance(tv, str):
                            ct = clean_chat_title(tv)
                            if ct:
                                title = ct
                                break
                if not title and obj.get("role") == "user":
                    content = obj.get("content") or obj.get("text") or obj.get("message")
                    if isinstance(content, str):
                        ct = clean_chat_title(content)
                        if ct:
                            title = ct

                if not proj:
                    for pk in ("cwd", "workspace", "projectPath", "project", "rootPath"):
                        pv = obj.get(pk)
                        if isinstance(pv, str) and pv.strip():
                            proj = extract_project_from_text(pv) or Path(pv.strip()).name[:32]
                            break

                m_str = obj.get("model") or obj.get("modelName") or obj.get("model_id")
                if isinstance(m_str, str) and m_str.strip():
                    cur_m = classify_model(m_str)
                    cur_full = format_full_model_name(m_str, cur_m)
                else:
                    cur_m = model_hint
                    cur_full = full_hint or MODEL_FULL_NAMES.get(cur_m, MODEL_FULL_NAMES["default"])

                inp = next((obj[k] for k in ("input_tokens", "inputTokens", "promptTokenCount") if isinstance(obj.get(k), int)), 0)
                cr = next((obj[k] for k in ("cache_read_tokens", "cacheReadInputTokens", "cachedContentTokenCount") if isinstance(obj.get(k), int)), 0)
                cw = next((obj[k] for k in ("cache_write_tokens", "cacheCreationInputTokens") if isinstance(obj.get(k), int)), 0)
                out = next((obj[k] for k in ("output_tokens", "outputTokens", "candidatesTokenCount") if isinstance(obj.get(k), int)), 0)
                th = next((obj[k] for k in ("thinking_tokens", "reasoningTokens", "thoughtsTokenCount") if isinstance(obj.get(k), int)), 0)
                tot = next((obj[k] for k in ("total_tokens", "totalTokens", "totalTokenCount") if isinstance(obj.get(k), int)), 0)

                if inp or cr or cw or out or tot:
                    row_tot = max(tot, inp + cr + cw + out)
                    row_cost = calc_cost(inp, cr, cw, out, cur_m)
                    acc[0] += inp
                    acc[1] += cr
                    acc[2] += cw
                    acc[3] += out
                    acc[4] += th
                    acc[5] += row_tot
                    acc[6] += row_cost

                    m_acc = models.get(cur_m)
                    if m_acc is None:
                        models[cur_m] = [row_tot, round(row_cost, 6)]
                    else:
                        m_acc[0] += row_tot
                        m_acc[1] = round(m_acc[1] + row_cost, 6)
                    model_names[cur_full] = model_names.get(cur_full, 0) + row_tot

                for v in obj.values():
                    walk(v, cur_m, cur_full)
            elif isinstance(obj, list):
                for item in obj:
                    walk(item, model_hint, full_hint)

        empty_res = {
            "sig": sig,
            "cid": fp.stem,
            "proj": "",
            "title": "",
            "days": {},
            "hours": [0] * 24,
            "models": {},
            "model_names": {},
            "recent": [],
        }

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
            return empty_res

        if acc[5] <= 0:
            return empty_res

        local_dt = datetime.fromtimestamp(mtime).astimezone()
        d_str = local_dt.strftime("%Y-%m-%d")
        hours = [0] * 24
        hours[local_dt.hour] = int(acc[5])
        acc[6] = round(acc[6], 6)
        ts_i = int(mtime)
        recent = [[ts_i, int(acc[5]), acc[6]]] if ts_i >= (int(time.time()) - 2100) else []
        return {
            "sig": sig,
            "cid": fp.stem,
            "proj": proj,
            "title": title,
            "days": {d_str: acc},
            "hours": hours,
            "models": models,
            "model_names": model_names,
            "recent": recent,
        }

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
                    "daily_thinking": d_th,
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

    def __init__(
        self,
        stop_event: threading.Event,
        wake_event: threading.Event,
        immediate_event: threading.Event,
        cached_bin: str = "",
    ):
        super().__init__()
        self.stop_event = stop_event
        self.wake_event = wake_event
        self.immediate_event = immediate_event
        self.cached_bin = cached_bin

    def run(self):
        agy_bin = find_agy_binary(self.cached_bin)
        if agy_bin and agy_bin != self.cached_bin:
            self.bin_resolved.emit(agy_bin)

        last_fetch_mono = 0.0
        while not self.stop_event.is_set():
            self.wake_event.clear()
            self.immediate_event.clear()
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
# Crisp Custom Vector Icons & Chrome Controls (No Uneven Unicode Glyphs)
# ---------------------------------------------------------------------------
class BrandMark(QWidget):
    """Minimal geometric Antigravity mark (16x16)."""

    def __init__(self):
        super().__init__()
        self.setFixedSize(16, 16)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        path = QPainterPath()
        path.moveTo(8.0, 2.0)
        path.lineTo(14.0, 14.0)
        path.lineTo(11.4, 14.0)
        path.lineTo(8.0, 7.0)
        path.lineTo(4.6, 14.0)
        path.lineTo(2.0, 14.0)
        path.closeSubpath()
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#E4E4E7"))
        p.drawPath(path)
        p.end()


class VectorIconButton(QPushButton):
    """Uniform 28x28 crisp monochrome vector icon button with smooth hover & toggle states."""

    def __init__(self, icon_name: str, tooltip: str = "", checkable: bool = False, danger_hover: bool = False):
        super().__init__()
        self._icon_name = icon_name
        self._danger_hover = danger_hover
        self._hovered = False
        self.setCheckable(checkable)
        self.setFixedSize(28, 28)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip(tooltip)
        self.setObjectName("IconActionDanger" if danger_hover else "IconAction")

    def set_icon_name(self, icon_name: str):
        if icon_name != self._icon_name:
            self._icon_name = icon_name
            self.update()

    def enterEvent(self, event):
        self._hovered = True
        self.update()
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._hovered = False
        self.update()
        super().leaveEvent(event)

    def paintEvent(self, event):
        super().paintEvent(event)
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)

        if self._icon_name == "bell":
            if self.isChecked():
                col = QColor("#FAFAFA") if self._hovered else QColor("#A1A1AA")
            else:
                col = QColor("#71717A") if self._hovered else QColor("#4A4A54")
        elif self._danger_hover and self._hovered:
            col = QColor("#F87171")
        elif self._hovered:
            col = QColor("#FAFAFA")
        else:
            col = QColor("#71717A")

        pen = QPen(col, 1.35, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
        p.setPen(pen)
        p.setBrush(Qt.BrushStyle.NoBrush)

        kind = self._icon_name
        if kind == "hud":
            # Minimal floating corner pill icon
            p.drawRoundedRect(QRectF(8.0, 9.0, 12.0, 10.0), 2.0, 2.0)
            p.setBrush(col)
            p.setPen(Qt.PenStyle.NoPen)
            p.drawRoundedRect(QRectF(13.2, 13.8, 4.8, 3.2), 1.0, 1.0)
        elif kind == "export":
            # Minimal upload / export tray
            p.drawLine(QPointF(14.0, 15.2), QPointF(14.0, 8.6))
            p.drawLine(QPointF(11.3, 11.2), QPointF(14.0, 8.5))
            p.drawLine(QPointF(16.7, 11.2), QPointF(14.0, 8.5))
            path = QPainterPath()
            path.moveTo(9.2, 14.8)
            path.lineTo(9.2, 18.2)
            path.lineTo(18.8, 18.2)
            path.lineTo(18.8, 14.8)
            p.drawPath(path)
        elif kind == "bell":
            path = QPainterPath()
            path.moveTo(9.8, 16.4)
            path.lineTo(18.2, 16.4)
            path.lineTo(17.2, 14.9)
            path.lineTo(17.2, 12.3)
            path.arcTo(QRectF(10.8, 9.0, 6.4, 6.4), 0, 180)
            path.lineTo(10.8, 14.9)
            path.closeSubpath()
            p.drawPath(path)
            p.drawArc(QRectF(12.7, 16.1, 2.6, 2.4), 180 * 16, 180 * 16)
            if not self.isChecked():
                p.setPen(QPen(QColor("#71717A"), 1.4, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
                p.drawLine(QPointF(8.8, 19.2), QPointF(19.2, 8.8))
            else:
                # Subtle emerald active dot
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor("#34D399"))
                p.drawEllipse(QPointF(18.4, 9.6), 1.7, 1.7)
        elif kind == "refresh":
            p.drawArc(QRectF(9.2, 9.2, 9.6, 9.6), 35 * 16, 285 * 16)
            p.drawLine(QPointF(18.6, 9.4), QPointF(18.4, 12.5))
            p.drawLine(QPointF(15.5, 12.3), QPointF(18.4, 12.5))
        elif kind == "min":
            p.drawLine(QPointF(10.0, 14.5), QPointF(18.0, 14.5))
        elif kind == "max":
            p.drawRoundedRect(QRectF(9.8, 9.8, 8.4, 8.4), 1.4, 1.4)
        elif kind == "restore":
            p.drawRoundedRect(QRectF(9.5, 11.4, 7.0, 7.0), 1.2, 1.2)
            path = QPainterPath()
            path.moveTo(11.5, 11.4)
            path.lineTo(11.5, 9.6)
            path.lineTo(18.5, 9.6)
            path.lineTo(18.5, 16.6)
            path.lineTo(16.5, 16.6)
            p.drawPath(path)
        elif kind == "close":
            p.drawLine(QPointF(10.2, 10.2), QPointF(17.8, 17.8))
            p.drawLine(QPointF(17.8, 10.2), QPointF(10.2, 17.8))
        elif kind == "expand":
            p.drawLine(QPointF(9.5, 18.5), QPointF(18.5, 9.5))
            p.drawLine(QPointF(14.2, 9.5), QPointF(18.5, 9.5))
            p.drawLine(QPointF(18.5, 13.8), QPointF(18.5, 9.5))
            p.drawLine(QPointF(9.5, 14.2), QPointF(9.5, 18.5))
            p.drawLine(QPointF(13.8, 18.5), QPointF(9.5, 18.5))
        p.end()


def make_vline(color: str = "#1A1A1F", height: int | None = None) -> QFrame:
    line = QFrame()
    line.setFixedWidth(1)
    if height is not None:
        line.setFixedHeight(height)
    line.setStyleSheet(f"background-color: {color}; border: none;")
    return line


def make_hline(color: str = "#1A1A1F") -> QFrame:
    line = QFrame()
    line.setFixedHeight(1)
    line.setStyleSheet(f"background-color: {color}; border: none;")
    return line


DARK_MENU_QSS = """
QMenu {
    background-color: #111115;
    border: 1px solid #222229;
    border-radius: 8px;
    padding: 5px;
    color: #D4D4D8;
    font-family: 'Segoe UI', 'Inter', sans-serif;
    font-size: 11px;
}
QMenu::item {
    padding: 6px 14px 6px 12px;
    border-radius: 5px;
}
QMenu::item:selected {
    background-color: #1E1E24;
    color: #FAFAFA;
}
QMenu::separator {
    height: 1px;
    background: #1D1D23;
    margin: 4px 8px;
}
"""


# ---------------------------------------------------------------------------
# Compact Always-On-Top Floating HUD Pill
# ---------------------------------------------------------------------------
class FloatingHud(QFrame):
    expand_requested = pyqtSignal()
    position_changed = pyqtSignal(int, int)

    def __init__(self):
        super().__init__(
            None,
            Qt.WindowType.FramelessWindowHint
            | Qt.WindowType.WindowStaysOnTopHint
            | Qt.WindowType.Tool,
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self._drag_offset = None

        outer = QHBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)

        self.pill = QFrame()
        self.pill.setObjectName("HudPill")
        outer.addWidget(self.pill)

        lay = QHBoxLayout(self.pill)
        lay.setContentsMargins(12, 5, 6, 5)
        lay.setSpacing(8)

        self.dot = QFrame()
        self.dot.setFixedSize(6, 6)
        self.dot.setStyleSheet("background-color: #34D399; border-radius: 3px; border: none;")

        self.text_lbl = QLabel("Gemini —  ·  Today $0.00")
        self.text_lbl.setObjectName("HudText")

        self.expand_btn = VectorIconButton("expand", "Expand Dashboard (Ctrl+H)")
        self.expand_btn.setFixedSize(24, 24)
        self.expand_btn.clicked.connect(self.expand_requested.emit)

        lay.addWidget(self.dot)
        lay.addWidget(self.text_lbl)
        lay.addWidget(self.expand_btn)

        self.setStyleSheet(
            """
            QFrame#HudPill {
                background-color: rgba(11, 11, 14, 244);
                border: 1px solid #23232A;
                border-radius: 17px;
            }
            QLabel#HudText {
                background: transparent;
                color: #E4E4E7;
                font-family: 'Cascadia Code', 'Consolas', monospace;
                font-size: 11px;
                font-weight: 500;
            }
            QPushButton#IconAction {
                background: transparent;
                border: none;
                border-radius: 12px;
            }
            QPushButton#IconAction:hover {
                background-color: #1D1D24;
            }
            """
        )

    def update_hud(self, text: str, dot_color: str = "#34D399"):
        if self.text_lbl.text() != text:
            self.text_lbl.setText(text)
            self.adjustSize()
        self.dot.setStyleSheet(f"background-color: {dot_color}; border-radius: 3px; border: none;")

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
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
            pos = self.pos()
            self.position_changed.emit(pos.x(), pos.y())
        super().mouseReleaseEvent(event)

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.expand_requested.emit()
            event.accept()
            return
        super().mouseDoubleClickEvent(event)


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
# Unified Metric Strip (Single Surface, 5 Hairline-Separated KPI Columns)
# ---------------------------------------------------------------------------
class KpiColumn(QWidget):
    def __init__(self, title: str, value_color: str = "#FAFAFA"):
        super().__init__()
        lay = QVBoxLayout(self)
        lay.setContentsMargins(18, 13, 18, 13)
        lay.setSpacing(3)

        self.t_lbl = QLabel(title.upper())
        self.t_lbl.setObjectName("MicroLabel")

        self.v_lbl = QLabel("—")
        self.v_lbl.setObjectName("KpiValue")
        self.v_lbl.setStyleSheet(f"color: {value_color}; background: transparent;")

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


# ---------------------------------------------------------------------------
# Minimal Hairline Bars & Panes (Quota + Model Spend + Thinking Split)
# ---------------------------------------------------------------------------
class HairlineBar(QWidget):
    def __init__(self, height: int = 4, fixed_color: str | None = None):
        super().__init__()
        self.pct: float = 0.0
        self.disabled: bool = False
        self.fixed_color: str | None = fixed_color
        self.setFixedHeight(height)

    def set_value(self, pct: float, disabled: bool = False, color: str | None = None):
        new_pct = max(0.0, min(100.0, pct))
        if color is not None:
            self.fixed_color = color
        if new_pct != self.pct or disabled != self.disabled or color is not None:
            self.pct = new_pct
            self.disabled = disabled
            self.update()

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)

        rect = QRectF(0, 0, self.width(), self.height())
        radius = rect.height() / 2.0

        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#1A1A20"))
        p.drawRoundedRect(rect, radius, radius)

        if self.disabled:
            p.end()
            return

        if self.fixed_color:
            col = QColor(self.fixed_color)
        elif self.pct > 50:
            col = QColor("#34D399")
        elif self.pct > 15:
            col = QColor("#E5A95C")
        else:
            col = QColor("#E06C75")

        if self.pct > 0:
            fill_w = max(rect.height(), rect.width() * (self.pct / 100.0))
            p.setBrush(col)
            p.drawRoundedRect(QRectF(0, 0, min(rect.width(), fill_w), rect.height()), radius, radius)
        else:
            p.setBrush(QColor(224, 108, 117, 130))
            p.drawRoundedRect(QRectF(0, 0, rect.height(), rect.height()), radius, radius)
        p.end()


class SegmentedShareBar(QWidget):
    def __init__(self):
        super().__init__()
        self.segments: list[tuple[str, float, str, str]] = []
        self._rects: list[tuple[QRectF, str]] = []
        self.setFixedHeight(5)
        self.setMouseTracking(True)

    def set_segments(self, segments: list[tuple[str, float, str, str]]):
        self.segments = segments
        self.update()

    def mouseMoveEvent(self, event):
        pos = event.position()
        for r, tip in self._rects:
            if r.contains(pos):
                self.setToolTip(tip)
                return
        self.setToolTip("")

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        self._rects = []

        w, h = float(self.width()), float(self.height())
        track = QRectF(0, 0, w, h)
        rad = h / 2.0

        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#1A1A20"))
        p.drawRoundedRect(track, rad, rad)

        active = [s for s in self.segments if s[1] > 0.2]
        if not active:
            p.end()
            return

        clip = QPainterPath()
        clip.addRoundedRect(track, rad, rad)
        p.setClipPath(clip)

        total_pct = sum(s[1] for s in active) or 100.0
        gap = 2.0 if len(active) > 1 else 0.0
        usable_w = max(1.0, w - gap * (len(active) - 1))
        x = 0.0

        for idx, (_lbl, pct, col_hex, tip) in enumerate(active):
            seg_w = (pct / total_pct) * usable_w
            if idx == len(active) - 1:
                seg_w = max(0.0, w - x)
            r = QRectF(x, 0, max(1.5, seg_w), h)
            p.setBrush(QColor(col_hex))
            p.drawRect(r)
            self._rects.append((r, tip))
            x += seg_w + gap

        p.end()


class QuotaPane(QWidget):
    countdown_reached = pyqtSignal()

    def __init__(self, title: str):
        super().__init__()
        self.reset_dt: datetime | None = None
        self._zero_fired: bool = False
        self._weekly_eta_str: str = ""

        lay = QVBoxLayout(self)
        lay.setContentsMargins(18, 13, 18, 13)
        lay.setSpacing(7)

        top = QHBoxLayout()
        self.title_lbl = QLabel(title)
        self.title_lbl.setObjectName("PaneTitle")
        self.pct_lbl = QLabel("—")
        self.pct_lbl.setObjectName("QuotaPct")
        top.addWidget(self.title_lbl)
        top.addStretch()
        top.addWidget(self.pct_lbl)
        lay.addLayout(top)

        self.weekly_bar = HairlineBar(height=4)
        lay.addWidget(self.weekly_bar)

        meta = QHBoxLayout()
        self.weekly_meta = QLabel("Weekly · syncing")
        self.weekly_meta.setObjectName("MutedMono")
        self.five_meta = QLabel("5h · —")
        self.five_meta.setObjectName("MutedMono")
        meta.addWidget(self.weekly_meta)
        meta.addStretch()
        meta.addWidget(self.five_meta)
        lay.addLayout(meta)

        self.five_bar = HairlineBar(height=2)
        lay.addWidget(self.five_bar)

    def flash_title(self, color: str = "#34D399"):
        self.title_lbl.setStyleSheet(f"color: {color}; background: transparent;")
        QTimer.singleShot(5000, lambda: self.title_lbl.setStyleSheet(""))

    def set_group_data(
        self,
        weekly_pct: float | None,
        weekly_reset: datetime | None,
        five_pct: float | None,
        five_disabled: bool,
        weekly_eta: str = "",
        five_eta: str = "",
    ):
        if weekly_reset != self.reset_dt:
            self.reset_dt = weekly_reset
            self._zero_fired = False
        self._weekly_eta_str = weekly_eta

        if weekly_pct is None:
            self.pct_lbl.setText("—")
            self.pct_lbl.setStyleSheet("color: #63636E; background: transparent;")
            self.weekly_bar.set_value(0, disabled=True)
            self.weekly_meta.setText("Weekly · unavailable")
        else:
            self.pct_lbl.setText(f"{weekly_pct:.0f}%")
            if weekly_pct > 50:
                c = "#34D399"
            elif weekly_pct > 15:
                c = "#E5A95C"
            else:
                c = "#E06C75"
            self.pct_lbl.setStyleSheet(f"color: {c}; background: transparent;")
            self.weekly_bar.set_value(weekly_pct, disabled=False)
            self.tick_countdown()

        if five_disabled:
            self.five_bar.set_value(0, disabled=True)
            self.five_meta.setText("5h · Paused")
        elif five_pct is not None:
            self.five_bar.set_value(five_pct, disabled=False)
            eta_suffix = f" · {five_eta}" if five_eta else ""
            self.five_meta.setText(f"5h · {five_pct:.0f}%{eta_suffix}")
        else:
            self.five_bar.set_value(0, disabled=True)
            self.five_meta.setText("5h · —")

    def tick_countdown(self):
        eta_part = f" · {self._weekly_eta_str} ETA" if self._weekly_eta_str else ""
        if self.reset_dt is not None:
            secs = int((self.reset_dt - datetime.now(timezone.utc)).total_seconds())
            self.weekly_meta.setText(f"Weekly · resets in {fmt_countdown(self.reset_dt)}{eta_part}")
            if secs <= 0 and not self._zero_fired:
                self._zero_fired = True
                self.countdown_reached.emit()
        elif eta_part:
            self.weekly_meta.setText(f"Weekly{eta_part}")


class ModelSharePane(QWidget):
    def __init__(self):
        super().__init__()
        lay = QVBoxLayout(self)
        lay.setContentsMargins(18, 11, 18, 11)
        lay.setSpacing(7)

        top = QHBoxLayout()
        lbl = QLabel("MODEL SPEND")
        lbl.setObjectName("MicroLabel")
        self.burn_lbl = QLabel("30m · idle")
        self.burn_lbl.setObjectName("MutedMono")
        top.addWidget(lbl)
        top.addStretch()
        top.addWidget(self.burn_lbl)
        lay.addLayout(top)

        self.bar = SegmentedShareBar()
        lay.addWidget(self.bar)

        self.legend_lbl = QLabel("—")
        self.legend_lbl.setObjectName("MutedMono")
        self.legend_lbl.setTextFormat(Qt.TextFormat.RichText)
        lay.addWidget(self.legend_lbl)

    def set_data(self, models: list[dict], burn_tok_min: float, burn_usd_hr: float):
        if burn_tok_min > 0:
            self.burn_lbl.setText(f"30m · {fmt_compact(burn_tok_min)}/m · {fmt_usd(burn_usd_hr)}/h")
        else:
            self.burn_lbl.setText("30m · idle")

        if not models:
            self.bar.set_segments([])
            self.legend_lbl.setText("No model breakdown yet")
            return

        segs = [
            (
                m["name"],
                m["pct"],
                m["color"],
                f"{m.get('full_name', m['name'])}  ·  {m['pct']:.1f}%  ·  {fmt_usd(m['cost'])}  ({fmt_compact(m['tokens'])} tok)",
            )
            for m in models
        ]
        self.bar.set_segments(segs)

        chips = []
        for m in models[:5]:
            chips.append(
                f"<span style='color:{m['color']};'>●</span> "
                f"<span style='color:#D4D4D8;'>{m['name']}</span> "
                f"<span style='color:#63636E;'>{m['pct']:.0f}%</span>"
            )
        self.legend_lbl.setText("   ".join(chips))


class ThinkingSplitPane(QWidget):
    def __init__(self):
        super().__init__()
        lay = QVBoxLayout(self)
        lay.setContentsMargins(18, 11, 18, 11)
        lay.setSpacing(7)

        top = QHBoxLayout()
        lbl = QLabel("REASONING RATIO")
        lbl.setObjectName("MicroLabel")
        self.ratio_lbl = QLabel("—")
        self.ratio_lbl.setObjectName("MutedMono")
        top.addWidget(lbl)
        top.addStretch()
        top.addWidget(self.ratio_lbl)
        lay.addLayout(top)

        self.bar = SegmentedShareBar()
        lay.addWidget(self.bar)

        self.legend_lbl = QLabel("—")
        self.legend_lbl.setObjectName("MutedMono")
        self.legend_lbl.setTextFormat(Qt.TextFormat.RichText)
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
        code_pct = 100.0 - th_pct

        self.ratio_lbl.setText(f"{th_pct:.0f}% thinking")
        self.bar.set_segments(
            [
                ("Thinking", th_pct, "#A78BFA", f"Hidden reasoning: {fmt_compact(th)} ({th_pct:.1f}%)"),
                ("Code/Text", code_pct, "#5EEAD4", f"Final output: {fmt_compact(code_out)} ({code_pct:.1f}%)"),
            ]
        )
        self.legend_lbl.setText(
            f"<span style='color:#A78BFA;'>●</span> <span style='color:#D4D4D8;'>Think</span> "
            f"<span style='color:#63636E;'>{fmt_compact(th)}</span>   "
            f"<span style='color:#5EEAD4;'>●</span> <span style='color:#D4D4D8;'>Output</span> "
            f"<span style='color:#63636E;'>{fmt_compact(code_out)}</span>"
        )


# ---------------------------------------------------------------------------
# Top 5 Sessions Editorial List (Chat Name + Whole AI Model Name)
# ---------------------------------------------------------------------------
class TopSessionsPanel(QFrame):
    def __init__(self):
        super().__init__()
        self.setObjectName("Surface")
        self.setMinimumWidth(315)
        self._sessions: list[dict] = []

        lay = QVBoxLayout(self)
        lay.setContentsMargins(18, 14, 18, 12)
        lay.setSpacing(0)

        head = QHBoxLayout()
        head.setContentsMargins(0, 0, 0, 10)
        title = QLabel("Top Sessions")
        title.setObjectName("PaneTitle")
        self.sub = QLabel("by tokens")
        self.sub.setObjectName("MutedMono")
        head.addWidget(title)
        head.addStretch()
        head.addWidget(self.sub)
        lay.addLayout(head)

        self._rows: list[tuple[QWidget, QFrame, QLabel, QLabel, QFrame, QLabel, QLabel, HairlineBar]] = []
        for i in range(5):
            sep = make_hline("#16161B")
            if i > 0:
                lay.addWidget(sep)
            else:
                sep.setVisible(False)

            row_w = QWidget()
            rl = QVBoxLayout(row_w)
            rl.setContentsMargins(0, 8, 0, 8)
            rl.setSpacing(4)

            top = QHBoxLayout()
            top.setSpacing(10)
            chat_lbl = QLabel("—")
            chat_lbl.setObjectName("SessionName")
            val_lbl = QLabel("")
            val_lbl.setObjectName("SessionVal")
            top.addWidget(chat_lbl, stretch=1)
            top.addWidget(val_lbl)

            mid = QHBoxLayout()
            mid.setSpacing(6)
            dot = QFrame()
            dot.setFixedSize(5, 5)
            dot.setStyleSheet("background-color: #646470; border-radius: 2px; border: none;")
            ai_lbl = QLabel("")
            ai_lbl.setObjectName("SessionAi")
            meta_lbl = QLabel("")
            meta_lbl.setObjectName("SessionMeta")
            mid.addWidget(dot)
            mid.addWidget(ai_lbl, stretch=1)
            mid.addWidget(meta_lbl)

            bar = HairlineBar(height=2)

            rl.addLayout(top)
            rl.addLayout(mid)
            rl.addWidget(bar)
            lay.addWidget(row_w)
            row_w.setVisible(False)
            sep.setVisible(False)
            self._rows.append((row_w, sep, chat_lbl, val_lbl, dot, ai_lbl, meta_lbl, bar))

        lay.addStretch()

    def set_sessions(self, sessions: list[dict]):
        self._sessions = sessions
        self._refresh_rows()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if self._sessions:
            self._refresh_rows()

    def _refresh_rows(self):
        sessions = self._sessions
        max_tok = max((s["tokens"] for s in sessions), default=1) or 1
        avail_w = max(180, self.width() - 38)

        for i, (row_w, sep, chat_lbl, val_lbl, dot, ai_lbl, meta_lbl, bar) in enumerate(self._rows):
            if i >= len(sessions):
                row_w.setVisible(False)
                sep.setVisible(False)
                continue
            s = sessions[i]
            row_w.setVisible(True)
            sep.setVisible(i > 0)

            m_key = s.get("model", "default")
            _short_m, m_col = MODEL_META.get(m_key, MODEL_META["default"])
            full_ai = s.get("model_full") or MODEL_FULL_NAMES.get(m_key, MODEL_FULL_NAMES["default"])
            chat_name = s.get("chat_name") or s.get("name") or f"Chat {s['id'][:8]}"
            proj = s.get("project", "")

            tok_str = fmt_compact(s["tokens"])
            val_lbl.setText(tok_str)
            tok_w = QFontMetrics(val_lbl.font()).horizontalAdvance(tok_str) + 14
            fm_chat = QFontMetrics(chat_lbl.font())
            chat_lbl.setText(fm_chat.elidedText(chat_name, Qt.TextElideMode.ElideRight, max(90, avail_w - tok_w)))

            right_parts = []
            if proj and proj.lower() != chat_name.lower():
                short_proj = proj if len(proj) <= 13 else f"{proj[:11]}…"
                right_parts.append(short_proj)
            right_parts.append(fmt_usd(s["cost"]))
            right_parts.append(s["date"][5:] if len(s["date"]) == 10 else s["date"])
            right_str = " · ".join(right_parts)
            meta_lbl.setText(right_str)

            right_w = QFontMetrics(meta_lbl.font()).horizontalAdvance(right_str) + 18
            fm_ai = QFontMetrics(ai_lbl.font())
            ai_lbl.setText(fm_ai.elidedText(full_ai, Qt.TextElideMode.ElideRight, max(95, avail_w - right_w)))
            dot.setStyleSheet(f"background-color: {m_col}; border-radius: 2px; border: none;")

            tip_lines = [
                f"Chat: {chat_name}",
                f"AI Model: {full_ai}",
            ]
            if proj:
                tip_lines.append(f"Project: {proj}")
            tip_lines.append(f"Usage: {s['tokens']:,} tokens ({fmt_usd(s['cost'])})")
            tip_lines.append(f"Last active: {s['date']}  ·  ID: {s['id']}")
            row_w.setToolTip("\n".join(tip_lines))

            bar.set_value((s["tokens"] / max_tok) * 100.0, disabled=False, color=m_col)


# ---------------------------------------------------------------------------
# Scrollable & Mouse-Wheel Zoomable Graph (Lifetime | Daily | Peak Hours)
# ---------------------------------------------------------------------------
class TokenGraph(QWidget):
    viewport_changed = pyqtSignal()

    def __init__(self):
        super().__init__()
        self.full_timeline: list[dict] = []
        self.timeline: list[dict] = []
        self.hours: list[int] = [0] * 24
        self.mode: str = "cumulative"
        self.range_key: str = "ALL"
        self.hover_idx: int | None = None

        self.view_start: float = 0.0
        self.view_end: float = 0.0
        self._is_zoomed: bool = False
        self._panning: bool = False
        self._pan_anchor_x: float = 0.0
        self._pan_start_v0: float = 0.0
        self._pan_start_v1: float = 0.0

        self.setMouseTracking(True)
        self.setMinimumHeight(210)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        self.setToolTip("Mouse wheel: zoom · Drag or Shift+Wheel: scroll · Double-click: reset zoom")

        self._pl = 52
        self._pr = 12
        self._pt = 14
        self._pb = 28

    def _data_len(self) -> int:
        return 24 if self.mode == "hours" else len(self.timeline)

    def _reset_viewport(self):
        n = self._data_len()
        self.view_start = 0.0
        self.view_end = float(max(0, n - 1))
        self._is_zoomed = False
        self._update_cursor()

    def _clamp_viewport(self):
        n = self._data_len()
        if n <= 1:
            self.view_start = 0.0
            self.view_end = 0.0
            self._is_zoomed = False
            return
        max_idx = float(n - 1)
        min_span = min(max_idx, 3.0 if self.mode == "hours" else 1.5)
        span = self.view_end - self.view_start
        if span >= max_idx - 1e-4:
            self.view_start = 0.0
            self.view_end = max_idx
            self._is_zoomed = False
        else:
            span = max(min_span, min(max_idx, span))
            v0 = max(0.0, min(max_idx - span, self.view_start))
            self.view_start = v0
            self.view_end = v0 + span
            self._is_zoomed = (span < max_idx - 1e-3)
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
        if n <= 1 or not self._is_zoomed:
            return 1.0
        span = max(1e-6, self.view_end - self.view_start)
        return (n - 1) / span

    def zoom_by(self, factor: float, anchor_ratio: float = 0.5):
        n = self._data_len()
        if n <= 2:
            return
        max_idx = float(n - 1)
        min_span = min(max_idx, 3.0 if self.mode == "hours" else 1.5)

        cur_span = self.view_end - self.view_start
        if cur_span <= 0:
            cur_span = max_idx
        anchor = self.view_start + max(0.0, min(1.0, anchor_ratio)) * cur_span
        new_span = max(min_span, min(max_idx, cur_span * factor))

        self.view_start = anchor - max(0.0, min(1.0, anchor_ratio)) * new_span
        self.view_end = self.view_start + new_span
        self._clamp_viewport()
        self.viewport_changed.emit()
        self.update()

    def pan_by_index_delta(self, delta_indices: float):
        if not self._is_zoomed:
            return
        self.view_start += delta_indices
        self.view_end += delta_indices
        self._clamp_viewport()
        self.viewport_changed.emit()
        self.update()

    def set_data(self, timeline: list[dict], hours: list[int]):
        self.full_timeline = timeline
        self.hours = hours if len(hours) == 24 else [0] * 24
        self._apply_range(preserve_zoom=self._is_zoomed)

    def set_mode(self, mode: str):
        if mode != self.mode:
            self.mode = mode
            self.hover_idx = None
            self._reset_viewport()
            self.viewport_changed.emit()
            self.update()

    def set_range(self, range_key: str):
        if range_key != self.range_key or self._is_zoomed:
            self.range_key = range_key
            self._apply_range(preserve_zoom=False)

    def _apply_range(self, preserve_zoom: bool = False):
        if self.range_key == "ALL" or not self.full_timeline:
            self.timeline = self.full_timeline
        else:
            days_n = {"7D": 7, "30D": 30, "90D": 90}.get(self.range_key, 9999)
            cutoff = (datetime.now().astimezone().date() - timedelta(days=days_n - 1)).strftime("%Y-%m-%d")
            filtered = [d for d in self.full_timeline if d["date"] >= cutoff]
            self.timeline = filtered if filtered else self.full_timeline[-min(len(self.full_timeline), days_n) :]

        if preserve_zoom and self._is_zoomed:
            self._clamp_viewport()
        else:
            self._reset_viewport()

        max_len = self._data_len()
        if self.hover_idx is not None and self.hover_idx >= max_len:
            self.hover_idx = None
        self.viewport_changed.emit()
        self.update()

    def active_span_text(self) -> str:
        zoom_tag = f" · {self.zoom_factor():.1f}×" if self._is_zoomed else ""
        if self.mode == "hours":
            tot_h = sum(self.hours)
            if tot_h <= 0:
                return "24h"
            i0 = max(0, min(23, int(round(self.view_start))))
            i1 = max(0, min(23, int(round(self.view_end))))
            if self._is_zoomed:
                return f"{i0:02d}:00–{i1:02d}:59{zoom_tag}"
            peak_h = max(range(24), key=lambda h: self.hours[h])
            return f"peak {peak_h:02d}:00–{(peak_h + 1) % 24:02d}:00"
        if not self.timeline:
            return ""
        i0 = max(0, min(len(self.timeline) - 1, int(round(self.view_start))))
        i1 = max(0, min(len(self.timeline) - 1, int(round(self.view_end))))
        return f"{self.timeline[i0]['date']} → {self.timeline[i1]['date']}{zoom_tag}"

    def _rect(self) -> QRectF:
        return QRectF(
            self._pl,
            self._pt,
            max(10, self.width() - self._pl - self._pr),
            max(10, self.height() - self._pt - self._pb),
        )

    def _index_to_x(self, idx: float, r: QRectF, n: int) -> float:
        if n <= 1:
            return r.left() + r.width() * 0.5
        span = max(1e-6, self.view_end - self.view_start)
        return r.left() + ((idx - self.view_start) / span) * r.width()

    def _x_to_index(self, x: float, r: QRectF, n: int) -> float:
        if n <= 1:
            return 0.0
        span = max(1e-6, self.view_end - self.view_start)
        return self.view_start + ((x - r.left()) / r.width()) * span

    def wheelEvent(self, event):
        n = self._data_len()
        if n <= 2:
            event.ignore()
            return

        r = self._rect()
        delta = event.angleDelta()
        dy = delta.y()
        dx = delta.x()

        if (event.modifiers() & Qt.KeyboardModifier.ShiftModifier) or (dx != 0 and dy == 0):
            if self._is_zoomed:
                step = dx if dx != 0 else dy
                span = self.view_end - self.view_start
                self.pan_by_index_delta((-step / 120.0) * span * 0.18)
            event.accept()
            return

        if dy != 0:
            x = event.position().x()
            anchor_ratio = max(0.0, min(1.0, (x - r.left()) / max(1.0, r.width())))
            steps = dy / 120.0
            factor = math.pow(0.82, steps)
            self.zoom_by(factor, anchor_ratio)
            idx = int(round(max(0.0, min(float(n - 1), self._x_to_index(x, r, n)))))
            self.hover_idx = idx
            self.update()
            event.accept()
            return

        super().wheelEvent(event)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self._is_zoomed:
            r = self._rect()
            if r.contains(event.position()):
                self._panning = True
                self._pan_anchor_x = event.position().x()
                self._pan_start_v0 = self.view_start
                self._pan_start_v1 = self.view_end
                self._update_cursor()
                event.accept()
                return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        n = self._data_len()
        if n <= 0:
            return
        r = self._rect()
        x = event.position().x()

        if self._panning:
            span = self._pan_start_v1 - self._pan_start_v0
            dx_px = x - self._pan_anchor_x
            delta_idx = -(dx_px / max(1.0, r.width())) * span
            self.view_start = self._pan_start_v0 + delta_idx
            self.view_end = self._pan_start_v1 + delta_idx
            self._clamp_viewport()
            self.viewport_changed.emit()
            self.update()
            event.accept()
            return

        if r.left() - 10 <= x <= r.right() + 10:
            raw_idx = self._x_to_index(x, r, n)
            idx = int(round(max(0.0, min(float(n - 1), raw_idx))))
            if idx != self.hover_idx:
                self.hover_idx = idx
                self.update()
        elif self.hover_idx is not None:
            self.hover_idx = None
            self.update()

    def mouseReleaseEvent(self, event):
        if self._panning and event.button() == Qt.MouseButton.LeftButton:
            self._panning = False
            self._update_cursor()
            event.accept()
            return
        super().mouseReleaseEvent(event)

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self._is_zoomed:
            self._reset_viewport()
            self.viewport_changed.emit()
            self.update()
            event.accept()
            return
        super().mouseDoubleClickEvent(event)

    def leaveEvent(self, _event):
        if not self._panning and self.hover_idx is not None:
            self.hover_idx = None
            self.update()

    def _draw_scrollbar_indicator(self, p: QPainter, r: QRectF, n: int):
        if not self._is_zoomed or n <= 1:
            return
        max_idx = float(n - 1)
        y = self.height() - 3.5
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#17171C"))
        p.drawRoundedRect(QRectF(r.left(), y, r.width(), 2.0), 1.0, 1.0)

        t0 = max(0.0, self.view_start / max_idx)
        t1 = min(1.0, self.view_end / max_idx)
        thumb_w = max(24.0, (t1 - t0) * r.width())
        thumb_x = min(r.right() - thumb_w, r.left() + t0 * r.width())
        p.setBrush(QColor("#52525E"))
        p.drawRoundedRect(QRectF(thumb_x, y, thumb_w, 2.0), 1.0, 1.0)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.TextAntialiasing)

        r = self._rect()
        if self.mode == "hours":
            self._paint_peak_hours(p, r)
            self._draw_scrollbar_indicator(p, r, 24)
            p.end()
            return

        if not self.timeline:
            p.setPen(QColor("#52525B"))
            p.setFont(QFont("Segoe UI", 9))
            p.drawText(r, Qt.AlignmentFlag.AlignCenter, "Syncing history…")
            p.end()
            return

        n = len(self.timeline)
        vis_i0 = max(0, int(math.floor(self.view_start)))
        vis_i1 = min(n - 1, int(math.ceil(self.view_end)))

        vals = [d["cum_total"] if self.mode == "cumulative" else d["daily_total"] for d in self.timeline]
        vis_vals = vals[vis_i0 : vis_i1 + 1]
        y_max = max(1, max(vis_vals) if vis_vals else max(vals)) * 1.12

        axis_font = QFont("Cascadia Code", 8)
        p.setFont(axis_font)
        grid_pen = QPen(QColor("#15151A"), 1, Qt.PenStyle.SolidLine)
        for i in range(5):
            frac = i / 4.0
            y = r.bottom() - frac * r.height()
            p.setPen(grid_pen)
            p.drawLine(QPointF(r.left(), y), QPointF(r.right(), y))
            p.setPen(QColor("#52525E"))
            p.drawText(
                QRectF(0, y - 9, self._pl - 10, 18),
                Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter,
                fmt_compact(frac * y_max),
            )

        xs = [self._index_to_x(float(i), r, n) for i in range(n)]

        p.save()
        p.setClipRect(QRectF(r.left(), r.top() - 8, r.width() + 2, r.height() + 10))

        if self.mode == "cumulative":
            draw_i0 = max(0, vis_i0 - 1)
            draw_i1 = min(n - 1, vis_i1 + 1)
            pts = [
                QPointF(xs[i], r.bottom() - (vals[i] / y_max) * r.height())
                for i in range(draw_i0, draw_i1 + 1)
            ]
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
            grad.setColorAt(0.0, QColor(148, 163, 184, 38))
            grad.setColorAt(1.0, QColor(14, 14, 17, 0))
            p.fillPath(fill, QBrush(grad))

            p.setPen(QPen(QColor("#CBD5E1"), 1.75, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.drawPath(path)

            if draw_i1 == n - 1:
                last_pt = pts[-1]
                p.setBrush(QColor(226, 232, 240, 45))
                p.setPen(Qt.PenStyle.NoPen)
                p.drawEllipse(last_pt, 5.0, 5.0)
                p.setBrush(QColor("#F8FAFC"))
                p.drawEllipse(last_pt, 2.3, 2.3)
        else:
            vis_span = max(1.0, self.view_end - self.view_start + 1.0)
            slot_w = r.width() / vis_span
            bar_w = max(3.0, min(26.0, slot_w * 0.60))
            for i in range(vis_i0, vis_i1 + 1):
                d = self.timeline[i]
                cx = xs[i]
                h_cache = ((d["daily_cache_read"] + d["daily_cache_write"]) / y_max) * r.height()
                h_inp = (d["daily_input"] / y_max) * r.height()
                h_out = (d["daily_output"] / y_max) * r.height()
                alpha = 235 if (self.hover_idx is None or self.hover_idx == i) else 80
                yc = r.bottom()
                for sh, col in (
                    (h_cache, QColor(129, 140, 248, alpha)),
                    (h_inp, QColor(96, 165, 250, alpha)),
                    (h_out, QColor(94, 234, 212, alpha)),
                ):
                    if sh > 0.5:
                        p.setBrush(col)
                        p.setPen(Qt.PenStyle.NoPen)
                        p.drawRoundedRect(QRectF(cx - bar_w / 2, yc - sh, bar_w, sh), 1.8, 1.8)
                        yc -= sh

        p.restore()

        p.setPen(QColor("#52525E"))
        p.setFont(axis_font)
        vis_count = vis_i1 - vis_i0 + 1
        lc = min(6, vis_count)
        if lc == 1:
            idxs = [vis_i0]
        else:
            idxs = sorted({vis_i0 + int(round(i * (vis_count - 1) / (lc - 1))) for i in range(lc)})
        for idx in idxs:
            cx = xs[idx]
            if cx < r.left() - 16 or cx > r.right() + 16:
                continue
            ds = self.timeline[idx]["date"]
            try:
                label = datetime.strptime(ds, "%Y-%m-%d").strftime("%b %d")
            except ValueError:
                label = ds
            p.drawText(QRectF(cx - 30, r.bottom() + 5, 60, 16), Qt.AlignmentFlag.AlignCenter, label)

        if not self._panning and self.hover_idx is not None and vis_i0 <= self.hover_idx <= vis_i1:
            d = self.timeline[self.hover_idx]
            hx = xs[self.hover_idx]
            if r.left() - 2 <= hx <= r.right() + 2:
                hy = r.bottom() - (vals[self.hover_idx] / y_max) * r.height()

                p.setPen(QPen(QColor(255, 255, 255, 32), 1, Qt.PenStyle.DashLine))
                p.drawLine(QPointF(hx, r.top()), QPointF(hx, r.bottom()))

                if self.mode == "cumulative":
                    p.setBrush(QColor("#FAFAFA"))
                    p.setPen(QPen(QColor("#64748B"), 1.8))
                    p.drawEllipse(QPointF(hx, hy), 3.3, 3.3)

                try:
                    nd = datetime.strptime(d["date"], "%Y-%m-%d").strftime("%b %d, %Y")
                except ValueError:
                    nd = d["date"]

                lines = [
                    (nd, QColor("#FAFAFA"), True),
                    (f"Lifetime   {fmt_compact(d['cum_total'])}  ({fmt_usd(d['cum_cost'])})", QColor("#D4D4D8"), False),
                    (f"Day        +{fmt_compact(d['daily_total'])}  ({fmt_usd(d['daily_cost'])})", QColor("#34D399"), False),
                    (f"Cache      {fmt_compact(d['daily_cache_read'] + d['daily_cache_write'])}", QColor("#A1A1AA"), False),
                    (f"In / Out   {fmt_compact(d['daily_input'])} / {fmt_compact(d['daily_output'])}", QColor("#71717A"), False),
                ]
                self._draw_tooltip(p, r, hx, hy, lines)

        self._draw_scrollbar_indicator(p, r, n)
        p.end()

    def _paint_peak_hours(self, p: QPainter, r: QRectF):
        tot = sum(self.hours)
        if tot <= 0:
            p.setPen(QColor("#52525B"))
            p.setFont(QFont("Segoe UI", 9))
            p.drawText(r, Qt.AlignmentFlag.AlignCenter, "No hourly data yet")
            return

        vis_h0 = max(0, int(math.floor(self.view_start)))
        vis_h1 = min(23, int(math.ceil(self.view_end)))
        vis_vals = self.hours[vis_h0 : vis_h1 + 1]
        max_h = max(vis_vals) if vis_vals else (max(self.hours) or 1)
        y_max = max(1, max_h) * 1.15
        peak_h = max(range(24), key=lambda h: self.hours[h])
        now_h = datetime.now().astimezone().hour

        axis_font = QFont("Cascadia Code", 8)
        p.setFont(axis_font)
        grid_pen = QPen(QColor("#15151A"), 1, Qt.PenStyle.SolidLine)
        for i in range(5):
            frac = i / 4.0
            y = r.bottom() - frac * r.height()
            p.setPen(grid_pen)
            p.drawLine(QPointF(r.left(), y), QPointF(r.right(), y))
            p.setPen(QColor("#52525E"))
            p.drawText(
                QRectF(0, y - 9, self._pl - 10, 18),
                Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter,
                fmt_compact(frac * y_max),
            )

        xs = [self._index_to_x(float(h), r, 24) for h in range(24)]
        vis_span = max(1.0, self.view_end - self.view_start + 1.0)
        bar_w = max(5.0, min(26.0, (r.width() / vis_span) * 0.62))

        p.save()
        p.setClipRect(QRectF(r.left(), r.top() - 4, r.width() + 2, r.height() + 6))
        for h in range(vis_h0, vis_h1 + 1):
            val = self.hours[h]
            bh = (val / y_max) * r.height()
            alpha = 240 if (self.hover_idx is None or self.hover_idx == h) else 80
            if h == peak_h:
                col = QColor(167, 139, 250, alpha)
            elif h == now_h:
                col = QColor(52, 211, 153, alpha)
            else:
                col = QColor(113, 113, 122, int(alpha * 0.62))

            if bh > 0.5:
                p.setBrush(col)
                p.setPen(Qt.PenStyle.NoPen)
                p.drawRoundedRect(QRectF(xs[h] - bar_w / 2, r.bottom() - bh, bar_w, bh), 2.0, 2.0)
        p.restore()

        p.setPen(QColor("#52525E"))
        p.setFont(axis_font)
        step = 1 if vis_span <= 8 else (2 if vis_span <= 14 else 4)
        for h in range(vis_h0, vis_h1 + 1):
            if h % step == 0 or h == vis_h1:
                cx = xs[h]
                if r.left() - 12 <= cx <= r.right() + 12:
                    p.drawText(QRectF(cx - 18, r.bottom() + 5, 36, 16), Qt.AlignmentFlag.AlignCenter, f"{h:02d}h")

        if not self._panning and self.hover_idx is not None and vis_h0 <= self.hover_idx <= vis_h1:
            h = self.hover_idx
            val = self.hours[h]
            hx = xs[h]
            if r.left() - 2 <= hx <= r.right() + 2:
                hy = r.bottom() - (val / y_max) * r.height()
                pct = (val / tot) * 100.0
                tag = "  (Peak)" if h == peak_h else ("  (Now)" if h == now_h else "")
                lines = [
                    (f"{h:02d}:00 – {(h + 1) % 24:02d}:00{tag}", QColor("#FAFAFA"), True),
                    (f"Tokens   {fmt_compact(val)}", QColor("#D4D4D8"), False),
                    (f"Share    {pct:.1f}% of lifetime", QColor("#34D399"), False),
                ]
                self._draw_tooltip(p, r, hx, hy, lines)

    @staticmethod
    def _draw_tooltip(p: QPainter, r: QRectF, hx: float, hy: float, lines: list[tuple[str, QColor, bool]]):
        tf = QFont("Cascadia Code", 8)
        tb = QFont("Segoe UI", 8, QFont.Weight.DemiBold)
        fm = QFontMetrics(tf)
        bw = max(fm.horizontalAdvance(t) for t, _, _ in lines) + 24
        bh = len(lines) * 16 + 14

        tx = hx + 12 if hx + 12 + bw < r.right() else hx - bw - 12
        ty = max(r.top() + 4, min(hy - bh / 2, r.bottom() - bh - 4))

        p.setBrush(QColor(15, 15, 19, 246))
        p.setPen(QPen(QColor("#26262E"), 1))
        p.drawRoundedRect(QRectF(tx, ty, bw, bh), 7, 7)

        yc = ty + 7
        for txt, col, bold in lines:
            p.setFont(tb if bold else tf)
            p.setPen(col)
            p.drawText(QRectF(tx + 12, yc, bw - 24, 16), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, txt)
            yc += 16


# ---------------------------------------------------------------------------
# Custom Vector Taskbar Icon
# ---------------------------------------------------------------------------
def build_app_icon() -> QIcon:
    pix = QPixmap(64, 64)
    pix.fill(Qt.GlobalColor.transparent)
    p = QPainter(pix)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)

    p.setBrush(QColor("#0E0E11"))
    p.setPen(QPen(QColor("#26262E"), 2))
    p.drawRoundedRect(QRectF(2, 2, 60, 60), 15, 15)

    path = QPainterPath()
    path.moveTo(32, 14)
    path.lineTo(48, 48)
    path.lineTo(40, 48)
    path.lineTo(32, 30)
    path.lineTo(24, 48)
    path.lineTo(16, 48)
    path.closeSubpath()

    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(QColor("#F4F4F5"))
    p.drawPath(path)
    p.end()
    return QIcon(pix)


# ---------------------------------------------------------------------------
# Main Minimal Professional Frameless Dashboard
# ---------------------------------------------------------------------------
class AntigravityMonitor(QMainWindow):
    def __init__(self, app_icon: QIcon, start_minimized: bool = False):
        super().__init__()
        self.app_icon = app_icon
        self._start_minimized = start_minimized
        self._really_quitting = False
        self._tray_tip_shown = False

        self.setWindowTitle("Antigravity")
        self.setWindowIcon(app_icon)
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.Window)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setMinimumSize(900, 620)
        self.resize(1120, 730)

        self.summary: dict | None = None
        self.quotas: dict[str, dict] = {}
        self.account_count: int = 0
        self.cached_agy_bin: str = ""
        self._snap_dirty: bool = False
        self._tick_count: int = 0
        self._hud_pos: tuple[int, int] | None = None

        self._bucket_baseline: dict[tuple[str, str, str], tuple[float, bool]] = {}
        self._low_warned: set[tuple[str, str, str]] = set()
        self._quota_history: dict[tuple[str, str], list[tuple[float, float]]] = defaultdict(list)
        self._last_alert_mono: float = 0.0
        self._reset_banner_until: float = 0.0
        self._pulse_active: bool = False
        self._pulse_phase: bool = False
        self._pulse_color: str = "#34D399"
        self._repeat_chimes_left: int = 0
        self._is_temp_topmost: bool = False

        self._stop_event = threading.Event()
        self._tok_force = threading.Event()
        self._quota_wake = threading.Event()
        self._quota_now = threading.Event()
        self._tok_engine: LiveTokenEngine | None = None
        self._quota_engine: LiveQuotaEngine | None = None

        self.hud = FloatingHud()
        self.hud.expand_requested.connect(self._exit_hud_mode)
        self.hud.position_changed.connect(self._on_hud_moved)

        self._build_ui()
        self._setup_tray()
        self._apply_styles()
        self._bind_shortcuts()
        self._load_snapshot()

        self._resizer = FramelessEdgeResizer(self)
        app = QApplication.instance()
        if app is not None:
            app.installEventFilter(self._resizer)

        self.clock = QTimer(self)
        self.clock.timeout.connect(self._on_second_tick)
        self.clock.start(1000)

        self._pulse_timer = QTimer(self)
        self._pulse_timer.timeout.connect(self._on_pulse_tick)

        self._chime_repeat_timer = QTimer(self)
        self._chime_repeat_timer.timeout.connect(self._on_repeat_chime)

        QTimer.singleShot(0, self._start_engines)

    def _setup_tray(self):
        self.tray = QSystemTrayIcon(self.app_icon, self)
        self.tray.setToolTip("Antigravity Monitor")

        menu = QMenu()
        menu.setStyleSheet(DARK_MENU_QSS)
        act_open = QAction("Open Dashboard", self)
        act_open.triggered.connect(self._bring_to_front)

        act_hud = QAction("Floating Mini HUD", self)
        act_hud.triggered.connect(self._enter_hud_mode)

        menu.addAction(act_open)
        menu.addAction(act_hud)
        menu.addSeparator()

        if sys.platform == "win32":
            self.act_startup = QAction("Launch on Windows Startup", self)
            self.act_startup.setCheckable(True)
            self.act_startup.setChecked(is_windows_startup_enabled())
            self.act_startup.toggled.connect(self._on_startup_toggled)
            menu.addAction(self.act_startup)

        act_exp_csv = QAction("Export CSV…", self)
        act_exp_csv.triggered.connect(self._export_csv)
        act_exp_json = QAction("Export JSON…", self)
        act_exp_json.triggered.connect(self._export_json)
        menu.addAction(act_exp_csv)
        menu.addAction(act_exp_json)
        menu.addSeparator()

        act_quit = QAction("Quit", self)
        act_quit.triggered.connect(self._quit_app)
        menu.addAction(act_quit)

        self.tray.setContextMenu(menu)
        self.tray.activated.connect(self._on_tray_activated)
        self.tray.messageClicked.connect(self._bring_to_front)
        self.tray.show()

    def _on_startup_toggled(self, checked: bool):
        ok = set_windows_startup(checked)
        if not ok and hasattr(self, "act_startup"):
            self.act_startup.blockSignals(True)
            self.act_startup.setChecked(is_windows_startup_enabled())
            self.act_startup.blockSignals(False)

    def _on_tray_activated(self, reason):
        if reason in (
            QSystemTrayIcon.ActivationReason.Trigger,
            QSystemTrayIcon.ActivationReason.DoubleClick,
        ):
            self._bring_to_front()

    def _start_engines(self):
        self._tok_engine = LiveTokenEngine(self._stop_event, self._tok_force)
        self._tok_engine.summary_ready.connect(self._on_summary_ready)
        self._tok_engine.start()

        self._quota_engine = LiveQuotaEngine(
            self._stop_event,
            self._quota_wake,
            self._quota_now,
            self.cached_agy_bin,
        )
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

        shell_lay = QVBoxLayout(self.shell)
        shell_lay.setContentsMargins(0, 0, 0, 0)
        shell_lay.setSpacing(0)

        # ---- Clean Architectural Title Bar ----
        self.header = DragHeader(self)
        self.header.setFixedHeight(44)
        top = QHBoxLayout(self.header)
        top.setContentsMargins(18, 0, 12, 0)
        top.setSpacing(8)

        brand = BrandMark()
        title = QLabel("Antigravity")
        title.setObjectName("AppTitle")

        slash = QLabel("/")
        slash.setObjectName("HeaderSlash")

        self.status_lbl = QLabel("live")
        self.status_lbl.setObjectName("MutedMono")

        self.pulse_dot = QFrame()
        self.pulse_dot.setFixedSize(5, 5)
        self.pulse_dot.setStyleSheet("background-color: #34D399; border-radius: 2px; border: none;")

        self.speed_pill = QLabel("")
        self.speed_pill.setObjectName("SpeedBadge")
        self.speed_pill.setVisible(False)

        top.addWidget(brand)
        top.addWidget(title)
        top.addWidget(slash)
        top.addWidget(self.pulse_dot)
        top.addWidget(self.status_lbl)
        top.addWidget(self.speed_pill)
        top.addStretch()

        # Crisp vector toolbar icons (no clunky pill borders)
        self.hud_btn = VectorIconButton("hud", "Floating Mini HUD (Ctrl+H)")
        self.hud_btn.clicked.connect(self._enter_hud_mode)

        self.export_btn = VectorIconButton("export", "Export CSV / JSON (Ctrl+E)")
        self.export_btn.clicked.connect(self._show_export_menu)

        self.bell_btn = VectorIconButton("bell", "Quota alert sounds: ON (Ctrl+M)", checkable=True)
        self.bell_btn.setChecked(True)
        self.bell_btn.toggled.connect(self._on_alert_toggled)

        self.refresh_btn = VectorIconButton("refresh", "Refresh (F5)")
        self.refresh_btn.clicked.connect(self._force_refresh)

        top.addWidget(self.hud_btn)
        top.addWidget(self.export_btn)
        top.addWidget(self.bell_btn)
        top.addWidget(self.refresh_btn)
        top.addSpacing(2)
        top.addWidget(make_vline("#1E1E24", height=14))
        top.addSpacing(2)

        btn_min = VectorIconButton("min", "Minimize")
        btn_min.clicked.connect(self.showMinimized)

        self.btn_max = VectorIconButton("max", "Maximize")
        self.btn_max.clicked.connect(self._toggle_max)

        btn_close = VectorIconButton("close", "Hide to System Tray (Ctrl+Q to quit)", danger_hover=True)
        btn_close.clicked.connect(self.close)

        top.addWidget(btn_min)
        top.addWidget(self.btn_max)
        top.addWidget(btn_close)

        shell_lay.addWidget(self.header)
        shell_lay.addWidget(make_hline("#18181D"))

        # ---- Main Content Canvas ----
        body = QWidget()
        body.setStyleSheet("background: transparent;")
        root = QVBoxLayout(body)
        root.setContentsMargins(18, 14, 18, 16)
        root.setSpacing(12)
        shell_lay.addWidget(body, stretch=1)

        # ---- Dismissible Alert Banner (Hidden Until Triggered) ----
        self.alert_banner = QFrame()
        self.alert_banner.setObjectName("AlertBanner")
        self.alert_banner.setVisible(False)
        ab_lay = QHBoxLayout(self.alert_banner)
        ab_lay.setContentsMargins(14, 8, 10, 8)
        ab_lay.setSpacing(10)

        self.ab_dot = QFrame()
        self.ab_dot.setFixedSize(6, 6)
        self.ab_dot.setStyleSheet("background-color: #34D399; border-radius: 3px; border: none;")
        self.alert_banner_lbl = QLabel("")
        self.alert_banner_lbl.setObjectName("AlertBannerText")

        ab_dismiss = QPushButton("Dismiss")
        ab_dismiss.setObjectName("AlertDismissBtn")
        ab_dismiss.setCursor(Qt.CursorShape.PointingHandCursor)
        ab_dismiss.clicked.connect(self._dismiss_alert)

        ab_lay.addWidget(self.ab_dot)
        ab_lay.addWidget(self.alert_banner_lbl, stretch=1)
        ab_lay.addWidget(ab_dismiss)
        root.addWidget(self.alert_banner)

        # ---- Surface 1: Unified 5-Column KPI Strip ----
        kpi_surface = QFrame()
        kpi_surface.setObjectName("Surface")
        kpi_lay = QHBoxLayout(kpi_surface)
        kpi_lay.setContentsMargins(0, 0, 0, 0)
        kpi_lay.setSpacing(0)

        self.kpi_total = KpiColumn("Lifetime Tokens", "#FAFAFA")
        self.kpi_usd = KpiColumn("Est. Value", "#34D399")
        self.kpi_cache = KpiColumn("Cache", "#FAFAFA")
        self.kpi_input = KpiColumn("Input", "#FAFAFA")
        self.kpi_output = KpiColumn("Output", "#FAFAFA")

        for idx, col in enumerate((self.kpi_total, self.kpi_usd, self.kpi_cache, self.kpi_input, self.kpi_output)):
            if idx > 0:
                kpi_lay.addWidget(make_vline("#17171C"))
            kpi_lay.addWidget(col, stretch=1)

        root.addWidget(kpi_surface)

        # ---- Surface 2: Unified Quota + Breakdown Panel ----
        quota_surface = QFrame()
        quota_surface.setObjectName("Surface")
        qs_lay = QVBoxLayout(quota_surface)
        qs_lay.setContentsMargins(0, 0, 0, 0)
        qs_lay.setSpacing(0)

        q_top = QHBoxLayout()
        q_top.setContentsMargins(0, 0, 0, 0)
        q_top.setSpacing(0)
        self.tile_gemini = QuotaPane("Gemini Models")
        self.tile_claude = QuotaPane("Claude & GPT")
        self.tile_gemini.countdown_reached.connect(self._on_countdown_reached)
        self.tile_claude.countdown_reached.connect(self._on_countdown_reached)
        q_top.addWidget(self.tile_gemini, stretch=1)
        q_top.addWidget(make_vline("#17171C"))
        q_top.addWidget(self.tile_claude, stretch=1)

        q_bot = QHBoxLayout()
        q_bot.setContentsMargins(0, 0, 0, 0)
        q_bot.setSpacing(0)
        self.model_share_card = ModelSharePane()
        self.thinking_card = ThinkingSplitPane()
        q_bot.addWidget(self.model_share_card, stretch=13)
        q_bot.addWidget(make_vline("#17171C"))
        q_bot.addWidget(self.thinking_card, stretch=7)

        qs_lay.addLayout(q_top)
        qs_lay.addWidget(make_hline("#17171C"))
        qs_lay.addLayout(q_bot)
        root.addWidget(quota_surface)

        # ---- Surface 3 & 4: Usage Graph (Left) + Top Sessions (Right) ----
        bottom = QHBoxLayout()
        bottom.setSpacing(12)

        graph_panel = QFrame()
        graph_panel.setObjectName("Surface")
        gl = QVBoxLayout(graph_panel)
        gl.setContentsMargins(18, 14, 18, 12)
        gl.setSpacing(10)

        gh = QHBoxLayout()
        gh.setSpacing(8)
        g_title = QLabel("Usage")
        g_title.setObjectName("PaneTitle")
        self.graph_meta = QLabel("")
        self.graph_meta.setObjectName("MutedMono")

        # Clean borderless inline tabs for Range Zoom
        self.range_box = QWidget()
        self.range_box.setStyleSheet("background: transparent;")
        rl = QHBoxLayout(self.range_box)
        rl.setContentsMargins(0, 0, 0, 0)
        rl.setSpacing(2)

        self.range_group = QButtonGroup(self)
        self.range_group.setExclusive(True)
        self._range_btns: dict[str, QPushButton] = {}
        for idx, rk in enumerate(("7D", "30D", "90D", "ALL")):
            rb = QPushButton(rk)
            rb.setObjectName("TabSmall")
            rb.setCheckable(True)
            if rk == "ALL":
                rb.setChecked(True)
            rb.setCursor(Qt.CursorShape.PointingHandCursor)
            self.range_group.addButton(rb, idx)
            self._range_btns[rk] = rb
            rl.addWidget(rb)
        self.range_group.idClicked.connect(self._on_range_clicked)

        # Clean inline segmented control for Mode
        mode_box = QFrame()
        mode_box.setObjectName("TabTrack")
        ml = QHBoxLayout(mode_box)
        ml.setContentsMargins(2, 2, 2, 2)
        ml.setSpacing(2)

        self.mode_group = QButtonGroup(self)
        self.mode_group.setExclusive(True)
        self._mode_btns: dict[str, QPushButton] = {}
        for idx, (m_key, m_lbl) in enumerate((("cumulative", "Lifetime"), ("daily", "Daily"), ("hours", "Hours"))):
            mb = QPushButton(m_lbl)
            mb.setObjectName("TabBtn")
            mb.setCheckable(True)
            if m_key == "cumulative":
                mb.setChecked(True)
            mb.setCursor(Qt.CursorShape.PointingHandCursor)
            self.mode_group.addButton(mb, idx)
            self._mode_btns[m_key] = mb
            ml.addWidget(mb)
        self.mode_group.idClicked.connect(self._on_mode_clicked)

        gh.addWidget(g_title)
        gh.addWidget(self.graph_meta)
        gh.addStretch()
        gh.addWidget(self.range_box)
        gh.addWidget(make_vline("#1E1E24", height=12))
        gh.addWidget(mode_box)
        gl.addLayout(gh)

        self.graph = TokenGraph()
        self.graph.viewport_changed.connect(self._on_graph_viewport_changed)
        gl.addWidget(self.graph, stretch=1)

        self.top_sessions_card = TopSessionsPanel()

        bottom.addWidget(graph_panel, stretch=13)
        bottom.addWidget(self.top_sessions_card, stretch=7)
        root.addLayout(bottom, stretch=1)

    def _apply_styles(self, radius: int | None = None, shell_border: str | None = None):
        if radius is None:
            radius = 0 if self.isMaximized() else 12
        border_col = shell_border or "#1D1D23"
        border_w = 2 if shell_border else 1
        self.setStyleSheet(
            f"""
            QFrame#WindowShell {{
                background-color: #09090B;
                border: {border_w}px solid {border_col};
                border-radius: {radius}px;
                font-family: 'Segoe UI', 'Inter', sans-serif;
                color: #F4F4F5;
            }}
            QLabel {{ background: transparent; border: none; }}
            QLabel#AppTitle {{ font-size: 13px; font-weight: 600; letter-spacing: -0.2px; color: #F4F4F5; }}
            QLabel#HeaderSlash {{ font-size: 12px; color: #2E2E36; }}
            QLabel#PaneTitle {{ font-size: 12.5px; font-weight: 600; color: #E4E4E7; }}
            QLabel#MicroLabel {{ font-size: 9px; font-weight: 600; letter-spacing: 0.9px; color: #63636E; }}
            QLabel#KpiValue {{ font-size: 21px; font-weight: 600; letter-spacing: -0.5px; }}
            QLabel#QuotaPct {{ font-size: 16px; font-weight: 600; font-family: 'Cascadia Code', 'Consolas', monospace; }}
            QLabel#MutedMono {{ font-size: 10px; color: #63636E; font-family: 'Cascadia Code', 'Consolas', monospace; }}
            QLabel#SessionName {{ font-size: 11px; font-weight: 600; color: #E4E4E7; }}
            QLabel#SessionVal {{ font-size: 10.5px; font-weight: 600; color: #D4D4D8; font-family: 'Cascadia Code', 'Consolas', monospace; }}
            QLabel#SessionAi {{ font-size: 9.5px; font-weight: 500; color: #A1A1AA; }}
            QLabel#SessionMeta {{ font-size: 9px; color: #63636E; font-family: 'Cascadia Code', 'Consolas', monospace; }}

            QLabel#SpeedBadge {{
                background-color: #14141A;
                color: #D4D4D8;
                border: 1px solid #23232C;
                border-radius: 5px;
                padding: 1px 7px;
                font-size: 10px;
                font-weight: 500;
                font-family: 'Cascadia Code', 'Consolas', monospace;
            }}

            QFrame#Surface {{
                background-color: #0E0E11;
                border: 1px solid #1A1A1F;
                border-radius: 10px;
            }}

            QFrame#AlertBanner {{
                background-color: rgba(52, 211, 153, 0.09);
                border: 1px solid rgba(52, 211, 153, 0.32);
                border-radius: 8px;
            }}
            QLabel#AlertBannerText {{ font-size: 11.5px; font-weight: 500; color: #D1FAE5; }}
            QPushButton#AlertDismissBtn {{
                background-color: rgba(255, 255, 255, 0.06);
                color: #D4D4D8;
                border: 1px solid rgba(255, 255, 255, 0.14);
                border-radius: 5px;
                padding: 3px 10px;
                font-size: 10px;
                font-weight: 500;
            }}
            QPushButton#AlertDismissBtn:hover {{ background-color: rgba(255, 255, 255, 0.12); color: #FAFAFA; }}

            QFrame#TabTrack {{
                background-color: #09090B;
                border: 1px solid #1B1B21;
                border-radius: 6px;
            }}
            QPushButton#TabBtn, QPushButton#TabSmall {{
                background-color: transparent;
                color: #63636E;
                border: none;
                border-radius: 4px;
                font-weight: 600;
            }}
            QPushButton#TabBtn {{ padding: 3px 9px; font-size: 10.5px; }}
            QPushButton#TabSmall {{ padding: 3px 6px; font-size: 9.5px; font-family: 'Cascadia Code', 'Consolas', monospace; }}
            QPushButton#TabBtn:hover, QPushButton#TabSmall:hover {{ color: #D4D4D8; }}
            QPushButton#TabBtn:checked {{
                background-color: #1D1D23;
                color: #FAFAFA;
            }}
            QPushButton#TabSmall:checked {{
                background-color: #18181E;
                color: #E4E4E7;
            }}

            QPushButton#IconAction, QPushButton#IconActionDanger {{
                background-color: transparent;
                border: none;
                border-radius: 6px;
            }}
            QPushButton#IconAction:hover {{ background-color: #17171C; }}
            QPushButton#IconActionDanger:hover {{ background-color: rgba(224, 108, 117, 0.16); }}
            """
        )

    def _bind_shortcuts(self):
        QShortcut(QKeySequence("F5"), self, activated=self._force_refresh)
        QShortcut(QKeySequence("Ctrl+R"), self, activated=self._force_refresh)
        QShortcut(QKeySequence("Ctrl+M"), self, activated=self.bell_btn.toggle)
        QShortcut(QKeySequence("Ctrl+H"), self, activated=self._toggle_hud_mode)
        QShortcut(QKeySequence("Ctrl+E"), self, activated=self._show_export_menu)
        QShortcut(QKeySequence("Ctrl+0"), self, activated=self._reset_graph_zoom)
        QShortcut(QKeySequence("Escape"), self, activated=self._dismiss_alert)
        QShortcut(QKeySequence("Ctrl+Q"), self, activated=self._quit_app)

    # -----------------------------------------------------------------------
    # Graph Controls
    # -----------------------------------------------------------------------
    def _on_graph_viewport_changed(self):
        self.graph_meta.setText(self.graph.active_span_text())

    def _reset_graph_zoom(self):
        self.graph._reset_viewport()
        self.graph.viewport_changed.emit()
        self.graph.update()

    def _on_mode_clicked(self, idx: int):
        mode = ("cumulative", "daily", "hours")[idx]
        self.graph.set_mode(mode)
        self.range_box.setVisible(mode != "hours")
        self.graph_meta.setText(self.graph.active_span_text())
        self._snap_dirty = True

    def _on_range_clicked(self, idx: int):
        rk = ("7D", "30D", "90D", "ALL")[idx]
        self.graph.set_range(rk)
        self.graph_meta.setText(self.graph.active_span_text())
        self._snap_dirty = True

    # -----------------------------------------------------------------------
    # Floating HUD Mode
    # -----------------------------------------------------------------------
    def _toggle_hud_mode(self):
        if self.hud.isVisible():
            self._exit_hud_mode()
        else:
            self._enter_hud_mode()

    def _enter_hud_mode(self):
        self._update_hud_text()
        self.hud.adjustSize()
        if self._hud_pos is not None and self._is_point_on_screen(*self._hud_pos):
            self.hud.move(*self._hud_pos)
        else:
            screen = QApplication.primaryScreen()
            if screen is not None:
                ag = screen.availableGeometry()
                self.hud.move(ag.right() - self.hud.width() - 18, ag.bottom() - self.hud.height() - 18)
        self.hide()
        self.hud.show()
        self.hud.raise_()

    def _exit_hud_mode(self):
        self.hud.hide()
        self._bring_to_front()

    def _on_hud_moved(self, x: int, y: int):
        self._hud_pos = (x, y)
        self._snap_dirty = True

    def _update_hud_text(self):
        q_list = list(self.quotas.values())
        gw, gr, _gf, _gfd = self._aggregate_group(q_list, "gemini") if q_list else (None, None, None, False)
        cw, cr, _cf, _cfd = self._aggregate_group(q_list, "claude") if q_list else (None, None, None, False)

        parts = []
        if gw is not None:
            cd = f" {fmt_countdown(gr, compact=True)}" if (gw == 0 and gr) else ""
            parts.append(f"Gemini {gw:.0f}%{cd}")
        if cw is not None:
            cd = f" {fmt_countdown(cr, compact=True)}" if (cw == 0 and cr) else ""
            parts.append(f"Claude {cw:.0f}%{cd}")

        today_usd = self.summary.get("today_cost", 0.0) if self.summary else 0.0
        parts.append(f"Today {fmt_usd(today_usd)}")

        speed = self.summary.get("live_tok_per_min", 0.0) if self.summary else 0.0
        if speed >= 100:
            parts.append(f"{fmt_compact(speed)}/m")

        dot_col = "#A78BFA" if speed >= 100 else ("#E5A95C" if (gw is not None and 0 < gw < 15) else "#34D399")
        self.hud.update_hud("  ·  ".join(parts), dot_col)

    # -----------------------------------------------------------------------
    # One-Click CSV / JSON Export
    # -----------------------------------------------------------------------
    def _show_export_menu(self):
        menu = QMenu(self)
        menu.setStyleSheet(DARK_MENU_QSS)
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
        stamp = datetime.now().strftime("%Y-%m-%d")
        default_path = str(Path.home() / f"antigravity_usage_{stamp}.csv")
        path, _ = QFileDialog.getSaveFileName(self, "Export Daily Usage CSV", default_path, "CSV Files (*.csv)")
        if not path:
            return
        try:
            with open(path, "w", newline="", encoding="utf-8") as fh:
                writer = csv.writer(fh)
                writer.writerow(
                    [
                        "date",
                        "daily_tokens",
                        "cumulative_tokens",
                        "input_tokens",
                        "cache_read_tokens",
                        "cache_write_tokens",
                        "output_tokens",
                        "thinking_tokens",
                        "daily_usd",
                        "cumulative_usd",
                    ]
                )
                for row in self.summary["timeline"]:
                    writer.writerow(
                        [
                            row["date"],
                            row["daily_total"],
                            row["cum_total"],
                            row["daily_input"],
                            row["daily_cache_read"],
                            row["daily_cache_write"],
                            row["daily_output"],
                            row.get("daily_thinking", 0),
                            f"{row['daily_cost']:.4f}",
                            f"{row['cum_cost']:.4f}",
                        ]
                    )
            self._send_windows_notification("Export Complete", f"Saved CSV to {Path(path).name}")
        except OSError:
            pass

    def _export_json(self):
        if not self.summary:
            return
        stamp = datetime.now().strftime("%Y-%m-%d")
        default_path = str(Path.home() / f"antigravity_report_{stamp}.json")
        path, _ = QFileDialog.getSaveFileName(self, "Export Full Usage Report JSON", default_path, "JSON Files (*.json)")
        if not path:
            return
        try:
            payload = {
                "exported_at": datetime.now(timezone.utc).isoformat(),
                "accounts": self.account_count,
                "summary": self.summary,
            }
            Path(path).write_text(json.dumps(payload, indent=2), encoding="utf-8")
            self._send_windows_notification("Export Complete", f"Saved JSON report to {Path(path).name}")
        except OSError:
            pass

    # -----------------------------------------------------------------------
    # Window State & Geometry Restoration
    # -----------------------------------------------------------------------
    @staticmethod
    def _is_point_on_screen(x: int, y: int) -> bool:
        for scr in QApplication.screens():
            if scr.availableGeometry().adjusted(-40, -40, 40, 40).contains(x, y):
                return True
        return False

    def _restore_geometry(self, geom: list):
        if not isinstance(geom, list) or len(geom) < 5:
            return
        try:
            x, y, w, h, is_max = int(geom[0]), int(geom[1]), int(geom[2]), int(geom[3]), bool(geom[4])
        except (TypeError, ValueError):
            return
        w = max(self.minimumWidth(), min(w, 3840))
        h = max(self.minimumHeight(), min(h, 2160))
        target = QRect(x, y, w, h)
        visible_on_any = any(scr.availableGeometry().intersects(target) for scr in QApplication.screens())
        if visible_on_any:
            self.setGeometry(target)
        else:
            self.resize(w, h)
        if is_max and not self._start_minimized:
            self.showMaximized()

    def _toggle_max(self):
        if self.isMaximized():
            self.showNormal()
        else:
            self.showMaximized()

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
            self._apply_styles(
                radius=0 if maximized else 12,
                shell_border=self._pulse_color if (self._pulse_active and self._pulse_phase) else None,
            )
            self._snap_dirty = True
        elif etype == QEvent.Type.ActivationChange:
            if self.isActiveWindow():
                win32_flash_taskbar(int(self.winId()), False)
                self._chime_repeat_timer.stop()
                self._repeat_chimes_left = 0
                if self._is_temp_topmost:
                    self._is_temp_topmost = False
                    win32_release_topmost(int(self.winId()))
        super().changeEvent(event)

    def _force_refresh(self):
        self._tok_force.set()
        self._quota_now.set()

    def _on_countdown_reached(self):
        self._quota_now.set()

    def _on_alert_toggled(self, checked: bool):
        state = "ON" if checked else "OFF"
        self.bell_btn.setToolTip(f"Quota alert sounds: {state} (Ctrl+M)")
        self._snap_dirty = True
        self._update_status_line()

    # -----------------------------------------------------------------------
    # Multi-Layer Alert Pipeline (Reset + Low-Quota <15% Warning)
    # -----------------------------------------------------------------------
    def _bring_to_front(self):
        if self.hud.isVisible():
            self.hud.hide()
        was_minimized = self.isMinimized()
        if not self.isVisible():
            self.show()
        if was_minimized:
            self.setWindowState((self.windowState() & ~Qt.WindowState.WindowMinimized) | Qt.WindowState.WindowActive)
            self.showNormal()
        self.raise_()
        self.activateWindow()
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

    def _start_visual_pulse(self, color: str = "#34D399"):
        self._pulse_color = color
        self._pulse_active = True
        self._pulse_phase = True
        self._apply_styles(shell_border=color)
        if not self._pulse_timer.isActive():
            self._pulse_timer.start(480)

    def _stop_visual_pulse(self):
        self._pulse_active = False
        self._pulse_phase = False
        self._pulse_timer.stop()
        self._apply_styles(shell_border=None)

    def _on_pulse_tick(self):
        if not self._pulse_active:
            self._pulse_timer.stop()
            return
        self._pulse_phase = not self._pulse_phase
        dim = "#134E4A" if self._pulse_color == "#34D399" else "#78350F"
        self._apply_styles(shell_border=self._pulse_color if self._pulse_phase else dim)

    def _on_repeat_chime(self):
        if self._repeat_chimes_left <= 0 or not self.bell_btn.isChecked() or self.isActiveWindow():
            self._chime_repeat_timer.stop()
            self._repeat_chimes_left = 0
            return
        self._repeat_chimes_left -= 1
        play_chime("reset")

    def _dismiss_alert(self):
        self.alert_banner.setVisible(False)
        self._stop_visual_pulse()
        self._chime_repeat_timer.stop()
        self._repeat_chimes_left = 0
        win32_flash_taskbar(int(self.winId()), False)
        self._release_temp_topmost()

    def _show_banner(self, text: str, kind: str = "reset"):
        if kind == "warn":
            self.alert_banner.setStyleSheet(
                "QFrame#AlertBanner { background-color: rgba(229, 169, 92, 0.11); "
                "border: 1px solid rgba(229, 169, 92, 0.36); border-radius: 8px; }"
            )
            self.ab_dot.setStyleSheet("background-color: #E5A95C; border-radius: 3px; border: none;")
            self.alert_banner_lbl.setStyleSheet("color: #FEF3C7; font-size: 11.5px; font-weight: 500;")
        else:
            self.alert_banner.setStyleSheet("")
            self.ab_dot.setStyleSheet("background-color: #34D399; border-radius: 3px; border: none;")
            self.alert_banner_lbl.setStyleSheet("")
        self.alert_banner_lbl.setText(text)
        self.alert_banner.setVisible(True)

    def _fire_reset_alert(self, reset_groups: set[str]):
        unfocused = (not self.isActiveWindow()) or self.isMinimized() or (not self.isVisible())

        names = []
        if "gemini" in reset_groups:
            names.append("Gemini")
        if "claude" in reset_groups:
            names.append("Claude & GPT")
        group_str = " & ".join(names) if names else "Antigravity"

        self._send_windows_notification(
            "Antigravity Quota Reset",
            f"{group_str} token limits have refreshed and are ready to use.",
        )

        self._show_banner(f"{group_str} quota reset — fresh tokens available", kind="reset")
        self._start_visual_pulse("#34D399")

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
            gname = "Gemini" if gkey == "gemini" else "Claude & GPT"
            wname = "Weekly" if win == "weekly" else "5h"
            parts.append(f"{gname} {wname} at {pct:.0f}%")
            if gkey == "gemini":
                self.tile_gemini.flash_title("#E5A95C")
            else:
                self.tile_claude.flash_title("#E5A95C")

        msg = f"{', '.join(parts)} — consider switching to a lighter model."
        self._send_windows_notification("Antigravity Low Quota (<15%)", msg)
        self._show_banner(f"Low quota: {msg}", kind="warn")
        self._start_visual_pulse("#E5A95C")
        if self.bell_btn.isChecked():
            play_chime("warn")
        QTimer.singleShot(8000, self._stop_visual_pulse)

    def _trigger_reset_alert(self, reset_groups: set[str]):
        if "gemini" in reset_groups:
            self.tile_gemini.flash_title("#34D399")
        if "claude" in reset_groups:
            self.tile_claude.flash_title("#34D399")

        self._reset_banner_until = time.monotonic() + 10.0
        self._update_status_line()

        now_m = time.monotonic()
        if (now_m - self._last_alert_mono) >= 3.0:
            self._last_alert_mono = now_m
            self._fire_reset_alert(reset_groups)

    def _flash_live_dot(self):
        self.pulse_dot.setStyleSheet("background-color: #A78BFA; border-radius: 2px; border: none;")
        QTimer.singleShot(
            450,
            lambda: self.pulse_dot.setStyleSheet("background-color: #34D399; border-radius: 2px; border: none;"),
        )

    # -----------------------------------------------------------------------
    # Snapshot Load / Save
    # -----------------------------------------------------------------------
    def _load_snapshot(self):
        snap_src = SNAPSHOT_PATH if SNAPSHOT_PATH.is_file() else (
            PREV_SNAPSHOT_PATH if PREV_SNAPSHOT_PATH.is_file() else None
        )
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
            self.bell_btn.blockSignals(True)
            self.bell_btn.setChecked(snap["alerts_enabled"])
            self.bell_btn.blockSignals(False)
            state = "ON" if snap["alerts_enabled"] else "OFF"
            self.bell_btn.setToolTip(f"Quota alert sounds: {state} (Ctrl+M)")

        saved_mode = snap.get("graph_mode", "cumulative")
        if saved_mode in self._mode_btns:
            self._mode_btns[saved_mode].setChecked(True)
            self.graph.set_mode(saved_mode)
            self.range_box.setVisible(saved_mode != "hours")

        saved_range = snap.get("graph_range", "ALL")
        if saved_range in self._range_btns:
            self._range_btns[saved_range].setChecked(True)
            self.graph.set_range(saved_range)

        if isinstance(snap.get("geometry"), list):
            self._restore_geometry(snap["geometry"])
        if isinstance(snap.get("hud_pos"), list) and len(snap["hud_pos"]) == 2:
            self._hud_pos = (int(snap["hud_pos"][0]), int(snap["hud_pos"][1]))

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
            g = self.normalGeometry() if self.isMaximized() else self.geometry()
            payload = {
                "agy_bin": self.cached_agy_bin,
                "accounts": self.account_count,
                "alerts_enabled": self.bell_btn.isChecked(),
                "tray_tip_shown": self._tray_tip_shown,
                "graph_mode": self.graph.mode,
                "graph_range": self.graph.range_key,
                "geometry": [g.x(), g.y(), g.width(), g.height(), self.isMaximized()],
                "hud_pos": list(self._hud_pos) if self._hud_pos else None,
                "summary": self.summary,
                "quotas": self.quotas,
            }
            tmp = SNAPSHOT_PATH.with_suffix(".tmp")
            tmp.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
            tmp.replace(SNAPSHOT_PATH)
        except OSError:
            pass

    # -----------------------------------------------------------------------
    # Live Engine Slots & Burn-Rate ETA
    # -----------------------------------------------------------------------
    def _on_bin_resolved(self, path_str: str):
        self.cached_agy_bin = path_str
        self._snap_dirty = True

    def _on_summary_ready(self, summary: dict, account_count: int, increased: bool):
        self.summary = summary
        self.account_count = account_count
        self._render_summary()
        self._update_status_line()
        self._update_hud_text()
        self._snap_dirty = True
        if increased:
            self._flash_live_dot()
            self._quota_wake.set()

    def _inspect_quota_events(self, acc_id: str, payload: dict) -> tuple[set[str], list[tuple[str, str, float]]]:
        reset_groups: set[str] = set()
        low_warnings: list[tuple[str, str, float]] = []

        groups = payload.get("command", {}).get("data", {}).get("groups", [])
        for grp in groups:
            gkey = "gemini" if "gemini" in grp.get("name", "").lower() else "claude"
            for b in grp.get("buckets", []):
                win = b.get("window", "")
                frac = b.get("remaining_fraction")
                if not win or not isinstance(frac, (int, float)):
                    continue
                pct = float(frac) * 100.0 if frac <= 1.0 else float(frac)
                dis = bool(b.get("disabled", False))
                state_key = (acc_id, gkey, win)

                prev = self._bucket_baseline.get(state_key)
                self._bucket_baseline[state_key] = (pct, dis)

                if pct >= 20.0:
                    self._low_warned.discard(state_key)

                if prev is not None:
                    prev_pct, prev_dis = prev
                    if (not dis and pct >= prev_pct + 10.0) or (prev_dis and not dis and pct > 0.0):
                        reset_groups.add(gkey)
                        self._low_warned.discard(state_key)
                    elif (
                        not dis
                        and 0.0 < pct < 15.0
                        and prev_pct >= 15.0
                        and state_key not in self._low_warned
                    ):
                        self._low_warned.add(state_key)
                        low_warnings.append((gkey, win, pct))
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
        cutoff = now_m - 2700.0
        while len(hist) > 2 and hist[0][0] < cutoff:
            hist.pop(0)

    def _compute_eta_str(self, gkey: str, win: str, cur_pct: float | None) -> str:
        if cur_pct is None or cur_pct <= 0.0:
            return ""
        hist = self._quota_history.get((gkey, win), [])
        if len(hist) < 2:
            return ""
        dt_sec = hist[-1][0] - hist[0][0]
        dpct = hist[0][1] - hist[-1][1]
        if dt_sec < 30.0 or dpct <= 0.25:
            return ""
        pct_per_hr = (dpct / dt_sec) * 3600.0
        if pct_per_hr <= 0.01:
            return ""
        return fmt_eta_hours(cur_pct / pct_per_hr)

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
            self._render_quotas()
            self._update_hud_text()
            self._snap_dirty = True

    def _on_second_tick(self):
        self.tile_gemini.tick_countdown()
        self.tile_claude.tick_countdown()
        self._update_status_line()
        if self.hud.isVisible():
            self._update_hud_text()
        self._tick_count += 1
        if self._snap_dirty and (self._tick_count % 3 == 0):
            self._snap_dirty = False
            self._save_snapshot()

    def _update_status_line(self):
        if time.monotonic() < self._reset_banner_until:
            self.status_lbl.setStyleSheet("color: #34D399; background: transparent;")
            self.status_lbl.setText("quota reset")
            return
        self.status_lbl.setStyleSheet("")
        now = datetime.now().strftime("%H:%M:%S")
        if self.account_count > 0:
            s = "s" if self.account_count != 1 else ""
            self.status_lbl.setText(f"{self.account_count} account{s} · {now}")
        else:
            self.status_lbl.setText(f"live · {now}")

    def _render_summary(self):
        s = self.summary
        if not s:
            return
        cache_tot = s["cache_read"] + s["cache_write"]
        prompt_tot = s["input"] + s["cache_read"]
        hit = (s["cache_read"] / prompt_tot * 100.0) if prompt_tot else 0.0
        out_tot = s["output"]
        th_tot = min(s.get("thinking", 0), out_tot)
        th_pct = (th_tot / out_tot * 100.0) if out_tot else 0.0

        self.kpi_total.set_data(fmt_compact(s["total"]), f"{s['sessions']:,} sessions")
        self.kpi_usd.set_data(
            fmt_usd(s["cost"]),
            f"7d {fmt_usd(s['last_7d_cost'])} · today {fmt_usd(s['today_cost'])}",
        )
        self.kpi_cache.set_data(fmt_compact(cache_tot), f"{hit:.0f}% hit rate")
        self.kpi_input.set_data(fmt_compact(s["input"]), f"7d · {fmt_compact(s['last_7d'])}")
        self.kpi_output.set_data(fmt_compact(out_tot), f"think {th_pct:.0f}% · today {fmt_compact(s['today'])}")

        speed = float(s.get("live_tok_per_min", 0.0))
        if speed >= 100.0:
            self.speed_pill.setText(f"{fmt_compact(speed)}/m")
            self.speed_pill.setVisible(True)
        else:
            self.speed_pill.setVisible(False)

        self.model_share_card.set_data(
            s.get("models", []),
            float(s.get("burn_30m_tok_per_min", 0.0)),
            float(s.get("burn_30m_usd_per_hr", 0.0)),
        )
        self.thinking_card.set_data(out_tot, th_tot)

        self.graph.set_data(s.get("timeline", []), s.get("hours", [0] * 24))
        self.graph_meta.setText(self.graph.active_span_text())
        self.top_sessions_card.set_sessions(s.get("top_sessions", []))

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
            self.tile_gemini.set_group_data(None, None, None, False)
            self.tile_claude.set_group_data(None, None, None, False)
            return

        gw, gr, gf, gfd = self._aggregate_group(q_list, "gemini")
        cw, cr, cf, cfd = self._aggregate_group(q_list, "claude")

        self._record_quota_sample("gemini", "weekly", gw)
        self._record_quota_sample("gemini", "5h", None if gfd else gf)
        self._record_quota_sample("claude", "weekly", cw)
        self._record_quota_sample("claude", "5h", None if cfd else cf)

        self.tile_gemini.set_group_data(
            gw,
            gr,
            gf,
            gfd,
            weekly_eta=self._compute_eta_str("gemini", "weekly", gw),
            five_eta="" if gfd else self._compute_eta_str("gemini", "5h", gf),
        )
        self.tile_claude.set_group_data(
            cw,
            cr,
            cf,
            cfd,
            weekly_eta=self._compute_eta_str("claude", "weekly", cw),
            five_eta="" if cfd else self._compute_eta_str("claude", "5h", cf),
        )

    # -----------------------------------------------------------------------
    # Minimize-to-Tray on X vs Real Quit
    # -----------------------------------------------------------------------
    def _quit_app(self):
        self._really_quitting = True
        self.close()

    def closeEvent(self, event):
        if not self._really_quitting and self.tray.isVisible():
            event.ignore()
            self.hide()
            self._save_snapshot()
            if not self._tray_tip_shown:
                self._tray_tip_shown = True
                self._save_snapshot()
                self._send_windows_notification(
                    "Antigravity Monitor",
                    "Running quietly in the system tray for quota alerts. Right-click the tray icon to Quit.",
                )
            return

        self.clock.stop()
        self._pulse_timer.stop()
        self._chime_repeat_timer.stop()
        self._stop_event.set()
        win32_flash_taskbar(int(self.winId()), False)
        self.hud.hide()
        self.tray.hide()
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

    start_minimized = "--minimized" in sys.argv[1:]

    QApplication.setHighDpiScaleFactorRoundingPolicy(
        Qt.HighDpiScaleFactorRoundingPolicy.PassThrough
    )
    app = QApplication(sys.argv)
    app.setQuitOnLastWindowClosed(False)
    app.setFont(QFont("Segoe UI", 10))
    icon = build_app_icon()
    app.setWindowIcon(icon)

    win = AntigravityMonitor(icon, start_minimized=start_minimized)
    if not start_minimized:
        win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
