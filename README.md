# Antigravity Monitor

A minimal, frameless PyQt6 desktop dashboard for tracking Google Antigravity token usage, estimated API-equivalent USD cost, and live remaining quotas across all local accounts in real time.
![Antigravity Monitor Dashboard](https://cdn.discordapp.com/attachments/1581373791508897955/1581713461258363095/Screenshot_1.png?ex=6b201cf3&is=6b1ecb73&hm=51835bb6a72c0289d991ef30c5dc0731cb1a415d08c054301c82e4776f24dd4e&)
## Features

- **Instant Startup** — Renders immediately from a compact local snapshot (`~/.cache/agy_monitor_v5_snap.json`) before background sync threads start.
- **Real-Time WAL-Aware Tracking** — Polls active conversation folders every `350ms` via `os.scandir()`, detects live SQLite write-ahead log (`.db-wal`) updates, and reads only newly appended `gen_metadata` rows (`WHERE idx > last_idx`).
- **Multi-Account Aggregation** — Automatically discovers, combines, and deduplicates usage across native `~/.gemini`, `GEMINI_HOME`, isolated T3 Code profiles, and custom directories.
- **Live Remaining Quotas** — Streams **Weekly** and **5-Hour** remaining capacity for both **Gemini Models** and **Claude & GPT** via the official `agy` CLI, complete with live ticking reset countdowns and activity-triggered refreshes.
- **Estimated USD Value** — Detects the model per turn from protobuf/JSON metadata to estimate lifetime, 7-day, and daily API-equivalent spend.
- **Interactive Vector Graphs** — Built with pure `QPainter` (no plotting libraries):
  - **Lifetime** — Smooth cumulative area spline with live endpoint indicator.
  - **Daily** — Stacked daily bars broken down by Cache, Input, and Output tokens.
  - **Hover Tooltip** — Exact date, lifetime/daily token totals, USD estimates, cache volume, and input/output split.
- **Frameless Native Feel** — Borderless dark UI with header dragging, native Windows Snap, double-click maximize/restore, 6px edge/corner resizing, and a custom vector taskbar icon.

## Requirements

- **Python 3.8+**
- **PyQt6** (the only external dependency; protobuf wire decoding, SQLite reading, and UI rendering use the Python standard library + Qt)
- **Antigravity CLI (`agy`)** installed and authenticated (used for live `/usage` quota queries)

## Quick Start

1. Install PyQt6:
   ```bash
   pip install PyQt6
