#!/usr/bin/env python3
"""Compatibility entry point. New callers should use bin/sigaba."""

import runpy
from pathlib import Path

if __name__ == "__main__":
    runpy.run_path(str(Path(__file__).resolve().parents[1] / "bin/sigaba"), run_name="__main__")
