#!/usr/bin/env python3
"""Compatibility entry point for checkouts that used python3 scripts/dev.py."""

import os
from pathlib import Path
import sys


if __name__ == "__main__":
    command = str(Path(__file__).resolve().parents[1] / "dev")
    os.execv(command, [command, *sys.argv[1:]])
