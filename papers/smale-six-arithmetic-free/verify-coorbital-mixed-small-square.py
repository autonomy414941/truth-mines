#!/usr/bin/env python3
"""Replay the cubic neighbourhood certificate and shared-centre square sweep."""
import json
from pathlib import Path
from runpy import run_path
from subprocess import run
import sys

here = Path(__file__).resolve().parent
dyadic = "--dyadic" in sys.argv
v = run_path(str(here / "verify-coorbital-mixed-cubic-quotient.py"))
centres = [x for x, y in v["dc"] if -.024 < x < -.023 and abs(y) < 1e-12]
if len(centres) != 1 or len([y for x, y in v["dc"] if x == centres[0] and y == 0]) != 1:
    raise RuntimeError("expected the real discriminant centre")
rows = [[int(i), int(j), int(a)] for (j,), u in v["F"].items() for (i,), a in u.items()]
run(
    ["node", str(here / ("verify-coorbital-mixed-small-square-dyadic.js" if dyadic
                    else "verify-coorbital-mixed-small-square.js"))],
    input=json.dumps([rows, centres[0]]),
    text=True,
    check=True,
)
