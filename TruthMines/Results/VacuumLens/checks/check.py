"""Run the exact tests once, in a single process with assertions enabled."""

import runpy
import sys
from pathlib import Path

import sympy

if not __debug__:
    raise RuntimeError("Please enable assertions for these tests.")
if __name__ == "__main__":
    print("Python", sys.version.split()[0], "SymPy", sympy.__version__)
    for group in ("transport", "algebra", "vacuum", "extremal", "armas_charges", "armas_cs"):
        print(f"\n[{group}]")
        runpy.run_path(str(Path(__file__).with_name(group + ".py")), run_name="__main__")
    print("\nAll tests passed.")
