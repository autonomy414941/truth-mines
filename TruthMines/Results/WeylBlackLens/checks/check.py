"""Run with python3 -B check.py (SymPy 1.14)."""

from cones import cones
from polar import polar
from vacua import vacua

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("These tests require assertions")
    vacua()
    cones()
    polar()

    from charged import charged

    charged()
    print("Metric tests passed")
