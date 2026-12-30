"""Translation-averaged action correlations. Replay without an optimizer."""

from pathlib import Path
import sys, subprocess
from fractions import Fraction as Q
from palm import Palm
from hopfprice import ceiling
from starproof import require


def audit():
    for j, name, cap in [(0, "markV", "1.205218"), (1, "markC", "1.318976")]:
        p = Palm().make(4, 3, 2, 3, 1, 1, j)
        require(len(p.keys) == 6583, "variables")
        ceiling(p, name, 8 * Q(cap))
    print("PASS integrated second moment of H at both placements")


if __name__ == "__main__":
    here = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] not in ([], ["tail"]):
        raise ValueError(sys.argv)
    if len(sys.argv) == 1:
        subprocess.run(args + [str(here.with_name("hopfprice.py"))], check=True)
    subprocess.run(args + [str(here.with_name("palmaudit.py"))], check=True)
    audit()
