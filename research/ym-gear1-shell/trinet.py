"""All three-vector moments at the corners of a maximal face. Exact replay."""

from triples import Three
from starproof import require
from starproof import check
import lzma, json
from fractions import Fraction as Q
from pathlib import Path
import sys, subprocess


def replay():
    obj = Three().master(40, 50, 5, 3, 150, 2, 3, 1, 2, 524, 1, 2, 2, 1, 2, 3)
    require(len(obj.keys) == 12302, "variables")
    raw = Path(__file__).with_name("trinet040.xz").read_bytes()
    pr = obj.package()
    require([len(p) for p in pr[1:]] == [1621, 19869, 6049, 12303], "dimensions")
    price = check(pr, json.loads(lzma.decompress(raw)))
    print("trinet040", price, flush=True)
    require(price > Q("10.76876"), "price")
    require(12 * Q("3.141593") ** 2 / 11 < Q("10.76685"), "action")
    print("PASS max s < .40, max chord < 2/sqrt(5), max sine < 4/5", flush=True)


if __name__ == "__main__":
    x = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if sys.argv[1:] not in [[], ["tail"]]:
        raise ValueError(sys.argv)
    if len(sys.argv) == 1:
        subprocess.run(args + [str(x.with_name("hopfprice.py"))], check=True)
    subprocess.run(args + [str(x.with_name("tripleaudit.py"))], check=True)
    replay()
