"""Two more dual certificates. Price the deficit in the lower endpoint explicitly."""

from fractions import Fraction as Q
import subprocess, sys, json, lzma
from pathlib import Path
from starproof import check, require
from starchain import FULL, proof
from boxstar import upper, lower, reps, origin, reduced, mat, lin
from pivotpath import Pivot
from math import gcd


class Repair(Pivot):
    def money(self, P):
        super().money(P)
        s, a, o = self.s, self.a, origin
        l, h, w = self.lhw
        costs = {}

        def mark(row, price):
            if not row:
                return
            t = reduced(row)
            require(t in self.ge, "missing scalar")
            costs[t] = max(costs.get(t, 0), Q(price, gcd(*row.values())))

        # Suppose .49 <= maximum < .50, deficit eps=.50-s(o).
        mark(w * s(o) - l, w)
        mark(w * (l + h) * s(o) - w * w * a(o, o) - h * l, 600)
        for p in reps(P):
            mark(w * a(o, p) - l * s(p), 50)
            mark(w * (a(o, o) - a(o, p)) - l * (s(o) - s(p)), 50)
        self.prices = costs

    def diagonal(self, p, level):
        super().diagonal(p, level)
        if p == origin:
            M = self.ps[-1]
            require(len(M) == 5 and M[0][0] == 100 * self.s(p) - 50, "selected Gram")
            self.index = len(self.ps) - 1


def half():
    root = Path(__file__).resolve()
    P = Repair().build(50, 55, 4, 3, 160, 2, 3, 1, 2, 553, 1, 2, 2, 1, 1)
    pr = P.package()
    data = json.loads(lzma.decompress(root.with_name("layer050.xz").read_bytes()))
    bound = check(pr, data)
    w, L, K = data
    e = pr[1]
    weight = sum(
        z * P.prices.get(tuple(sorted(pr[2][i - len(e)].items())), 0) for i, z in L if i >= len(e)
    )
    gram = sum(
        (10 * abs(x[0]) + 16 * sum(map(abs, x[1:]))) ** 2 for i, T in K if i == P.index for x in T
    )
    fee = Q(weight + gram, w * w)
    print(
        "layer050",
        bound,
        "fee",
        fee,
        "ten-millionths of allowable slack",
        int(10**7 * (bound - FULL) / fee),
        flush=True,
    )
    require(bound - Q(18, 10000) * fee > FULL and fee > 0, "lowered threshold")
    print("PASS for s<.4982 and D<1.60 after LXXVI", flush=True)
    return bound, fee


if __name__ == "__main__":
    flag = sys.argv[1:]
    here = Path(__file__).resolve()
    if flag == ["link"]:
        from pivotlink import PivotLink, configure

        configure()
        proof(PivotLink().assemble(160, 170, 4, 3, 55, 2, 2, 1, 553, 1, 2, 1, 1), "layer160")
    elif flag == ["face"]:
        half()
    elif flag in ([], ["tail"]):
        args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
        if not flag:
            subprocess.run(args + [str(here.with_name("lower.py"))], check=True)
        subprocess.run(args + [str(here), "link"], check=True)
        half()
    else:
        raise ValueError(flag)
