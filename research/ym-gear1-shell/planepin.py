"""The next four bounds and one upper bound on adjacent link sums.
All certificates, exponents and prices are evaluated with integer arithmetic.
"""

import subprocess, sys, lzma, json
from fractions import Fraction as Q
from pathlib import Path
from starchain import proof
from starproof import check, require


def price():
    # Convex hull above the componentwise minimum. One extreme per leg.
    a = Q(399, 200)
    deficit = Q(6518, 1000)
    require(4 - Q(6518, 2000) == Q(741, 1000), "surplus")
    require(6 - 2 - 2 * a == Q(1, 100), "reserve")
    for j in range(4):
        t = [a] * 4
        t[j] += 4 - deficit / 2

        def minors(x):
            k = [y - 1 + x for y in t] + [1 - x]
            D = [Q(1), k[0] + k[1]]
            for i in range(1, 4):
                D.append((k[i] + k[i + 1]) * D[-1] - (k[i] ** 2 + 2 * x - x * x) * D[-2])
            return D[1:]

        # By the recurrence degrees are <=4, so five values suffice.
        def fit(vals):
            c = [0] * 5
            for i, z in enumerate(vals):
                r = [z]
                for u in range(5):
                    if u != i:
                        r = [(s - u * w) / (i - u) for s, w in zip([0] + r, r + [0])]
                c = [u + v for u, v in zip(c, r)]
            return c

        rows = [fit(V) for V in zip(*(minors(i) for i in range(5)))]
        require(all(r[0] > 0 and min(r) >= 0 for r in rows[:3]), "leading")
        m = minors(Q(13, 20))[-1]
        require(max(rows[-1][1:]) <= 0 and m == Q(11957529, 500000000), "fourth")
    print("All four corners, M4 >=", m, flush=True)


def main():
    flag = sys.argv[1:]
    root = Path(__file__).resolve()
    if flag == ["link"]:
        from wlink import CLink, configure

        configure()
        for lo, hi, cap in [(220, 235, 70), (200, 220, 65)]:
            proof(CLink().build(lo, hi, 4, 3, cap).supplement(2, 3).add(2, 1), "plane" + str(lo))
        return
    if flag == ["face"]:
        from shellcap import Tower

        for lo, hi, r in [(70, 75, 2), (65, 70, 3)]:
            P = (
                Tower()
                .setup(lo, hi, 4, 3, cap=(235, 100))
                .supplement(2, 3)
                .add(r, 1)
                .masks(2, 695)
            )
            proof(P, "plane%03d" % lo)
        return
    if flag == ["sum"]:
        from shellcap import Ceiling

        pr = Ceiling().buildcap(4, 3, 75, 235, 0, 2, 2, 1).package()
        val = check(pr, json.loads(lzma.decompress(root.with_name("planeSum.xz").read_bytes())))
        require(-val < Q(6518, 1000), "link sum")
        print("Sum D <=", -val)
        return
    if flag not in ([], ["tail"], ["algebra"]):
        raise ValueError(flag)
    price()
    if flag == ["algebra"]:
        return
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if not flag:
        subprocess.run(args + [str(root.with_name("turned.py"))], check=True)
    for z in ["sum", "face", "link"]:
        subprocess.run(args + [str(root), z], check=True)
    print(
        "PASS",
        "from LXXIV" if flag else "from the critical budget",
        "to s<.65, D<2 and sum D<6.518 around each square.",
    )


if __name__ == "__main__":
    main()
