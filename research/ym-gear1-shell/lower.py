"""From LXXV through the lifted scalar columns and a three-dimensional pinning set."""

import subprocess, sys, lzma, json
from fractions import Fraction as Q
from pathlib import Path
from starchain import proof
from starproof import check, require


def price():
    # Tangent links of one plane with an attached half-space of parallel links.
    H = Q(43, 10)
    p = Q(1, 20)
    q = Q(31, 50)
    require(2 + q + 1 / q < H - p, "interior")
    t0 = [(H - p - q) / 2, (H - p) / 2] * 2
    surplus = (4 * Q(17, 10) - Q(553, 100)) / 2
    for j in range(4):
        t = t0[:]
        t[j] += surplus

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
        m = minors(Q(11, 20))[-1]
        require(max(rows[-1][1:]) <= 0 and m > Q(28, 100), "fourth")
        print("corner", j, "minimum", m, flush=True)


def main():
    flag = sys.argv[1:]
    root = Path(__file__).resolve()
    if flag == ["link"]:
        from wlink import CLink, configure

        configure()
        for lo, hi, cap in [(185, 200, 60), (170, 185, 55)]:
            proof(CLink().build(lo, hi, 4, 3, cap).supplement(2, 3).add(2, 1), "lower" + str(lo))
        return
    if flag == ["face"]:
        from pivotpath import Pivot, Tower

        proof(
            Tower().setup(60, 65, 4, 3, cap=(200, 100)).supplement(2, 3).add(3, 1).masks(2, 652),
            "lower060",
        )
        proof(Pivot().build(55, 60, 4, 3, 185, 2, 3, 1, 2, 600, 1, 2, 2, 1, 1), "lower055")
        return
    if flag == ["sum"]:
        from shellcap import Ceiling

        for s, d, c in [(65, 200, 600), (55, 175, 553)]:
            pr = Ceiling().buildcap(4, 3, s, d, 0, 2, 3, 1).package()
            fn = "lower" + str(c) + ".xz"
            u = -check(pr, json.loads(lzma.decompress(root.with_name(fn).read_bytes())))
            require(u < Q(c, 100), "sum")
            print("C <=", u, flush=True)
        return
    if flag not in ([], ["tail"], ["algebra"]):
        raise ValueError(flag)
    price()
    if flag == ["algebra"]:
        return
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if not flag:
        subprocess.run(args + [str(root.with_name("planepin.py"))], check=True)
    for dep in ["sum", "face", "link"]:
        subprocess.run(args + [str(root), dep], check=True)
    print(
        "PASS", "from LXXV" if flag else "from the critical budget", "to s<.55, D<1.7, sum D<5.53"
    )


if __name__ == "__main__":
    main()
