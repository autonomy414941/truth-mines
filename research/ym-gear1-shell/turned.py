"""Replay the k=2 cubic lifts, shifted paths and six-edge tests following hinge.py."""

from fractions import Fraction as Q
from pathlib import Path
import json, lzma, subprocess, sys
from starchain import proof
from starproof import require, check
from sixward import Ward


def strip():
    # Laurent-free continuant at x=1-c. Direct coefficient comparison at
    # K=(1.8, 3.6, 1.8, 3.6). Sample at four integers, interpolate exactly.
    def minors(x):
        t = [Q(9, 5), Q(18, 5)] * 2
        k = [y - 1 + x for y in t] + [1 - x]
        D = [1, k[0] + k[1]]
        for j in range(1, 4):
            D.append((k[j] + k[j + 1]) * D[-1] - (k[j] ** 2 + 2 * x - x**2) * D[-2])
        return D[1:]

    def interpolate(vals):
        p = [0] * 5
        for i, v in enumerate(vals):
            b = [v]
            for j in range(5):
                if j != i:
                    b = [(s - j * t) / (i - j) for s, t in zip([0] + b, b + [0])]
            p = [s + t for s, t in zip(p, b)]
        return p

    M = [interpolate(V) for V in zip(*(minors(i) for i in range(5)))]
    require(all(c >= 0 for r in M[:3] for c in r) and all(r[0] > 0 for r in M[:3]), "leading")
    require(all(c <= 0 for c in M[-1][1:]) and minors(Q(3, 4))[-1] > 6, "last")
    require(6 - Q(47, 20) - Q(18, 5) == Q(1, 20), "slack")
    print("strip", M, "min M4", minors(Q(3, 4))[-1], flush=True)


def main():
    flag = sys.argv[1:]
    root = Path(__file__).resolve()
    if flag == ["face"]:
        proof(Ward().setup(75, 86, 4, 3, cap=(258, 100)).supplement(2, 3).add(2, 1), "turned075")
        return
    if flag == ["link"]:
        from wlink import CLink, configure

        configure()
        proof(CLink().build(235, 258, 4, 2, 75).supplement(2, 3).add(2, 1), "turned235")
        return
    if flag == ["sum"]:
        from shellcap import Ceiling

        pr = Ceiling().buildcap(4, 3, 86, 258, 0, 2, 2, 1).package()
        cert = json.loads(lzma.decompress(root.with_name("turnedSum.xz").read_bytes()))
        val = check(pr, cert)
        print("upper bound on sum of D", -val, flush=True)
        require(-val < Q(6946, 1000), "sum")
        return
    if flag not in ([], ["tail"], ["algebra"]):
        raise ValueError(flag)
    strip()
    if flag == ["algebra"]:
        return
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if not flag:
        subprocess.run(args + [str(root.with_name("hinge.py"))], check=True)
    for z in ["sum", "face", "link"]:
        subprocess.run(args + [str(root), z], check=True)
    print(
        "PASS",
        "from LXXIII" if flag else "from the critical budget",
        "to s<.75, D<2.35 and sum D<6.946 around each square.",
    )


if __name__ == "__main__":
    main()
