"""Tail for two folded or coplanar faces. All arithmetic is integral or rational."""

from fractions import Fraction as Q
import subprocess, sys
from pathlib import Path
from boxstar import Program, origin, lower, upper
from starchain import proof
from starproof import require


def coeff():
    # Polynomials in x = 1-c, ascending coefficients.
    def add(*p):
        a = [sum(v[k] for v in p if len(v) > k) for k in range(max(map(len, p)))]
        while a and not a[-1]:
            a.pop()
        return a

    def times(a, b):
        return add(*([0] * i + [u * t for t in b] for i, u in enumerate(a)))

    def minors(t):
        k = [[a - 1, 1] for a in t] + [[1, -1]]
        H = [[1]]
        for i in range(len(t)):
            g = times(add(k[i], k[i + 1]), H[-1])
            if i:
                h = times(add(times(k[i], k[i]), [0, 2, -1]), H[-2])
                g = add(g, [-s for s in h])
            H.append(g)
        return H[1:]

    H = minors([Q(z, 10) for z in (17, 24, 34, 24)])
    require(all(min(z) > 0 for z in H[:3]), "positive leading minors")
    require(all(h <= 0 for h in H[-1][1:]), "decreasing")
    m = sum(z * Q(43, 50) ** i for i, z in enumerate(H[-1]))
    require(m == Q(604, 625), "minimum")
    require(minors([Q(1)] * 2)[-1] == [], "pairs")
    require(6 - Q(129, 50) - Q(34, 10) == Q(1, 50), "slack")
    print("hinge minors in x = 1 - c", H, "minimum of last", m)


def geometry():
    # Check all choices of two faces at the representative link, on Z^4.
    import itertools

    e = lower(origin)[0]
    cross = []
    for p, q in itertools.combinations(upper(e), 2):
        Y = set(lower(p)) | set(lower(q))
        require(len(Y) == 7, "links")
        A = {z for j in Y for z in upper(j)} - {p, q}
        B = [Y & set(lower(z)) for z in A if len(Y & set(lower(z))) > 1]
        require(len(B) in (0, 2), "fold")
        T = []
        for X in B:
            require(len(X) == 2 and e not in X, "fold contacts")
            for f in X:
                require(set(lower(f)) & set(lower(e)), "end contacts")
            T.extend(X)
        require(len(T) == len(set(T)), "disjoint contacts")
        cross.append(len(B))
    require(sorted(cross) == [0] * 3 + [2] * 12, "coplanar and right angle")
    print("neighboring plaquette pairs", cross)


def main():
    opt = sys.argv[1:]
    if opt == ["link"]:
        from linkstar import configure, Link

        configure()
        proof(Link().build(275, 300, 4, 3, 95), "price275")
        proof(Link().build(258, 275, 4, 3, 86), "price258")
        return
    if opt == ["face"]:
        for lo, hi, r in [(90, 95, 3), (86, 90, 4)]:
            proof(Program().setup(lo, hi, 4, r, cap=(280, 100)), f"price{lo:03d}")
        return
    if opt not in ([], ["tail"], ["algebra"]):
        raise ValueError(opt)
    coeff()
    geometry()
    if opt == ["algebra"]:
        return
    root = Path(__file__).resolve()
    args = [sys.executable, "-E", "-B", "-O", "-W", "error"]
    if not opt:
        subprocess.run(args + [str(root.with_name("northern.py"))], check=True)
    # Independent files grouped by stabilizer. Logical order is 275,090,086,258.
    for step in ("link", "face"):
        subprocess.run(args + [str(root), step], check=True)
    print(
        "PASS",
        "from LXXII" if opt else "from the critical budget",
        "to s<43/50, D<129/50 and 1/50 slack on all two-square hinges.",
    )


if __name__ == "__main__":
    main()
