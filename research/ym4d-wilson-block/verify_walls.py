"""Exact checks for conditional wall replicas. Python 3.10+, no dependencies.

The matrix computation checks abstract trace algebra on a finite positive
kernel, not the Wilson spectrum. Geometry and constants use integer/rational
arithmetic. The companion boundary script gives the actual wall signs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
from runpy import run_path

geo = run_path(str(Path(__file__).with_name("verify_homogeneous.py")))
add, children, pin, force, check = (geo[k] for k in ("add", "children", "pin", "force", "check"))


def torus(L, d, T):
    s = L//d
    lengths = (L, L, L, T)
    check(d*s == L and T % 5 == 0 and L % 2 == 0)
    def wrap(e):
        v, i = e
        return tuple(a % n for a, n in zip(v, lengths, strict=True)), i
    def fixed(e):
        v, i = e
        return v[2] % d == 0 and i != 2
    def wall(e):
        (x, y, w, z), i = e
        return pin(((x, y, z+3), 2 if i == 3 else i))
    nfixed, pure, varied = 0, 0, Counter()
    seam_free = [0]*3
    seam_wall = [0]*3
    broken = [0]*3
    flips = [set() for _ in range(3)]
    vertices = list(product(*(range(t) for t in lengths)))
    for v in vertices:
        for i in range(4):
            e = v, i
            nfixed += int(fixed(e))
            if i < 3 and v[i] == L-1 and not fixed(e):
                flips[i].add(e)
    for v in vertices:
        for i, j in combinations(range(4), 2):
            E = {wrap(e) for e in children((v, i, j))}
            free = {e for e in E if not fixed(e)}
            if not free:
                pure += 1
            else:
                slabs = {x[2]//d for x, _ in free}
                check(len(slabs) == 1, "free links cross a fixed plane")
                varied[next(iter(slabs))] += 1
            if j != 3:
                for a, M in enumerate(flips):
                    broken[a] += len(E & M) % 2
            elif v[i] == L-1 and v[3] == T-1:
                if free:
                    check(len(E & flips[i]) == 2)
                    seam_free[i] += 1
                else:
                    check(i < 2)
                    a = [wall(e) for e in E if e[1] == i]
                    b = [wall(e) for e in E if e[1] == 3]
                    check(a[0] == a[1] and b == [(1, 0, 0, 0)]*2)
                    seam_wall[i] += 1
    check(nfixed == pure == 3*s*L**2*T)
    check(all(varied[k] == (6*d-3)*L**2*T for k in range(s)))
    check(seam_wall == [s*L, s*L, 0])
    check(seam_free == [L**2-s*L, L**2-s*L, L**2])
    check(broken[0] > 0 and broken[1] > 0 and broken[2] == 0)
    check([force(j) for j in (3, 4, 0, 1, 2)] == [force(j) for j in (2, 1, 0, 4, 3)])
    print(f"L={L}, T={T}, s={s}: {pure} fixed faces, twisted seam counts {seam_wall},",
          "normal symmetry and tangential countertest passed")


def matmul(A, B):
    return [[sum(x*y for x, y in zip(r, c, strict=True))
             for c in zip(*B, strict=True)] for r in A]


def transpose(A):
    return [list(r) for r in zip(*A, strict=True)]


def chain(*xs):
    y = xs[0]
    for x in xs[1:]:
        y = matmul(y, x)
    return y


def tr_g(A, g):
    return sum(A[j ^ g][j] for j in range(len(A)))


def halfbond():
    # R is one positive square root. C_g are the regular translations.
    r = range(8)
    R = [[prod(2+a if ((i ^ j) >> a) & 1 == 0 else 1 for a in range(3))
          for j in r] for i in r]
    V = matmul(R, R)
    M = [[[0 if i != j else (1+((5+p)*(i % 4)+p*p) % 13) for j in r] for i in r]
         for p in (0, 1, 2, 2, 1)]
    D = chain(R, M[3], V, M[4], V, M[0], V, M[1], V, M[2], R)
    X = chain(R, M[3], V, M[4], V)
    check(D == chain(X, M[0], transpose(X)) and D == transpose(D))
    for g in r:
        check(all(R[i ^ g][j ^ g] == R[i][j] for i in r for j in r))
    check(all(M[p][i ^ 4][i ^ 4] == M[p][i][i] for p in range(5) for i in r))
    check(any(M[p][i ^ 1][i ^ 1] != M[p][i][i] for p in range(5) for i in r))
    direct = chain(M[3], V, M[4], V, M[0], V, M[1], V, M[2], V)
    for t in (1, 2, 3):
        raw, bonded = chain(*([direct]*t)), chain(*([D]*t))
        for g in r:
            check(0 < tr_g(raw, g) == tr_g(bonded, g) <= tr_g(bonded, 0))
        for s in (1, 3, 4):
            h = F(1, 7)**s
            vals = [tr_g(raw, g & 3)**(s-1)*tr_g(raw, g)*h**((g & 3).bit_count()) for g in r]
            normal, avg = F(vals[0]+vals[4], 2), sum(vals)/8
            check(normal/4 <= avg <= normal*(1+6*h)/4)
    # A non-reflected product can have a twisted trace above its ordinary trace.
    Q, A, B = [[4, 1], [1, 4]], [[40, 0], [0, 1]], [[1, 0], [0, 40]]
    bad = chain(A, Q, B, Q)
    check(tr_g(bad, 1) > tr_g(bad, 0))
    print("eight center insertions, three powers, one/three/four slabs,",
          "bond factorization and non-reflected negative control passed")


def dissemination():
    # A retained arc of length n/2 can end or start at any integer wall.
    for n in range(2, 50, 2):
        for i in range(n):
            S = {i}
            width = 1
            while width < n:
                pivot = i+min(width, n//2)
                keep = {j for j in S if (pivot-1-j) % n < n//2}
                S = keep | {(2*pivot-1-j) % n for j in keep}
                width = min(width*2, n)
                check(S == {(i+j) % n for j in range(width)})
    print("dissemination on every even cycle through 48 passed")


def margins():
    B = 512
    # Verify the two prefactors used to pass from (42) to disagreement.
    check(16*324*4 < 2**15 and 1296 < 2**11 and F(B, 42) > 11)
    check(2*4096*4 == 2**15 and F(B, 24) > 15)
    check((F(1, 7)-F(1, 32)-F(1, 8*16))*B > 6)
    check(F(1, 16) > F(1, 8*4))
    check(6*3*25*4 <= 4096)  # L <= 5(m+1), m >= 1
    check(F(B, 16) > 31)
    rb = 2-F(4, 2**32)
    x = F(68, 100)
    trunc = 1+x+x*x/2+x**3/6+x**4/24/(1-x/5)
    check(trunc < F(198, 100) < rb)
    four = rb**4/(4*(1+F(6, 2**32)))
    check(four > F(198, 100)**2)
    check(60+2 < 200*(F(1, 2)-F(5, 64)))
    check(F(72, 2**16) < F(1, 800))
    # Enough room above .34 even after the indicated perturbation.
    check(1/(1-F(1, 400))*F(198, 100) < rb)
    check(128*F(1, 2**32753) < F(1, 4))
    print("long-cut constants, two trace thresholds, gap and stability margins passed")


if __name__ == "__main__":
    for dims in ((4, 4, 5), (8, 4, 5), (8, 2, 10)):
        torus(*dims)
    halfbond()
    dissemination()
    margins()
