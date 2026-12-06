import sys
from itertools import combinations

fails = []
counts = {"checks": 0}


def check(cond, msg):
    counts["checks"] += 1
    if not cond:
        fails.append(msg)


def bit(x, i):
    return (x >> i) & 1


def mm(A, B):
    K, m = len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(K) if A[i][t]) for j in range(m)] for i in range(len(A))]


def tr(A):
    return [list(r) for r in zip(*A)]


def ident(N, c=1):
    return [[c if i == j else 0 for j in range(N)] for i in range(N)]


def rot(x, n, k):
    # new bit i = old bit (i+k) mod n; old bit 0 wraps over the seam to the top
    return sum(bit(x, (i + k) % n) << i for i in range(n))


def walsh_step(n):
    # unnormalized U = H_{n-1} R : cyclic shift, then integer Hadamard on the top (seam) bit
    N, lo = 1 << n, (1 << (n - 1)) - 1
    R = [[int(y == rot(x, n, 1)) for x in range(N)] for y in range(N)]
    Hs = [[0 if (x ^ y) & lo else (-1) ** (bit(x, n - 1) * bit(y, n - 1)) for x in range(N)] for y in range(N)]
    return mm(Hs, R)


def expected_power(n, k):
    # U^k = (k-bit signed integer Hadamard on the top k bits) R^k
    N, lo = 1 << n, (1 << (n - k)) - 1
    E = [[0] * N for _ in range(N)]
    for y in range(N):
        for x in range(N):
            xp = rot(x, n, k)
            if not (y ^ xp) & lo:
                E[y][x] = (-1) ** bin(y & xp & ~lo).count("1")
    return E


def sylvester(n):
    S = [[1]]
    for _ in range(n):
        S = [r + r for r in S] + [r + [-v for v in r] for r in S]
    return S


def cylinder_image(n, a, b):
    # label a lands on bit n-2, label b on bit n-1, each as H|l><l|H (unnormalized)
    N, lo = 1 << n, (1 << (n - 2)) - 1
    return [[0 if (x ^ y) & lo else
             (-1) ** ((bit(y, n - 2) + bit(x, n - 2)) * a + (bit(y, n - 1) + bit(x, n - 1)) * b)
             for x in range(N)] for y in range(N)]


for n in range(1, 6):
    N = 1 << n
    U = walsh_step(n)
    check(mm(U, tr(U)) == ident(N, 2), f"U U^T != 2I n={n}")
    P, U2 = ident(N), None
    for k in range(n + 1):
        check(P == expected_power(n, k), f"U^{k} mismatch n={n}")
        if k == 2:
            U2 = P
        if k < n:
            P = mm(U, P)
    check(P == sylvester(n), f"U^n != global Hadamard n={n}")
    if n >= 2:
        for a in (0, 1):
            for b in (0, 1):
                Pc = [[int(x == y and bit(x, 0) == a and bit(x, 1) == b) for x in range(N)] for y in range(N)]
                C = mm(mm(U2, Pc), tr(U2))
                check(C == cylinder_image(n, a, b), f"cylinder n={n} a={a} b={b}")
                check((C == cylinder_image(n, b, a)) == (a == b), f"reversal not rejected n={n} a={a} b={b}")


def hop_direct(n, wrap=False):
    N = 1 << n
    edges = [(i, i + 1) for i in range(n - 1)] + ([(0, n - 1)] if wrap else [])
    H = [[0] * N for _ in range(N)]
    for x in range(N):
        for i, j in edges:
            if bit(x, i) != bit(x, j):
                H[x ^ (1 << i) ^ (1 << j)][x] += 1
    return H


def path_adj(n, wrap=False):
    A = [[int(abs(i - j) == 1) for j in range(n)] for i in range(n)]
    if wrap:
        A[0][n - 1] = A[n - 1][0] = 1
    return A


def perm_sign(L):
    inv = sum(1 for i in range(len(L)) for j in range(i + 1, len(L)) if L[i] > L[j])
    return -1 if inv % 2 else 1


def exterior_action(A, n, p):
    subs = list(combinations(range(n), p))
    idx = {S: c for c, S in enumerate(subs)}
    M = [[0] * len(subs) for _ in subs]
    for c, S in enumerate(subs):
        for j, s in enumerate(S):
            for t in range(n):
                if A[t][s] and (t == s or t not in S):
                    L = list(S)
                    L[j] = t
                    M[idx[tuple(sorted(L))]][c] += perm_sign(L) * A[t][s]
    return M


def sector(H, n, p):
    masks = [sum(1 << s for s in S) for S in combinations(range(n), p)]
    return [[H[y][x] for x in masks] for y in masks]


for n in range(1, 6):
    Hd, Hw = hop_direct(n), hop_direct(n, wrap=True)
    for p in range(n + 1):
        check(sector(Hd, n, p) == exterior_action(path_adj(n), n, p), f"open path n={n} p={p}")
        if n >= 3:
            Ec = exterior_action(path_adj(n, wrap=True), n, p)
            if 1 <= p <= n - 1:
                check(sector(Hd, n, p) != Ec, f"wrap edge not rejected n={n} p={p}")
                check((sector(Hw, n, p) == Ec) == (p % 2 == 1), f"wrap sign parity n={n} p={p}")

print(f"{counts['checks']} checks, {len(fails)} failures")
for f in fails:
    print("FAIL:", f)
sys.exit(1 if fails else 0)
