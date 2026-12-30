"""Check the split K3 count and the inert rank-three contraction numerically."""
from fractions import Fraction as F
from MirrorCheck import check, chi, field, counts, split_test
from FullFieldCheck import add, scale, value, charlog, open_sums, boundary
from collections import Counter, defaultdict


def k3_tests(p):
    # Count the two independent simplex products, including the normalizing constants.
    binom = Counter(4*x*(1-x) % p for x in range(p))
    trinom = Counter(27*y*z*(1-y-z) % p for y in range(p) for z in range(p))
    b = (0, 0, 0, 0, 1, 5)
    log = charlog(p)
    affine = open_sums(p, log, b)
    at_inf = boundary(p, log, b)
    tested = {}
    for t in range(1, p):
        x = pow(t, 6, p)
        if x == 1:
            continue
        N = sum(n * trinom[pow(i*x, -1, p)] for i, n in binom.items() if i)
        t1, t2 = scale(add(affine[6*t % p], at_inf), F(1, p))
        S = N + 23*p - 4
        extra = S - 1 - p*p - 19*p
        check(t2 == 0 and extra == chi(-1, p)*t1, p, t, N, S, t1, extra)
        if x in tested:
            check(tested[x] == (N, t1))
        tested[x] = (N, t1)
    print(f"split p={p}  sign={chi(-1,p):+}  parameters={6*len(tested)}  "
          f"(t^6,open K3 count,character trace divided by p)=",
          [(x, n, int(T)) for x, (n, T) in sorted(tested.items())])


def inert(p, t):
    # The degree-two coefficient field of definition now contains sixth roots.
    plus, times, neg, inv = field(p, 2)
    q = p*p
    log = {}
    for g in range(1, q):
        x = 1
        log.clear()
        for j in range(q-1):
            if x in log:
                break
            log[x] = j % 6
            x = times[x][g]
        if len(log) == q-1:
            break
    check(len(log) == q-1 and p % 6 == 5)

    def trace_stats(b):
        dist = {(0, 1, 0): 1}
        for e in b[:-1]:
            step = defaultdict(int)
            for (s, v, j), z in dist.items():
                for x, h in log.items():
                    step[plus[s][x], times[v][x], (j+e*h)%6] += z
            dist = step
        target = 6*t % p
        H = [0]*6
        for (s, v, j), z in dist.items():
            if plus[s][inv[v]] == target:
                H[(j-b[-1]*log[v]) % 6] += z
        total = value(H)
        c = (0, 0)
        for mask in range(1, 63):
            J = [i for i in range(6) if mask >> i & 1]
            if len({b[i] for i in J}) > 1:
                continue
            d = {(0, 0): 1}
            for i in range(6):
                if i in J:
                    continue
                step = defaultdict(int)
                for (s, j), z in d.items():
                    for x, h in log.items():
                        step[plus[s][x], (j+(b[i]-b[J[0]])*h)%6] += z
                d = step
            c = add(c, scale(value([d[0, j] for j in range(6)]), F(1, q-1)))
        return scale(add(total, c), F(1, q*q)), total, c

    T, U, C = trace_stats((0, 0, 0, 1, 1, 4))
    check(T[1] == 0)
    a, e = T[0]-1, chi(t**6-1, p)
    tr, tr2 = (counts(p, i, [t])[t][1] for i in (1, 2))
    x = tr-e
    y = (tr*tr-tr2)/2-e*x-2
    print("inert", p, "parameter", t, "rank-five", split_test(x, y),
          "open weighted", U, "boundary", C, "tr(F^2 on U)", T[0],
          "moving pair sum", a)
    return split_test(x, y), a


if __name__ == '__main__':
    for prime in (13, 19, 31, 37, 43):
        k3_tests(prime)
    check(inert(5, 2) == ('pass', F(-13, 25)))
    print("F_5 example passed. No torsion in the moving pair since -13/25 is nonintegral.")
