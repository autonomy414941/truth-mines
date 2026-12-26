"""Check the rank-three Fourier tests and two-prime selection criterion."""
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import subprocess
import sys

from verify import arithmetic, check, path, prime, rank_test, rhs

P = 7
BASIS = (29, 43, 71, 127, 197, 239)
# Generators also specify the tangent coordinates.
ROOTS = {29: 2, 43: 3, 71: 7, 127: 3, 197: 2, 239: 7, 281: 3,
         337: 10, 491: 2, 16073: 3, 63799: 6, 30871: 3}
EXPECTED = {281: (5, 5, 5, 5, 6, 2), 337: (4, 1, 1, 3, 0, 1),
            16073: (4, 2, 5, 4, 6, 4), 491: (6, 4, 0, 1, 5, 6),
            63799: (0, 4, 1, 5, 5, 4), 30871: (6, 2, 4, 2, 6, 2)}
PAIRS = [(337, 43), (16073, 491), (63799, 30871)]
E = [tuple(int(i == j) for j in range(6)) for i in range(6)]


def trace(q):
    check(q != 5077 and prime(q) and (q-1) % P == 0, "prime")
    summands = [pow((1+4*rhs(x)) % q, (q-1)//2, q) for x in range(q)]
    a = summands.count(q-1)-summands.count(1)
    check((a-2) % P != 0, "local torsion")
    return a


def cyclotomic(symbol):
    residues = [pow(3, i, 49) for i in range(42)]
    check(len(set(residues)) == 42, "generator modulo 49")
    sums = [sum(symbol[i] for i in path(a, 49)) for a in residues]
    moments = [sum(u*comb(i % 7, d) for i, u in enumerate(sums)) for d in range(7)]
    check(moments == [0, 28, 84, 120, 100, 44, 8] and moments[3] % P,
          "cyclotomic cubic")


def distributions(binary, symbol):
    a = {q: trace(q) for q in ROOTS}
    tests = list(combinations(BASIS, 3))
    tests.extend((q, r, 1) for q, r in product(BASIS, EXPECTED))
    inputs = [" ".join(map(str, symbol))]
    for Q in tests:
        inputs.append(" ".join(f"{q} {ROOTS[q] if q != 1 else 1}" for q in Q))
    output = subprocess.run([binary], input="\n".join(inputs)+"\n", text=True,
                            stdout=subprocess.PIPE, check=True).stdout.splitlines()
    check(len(output) == len(tests), "distribution count")
    result = {}
    total = 0
    for Q, line in zip(tests, output):
        parts = list(map(int, line.split()))
        check(len(parts) == 24 and tuple(parts[:3]) == Q, "output format")
        total += parts[3]
        check(parts[3] == prod(q-1 for q in Q if q > 1), "residue count")
        scale = pow(prod(a[q]-2 for q in Q if q > 1), -1, P)
        weights = iter(parts[4:])
        for d in range(4):
            for i in range(d+1):
                for j in range(d-i+1):
                    mon = (Q[0],)*i+(Q[1],)*j+(Q[2],)*(d-i-j)
                    value = next(weights)*scale % P
                    if d < 3 or 1 in mon:
                        check(value == 0, "lower-degree or absent variable")
                    else:
                        mon = tuple(sorted(mon))
                        check(mon not in result or result[mon] == value, "inconsistent marginal")
                        result[mon] = value
    print(f"Verified {total} unit paths in {len(tests)} distributions.")
    return result


def solve(matrix, rhs_column):
    M = [list(row)+[b] for row, b in zip(matrix, rhs_column)]
    for j in range(6):
        pivot = next((i for i in range(j, 6) if M[i][j]), None)
        check(pivot is not None, "singular derivative matrix")
        M[pivot], M[j] = M[j], M[pivot]
        c = pow(M[j][j], -1, 7)
        M[j] = [c*x % P for x in M[j]]
        for i in range(6):
            if i != j:
                M[i] = [(x-M[i][j]*y) % P for x, y in zip(M[i], M[j])]
    return tuple(row[-1] for row in M)


def add(v, w, k=1):
    return tuple((x+k*y) % P for x, y in zip(v, w))


def selection(C, flag):
    def grad(i, j):
        return (1+2*(i == j))*C[tuple(sorted((i, i, j)))] % P

    matrix = [[grad(i, j) for j in BASIS] for i in BASIS]
    coord = dict(zip(BASIS, E))
    for q, expected in EXPECTED.items():
        v = solve(matrix, [grad(i, q) for i in BASIS])
        if flag == "--bad-coordinate" and q == 30871:
            v = add(v, E[-1])
        check(v == expected, "wrong tangent coordinate")
        coord[q] = v
    check(all(coord[281]), "missing spanning replacement")

    terms = [(i, j, k, C[BASIS[i], BASIS[j], BASIS[k]])
             for i in range(6) for j in range(i, 6) for k in range(j, 6)]

    def Q(v):
        return sum(u*v[i]*v[j]*v[k] for i, j, k, u in terms) % P

    def slope(v, w):
        # Coefficient of t in Q(v+t*w).
        return (4*(Q(add(v, w))-Q(add(v, w, -1)))-Q(w)) % P

    for q, v in coord.items():
        check(Q(v) == C[q, q, q], "pure cubic")
        for i, r in enumerate(BASIS):
            check(slope(v, E[i]) == grad(q, r), "reverse mixed coefficient")
    print("Verified six independent tangents and a simultaneous replacement.")

    pairs = list(PAIRS)
    if flag == "--split-plane":
        pairs[0] = (29, 43)
    for n, (q, r) in enumerate(pairs, 1):
        check((q-1) % P**n == (r-1) % P**n == 0 and q != r, "insufficient order")
        v, w = coord[q], coord[r]
        f, g = slope(v, w), Q(w)
        check(Q(v) == 0 and f and g, "rank or radical test")
        # The quadratic coefficient at v on ker(dQ_v) is a scalar
        # multiple of a binary form, by the rank-two determinant lemma.
        transverse = [add(u, w, -slope(v, u)*pow(f, -1, P)) for u in E]
        check(all(slope(v, u) == 0 for u in transverse), "wrong tangent space")

        def nonsplit(x, y):
            return slope(y, v) and all(slope(add(x, y, k), v) for k in range(P))

        check(any(nonsplit(x, y) for x, y in combinations(transverse, 2)),
              "split tangent plane")
        check(f*g % P in (1, 2, 4), "split complement")
        print(f"Verified pair {q} {r} at order {P**n}, coefficients {f} {g}.")


def main():
    check(len(sys.argv) in (2, 3), "expected distribution binary [control]")
    flag = sys.argv[2] if len(sys.argv) == 3 else ""
    check(flag in ("", "--bad-coordinate", "--split-plane"), "unknown control")
    arithmetic()
    symbol = list(map(int, Path(__file__).with_name("plus.txt").read_text().split()))
    rank_test(symbol)
    cyclotomic(symbol)
    selection(distributions(sys.argv[1], symbol), flag)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        print(f"Rejected: {exc}", file=sys.stderr)
        sys.exit(1)
