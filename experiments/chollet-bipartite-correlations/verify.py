"""Exact checks for the strong self-permanent inequality on bipartite supports."""

from fractions import Fraction as Q
from itertools import product
from math import factorial, prod

ZERO = (0, 0)
ONE = (1, 0)


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def times(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u)


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1])


def bar(z):
    return (z[0], -z[1])


def square_mod(z):
    return sum(x*x for x in z)


def permanent(matrix):
    size = len(matrix)
    sums = [ZERO] * (1 << size)
    sums[0] = ONE
    for mask in range(1, 1 << size):
        row = matrix[mask.bit_count() - 1]
        bits = mask
        value = ZERO
        while bits:
            bit = bits & -bits
            entry = row[bit.bit_length() - 1]
            if entry != ZERO:
                value = plus(value, times(sums[mask ^ bit], entry))
            bits ^= bit
        sums[mask] = value
    check(sums[-1][1] == 0, "nonreal permanent for a Hermitian matrix")
    return sums[-1][0]


def block(cross, diagonal):
    left, right = len(cross), len(cross[0])
    size = left + right
    a = [[(diagonal, 0) if i == j else ZERO for j in range(size)] for i in range(size)]
    for i, row in enumerate(cross):
        for j, z in enumerate(row, left):
            a[i][j], a[j][i] = z, bar(z)
    return a


def gap(matrix):
    magnitudes = [[(square_mod(z), 0) for z in row] for row in matrix]
    return prod(row[i][0] for i, row in enumerate(matrix)) * permanent(matrix) - permanent(magnitudes)


def cycle_check():
    # All partial functions of the two sides on K_{2,2}, including killing.
    weights = [[Q(1, 2), Q(1, 3)], [Q(1, 4), Q(1, 6)]]
    options = [[(None, 1-sum(row))] +
               [(j + 2, p) for j, p in enumerate(row)] for row in weights]
    for col in zip(*weights):
        options.append([(None, 1-sum(col))] + list(enumerate(col)))
    expected = 0
    t = Q(17, 12)
    for outcomes in product(*options):
        edges, probs = zip(*outcomes)
        cycles = set()
        for start in range(4):
            path = []
            u = start
            while u is not None and u not in path:
                path.append(u)
                u = edges[u]
            if u is not None:
                cycles.add(frozenset(path[path.index(u):]))
        active = sum(u is not None for u in edges[:2])
        mutual = sum(len(c) == 2 for c in cycles)
        check(2**len(cycles) <= t**active*(2/t)**mutual, "cycle charge")
        expected += prod(probs) * 2**len(cycles)
    w = [[(p, 0) for p in row] for row in weights]
    check(expected == permanent(block(w, 1)), "partial-map expectation")
    upper = prod(1+(t-1)*sum(row)+(2-t)*sum(p*p for p in row) for row in weights)
    check(expected < upper, "row product")
    return prod(len(row) for row in options)


def occupations():
    # q=(3z+4w)(-4z+3w)/25 represents an orthonormal pair.
    coeff = [12, -7, -12]
    probabilities = [Q(a*a*factorial(n)*factorial(2-n), 25**2) for n,a in enumerate(coeff)]
    check(sum(probabilities) == 1, "Fischer norm")
    r, s = Q(1), Q(3**4+4**4, 5**4)
    check(sum(n*p for n,p in enumerate(probabilities)) == r, "mean")
    check(sum(n*(n-1)*p for n,p in enumerate(probabilities)) == 2*(r*r-s), "second moment")
    cross = [[(3,0), (-4,0)], [(4,0), (3,0)]]
    moment = sum((1+n)*(3-n)*p for n,p in enumerate(probabilities))
    check(moment == Q(permanent(block(cross, 5)), 5**4), "occupation permanent")


def dense_case():
    # Six rows of the 7-dimensional Householder reflection, after a two-column
    # unitary rotation [[3,4i],[4i,3]]/5. The common denominator is 35.
    cross = []
    for i in range(6):
        h = [7*(i == j)-2 for j in range(7)]
        cross.append([(3*h[0], 4*h[1]), (3*h[1], 4*h[0])] + [(5*x,0) for x in h[2:]])
    for i, row in enumerate(cross):
        for j, other in enumerate(cross):
            value = ZERO
            for a, b in zip(row, other):
                value = plus(value, times(a,bar(b)))
            check(value == (35**2*(i == j),0), "row orthogonality")
    cycle_phase = times(times(cross[0][0], bar(cross[1][0])),
                        times(cross[1][1], bar(cross[0][1])))
    check(cycle_phase[1] != 0, "complex phase on four-cycle")
    # The smallest row sum of |C-I| exceeds one, on both sides of the support.
    for row in [*cross, *zip(*cross)]:
        check(sum(max(abs(re), abs(im)) for re, im in row) > 35,
              "scaled diagonal dominance must fail")
    gram = block(cross, 35)
    p = Q(permanent(gram), 35**13)
    squared = [[(square_mod(z), 0) for z in row] for row in gram]
    q = Q(permanent(squared), 35**26)
    upper = prod(1 + Q(5, 12) + Q(7, 12)*sum(Q(square_mod(z), 35**2)**2 for z in row)
                 for row in cross)
    check(p == Q(38098622493376, 1235829214375) and
          q == Q(9661091506094721135775424, 2138183385943821589296875),
          "agreement with independent rectangular-minor sums")
    check(q <= upper, "cycle upper bound on dense support")
    check(p >= Q(3, 2)**6, "occupation lower bound on dense support")
    check(p > q, "dense nontrivial six-by-seven support")
    edge_weights = [Q(square_mod(z), 35**2) for row in cross for z in row]
    loss = sum(y * (1-y) for y in edge_weights) / 648
    check(1 - q/p >= loss > 0, "rational certificate for the logarithmic gap")


def minor_control():
    # A strict contraction with a nonreal four-cycle phase.
    cross = [[(15, 0), (15, 0)], [(15, 0), (-12, 9)]]
    gram = block(cross, 25)
    off_diagonal = plus(times(bar(cross[0][0]), cross[0][1]),
                        times(bar(cross[1][0]), cross[1][1]))
    slack = 25**2 - 2*15**2
    check(slack > 0 and Q(slack**2-square_mod(off_diagonal), 25**4) == Q(83, 3125),
          "strict positivity of the contraction defect")
    full_minor = plus(times(cross[0][0], cross[1][1]), times(cross[0][1], cross[1][0]))
    moduli = [[(square_mod(z), 0) for z in row] for row in gram]
    delta = Q(square_mod(full_minor), 25**4) - Q(2 * 15**4, 25**4)**2
    check(delta == Q(-5994, 390625), "largest-minor comparison reverses")
    check(Q(permanent(gram), 25**4) == Q(7787, 3125), "full Gram permanent")
    check(Q(permanent(moduli), 25**8) == Q(619369, 390625), "full modulus permanent")


def outside_case():
    # A rational approximation of Drury's pentagon Gram construction.
    points = [(10,0), (3,10), (-8,6), (-8,-6), (3,-10)]
    vectors = [(ONE,ZERO),(ZERO,ONE)] + [((10,0),z) for z in points]
    a = [[plus(times(bar(x),u),times(bar(y),v)) for u,v in vectors] for x,y in vectors]
    value = gap(a)
    check(value < 0, "unrestricted strong inequality must fail")
    return value


def main():
    t = Q(17,12)
    log43_upper = Q(1,3)-Q(1,18)+Q(1,81)
    check(t*t > 2 and t < 2, "cycle price")
    check((2-t)/2-log43_upper == Q(1,648), "derivative margin")
    check(1+Q(3,4)+Q(3,4)**2/2 > 2, "log two bound")
    check(2*(2-t)-2*Q(3,4)**2 == Q(1,24), "curvature margin")
    for n in range(21):
        check((n+1)*4**(n*(n-1)//2) >= 2**n*3**(n*(n-1)//2), "integer logarithm minorant")
    count = cycle_check()
    occupations()
    dense_case()
    minor_control()
    exact = block([[(0,5),ZERO,ZERO],[ZERO,ZERO,(-5,0)]],5)
    check(gap(exact) == 0, "saturated partial matching")
    exact[0][2], exact[2][0] = (0,4),(0,-4)
    check(gap(exact) > 0, "unsaturated matching")
    print(f"PASS: {count} partial maps, moment identities, scalar margins, dense 6-by-7 and equality controls.")
    print(f"Nonbipartite Gram negative control, unnormalized gap = {outside_case()}")


if __name__ == "__main__":
    main()
