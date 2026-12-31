"""Independent finite dimension and intersection checks for the block correspondences."""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial, prod


def require(condition):
    if not condition:
        raise ArithmeticError("inconsistent block calculation")


def multiply(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] += x * y
    return out


def alternating(d, sizes):
    table = Counter({0: 1})
    for size in sizes:
        one = Counter(sum(c) for c in combinations(range(d-1), size))
        table = multiply(table, one)
    m = sum(sizes) * (d-2) // 2
    return {j-m: v for j, v in table.items() if (j-m) % d == 0}


def verify(d, b, c, e):
    sizes = [d-1]*b + [d-2]*c + [1]*e
    n = sum(sizes)
    q = c+e
    if n < 6 or n % 2 or not q:
        return 0
    count = Counter(j for length in sizes for j in range(1, length+1))
    du = dw = 1
    t = 0
    for j in range(d-1, d//2, -1):
        while count[j]:
            require(count[d-j] > 0)
            count[j] -= 1
            count[d-j] -= 1
            du *= d-j
            dw *= j
            t += 1
    k = d//2
    if d % 2 == 0:
        while count[k] >= 2:
            count[k] -= 2
            du *= k
            dw *= k
            t += 1
    eps = int(d % 2 == 0 and (b+c) % 2 == 1)
    require(sorted(count.elements()) == [1]*q + [k]*eps)
    require(n-2*t == q+eps and (q+eps) % 2 == 0)
    order = prod(factorial(j) for j in sizes)
    require(du*dw*d == order*(2 if eps else d))
    # Pull the double cover back to an ordinary hypersurface.
    # Invariance in its extra coordinate allows only exponent k-1.
    raw = Counter({(k-1)*eps: 1})
    for _ in range(q):
        raw = multiply(raw, Counter(range(d-1)))
    mid = (q+eps)*(d-2)//2
    smaller = {j-mid: v for j, v in raw.items() if (j-mid) % d == 0}
    require(alternating(d, sizes) == smaller)
    return 1


def main():
    for d in range(4, 13):
        num = sum(verify(d, b, c, e) for b, c, e in product(range(4), range(4), range(6)))
        print("degree", d, "tested", num)
    # The two disjoint transpositions have f fixed letters and j two-cycles.
    dims = [0, 0, 0]
    for a, b in product(range(2), repeat=2):
        j = a+b
        f = 6-2*j
        for i, char in enumerate((1, f-1, comb(f, 2)+j-f)):
            dims[i] += (-1)**j * char
    require(dims == [0, 0, 4])
    rows = alternating(4, [2, 2, 1, 1])
    require(rows == {-4: 1, 0: 19, 4: 1})
    require(sum(rows.values())-7 == 14)
    print("signed invariant multiplicities", [x//4 for x in dims])
    print("residual primitive pieces", sorted(rows.items()))
    print("stationary primitive dimensions inside quotient", sum(rows.values())-7)


if __name__ == "__main__":
    main()
