"""Exact identities and character checks for OddPage.md, using SymPy."""
from itertools import combinations_with_replacement
from math import gcd
from sympy import Matrix, Poly, expand, resultant, symbols

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

x, z = symbols("x z")
u = [1, x]
for _ in range(10):
    u.append(expand(x*u[-1]-u[-2]))


def equal(a, b):
    assert expand(a-b) == 0, (a, b)


def product_law(b, d):
    return sum(u[j] for j in range(abs(d-b), b+d+1, 2))


for b, d in combinations_with_replacement(range(5), 2):
    equal(u[b]*u[d], product_law(b, d))
equal(u[3]**2, 1 + u[2]*u[4])
equal(u[2]**2, 1 + u[2] + u[4])
equal(x*(u[3]+u[4]), x*u[4] + u[4] + u[2])
equal(u[5]*u[2], u[4]*u[3]-x)

targets = {5: (0, 3), 7: (1, 4), 9: (3, 4)}
edges = {5: [(0, 3), (1, 2)], 7: [(1, 4), (2, 3)], 9: [(3, 4)]}
orders = {5: (0, 1, -1, 0), 7: (0, 0, 1, -1), 9: (0, 0, 0, 1)}
polys = {}
for m in targets:
    r = (m-1)//2
    f = u[r]+u[r-1]
    polys[m] = f
    i, j = targets[m]
    equal(u[i]*u[j] + (x if m != 9 else 0), u[r-1]*u[r])
    assert Poly(u[i]+u[j], x).rem(Poly(f, x)).is_zero
    equal(z**r*f.subs(x, z+1/z), sum(z**a for a in range(m)))
    assert resultant(f, f.diff(x), x) != 0
    assert resultant(f, u[r-1], x) and gcd(m, r) == 1

    # Exact average of polynomial g under (1), using the roots-of-unity
    # filter on a Laurent polynomial. sin(theta)^2 has a finite expansion.
    def integral(g):
        g = expand(g)
        poly = expand((2-z**2-z**(-2))*g.subs(x, z+1/z)/2)
        return sum(c for (k,), c in Poly(z**24*poly, z).terms()
                   if (k-24) % m == 0)

    for a in range(12):
        assert integral(u[a]) == int(a % m == 0) - int((a+2) % m == 0)
    gram = Matrix(5, 5, lambda b, d: integral(u[b]*u[d]))
    for b, d in combinations_with_replacement(range(5), 2):
        expected = int(b == d) - int((b, d) in edges[m])
        if (m, b, d) == (5, 4, 4):
            expected = 0
        assert gram[b, d] == expected
    assert gram.rank() == r
    assert tuple(-integral(u[a]) for a in (1, 3, 5, 7)) == orders[m]
    print(f"m={m}: F={f}, rank={gram.rank()}, edges={edges[m]}")
for m, f in polys.items():
    for n, g in polys.items():
        if m != n:
            assert resultant(f, g, x) != 0
        assert resultant(f, g.subs(x, -x), x) != 0
print("All polynomial, order, Gram and separation checks passed.")
