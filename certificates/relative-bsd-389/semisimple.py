"""Verify the Fourier and residual duality tests in semisimple.md."""
from itertools import product
import sys

from verify import BASE, check_symbol, curve_checks, indices, path, require, trace

P = 11
FIELD = range(P)


def moments(symbol):
    """All monomials through degree two in (x-1, y-1, gamma-1)."""
    L = indices(23, 5, P, 22)
    M = indices(67, 2, P, 66)
    R = indices(121, 2, P, 110)
    m = 23*67*121
    count = 0
    result = [0]*10
    for a in range(1, m):
        if a % 23 == 0 or a % 67 == 0 or a % P == 0:
            continue
        count += 1
        x, y, z = L[a % 23], M[a % 67], R[a % 121]
        u = sum(symbol[i] for i in path(a, m))
        row = (1, x, y, z, x*(x-1)//2, x*y, x*z, y*(y-1)//2, y*z, z*(z-1)//2)
        for i, t in enumerate(row):
            result[i] += u*t
    require(count == 22*66*110 and result[0] == 0, "support or augmentation")
    require(all(a % P == 0 for a in result[1:4]), "linear coefficient")
    return tuple(t % P for t in result[4:])


def matrices(tr, det):
    for a, b, c in product(FIELD, repeat=3):
        d = (tr-a) % P
        if (a*d-b*c-det) % P == 0:
            yield a, b, c, d


def projective_forms():
    # Symmetric 2 by 2 forms up to scalar, via the first nonzero entry.
    for b, c in product(FIELD, repeat=2):
        yield 1, b, c
    for c in FIELD:
        yield 0, 1, c
    yield 0, 0, 1


def self_adjoint(X, J):
    a, b, c, d = X
    u, v, w = J
    return (u*b+v*(d-a)-w*c) % P == 0


def test_forms(Q):
    # det(z I - x X - y Y) = Q(x,y,2z)/(4 Q(0,0,1)).
    a, b, c, d, e, f = Q
    require(f != 0, "cyclotomic square")
    h = pow(4*f, -1, P)
    Xs = list(matrices(-2*c*h, a*h))
    Ys = list(matrices(-2*e*h, d*h))
    pairs = 0
    seen = set()
    for X, Y in product(Xs, Ys):
        i, j, k, l = X
        m, n, o, r = Y
        if (i*r+l*m-j*o-k*n-b*h) % P:
            continue
        pairs += 1
        require(j or k or i != l, "scalar first tangent")
        forms = [J for J in projective_forms() if self_adjoint(X, J) and self_adjoint(Y, J)]
        require(len(forms) == 1, "ambiguous residual form")
        u, v, w = forms[0]
        require((u*w-v*v) % P, "degenerate residual form")
        # Lines are (1,t) and (0,1).
        require(w and all((u+2*v*t+w*t*t) % P for t in FIELD), "isotropic residual form")
        seen.add(forms[0])
    require(pairs > 0, "empty tangent test")
    print(f"Verified {pairs} compatible pairs and {len(seen)} anisotropic forms.")


def main():
    require(sys.argv[1:] in ([], ["--bad-mixed"], ["--isotropic"]), "unknown control")
    curve_checks()
    require(tuple(map(trace, (2, P, 23, 67))) == (-2, -4, -4, -5), "Frobenius traces")
    require(all((t*t+2*t+2) % P for t in FIELD), "reducible Frobenius")
    symbol = list(map(int, (BASE/"plus.txt").read_text().split()))
    check_symbol(symbol)
    quad = moments(symbol)
    expected = (5, 4, 10, 0, 9, 6)
    if sys.argv[1:] == ["--bad-mixed"]:
        expected = (5, 5, 10, 0, 9, 6)
    require(quad == expected, "wrong quadratic")
    print("Verified conductor 186461, quadratic", *quad)
    if sys.argv[1:] == ["--isotropic"]:
        # Keep the pure cyclotomic coefficient and give a nonsingular
        # ternary quadratic whose residual form is split.
        quad = (6, 0, 0, 5, 0, 6)
    test_forms(quad)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        print(f"Rejected: {exc}", file=sys.stderr)
        sys.exit(1)
