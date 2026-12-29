"""Exact trapping interval in the closed PS rectangle, including all slopes."""
from pathlib import Path
from runpy import run_path

from sympy import Rational as R, cancel, diff, symbols

B = run_path(str(Path(__file__).resolve().parents[1]/'TurningPocket'/'certify.py'))
x, y, a, ix, iy, qx, qy, q, positive, center, require = [
    B[j] for j in 'x y a ix iy qx qy q positive center require'.split()]


def proof():
    # The separated y equation forces a critical point.
    # Bound the two roots by a quadratic sign test including infinity.
    l0, l1 = R(13, 10), R(14, 10)
    h0, h1 = R(16, 10), R(1645, 1000)
    d = diff(qy, y)
    positive(diff(d, a, 2), {y: iy}, 'vertical slope')
    for z, s in [(l0, 1), (l1, -1), (h0, -1), (h1, 1)]:
        positive(s*d.subs(a, z), {y: iy}, 'y force at '+str(z))
    positive(q, {x: ix, y: iy, a: (l0, l1)}, 'low roots forbidden')
    positive(-diff(q, a)-3, {x: ix, y: iy, a: (h0, h1)}, 'monotonicity')
    positive(diff(qx, x, 2)-1, {x: ix, a: (h0, h1)}, 'x convexity')
    positive(diff(qy, y, 2)-R(1, 3), {y: iy, a: (h0, h1)}, 'y convexity')
    low = R(1632, 1000)
    high = R(1634, 1000)
    box = {a: (low, high)}
    for w, i, f in [(x, ix, qx), (y, iy, qy)]:
        for p, s in zip(i, [-1, 1]):
            positive(s*diff(f, w).subs(w, p), box, 'boundary derivative '+str(p))
    positive(qx.subs(x, ix[0])-qx.subs(x, ix[1]), box, 'x smaller endpoint')
    positive(qy.subs(y, iy[1])-qy.subs(y, iy[0]), box, 'y smaller endpoint')
    corner = q.subs({x: ix[1], y: iy[0]})
    upper = R(163339283067011, 10**14)
    require(corner.subs(a, upper) > 0 and corner.subs(a, upper+R(1, 10**14)) < 0,
            'upper endpoint')
    # Lower endpoint by global Hessian bound and evaluation at an interior point.
    lo = R(163201085309950, 10**14)
    hi = lo+R(1, 10**14)
    z = {x: R(-3403201653, 10**10), y: R(-22101619937, 10**10)}
    v = {**z, a: lo}
    m = q.subs(v)-R(3, 2)*sum(diff(q, r).subs(v)**2 for r in [x, y])
    require(m > 0 and q.subs({**z, a: hi}) < 0, 'lower endpoint')
    print('PASS: bottom in', (lo, hi), 'top in', (upper, upper+R(1, 10**14)))


if __name__ == '__main__':
    proof()
