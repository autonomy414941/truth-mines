"""Type-delta check for two-part shapes (a^p, b^q).
Usage:
  check_delta.py build AMAX PQMAX          all shapes a<=AMAX, p+q<=PQMAX, block construction
  check_delta.py sat   AMAX PQMAX [START STEP [FILTER]]   same grid, SAT (optionally a slice);
                       FILTER = all | multi (delta has >= 3 distinct parts) | two (<= 2)
  check_delta.py sample NSHAPES AMAX PQMAX SEED  random larger shapes, block construction + conditions
For each shape: delta from the corner formula (closed form of Lemma 5 when
max(a, p+q) > 40); the five summed conditions and
the per-colour bound hold for mu = delta; the hand-proof inequalities hold;
a tableau of type delta is produced and verified by check_tableau."""
import random
import sys
import time
from common import two_part, cds, check_tableau, alpha_two_part
from twopart import conditions, build, pos


def grid(AMAX, PQMAX):
    for a in range(2, AMAX + 1):
        for b in range(1, a):
            for p in range(1, PQMAX):
                for q in range(1, PQMAX - p + 1):
                    yield a, b, p, q


def hand_checks(a, b, p, q, d):
    """Numerically confirm the identities and bounds used in the hand proof."""
    N = p * a + q * b
    Delta = max(a, p + q)
    assert len(d) == Delta and d[0] == min(a, p + q, p + b)
    alpha = [0]
    for x in d:
        alpha.append(alpha[-1] + x)
    for k in range(len(alpha)):
        assert alpha[k] == alpha_two_part(a, b, p, q, k)
    for t in range(0, a + p + q + 2):
        assert sum(pos(x - t) for x in d) == max(alpha[k] - k * t for k in range(len(alpha)))
    # crude bound used for C5
    s = a - b + q
    assert sum(pos(x - s) for x in d) <= Delta * pos(d[0] - s) <= p * b


def cds_closed_form(a, b, p, q):
    """delta from the six-term closed form (Lemma 5); used only for shapes with
    max(a, p+q) > 40, where the O(n^4) corner-formula scan is too slow.  The
    closed form equals the corner formula on all shapes checked in check_alpha.py."""
    N, out, prev, k = p * a + q * b, [], 0, 1
    while prev < N:
        cur = alpha_two_part(a, b, p, q, k)
        out.append(cur - prev)
        prev, k = cur, k + 1
    return out


def one(a, b, p, q, mode):
    lam = two_part(a, b, p, q)
    d = cds(lam) if max(a, p + q) <= 40 else cds_closed_form(a, b, p, q)
    conds = conditions(a, b, p, q, d)
    assert all(conds.values()), (a, b, p, q, conds)
    hand_checks(a, b, p, q, d)
    if mode == 'sat':
        from sat_tableau import sat_find
        T = sat_find(lam, d)
        assert T is not None, ('SAT found no tableau', a, b, p, q, d)
    else:
        T = build(a, b, p, q, d)
        assert T is not None, ('count flow infeasible', a, b, p, q, d)
    ok, msg = check_tableau(lam, T, d)
    assert ok, (a, b, p, q, d, msg)
    return len(set(d))


if __name__ == '__main__':
    mode = sys.argv[1]
    t0 = time.time()
    if mode in ('build', 'sat'):
        AMAX, PQMAX = int(sys.argv[2]), int(sys.argv[3])
        start = int(sys.argv[4]) if len(sys.argv) > 4 else 0
        step = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        filt = sys.argv[6] if len(sys.argv) > 6 else 'all'
        nd = lambda s: len(set(cds(two_part(*s))))
        shapes = [s for s in grid(AMAX, PQMAX)
                  if filt == 'all' or (filt == 'multi') == (nd(s) >= 3)][start::step]
    else:
        n, AMAX, PQMAX, seed = map(int, sys.argv[2:6])
        rng = random.Random(seed)
        shapes = []
        while len(shapes) < n:
            a = rng.randint(2, AMAX)
            b = rng.randint(1, a - 1)
            p = rng.randint(1, PQMAX - 1)
            q = rng.randint(1, PQMAX - p)
            shapes.append((a, b, p, q))
    hist = {}
    for i, (a, b, p, q) in enumerate(shapes):
        k = one(a, b, p, q, 'sat' if mode == 'sat' else 'build')
        hist[k] = hist.get(k, 0) + 1
        if (i + 1) % 500 == 0:
            print('  %d/%d done, %.0fs' % (i + 1, len(shapes), time.time() - t0), flush=True)
    print("mode=%s args=%s: %d shapes, all verified (type delta). "
          "distinct nonzero part sizes of delta -> #shapes: %s. %.0fs"
          % (mode, sys.argv[2:], len(shapes), dict(sorted(hist.items())), time.time() - t0))
