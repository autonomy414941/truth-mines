#!/usr/bin/env python3
"""Exact finite checks for Apery-exponent sets of numerical semigroups.

Notation.  S is a numerical semigroup with multiplicity m and embedding
dimension e.  Its d = e - 1 non-multiplicity minimal generators
n_1 < ... < n_d index the coordinates.  For every Apery element w (the least
element of S in its class mod m) B keeps the lexicographically smallest
a in N^d with a . n = w.  The weight of a is a . n, beta is the largest weight
on B, c is the conductor, n counts the elements of S below c, and

    H = d*m*beta - (d+1) * (sum of the weights over B).

Checked here, with exact int and Fraction arithmetic over finite ranges:
  * the identity H = m(en - c) + (e-2)m(m-1)/2;
  * 2H >= beta when 3 <= e < m, with controls at m = e and e = 2;
  * grid simplices {a : a_1 + ... + a_d <= h} admit no lattice tiling
    when d, h >= 2, with controls h = 1 and d = 1;
  * the refresh core: one coordinate resampled uniformly on its fiber of a
    finite downset, coupled to U*C_i through a common uniform U, stays within
    lambda_i + S_i of U*C_i; deliberately wrong variants have to fail;
  * signed floor facts and box-packing volume bounds, against enumeration.

A PASS line is evidence over the range it names and nothing more; no open
case is settled here.  Exit status: 0 when every check passes, 1 otherwise.
"""

import heapq
import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial

GENUS_MAX = 12                    # every semigroup of genus <= this is enumerated
EXACT_GENUS_MAX = 8               # exact laws and probabilities up to this genus
SCAN_MULTIPLICITIES = (4, 5, 6)   # extra e = 3 scan beyond the genus range
SCAN_GENERATOR_MAX = 40
SYNTHETIC_SETS = 80               # extra downsets for the refresh core
SEED = 2026
NON_TILING = ((2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 2), (3, 3), (3, 4), (4, 2))
CYCLIC_CASES = ((2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 2), (3, 3))
TILING_CONTROLS = ((2, 1), (3, 1), (4, 1), (1, 3), (1, 6))
KNOWN_COUNTS = (1, 1, 2, 4, 7, 12, 23, 39, 67, 118, 204, 343, 592,
                1001, 1693, 2857)  # numerical semigroups of genus 0, 1, 2, ...

RESULTS = []


def report(label, ok, detail):
    RESULTS.append(bool(ok))
    print("%s  %s: %s" % ("PASS" if ok else "FAIL", label, detail))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def bump(a, i, value):
    """Copy of the tuple a with coordinate i set to value."""
    return a[:i] + (value,) + a[i + 1:]


# Semigroups ----------------------------------------------------------------

def kunz_vectors(m, gmax):
    """Kunz coordinates (k_1, ..., k_{m-1}) of every semigroup of multiplicity m, genus <= gmax.

    The Apery element in class r is k_r*m + r.  Admissible vectors are the
    positive integer solutions of k_i + k_j >= k_{i+j} (i + j < m) and
    k_i + k_j + 1 >= k_{i+j-m} (i + j > m); the genus is their sum.
    """
    found = []
    k = [0] * m

    def extend(t, used):
        if t == m:
            found.append(tuple(k[1:]))
            return
        hi = gmax - used - (m - 1 - t)
        for a in range(1, t // 2 + 1):              # a + (t - a) = t
            hi = min(hi, k[a] + k[t - a])
        lo = 1
        for a in range(max(1, m - t + 1), t + 1):   # a + t = c + m, 1 <= c < a
            c = a + t - m
            lo = max(lo, k[c] // 2 if a == t else k[c] - k[a] - 1)
        for v in range(lo, hi + 1):
            k[t] = v
            extend(t + 1, used + v)
        k[t] = 0

    extend(1, 0)
    return found


def minimal_generators(m, ap):
    """Apery elements that are not a sum of two nonzero Apery elements, ascending."""
    gens = []
    for r in range(1, m):
        if not any(ap[a] + ap[(r - a) % m] == ap[r] for a in range(1, m) if a != r):
            gens.append(ap[r])
    return sorted(gens)


def apery_by_paths(m, gens):
    """Shortest path from 0 to every residue class mod m, steps being the generators."""
    dist = [None] * m
    dist[0] = 0
    heap = [(0, 0)]
    while heap:
        dv, r = heapq.heappop(heap)
        if dv != dist[r]:
            continue
        for g in gens:
            s, nv = (r + g) % m, dv + g
            if dist[s] is None or nv < dist[s]:
                dist[s] = nv
                heapq.heappush(heap, (nv, s))
    return dist


def lex_first_reps(m, ap, gens):
    """Map each Apery element to its lexicographically smallest exponent vector.

    Every exponent vector of an Apery element is reached from the origin by
    unit steps that stay on Apery elements, so a walk finds all of them.
    """
    d = len(gens)
    zero = (0,) * d
    value = {zero: 0}
    stack = [zero]
    while stack:
        a = stack.pop()
        for j in range(d):
            w = value[a] + gens[j]
            if ap[w % m] == w:
                b = bump(a, j, a[j] + 1)
                if b not in value:
                    value[b] = w
                    stack.append(b)
    best = {}
    for a, w in value.items():
        if w not in best or a < best[w]:
            best[w] = a
    return best


# Downsets and the refresh core ----------------------------------------------

def is_downset(points):
    return all(bump(a, j, x - 1) in points
               for a in points for j, x in enumerate(a) if x)


def fiber_length(points, a, i):
    """Length L of the coordinate-i fiber through a; the fiber is {0, ..., L-1}."""
    length = a[i] + 1
    while bump(a, i, length) in points:
        length += 1
    return length


def fibers(points, i):
    return [(a, fiber_length(points, a, i)) for a in points if a[i] == 0]


def bound_holds(lam, cap, length, t):
    """Whether |lam*floor(U*L) - U*cap| <= t for every U in [0, 1).

    All four quantities carry one common positive scale.  On [k/L, (k+1)/L]
    the left side is |lam*k - U*cap|, convex in U, so the closed endpoints
    U = u/L decide; multiplying by L keeps everything integral.
    """
    return all(abs(lam * k * length - u * cap) <= t * length
               for k in range(length) for u in (k, k + 1))


def prob_within(lam, cap, length, t):
    """Exact P(|lam*floor(U*L) - U*cap| <= t) for U uniform on [0, 1)."""
    total = Fraction(0)
    for k in range(length):
        left, right = Fraction(k, length), Fraction(k + 1, length)
        if cap == 0:
            total += (right - left) if abs(lam * k) <= t else 0
            continue
        lo = max(left, (lam * k - t) / cap)
        hi = min(right, (lam * k + t) / cap)
        if hi > lo:
            total += hi - lo
    return total


def refresh_core(points, weights, top, exact):
    """Coupling bound for resampling one coordinate uniformly on its fiber.

    Scaled coordinates are x_j = weights[j]*a_j/top, and every point has
    scaled sum <= 1.  On a coordinate-i fiber of length L the old cap is
    C_i = 1 - (sum of the other scaled coordinates), lambda_i = weights[i]/top,
    and the slack S_i = C_i - lambda_i*(L-1) is the room above the fiber's top
    point.  The update lambda_i*floor(U*L) is compared with U*C_i.  The
    integer checks keep every quantity multiplied by top.
    """
    tally = Counter()
    for i, lam in enumerate(weights):
        for a, length in fibers(points, i):
            cap = top - dot(weights, a)
            slack = cap - lam * (length - 1)
            tally['fibers'] += 1
            tally['bound'] += slack >= 0 and bound_holds(lam, cap, length, lam + slack)
            tally['wrong'] += not bound_holds(lam, cap, length, slack)
            if exact:
                f_lam, f_cap, f_slack = (Fraction(v, top) for v in (lam, cap, slack))
                tally['exact'] += 1
                tally['prob_one'] += prob_within(f_lam, f_cap, length, f_lam + f_slack) == 1
                tally['prob_wrong'] += prob_within(f_lam, f_cap, length, f_slack) < 1
    return tally


def refresh_law(law, points, i, off_by_one):
    """Push a law on the downset through one refresh of coordinate i.

    Correct kernel: the new a_i is uniform on the fiber {0, ..., L-1}.
    Wrong control: draw from {0, ..., L}, one value too many, and clamp to L-1.
    """
    out = Counter()
    for a, p in law.items():
        length = fiber_length(points, a, i)
        draws = length + 1 if off_by_one else length
        for t in range(draws):
            out[bump(a, i, min(t, length - 1))] += p / draws
    return dict(out)


def uniform_is_fixed(points, d, off_by_one):
    law = {a: Fraction(1, len(points)) for a in points}
    return all(refresh_law(law, points, i, off_by_one) == law for i in range(d))


def synthetic_downsets():
    """Fixed-seed downsets with integer weights and a top at least every weight."""
    rng = random.Random(SEED)
    for _ in range(SYNTHETIC_SETS):
        d = rng.randint(1, 3)
        side = 4 if d < 3 else 3
        pts = set()
        for _ in range(rng.randint(1, 3)):
            corner = [rng.randrange(side) for _ in range(d)]
            pts.update(product(*[range(x + 1) for x in corner]))
        weights = [rng.randint(1, 7) for _ in range(d)]
        top = max(dot(a, weights) for a in pts) + rng.randrange(4)
        yield pts, weights, max(top, 1)


# Counting, floors, tilings --------------------------------------------------

def count_by_floor(r, gens):
    """#{a in N^d : a . gens <= r} by nested floor division."""
    if r < 0:
        return 0
    if len(gens) == 1:
        return r // gens[0] + 1
    return sum(count_by_floor(r - t * gens[0], gens[1:]) for t in range(r // gens[0] + 1))


def count_by_search(r, gens):
    """The same count by walking unit steps from the origin."""
    if r < 0:
        return 0
    start = (0,) * len(gens)
    seen = {start}
    stack = [(start, 0)]
    while stack:
        a, v = stack.pop()
        for j, g in enumerate(gens):
            b = bump(a, j, a[j] + 1)
            if v + g <= r and b not in seen:
                seen.add(b)
                stack.append((b, v + g))
    return len(seen)


def floor_by_search(p, q):
    """Largest integer t with t*q <= p (q > 0), by stepping from 0."""
    t = 0
    while (t + 1) * q <= p:
        t += 1
    while t * q > p:
        t -= 1
    return t


def simplex_points(d, h):
    """The grid simplex {a in N^d : a_1 + ... + a_d <= h}, low layers first."""
    return sorted((a for a in product(range(h + 1), repeat=d) if sum(a) <= h),
                  key=lambda a: (sum(a), a))


def ordered_factorisations(n, parts):
    if parts == 1:
        return [(n,)]
    return [(f,) + rest for f in range(1, n + 1) if n % f == 0
            for rest in ordered_factorisations(n // f, parts - 1)]


def sublattices(d, index):
    """Upper-triangular Hermite bases of every sublattice of Z^d with the given index.

    Row i has diagonal entry diag[i] and entries in [0, diag[j]) at columns j > i.
    """
    slots = [(i, j) for i in range(d) for j in range(i + 1, d)]
    for diag in ordered_factorisations(index, d):
        for offs in product(*[range(diag[j]) for _, j in slots]):
            rows = [[0] * d for _ in range(d)]
            for i in range(d):
                rows[i][i] = diag[i]
            for (i, j), v in zip(slots, offs):
                rows[i][j] = v
            yield rows


def residue_rep(v, rows):
    """Canonical representative modulo the lattice: coordinate i ends in [0, rows[i][i])."""
    v = list(v)
    for i, row in enumerate(rows):
        q = v[i] // row[i]
        if q:
            for j in range(i, len(v)):
                v[j] -= q * row[j]
    return tuple(v)


def lattice_tilings(d, h):
    """Translates of P by a lattice L tile Z^d exactly when P meets each class of
    Z^d/L once; with |P| equal to the index, that means no two points share a class.
    Returns (sublattices tried, tilings found)."""
    pts = simplex_points(d, h)
    total = tilings = 0
    for rows in sublattices(d, len(pts)):
        total += 1
        seen = set()
        for a in pts:
            rep = residue_rep(a, rows)
            if rep in seen:
                break
            seen.add(rep)
        else:
            tilings += 1
    return total, tilings


def cyclic_labellings(d, h):
    """Labellings a -> r . a mod m (m = simplex size) that are bijective on the simplex.

    Bijectivity on {0, e_1, ..., e_d} forces distinct nonzero r_j, so only
    those are scanned.  Returns (labellings tried, bijective ones).
    """
    pts = simplex_points(d, h)
    m = len(pts)
    rest = [a for a in pts if sum(a) >= 2]
    total = good = 0
    for r in permutations(range(1, m), d):
        total += 1
        seen = set(r)
        seen.add(0)
        for a in rest:
            v = dot(a, r) % m
            if v in seen:
                break
            seen.add(v)
        else:
            good += 1
    return total, good


# Checks ----------------------------------------------------------------------

def check_semigroups():
    """Enumerate by Kunz coordinates and run every per-semigroup check."""
    census = [0] * (GENUS_MAX + 1)
    groups = []
    for m in range(1, GENUS_MAX + 2):
        for kv in kunz_vectors(m, GENUS_MAX):
            census[sum(kv)] += 1
            if m > 1:
                groups.append((m, kv))
    known = list(KNOWN_COUNTS[:GENUS_MAX + 1])
    report("Kunz census", census[:len(known)] == known,
           "%d semigroups, by genus 0..%d: %s"
           % (sum(census), GENUS_MAX, ",".join(map(str, census))))

    t = Counter()
    core = Counter()
    least = None
    for m, kv in groups:
        ap = [0] + [kv[r - 1] * m + r for r in range(1, m)]
        gens = minimal_generators(m, ap)
        d = len(gens)
        e = d + 1
        cond = max(ap) - m + 1
        in_s = [x >= ap[x % m] for x in range(cond + m)]
        small = sum(in_s[:cond])
        genus = cond - small
        t['all'] += 1
        t['apery'] += (apery_by_paths(m, gens) == ap and genus == sum(kv)
                       and not in_s[cond - 1] and all(in_s[cond:])
                       and sum(ap) == m * genus + m * (m - 1) // 2)

        best = lex_first_reps(m, ap, gens)
        pts = set(best.values())
        weight = {a: dot(a, gens) for a in pts}
        beta = max(weight.values())
        units = [bump((0,) * d, i, 1) for i in range(d)]
        t['shape'] += (len(best) == m and len(pts) == m and is_downset(pts)
                       and all(u in pts for u in units)
                       and all(weight[a] == w for w, a in best.items())
                       and sorted(w % m for w in best) == list(range(m))
                       and beta == max(ap))

        H = d * m * beta - (d + 1) * sum(weight.values())
        rhs = m * (e * small - cond) + (e - 2) * m * (m - 1) // 2
        t['identity'] += H == rhs
        t['wrong_identity'] += H != rhs + m * (m - 1) // 2

        if 3 <= e < m:
            t['mid'] += 1
            t['mid_ok'] += 2 * H >= beta
            if least is None or 2 * H - beta < least[0]:
                least = (2 * H - beta, [m] + gens)
        if e == m:
            consecutive = gens == list(range(gens[0], gens[0] + d))
            t['med'] += 1
            t['med_ok'] += (pts == set([(0,) * d] + units)
                            and H == m * sum(beta - g for g in gens)
                            and e * small >= cond
                            and (e * small == cond) == consecutive)
            t['med_equal'] += e * small == cond
            t['med_break'] += 2 * H < beta
        if e == 2:
            t['two'] += 1
            t['two_ok'] += H == 0 and 2 * small == cond
        if d >= 2:
            height = max(sum(a) for a in pts)
            grid = len(pts) == comb(d + height, d)
            t['grid'] += 1
            t['grid_med'] += e == m
            t['grid_ok'] += (((grid and height == 1) == (e == m))
                             and not (grid and height >= 2))

        prod_n = 1
        for g in gens:
            prod_n *= g
        lattice = count_by_floor(beta, gens)
        scale = factorial(d) * prod_n
        outer = (beta + sum(gens)) ** d
        t['volume'] += (lattice == count_by_search(beta, gens) and m <= lattice
                        and beta ** d <= scale * lattice <= outer
                        and scale * m <= outer)

        exact = genus <= EXACT_GENUS_MAX
        tally = refresh_core(pts, gens, beta, exact)
        core.update(tally)
        core['groups'] += 1
        core['groups_wrong'] += tally['wrong'] > 0
        if exact:
            core['laws'] += 1
            core['law_ok'] += uniform_is_fixed(pts, d, False)
            core['law_broken'] += not uniform_is_fixed(pts, d, True)

    total = t['all']
    report("Apery cross-check", t['apery'] == total,
           "Kunz sets equal residue shortest paths; genus, conductor and Selmer sum agree: %d/%d"
           % (t['apery'], total))
    report("Lex-first B", t['shape'] == total,
           "downset of m points with every unit vector, one per class mod m, "
           "max weight = max Apery: %d/%d" % (t['shape'], total))
    report("Identity H = m(en-c) + (e-2)m(m-1)/2", t['identity'] == total,
           "%d/%d" % (t['identity'], total))
    report("Control: coefficient e-1 in place of e-2 breaks the identity",
           t['wrong_identity'] == total, "%d/%d" % (t['wrong_identity'], total))
    if least is None:
        where = "no case in range"
    else:
        where = "least 2H-beta = %d at <%s>" % (least[0], ",".join(map(str, least[1])))
    report("2H >= beta when 3 <= e < m", t['mid'] > 0 and t['mid_ok'] == t['mid'],
           "%d/%d; %s" % (t['mid_ok'], t['mid'], where))
    report("Equality control m = e", t['med'] > 0 and t['med_ok'] == t['med'],
           "B = {0, e_j}, H = m*sum(beta - n_j), en >= c with equality exactly for "
           "consecutive generators: %d/%d (%d equalities)"
           % (t['med_ok'], t['med'], t['med_equal']))
    report("Control m = e: 2H >= beta does fail there", t['med_break'] > 0,
           "%d of %d" % (t['med_break'], t['med']))
    report("Control e = 2: H = 0 and en = c", t['two'] > 0 and t['two_ok'] == t['two'],
           "%d/%d" % (t['two_ok'], t['two']))
    report("Grid-simplex shape of B (d >= 2)", t['grid_ok'] == t['grid'],
           "height 1 exactly when m = e (%d), height >= 2 never: %d/%d"
           % (t['grid_med'], t['grid_ok'], t['grid']))
    report("Packing and volume", t['volume'] == total,
           "N = #{a : a.n <= beta} by floor recursion equals search, m <= N, "
           "beta^d <= d!*prod(n)*N <= (beta+sum n)^d, d!*m*prod(n) <= (beta+sum n)^d: %d/%d"
           % (t['volume'], total))
    return core


def check_scan():
    """Adversarial e = 3 scan by residue shortest paths, beyond the genus range."""
    total = good = ident = 0
    least = None
    for m in SCAN_MULTIPLICITIES:
        for n1 in range(m + 1, SCAN_GENERATOR_MAX + 1):
            for n2 in range(n1 + 1, SCAN_GENERATOR_MAX + 1):
                if n1 % m == 0 or n2 % m == 0 or n1 % m == n2 % m:
                    continue
                ap = apery_by_paths(m, [n1, n2])
                if None in ap or minimal_generators(m, ap) != [n1, n2]:
                    continue
                beta = max(ap)
                cond = beta - m + 1
                small = sum(1 for x in range(cond) if x >= ap[x % m])
                H = 2 * m * beta - 3 * sum(ap)
                total += 1
                ident += H == m * (3 * small - cond) + m * (m - 1) // 2
                good += 2 * H >= beta
                if least is None or 2 * H - beta < least[0]:
                    least = (2 * H - beta, (m, n1, n2))
    where = "no case" if least is None else "least 2H-beta = %d at <%d,%d,%d>" % (
        (least[0],) + least[1])
    report("Scan e = 3, m in %s, generators <= %d"
           % (",".join(map(str, SCAN_MULTIPLICITIES)), SCAN_GENERATOR_MAX),
           total > 0 and good == total and ident == total,
           "identity %d/%d, 2H >= beta %d/%d; %s" % (ident, total, good, total, where))


def check_refresh(sg):
    syn = Counter()
    for pts, weights, top in synthetic_downsets():
        syn.update(refresh_core(pts, weights, top, True))
        syn['laws'] += 1
        syn['law_ok'] += uniform_is_fixed(pts, len(weights), False)
        syn['law_broken'] += not uniform_is_fixed(pts, len(weights), True)
    both = sg + syn
    report("Refresh bound |lambda_i*floor(U*L_i) - U*C_i| <= lambda_i + S_i, S_i >= 0, all U",
           both['fibers'] > 0 and both['bound'] == both['fibers'],
           "%d/%d fibers (%d from semigroup B, %d synthetic)"
           % (both['bound'], both['fibers'], sg['fibers'], syn['fibers']))
    report("Exact probability of that bound is 1",
           both['exact'] > 0 and both['prob_one'] == both['exact'],
           "%d/%d fibers" % (both['prob_one'], both['exact']))
    report("Control: slack alone (lambda_i dropped) fails",
           sg['groups_wrong'] == sg['groups'] and both['prob_wrong'] > 0,
           "on %d/%d semigroup B; positive exact failure probability on %d of %d fibers"
           % (sg['groups_wrong'], sg['groups'], both['prob_wrong'], both['exact']))
    report("Uniform law on the downset is fixed by every coordinate refresh",
           both['law_ok'] == both['laws'],
           "%d/%d downsets, exact rationals" % (both['law_ok'], both['laws']))
    report("Control: drawing from 0..L_i and clamping breaks uniformity",
           sg['law_broken'] == sg['laws'] and syn['law_broken'] > 0,
           "%d/%d semigroup B, %d/%d synthetic"
           % (sg['law_broken'], sg['laws'], syn['law_broken'], syn['laws']))


def check_signed_floor():
    cases = good = 0
    for p in range(-60, 61):
        for q in range(1, 10):
            f = p // q
            x = Fraction(p, q)
            cases += 1
            good += (f == floor_by_search(p, q)
                     and x - 1 < f <= x
                     and (-p) // q == (-f if p % q == 0 else -f - 1)
                     and all((p + s * q) // q == f + s for s in range(-3, 4)))
    report("Signed floor", good == cases,
           "p//q equals the stepped floor, x-1 < floor(x) <= x, floor(-x), integer shifts: %d/%d"
           % (good, cases))


def check_tilings():
    def text(cases):
        return " ".join("(%d,%d)" % c for c in cases)

    hard = [lattice_tilings(d, h) for d, h in NON_TILING]
    report("Grid simplices with d,h >= 2 tile by no lattice", all(k == 0 for _, k in hard),
           "%d tilings among %d sublattices of index C(d+h,d) for %s"
           % (sum(k for _, k in hard), sum(n for n, _ in hard), text(NON_TILING)))
    easy = [lattice_tilings(d, h) for d, h in TILING_CONTROLS]
    report("Control: h = 1 or d = 1 does tile", all(k > 0 for _, k in easy),
           "tilings found for each of %s (%d in all)"
           % (text(TILING_CONTROLS), sum(k for _, k in easy)))
    hard = [cyclic_labellings(d, h) for d, h in CYCLIC_CASES]
    report("No cyclic labelling a -> r.a mod m is bijective on grid simplices, d,h >= 2",
           all(k == 0 for _, k in hard),
           "%d of %d labellings for %s"
           % (sum(k for _, k in hard), sum(n for n, _ in hard), text(CYCLIC_CASES)))
    easy = [cyclic_labellings(d, h) for d, h in TILING_CONTROLS]
    report("Control: bijective cyclic labellings for h = 1 or d = 1", all(k > 0 for _, k in easy),
           "found for each of %s (%d in all)" % (text(TILING_CONTROLS), sum(k for _, k in easy)))


def main():
    print("Scope: all numerical semigroups of genus <= %d (Kunz coordinates), an e = 3 scan, "
          "synthetic downsets and small lattices; exact arithmetic; finite evidence only, "
          "no open case is settled." % GENUS_MAX)
    core = check_semigroups()
    check_scan()
    check_refresh(core)
    check_signed_floor()
    check_tilings()
    failed = RESULTS.count(False)
    print("SUMMARY: %d of %d checks passed" % (len(RESULTS) - failed, len(RESULTS)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
