"""Independent exact oracle for the truncated right-edge chain (small L only).

Works from the lattice definition, one occupation row at a time, with exact
rationals.  Shares no code with verify_site_drift.py: no masks-as-state
shortcut, no transfer tables, no fixed point.
"""

from fractions import Fraction
from itertools import product

H_DENOM = 10**9


def or_image(a):
    """Availability mask of a row a (a_{-1} = 0): w_j = a_{j-1} OR a_j."""
    return tuple(a[j] | (a[j - 1] if j > 0 else 0) for j in range(len(a)))


def mask_int(w):
    return sum(bit << i for i, bit in enumerate(w))


def mask_bits(m, L):
    return tuple((m >> i) & 1 for i in range(L))


def masks_by_construction(L):
    return sorted({mask_int(or_image((1,) + rest)) for rest in product((0, 1), repeat=L - 1)})


def masks_by_predicate(L):
    out = []
    for m in range(1 << L):
        w = mask_bits(m, L)
        if w[0] != 1 or (L >= 2 and w[1] != 1):
            continue
        if any(w[i - 1] == 0 and w[i] == 1 and w[i + 1] == 0 for i in range(1, L - 1)):
            continue
        out.append(m)
    return out


def _next_mask(wet_rel, L):
    """Mask of the next row.  wet_rel = indices i >= 0 (site R' - 2i) that are wet;
    i = 0 is the new edge.  Site R' + 2 is the destination before the first open
    enabled one, so it is dry.  Sites i >= L are reset to occupied (truncation)."""
    def occ(i):
        if i < 0:
            return 0
        return 1 if i >= L else int(i in wet_rel)
    return mask_int(tuple(occ(i - 1) | occ(i) for i in range(L)))


def one_step(a, p):
    """Exact (E[shift], {next mask: probability}) from occupation row a
    (a[0] = 1; sites R - 2j occupied for j >= L), enumerating the lattice sites."""
    L = len(a)
    q = 1 - p

    def occupied(j):
        if j < 0:
            return 0
        return 1 if j >= L else a[j]

    def enabled(d):  # destination R + 1 - 2d, parents R + 2 - 2d and R - 2d
        return occupied(d - 1) | occupied(d)

    dist = {}
    e_shift = Fraction(0)
    none_open = Fraction(1)
    for d in range(L):
        if not enabled(d):
            continue
        pd = none_open * p
        e_shift += pd * (1 - 2 * d)
        later = [i for i in range(1, L) if enabled(d + i)]
        for bits in product((0, 1), repeat=len(later)):
            pr = pd
            wet = {0}
            for i, bit in zip(later, bits):
                pr *= p if bit else q
                if bit:
                    wet.add(i)
            m = _next_mask(wet, L)
            dist[m] = dist.get(m, 0) + pr
        none_open *= q
    # Destinations d >= L all have the occupied parent R - 2d.  Given no open one
    # in 0..L-1, the first open one is L + G (G geometric, mean q/p) and the
    # following L-1 destinations are independent Bernoulli(p).
    e_shift += none_open * (1 - 2 * (L + q / p))
    for bits in product((0, 1), repeat=L - 1):
        pr = none_open
        wet = {0}
        for i, bit in enumerate(bits, 1):
            pr *= p if bit else q
            if bit:
                wet.add(i)
        m = _next_mask(wet, L)
        dist[m] = dist.get(m, 0) + pr
    return e_shift, dist


def preimage(w):
    """A rooted row whose availability mask is w (maximal preimage)."""
    L = len(w)
    a = tuple(w[j] & (w[j + 1] if j + 1 < L else 1) for j in range(L))
    assert a[0] == 1 and or_image(a) == tuple(w)
    return a


def exact_drifts(L, p, H):
    """{mask: exact D(w)} for certificate H (dict mask -> int), h = H / 10^9."""
    out = {}
    for m in masks_by_construction(L):
        e_shift, dist = one_step(preimage(mask_bits(m, L)), p)
        out[m] = e_shift + sum(pr * Fraction(H[m2], H_DENOM) for m2, pr in dist.items()) - Fraction(H[m], H_DENOM)
    return out


def sufficiency_violations(L, p):
    """Rooted rows with equal masks must have identical one-step laws."""
    seen, bad = {}, []
    for rest in product((0, 1), repeat=L - 1):
        a = (1,) + rest
        law = one_step(a, p)
        m = mask_int(or_image(a))
        if m in seen and seen[m] != law:
            bad.append((m, a))
        seen.setdefault(m, law)
    return bad


def kernel(L, p):
    """(masks, E[shift] vector, transition matrix) as floats, via one_step."""
    import numpy as np
    masks = masks_by_construction(L)
    index = {m: i for i, m in enumerate(masks)}
    n = len(masks)
    shift = np.zeros(n)
    trans = np.zeros((n, n))
    for i, m in enumerate(masks):
        e_shift, dist = one_step(preimage(mask_bits(m, L)), p)
        shift[i] = float(e_shift)
        for m2, pr in dist.items():
            trans[i, index[m2]] += float(pr)
    return masks, shift, trans


def poisson_certificate(L, p):
    """Integer certificate H solving shift + P h - h = gamma (float solve, rounded)."""
    import numpy as np
    masks, shift, trans = kernel(L, p)
    n = len(masks)
    ref = n - 1  # all-ones mask
    M = np.zeros((n + 1, n + 1))
    M[:n, :n] = np.eye(n) - trans
    M[:n, n] = 1.0          # gamma column
    M[n, ref] = 1.0         # h(all ones) = 0
    rhs = np.concatenate([shift, [0.0]])
    sol = np.linalg.solve(M, rhs)
    h, gamma = sol[:n], sol[n]
    H = {m: int(round(h[i] * H_DENOM)) for i, m in enumerate(masks)}
    stay = {m: float(trans[i, i]) for i, m in enumerate(masks)}
    return H, float(gamma), stay


def moment_drifts(L, p, terms):
    """Exact D(w) for H(w) = sum c * w_i * w_k over terms (i, k, c), using
    only pairwise joint laws of the next mask (independent of full enumeration)."""
    q = 1 - p

    def joint(prob_b, i, k):
        # P(w'_i = 1 and w'_k = 1); w'_0 = 1, w'_t = b_{t-1} OR b_t, b independent
        idx = sorted({x for t in (i, k) if t > 0 for x in (t - 1, t)})
        total = Fraction(0)
        for bits in product((0, 1), repeat=len(idx)):
            val = dict(zip(idx, bits))
            pr = Fraction(1)
            for x, bit in val.items():
                pb = prob_b(x)
                pr *= pb if bit else 1 - pb
            if pr == 0:
                continue
            ok = all(t == 0 or val[t - 1] | val[t] for t in (i, k))
            if ok:
                total += pr
        return total

    out = {}
    for m in masks_by_construction(L):
        W = lambda x: 1 if x >= L else (m >> x) & 1
        HW = sum(c * W(i) * W(k) for i, k, c in terms)
        e_shift = Fraction(0)
        e_h = Fraction(0)
        none_open = Fraction(1)
        for d in range(L):
            if not W(d):
                continue
            pd = none_open * p
            e_shift += pd * (1 - 2 * d)
            prob_b = lambda x, d=d: Fraction(1) if x == 0 else p * W(d + x)
            e_h += pd * sum(c * joint(prob_b, i, k) for i, k, c in terms)
            none_open *= q
        e_shift += none_open * (1 - 2 * (L + q / p))
        prob_full = lambda x: Fraction(1) if x == 0 else p
        e_h += none_open * sum(c * joint(prob_full, i, k) for i, k, c in terms)
        out[m] = e_shift + (e_h - HW) / H_DENOM
    return out
