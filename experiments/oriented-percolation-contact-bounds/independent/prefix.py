#!/usr/bin/env python3
"""Exact drift-certificate verifier for right-edge upper processes.

Models
  contact     continuous-time nearest-neighbour contact process on Z,
              death rate 1 per site, arrow rate LAM per directed edge.
  bond, site  discrete-time oriented bond / site percolation on the time
              slice (Belitsky-Ritchie right-edge chain).

State: right edge R and a leaf of a finite prefix tree read leftward from R
(step 1 for contact, step 2 for percolation). Bit 0 is the tip and is always
1. Reading stops once K occupied sites (tip included) or L bits have been
read; every site beyond the word is filled with ones.

Potential file: one signed integer H per line, h = H / UNIT, rows ordered by
increasing reconstructed L-bit mask (print the order with `leaves`).

Default check: drift < 0 in every row (certificate: extinction at the given
parameter, so the critical value is >= the parameter).
--control: drift > 0 in every row (rules out any negative certificate on the
same finite chain; says nothing about survival).
Exit status: 0 check holds, 1 check fails, 2 bad input.
All decisions use integer / Fraction arithmetic only.
"""
import argparse
import itertools
import os
import random
import re
import sys
import tempfile
from fractions import Fraction as F

UNIT = 10**9
HMAX = 10**18


class Tree:
    """Leaves of the prefix tree as reconstructed L-bit masks (bit 0 = tip)."""

    def __init__(self, L, K=None):
        if L < 1 or (K is not None and K < 1):
            raise ValueError('need L >= 1 and K >= 1')
        self.L, self.K = L, (K if K is not None and K < L else None)
        self.full = (1 << L) - 1
        out = []

        def rec(x, pos, ones):
            if pos == L or ones == self.K:
                out.append(x | (self.full ^ ((1 << pos) - 1)))
            else:
                rec(x, pos + 1, ones)
                rec(x | 1 << pos, pos + 1, ones + 1)
        rec(1, 1, 1)
        self.masks = sorted(out)
        self.index = {x: i for i, x in enumerate(self.masks)}

    def word_len(self, x):
        """Length of the recorded word read from L-bit mask x."""
        if self.K is None:
            return self.L
        y = x
        for _ in range(self.K - 1):
            y &= y - 1
        return (y & -y).bit_length() if y else self.L

    def leaf(self, x):
        """Index of the leaf read from mask x (bit 0 set); unread bits become ones."""
        return self.index[x | (self.full ^ ((1 << self.word_len(x)) - 1))]


# ---------------------------------------------------------------- contact

def contact_moves(tree, x):
    """Clocks that change the upper process or its edge, from leaf mask x.

    Yields (deaths, arrows, new_mask, dR); rate = deaths + arrows * lam.
    Deaths outside the recorded word are suppressed; arrows into filled
    sites have no effect.
    """
    L, full = tree.L, tree.full
    m = tree.word_len(x)
    yield 0, 1, ((x << 1) | 1) & full, 1                 # arrow R -> R+1
    rest = x >> 1
    s = (rest & -rest).bit_length() if rest else L       # next occupied offset
    yield 1, 0, (x >> s) | (full ^ (full >> s)), -s      # death at the tip
    for i in range(1, m):
        if x >> i & 1:
            yield 1, 0, x & ~(1 << i), 0                 # death inside the word
        else:
            n = (x >> (i - 1) & 1) + ((x >> (i + 1) & 1) if i + 1 < L else 1)
            if n:
                yield 0, n, x | (1 << i), 0              # arrows into a vacancy


def contact_rows(tree, H, lam, unit):
    """Exact drift per leaf: sum of rate * (dR + dh)."""
    a, b = lam.numerator, lam.denominator
    for i, x in enumerate(tree.masks):
        S = 0
        for d, n, y, dr in contact_moves(tree, x):
            S += (d * b + n * a) * (dr * unit + H[tree.leaf(y)] - H[i])
        yield x, F(S, b * unit)


# ------------------------------------------------------ oriented percolation

def op_probs(p, site):
    """Common denominator D and success numerators Q[j] for j occupied parents."""
    a, b = p.numerator, p.denominator
    if site:
        return b, (0, a, a)
    return b * b, (0, a * b, b * b - (b - a) ** 2)


def op_parents(tree, x, n):
    """j_k for targets k < n; target k sits at R+1-2k between word bits k-1 and k."""
    def bit(i):
        return 0 if i < 0 else 1 if i >= tree.L else x >> i & 1
    return [bit(k - 1) + bit(k) for k in range(n)]


def op_rows(tree, H, p, site, unit):
    """Exact drift per leaf: E[dR + dh] for one percolation step then fill.

    First success k* among targets 0,1,...; dR = 1 - 2k*. From T = m+1 on every
    target has two occupied parents, so k* - T is geometric and the new word
    is i.i.d. there; that tail is summed in closed form. New-word bit i is the
    success at target k*+i, independent Bernoulli given k*.
    """
    D, Q = op_probs(p, site)
    L, full, K = tree.L, tree.full, tree.K
    pw = [D ** i for i in range(L + 1)]
    memo = {}

    def expect(js):          # E[H(new leaf)] * D^(L-1); bit i ~ Q[js[i-1]] / D
        if js not in memo:
            def rec(x, pos, ones):
                if pos == L or ones == K:
                    return H[tree.index[x | (full ^ ((1 << pos) - 1))]] * pw[L - pos]
                q = Q[js[pos - 1]]
                v1 = q * rec(x | 1 << pos, pos + 1, ones + 1) if q else 0
                v0 = (D - q) * rec(x, pos + 1, ones) if q != D else 0
                return v1 + v0
            memo[js] = rec(1, 1, 1)
        return memo[js]

    q2 = F(Q[2], D)
    scale = pw[L - 1] * unit
    tail_h = F(expect((2,) * (L - 1)), scale)
    for i, x in enumerate(tree.masks):
        T = tree.word_len(x) + 1
        js = op_parents(tree, x, T + L)
        drift, surv, total = F(-H[i], unit), F(1), F(0)
        for k in range(T):
            w = surv * F(Q[js[k]], D)
            if w:
                drift += w * (1 - 2 * k + F(expect(tuple(js[k + 1:k + L])), scale))
                total += w
            surv *= F(D - Q[js[k]], D)
        drift += surv * (1 - 2 * T - 2 * (1 - q2) / q2 + tail_h)
        assert total + surv == 1
        yield x, drift


def drifts(model, tree, H, param, unit=UNIT):
    if model == 'contact':
        return list(contact_rows(tree, H, param, unit))
    return list(op_rows(tree, H, param, model == 'site', unit))


# ------------------------------------------------------------------ input

def parse_rows(text, n, hmax):
    lines = text.split('\n')
    if lines and lines[-1] == '':
        lines.pop()
    if len(lines) != n:
        raise ValueError(f'{len(lines)} rows, expected {n}')
    H = []
    for i, s in enumerate(lines, 1):
        s = s.strip()
        if not re.fullmatch(r'[+-]?[0-9]+', s):
            raise ValueError(f'row {i}: not an integer: {s!r}')
        v = int(s)
        if abs(v) > hmax:
            raise ValueError(f'row {i}: |H| = {abs(v)} exceeds hmax {hmax}')
        H.append(v)
    return H


def dec(f, n=12):
    """Exact decimal rendering (truncated toward zero) of a Fraction."""
    q = abs(f.numerator) * 10 ** n // f.denominator
    s = str(q).rjust(n + 1, '0')
    return ('-' if f < 0 else '') + s[:-n] + '.' + s[-n:]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('cmd', choices=['contact', 'bond', 'site', 'leaves', 'selftest'])
    ap.add_argument('--param', help='lam (contact) or p (bond/site), e.g. 59/50 or 0.63')
    ap.add_argument('--L', type=int, help='max word length incl. tip (default 18 contact, 10 bond/site)')
    ap.add_argument('--K', type=int, help='stop after K occupied sites incl. tip (default: never)')
    ap.add_argument('--model', default='contact', help='for `leaves`: sets the default L')
    ap.add_argument('--pot', help='potential file')
    ap.add_argument('--control', action='store_true', help='check drift > 0 in every row')
    ap.add_argument('--unit', type=int, default=UNIT)
    ap.add_argument('--hmax', type=int, default=HMAX, help='reject rows with |H| > hmax')
    ap.add_argument('--rows', help='write "mask<TAB>exact drift" per row to this file')
    a = ap.parse_args(argv)
    if a.cmd == 'selftest':
        selftest()
        print('selftest ok')
        return 0
    model = a.model if a.cmd == 'leaves' else a.cmd
    try:
        L = a.L if a.L is not None else (18 if model == 'contact' else 10)
        tree = Tree(L, a.K)
        if a.cmd == 'leaves':
            for x in tree.masks:
                print(x, format(x, f'0{L}b')[::-1])
            return 0
        param = F(a.param)
        if param <= 0 or (model != 'contact' and param >= 1) or a.unit < 1:
            raise ValueError('need lam > 0, 0 < p < 1, unit >= 1')
        with open(a.pot) as fh:
            H = parse_rows(fh.read(), len(tree.masks), a.hmax)
    except (ValueError, TypeError, OSError, ZeroDivisionError) as e:
        print(f'input error: {e}', file=sys.stderr)
        return 2
    rows = drifts(model, tree, H, param, a.unit)
    if a.rows:
        with open(a.rows, 'w') as fh:
            fh.writelines(f'{x}\t{d}\n' for x, d in rows)
    hi = max(rows, key=lambda r: r[1])
    lo = min(rows, key=lambda r: r[1])
    sign = [sum(1 for _, d in rows if c(d)) for c in (lambda d: d < 0, lambda d: d == 0, lambda d: d > 0)]
    name = 'lam' if model == 'contact' else 'p'
    word = lambda x: format(x, f'0{L}b')[::-1]
    print(f'model {model}  {name} {param}  L {L}  K {tree.K or "none"}  rows {len(rows)}  unit {a.unit}')
    print(f'H bounds: min {min(H)}  max {max(H)}  (hmax {a.hmax})')
    print(f'drift max {dec(hi[1])} at mask {hi[0]} word {word(hi[0])}\n  exact {hi[1]}')
    print(f'drift min {dec(lo[1])} at mask {lo[0]} word {word(lo[0])}\n  exact {lo[1]}')
    print(f'rows with drift <0: {sign[0]}  =0: {sign[1]}  >0: {sign[2]}')
    if a.control:
        ok = lo[1] > 0
        print('CONTROL HOLDS: drift > 0 in every row; no drift < 0 certificate exists for '
              'this chain (same model, parameter, L, K)' if ok else
              'CONTROL FAILS: some row has drift <= 0')
    else:
        ok = hi[1] < 0
        print(f'CERTIFICATE HOLDS: drift < 0 in every row; by the right-edge argument the '
              f'process dies out at {name} = {param}, so {name}_c >= {param}' if ok else
              'CERTIFICATE FAILS: some row has drift >= 0')
    return 0 if ok else 1


# --------------------------------------------------------------- selftest

def _naive_contact(tree, x):
    """Generator rows from explicit site sets, applying every clock literally."""
    L, m, lo = tree.L, tree.word_len(x), -(tree.L + 3)
    occ = {u for u in range(lo, 2) if u <= -m or (u <= 0 and x >> -u & 1)}
    events = [((1, 0), occ - {u}) for u in range(-m + 1, 1) if u in occ]
    events += [((0, 1), occ | {v}) for u in range(lo, 3) for v in (u - 1, u + 1)
               if u in occ and v >= lo and v not in occ]
    out = {}
    for (d, n), S in events:
        R = max(S)
        word = sum(1 << i for i in range(L) if R - i < lo or R - i in S)
        key = (tree.masks[tree.leaf(word)], R)
        a0, b0 = out.get(key, (0, 0))
        out[key] = (a0 + d, b0 + n)
    return out


def _bf_op(tree, x, p, site):
    """Law of (first success, new leaf) by enumerating every graphical mark."""
    a, b = p.numerator, p.denominator
    L, T = tree.L, tree.word_len(x) + 1
    N = T + L

    def occ(u):                       # old slice, R = 0, sites R - 2i
        return u <= 0 and u % 2 == 0 and (-u // 2 >= L or x >> (-u // 2) & 1)
    ys = [1 - 2 * k for k in range(N)]
    nvar = N if site else 2 * N
    law = {}
    for marks in itertools.product((0, 1), repeat=nvar):
        w = 1
        for v in marks:
            w *= a if v else b - a
        if site:
            new = [marks[k] and (occ(y - 1) or occ(y + 1)) for k, y in enumerate(ys)]
        else:
            new = [(marks[2 * k] and occ(y + 1)) or (marks[2 * k + 1] and occ(y - 1))
                   for k, y in enumerate(ys)]
        ks = [k for k in range(N) if new[k]]
        if ks and ks[0] <= T:
            k = ks[0]
            word = sum(1 << i for i in range(L) if new[k + i])
            key = (k, tree.masks[tree.leaf(word)])
        else:
            key = 'later'
        law[key] = law.get(key, 0) + w
    return {k: F(v, b ** nvar) for k, v in law.items() if v}


def _op_law(tree, x, p, site):
    """Explicit leaf-chain law: ({(k, leaf): prob} for k < T, P(k* >= T), q2, tail law, T)."""
    D, Q = op_probs(p, site)
    L, T = tree.L, tree.word_len(x) + 1
    js = op_parents(tree, x, T + L)

    def dist(probs):
        out = {}
        for bits in itertools.product((0, 1), repeat=L - 1):
            w, y = F(1), 1
            for i, (bit, q) in enumerate(zip(bits, probs), 1):
                w *= q if bit else 1 - q
                y |= bit << i
            if w:
                key = tree.masks[tree.leaf(y)]
                out[key] = out.get(key, 0) + w
        return out
    law, surv = {}, F(1)
    for k in range(T):
        q = F(Q[js[k]], D)
        for y, w in dist([F(Q[j], D) for j in js[k + 1:k + L]]).items():
            if q * w:
                law[(k, y)] = surv * q * w
        surv *= 1 - q
    q2 = F(Q[2], D)
    return law, surv, q2, dist([q2] * (L - 1)), T


def _kernel(model, tree, param):
    """G = P - I (discrete) or generator (continuous), and mean edge displacement d."""
    n = len(tree.masks)
    G = [[F(0)] * n for _ in range(n)]
    d = [F(0)] * n
    for i, x in enumerate(tree.masks):
        if model == 'contact':
            for dd, nn, y, dr in contact_moves(tree, x):
                r = dd + nn * param
                G[i][tree.leaf(y)] += r
                G[i][i] -= r
                d[i] += r * dr
        else:
            law, A, q2, tail, T = _op_law(tree, x, param, model == 'site')
            for (k, y), w in law.items():
                G[i][tree.index[y]] += w
                d[i] += w * (1 - 2 * k)
            for y, w in tail.items():
                G[i][tree.index[y]] += A * w
            d[i] += A * (1 - 2 * T - 2 * (1 - q2) / q2)
            G[i][i] -= 1
    return G, d


def _solve(A, rhs):
    n = len(A)
    M = [[F(v) for v in row] + [F(r)] for row, r in zip(A, rhs)]
    for c in range(n):
        r = next(r for r in range(c, n) if M[r][c])
        M[c], M[r] = M[r], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [u - f * w for u, w in zip(M[r], M[c])]
    return [M[r][n] for r in range(n)]


def selftest():
    rnd = random.Random(1)
    # Tree order and truncation against a literal reading loop.
    assert Tree(3).masks == [1, 3, 5, 7] and Tree(3, 2).masks == [1, 5, 7]
    assert Tree(4, 1).masks == [15] and len(Tree(18).masks) == 1 << 17
    for L in range(1, 8):
        for K in [None] + list(range(1, L + 2)):
            t = Tree(L, K)

            def read(x):
                n, ones = 0, 0
                while n < L and not (K and ones == K):
                    ones += x >> n & 1
                    n += 1
                return x & ((1 << n) - 1) | (t.full ^ ((1 << n) - 1))
            assert sorted({read(x) for x in range(1, 1 << L, 2)}) == t.masks
            assert all(t.masks[t.leaf(x)] == read(x) for x in range(1, 1 << L, 2))
    # Contact generator against explicit site sets.
    for L in range(1, 7):
        for K in [None] + list(range(1, L)):
            t = Tree(L, K)
            for x in t.masks:
                fast = {}
                for d, n, y, dr in contact_moves(t, x):
                    key = (t.masks[t.leaf(y)], dr)
                    a0, b0 = fast.get(key, (0, 0))
                    fast[key] = (a0 + d, b0 + n)
                assert fast == _naive_contact(t, x), (L, K, x)
    # Closed forms. Contact L=1: drift lam - 1. L=2: certificate iff 3 lam^2 - lam - 3 < 0.
    assert [d for _, d in drifts('contact', Tree(1), [0], F(3, 4))] == [F(-1, 4)]
    t2 = Tree(2)
    assert [d for _, d in drifts('contact', t2, [0, 180300000], F(59, 50))] == [F(-1438, 10**6), F(-3, 10**4)]
    assert [d for _, d in drifts('contact', t2, [0, 180000000], F(119, 100))] == [F(126, 10**4), F(1, 100)]
    # Percolation L=1: v = q1 + (1 - q1)(-1 - 2(1 - q2)/q2).
    assert drifts('bond', Tree(1), [0], F(1, 2))[0][1] == F(-1, 3)
    assert drifts('site', Tree(1), [0], F(1, 2))[0][1] == -1
    # Percolation law against literal enumeration of bonds / site variables,
    # and the tree-DP drift against the explicit law.
    for site in (False, True):
        for L, K in [(1, None), (2, None), (2, 1), (3, None), (3, 2)]:
            t, p = Tree(L, K), F(2, 5)
            H = [rnd.randrange(-10**9, 10**9) for _ in t.masks]
            dp = dict(drifts('site' if site else 'bond', t, H, p))
            for i, x in enumerate(t.masks):
                law, A, q2, tail, T = _op_law(t, x, p, site)
                ref = dict(law)
                for y, w in tail.items():
                    ref[(T, y)] = A * q2 * w
                ref['later'] = A * (1 - q2)
                assert ref == _bf_op(t, x, p, site), (site, L, K, x)
                e = sum(w * (1 - 2 * k + F(H[t.index[y]], UNIT)) for (k, y), w in law.items())
                e += A * (1 - 2 * T - 2 * (1 - q2) / q2 + sum(w * F(H[t.index[y]], UNIT) for y, w in tail.items()))
                assert dp[x] == e - F(H[i], UNIT)
    # Stationary-law identity and Poisson potentials: a certificate exists iff
    # the stationary edge speed is negative; a control exists iff it is positive.
    cases = [('contact', 3, None, F(9, 10), -1), ('contact', 3, None, F(2), 1),
             ('contact', 4, 2, F(9, 10), -1), ('contact', 4, 2, F(2), 1),
             ('bond', 3, None, F(1, 2), -1), ('bond', 3, None, F(4, 5), 1),
             ('site', 3, None, F(1, 2), -1), ('site', 3, None, F(9, 10), 1)]
    for model, L, K, param, want in cases:
        t = Tree(L, K)
        n = len(t.masks)
        G, d = _kernel(model, t, param)
        sol = _solve([[-1] + G[x][1:] for x in range(n)], [-v for v in d])
        v, h = sol[0], [F(0)] + sol[1:]
        At = [[G[x][y] for x in range(n)] for y in range(n - 1)] + [[1] * n]
        pi = _solve(At, [0] * (n - 1) + [1])
        assert v == sum(pi[x] * d[x] for x in range(n)) and (v > 0) - (v < 0) == want
        Hr = [rnd.randrange(-10**9, 10**9) for _ in range(n)]
        assert sum(pi[x] * dr for x, (_, dr) in enumerate(drifts(model, t, Hr, param))) == v
        Hp = [round(hx * UNIT) for hx in h]
        rows = [dr for _, dr in drifts(model, t, Hp, param)]
        assert all(abs(dr - v) < F(1, 10**6) for dr in rows)
        assert (max(rows) < 0) == (want < 0) and (min(rows) > 0) == (want > 0)
    # CLI: pass, fail, control, perturbed row, malformed and out-of-bound files.
    with tempfile.TemporaryDirectory() as tmp:
        def run(text, *extra):
            path = os.path.join(tmp, 'h.txt')
            with open(path, 'w') as fh:
                fh.write(text)
            with open(os.devnull, 'w') as null:
                old, sys.stdout = sys.stdout, null
                old_err, sys.stderr = sys.stderr, null
                try:
                    return main(['contact', '--L', '2', '--pot', path, *extra])
                finally:
                    sys.stdout, sys.stderr = old, old_err
        assert run('0\n180300000\n', '--param', '59/50') == 0
        assert run('0\n180300000\n', '--param', '59/50', '--control') == 1
        assert run('10000000\n180300000\n', '--param', '59/50') == 1
        assert run('0\n180000000\n', '--param', '1.19') == 1
        assert run('0\n180000000\n', '--param', '1.19', '--control') == 0
        assert run('0\n0\n', '--param', '1') == 1                 # drifts -1 and exactly 0
        assert run('0\n0\n', '--param', '1', '--control') == 1
        assert run('0\n', '--param', '1') == 2
        assert run('0\n1.5\n', '--param', '1') == 2
        assert run('0\n1e3\n', '--param', '1') == 2
        assert run('0\n\n', '--param', '1') == 2
        assert run('+0\n-5\n', '--param', '1', '--hmax', '4') == 2
        assert run('+0\n-5\n', '--param', '1', '--hmax', '5') == 1


if __name__ == '__main__':
    sys.exit(main())
