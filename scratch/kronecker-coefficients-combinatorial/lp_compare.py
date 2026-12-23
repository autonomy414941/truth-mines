# Numerical check of the fermionic formula reported from arXiv:2612.11653 (as transcribed from its introduction):
#   F_{lam,mu}(q) = sum over partition configurations nu = (nu^1..nu^{a+b-1}), nu^i |- n_i,
#        q^{e(nu)} prod_{(i,j): m_j(nu^i)>0} [ m_j(nu^i) + p_ij  choose  m_j(nu^i) ]_q ,
#   n_i = partial sums of (mu_b,...,mu_1,-lam_1,...,-lam_a),  Q_j(rho) = sum_t min(j, rho_t),
#   p_ij = Q_j(nu^{i-1}) - 2 Q_j(nu^i) + Q_j(nu^{i+1}) + 3 j [i = b],   e = (n - sum m_j(nu^i) p_ij)/2,
#   admissible iff p_ij >= 0 whenever m_j(nu^i) > 0.
# and comparison of its multiset of terms with the pieces of the layer-independent degeneration (three-row rule).
import sys, itertools
from collections import Counter
from kron import partitions
from rule33 import qbinom, pmul, exact_char, piece, piece_char
from supp_test import contingency

def Q(j, rho): return sum(min(j, x) for x in rho)

def lp_terms(lam, mu):
    lam = tuple(x for x in lam if x); mu = tuple(x for x in mu if x)
    a, b = len(lam), len(mu); n = sum(lam)
    steps = list(reversed(mu)) + [-x for x in lam]
    ns = list(itertools.accumulate(steps))[:a + b - 1]
    terms = []
    def pvals(prev, rho, nxt, ii):
        out = []
        for j in set(rho):
            p = Q(j, prev) - 2 * Q(j, rho) + Q(j, nxt) + (3 * j if ii == b else 0)
            if p < 0: return None
            out.append((rho.count(j), p))
        return out
    def rec(i, conf, acc):
        # conf = chosen nu^1..nu^i ; acc = list of (m, p) for levels 1..i-1 (already admissible)
        if i == len(ns):
            last = pvals(conf[-2] if len(conf) >= 2 else (), conf[-1], (), len(conf)) if conf else []
            if last is None: return
            allmp = acc + last
            tot = sum(m * p for m, p in allmp)
            if (n - tot) % 2 or n - tot < 0:
                terms.append(None); return
            poly = [1]
            for m, p in allmp: poly = pmul(poly, qbinom(m + p, m))
            e = (n - tot) // 2
            out = [0] * (n + 1)
            for d, cf in enumerate(poly): out[d + e] += cf
            terms.append(tuple(out))
            return
        for rho in partitions(ns[i]):
            rho = tuple(rho)
            if conf:
                pv = pvals(conf[-2] if len(conf) >= 2 else (), conf[-1], rho, len(conf))
                if pv is None: continue
                rec(i + 1, conf + [rho], acc + pv)
            else:
                rec(i + 1, [rho], acc)
    rec(0, [], [])
    return terms

if __name__ == "__main__":
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    maxrows = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    for n in range(nmin, nmax + 1):
        PN = [l for l in partitions(n) if len(l) <= maxrows]
        bad = tot = weird = same_multiset = same_count = cmp = 0
        ex_shown = 0
        for lam in PN:
            for mu in PN:
                terms = lp_terms(lam, mu)
                if any(t is None for t in terms): weird += 1
                terms = [t for t in terms if t is not None]
                total = [sum(t[d] for t in terms) for d in range(n + 1)]
                tot += 1
                if total != exact_char(lam, mu, n): bad += 1
                if maxrows <= 3:
                    L = lam + (0,) * (3 - len(lam)); Mu = mu + (0,) * (3 - len(mu))
                    mine = [tuple(piece_char(M, n)) for M in contingency(L, Mu) if piece(M) is not None]
                    cmp += 1
                    if Counter(mine) == Counter(terms): same_multiset += 1
                    elif ex_shown < 3:
                        ex_shown += 1
                        print("   differing decomposition", lam, mu, "| theirs:", sorted(Counter(terms).items()), "| mine:", sorted(Counter(mine).items()))
                    if len(mine) == len(terms): same_count += 1
        print("n=%d: pairs %d, formula != exact: %d, odd-parity configs: %d | same multiset of terms as degeneration pieces: %d of %d (same number of terms: %d)"
              % (n, tot, bad, weird, same_multiset, cmp, same_count), flush=True)
