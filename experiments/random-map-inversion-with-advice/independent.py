#!/usr/bin/env python3
"""Exact, exhaustive verifier: inverting small uniform random maps with M advice messages.

f:[N]->[N] is uniform over all N^N maps; a decoder is any map d:[N]->[N].
Scores of a decoder d on f:
  planted  P(f,d) = #{x : f(d(f(x))) = f(x)}            labels arrive as f(x), x uniform
  uniform  U(f,d) = #{y : f(d(y)) = y}                  labels arrive uniformly
  simult   S(f,d) = [f(d(y)) = y for every occupied y]  the whole image inverted at once
A fixed set D of M decoders (one per advice message) is worth E_f max_{d in D} score(f,d);
OPT(N,M) is the best such set, found by exhaustive search.  With image size J and loads
l_y, a uniform random permutation decoder succeeds simultaneously with probability
q = prod_{l_y>0} l_y / (N)_J, and the claim under test is
    E[1-(1-q)^M] <= OPT_S(N,M) <= E[min(1, M q)].
Lower: M iid uniform permutations average exactly the left side.  Upper: scores are
invariant under f -> s f t^-1, d -> t d s^-1; averaging one decoder over that group inverts
all of Im f with probability <= q(f); a union bound over the M decoders finishes.
Also checked: the law of J from independent geometric waiting times, and cyclic-shift
(Latin square) decoders, including shift covariance given a revealed coordinate of f.
Standard library only; no files, no arguments; every quantity is an exact rational.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, prod

OUTCOMES = []


def show(x):
    x = Fr(x)
    return str(x) if x.denominator == 1 else "%s~%.4f" % (x, float(x))


def check(label, ok, detail=""):
    OUTCOMES.append(bool(ok))
    print("%s  %s%s" % ("PASS" if ok else "FAIL", label, "  [%s]" % detail if detail else ""))


def control(label, wrong_claim_holds, detail=""):
    """Negative control: passes only when a deliberately wrong claim is refuted."""
    check("control, wrong claim refuted: " + label, not wrong_claim_holds, detail)


def all_maps(n):
    return list(product(range(n), repeat=n))


def falling(n, k):
    return prod(range(n - k + 1, n + 1))


def loads(f):
    count = [0] * len(f)
    for y in f:
        count[y] += 1
    return count


def q_perm(f):
    """prod_{l_y>0} l_y / (N)_J: a uniform random permutation decoder inverts all of Im f."""
    occupied = [a for a in loads(f) if a]
    return Fr(prod(occupied), falling(len(f), len(occupied)))


def q_func(f):
    """prod_{l_y>0} l_y / N^J: the same for a uniform random function decoder."""
    occupied = [a for a in loads(f) if a]
    return Fr(prod(occupied), len(f) ** len(occupied))


def mean_over_maps(F, g, q=q_perm):
    return sum((g(q(f)) for f in F), Fr(0)) / len(F)


def lower_g(m):
    return lambda q: 1 - (1 - q) ** m


def upper_g(m):
    return lambda q: min(Fr(1), m * q)


def planted(f, d):
    return sum(f[d[f[x]]] == f[x] for x in range(len(f)))


def uniform(f, d):
    return sum(f[d[y]] == y for y in range(len(f)))


def simult(f, d):
    return int(all(f[d[y]] == y for y in set(f)))


CRITERIA = (("planted", planted), ("uniform", uniform), ("simult", simult))


def scores_from_fibres(f, d):
    """Label y is inverted iff d(y) lies in the fibre f^-1(y); P weights it by fibre size."""
    n = len(f)
    fibre = [[x for x in range(n) if f[x] == y] for y in range(n)]
    hit = [d[y] in fibre[y] for y in range(n)]
    return (sum(len(fibre[y]) for y in range(n) if hit[y]),
            sum(hit),
            int(all(hit[y] for y in range(n) if fibre[y])))


def total(rows):
    """Sum over all maps f of the best score among the given decoder rows."""
    return sum(rows[0]) if len(rows) == 1 else sum(map(max, *rows))


def opt_exhaustive(rows, m):
    return max(total([rows[i] for i in c]) for c in combinations_with_replacement(range(len(rows)), m))


def partitions(n, largest):
    if n == 0:
        yield ()
        return
    for p in range(min(n, largest), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def opt_reduced(rows, index, n, m):
    """Decoder orbits under d -> t d s^-1 are the fibre-size partitions, so the first decoder
    of a set can be one fixed representative per partition."""
    best = 0
    for part in partitions(n, n):
        first = rows[index[tuple(i for i, p in enumerate(part) for _ in range(p))]]
        for c in combinations_with_replacement(range(len(rows)), m - 1):
            best = max(best, total([first] + [rows[i] for i in c]))
    return best


def fresh_label_chance(n, i):
    """Chance that a draw shows a new label once i-1 labels have been seen."""
    return Fr(n - i + 1, n)


def off_by_one_chance(n, i):
    return Fr(n - i, n)


def occupancy_law_from_waiting_times(n, chance):
    """The i-th new label needs G_i ~ Geometric(chance(n, i)) draws, the G_i independent;
    J >= j iff G_1 + ... + G_j <= N.  Returns [P(J=0), ..., P(J=N)]."""
    law, at_most_n = {0: Fr(1)}, [Fr(1)]
    for i in range(1, n + 1):
        p, nxt = chance(n, i), {}
        for t, w in law.items():
            for g in range(1, n - t + 1):
                nxt[t + g] = nxt.get(t + g, 0) + w * (1 - p) ** (g - 1) * p
        law = nxt
        at_most_n.append(sum(law.values(), Fr(0)))
    at_most_n.append(Fr(0))
    return [at_most_n[j] - at_most_n[j + 1] for j in range(n + 1)]


def surjections(n, j):
    return sum((-1) ** i * comb(j, i) * (j - i) ** n for i in range(j + 1))


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for a in range(1, n - k + 2):
        for rest in compositions(n - a, k - 1):
            yield (a,) + rest


def expect_via_occupancy(n, g, chance=fresh_label_chance):
    """E g(q) = sum_j P(J=j) E[g(q) | J=j], with P(J=j) from waiting times; given J=j the
    loads are the fibre sizes of a uniform surjection onto j labels (multinomial weights)."""
    p_j, out = occupancy_law_from_waiting_times(n, chance), Fr(0)
    for j in range(1, n + 1):
        num, den = Fr(0), 0
        for comp in compositions(n, j):
            w = factorial(n) // prod(factorial(a) for a in comp)
            num += w * g(Fr(prod(comp), falling(n, j)))
            den += w
        out += p_j[j] * num / den
    return out


def inverse(p):
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def section_q():
    print("== q = prod l_y / (N)_J against decoders enumerated one by one")
    for n in range(1, 5):
        F, perms = all_maps(n), list(permutations(range(n)))
        check("N=%d: q(f) = share of the N! permutation decoders that invert all of Im f, on all %d maps" % (n, len(F)),
              all(q_perm(f) == Fr(sum(simult(f, p) for p in perms), len(perms)) for f in F))
        e_q = mean_over_maps(F, lambda q: q)
        idempotent = sum(all(g[g[x]] == g[x] for x in range(n)) for g in F)
        check("N=%d: E q = #idempotent maps / N^N = sum_J C(N,J) J^(N-J) / N^N "
              "(f o pi is uniform and must fix its own image)" % n,
              e_q == Fr(idempotent, len(F)) and idempotent == sum(comb(n, j) * j ** (n - j) for j in range(1, n + 1)),
              "E q = %s" % show(e_q))
    F = all_maps(3)
    check("N=3: a uniform random function decoder succeeds with prod l_y / N^J instead",
          all(q_func(f) == Fr(sum(simult(f, d) for d in F), len(F)) for f in F))
    control("N=3: q may use N^J in place of (N)_J", all(q_func(f) == q_perm(f) for f in F))


def section_occupancy():
    print("== image size J: enumeration vs independent geometric waiting times vs Stirling numbers")
    for n in range(1, 7):
        count = [0] * (n + 1)
        for f in product(range(n), repeat=n):
            count[len(set(f))] += 1
        enum = [Fr(c, n ** n) for c in count]
        geo = occupancy_law_from_waiting_times(n, fresh_label_chance)
        stirling = [Fr(comb(n, j) * surjections(n, j), n ** n) for j in range(n + 1)]
        check("N=%d: law of J agrees three ways" % n, enum == geo == stirling,
              "P(J=1..N) = " + ", ".join(map(str, enum[1:])))
        e_j = sum(j * p for j, p in enumerate(geo))
        check("N=%d: E J = N(1-(1-1/N)^N) from the waiting-time law" % n,
              e_j == n * (1 - (1 - Fr(1, n)) ** n), show(e_j))
    truth = [Fr(comb(4, j) * surjections(4, j), 4 ** 4) for j in range(5)]
    control("N=4: waiting times with success chance (N-i)/N reproduce the law of J",
            occupancy_law_from_waiting_times(4, off_by_one_chance) == truth)
    check("N=1..7: E q from the waiting-time law of J and multinomial loads = #idempotent maps / N^N",
          all(expect_via_occupancy(n, lambda q: q)
              == Fr(sum(comb(n, j) * j ** (n - j) for j in range(1, n + 1)), n ** n) for n in range(1, 8)))


def symmetry_checks(n, F, index, rows):
    K, perms, rng = len(F), list(permutations(range(n))), range(len(F))
    invariant = untransformed_invariant = True
    hits = [[0] * K for _ in rng]  # hits[d][f] = #{(s,t): t d s^-1 inverts all of Im f}
    for s in perms:
        si = inverse(s)
        for t in perms:
            ti = inverse(t)
            fm = [index[tuple(s[f[ti[x]]] for x in range(n))] for f in F]
            dm = [index[tuple(t[d[si[y]]] for y in range(n))] for d in F]
            for name in rows:
                R = rows[name]
                invariant = invariant and all(R[dm[j]][fm[i]] == R[j][i] for j in rng for i in rng)
            U = rows["uniform"]
            untransformed_invariant = untransformed_invariant and all(U[j][fm[i]] == U[j][i] for j in rng for i in rng)
            for j in rng:
                acc, row = hits[j], rows["simult"][dm[j]]
                for i in rng:
                    acc[i] += row[i]
    check("N=%d: P, U, S invariant under f -> s f t^-1, d -> t d s^-1 for all %d pairs (s,t)" % (n, len(perms) ** 2),
          invariant)
    control("N=%d: scores stay invariant if the decoder is left untransformed" % n, untransformed_invariant)
    group, q = len(perms) ** 2, [q_perm(f) for f in F]
    check("N=%d: P_(s,t)[t d s^-1 inverts all of Im f] <= q(f) for every (d, f), with equality for "
          "permutation d (the union-bound step)" % n,
          all(Fr(hits[j][i], group) <= q[i] and (len(set(F[j])) < n or Fr(hits[j][i], group) == q[i])
              for j in rng for i in rng))


HAND = {
    # N=2, M=2: {identity, swap} inverts every input of every map, so OPT_P = 2; for uniform
    # labels the two constant maps give 1 and the two bijections 2: OPT_U = 6/4; OPT_S = 1.
    (2, 2): {"planted": Fr(2), "uniform": Fr(3, 2), "simult": Fr(1)},
    # N=3, simult: the 3 constant maps always succeed; a permutation decoder inverts 6 of the
    # 18 image-size-2 maps (singleton fibre at pi(b)) and 1 bijection, a non-permutation at
    # most 4 and 0; two permutations share such a map only where they agree.  Two that agree
    # nowhere give (3 + 12 + 2)/27; three Latin-square rows give (3 + 18 + 3)/27.
    (3, 2): {"simult": Fr(17, 27)},
    (3, 3): {"simult": Fr(24, 27)},
}


def section_optimum(n, m_exhaustive, m_reduced, record):
    F = all_maps(n)
    K = len(F)
    index = {f: i for i, f in enumerate(F)}
    rows = {name: [[score(f, d) for f in F] for d in F] for name, score in CRITERIA}
    P, U, S = rows["planted"], rows["uniform"], rows["simult"]
    perms = list(permutations(range(n)))
    print("== N=%d: %d maps, %d decoders; best fixed sets of M decoders" % (n, K, K))
    if n <= 3:
        check("N=%d: score tables equal an independent fibre-based recount on all %d pairs (f,d)" % (n, K * K),
              all((P[j][i], U[j][i], S[j][i]) == scores_from_fibres(F[i], F[j]) for j in range(K) for i in range(K)))
        symmetry_checks(n, F, index, rows)
    image = [len(set(f)) for f in F]
    check("N=%d: pointwise U <= P (an inverted label carries its whole fibre); S = 1 forces U = J and P = N" % n,
          all(U[j][i] <= P[j][i] and (not S[j][i] or (U[j][i] == image[i] and P[j][i] == n))
              for j in range(K) for i in range(K)))
    means = {name: {Fr(sum(r), K) for r in rows[name]} for name in rows}
    check("N=%d, M=1: every single decoder has E P = 2 - 1/N and E U = 1 (planted vs uniform)" % n,
          means["planted"] == {2 - Fr(1, n)} and means["uniform"] == {1}, "E P = %s" % show(2 - Fr(1, n)))
    best = max(means["simult"])
    check("N=%d, M=1: OPT_S = E q, attained exactly by the N! permutation decoders" % n,
          best == mean_over_maps(F, lambda q: q)
          and {j for j in range(K) if Fr(sum(S[j]), K) == best} == {index[p] for p in perms}, show(best))
    e_j = n - Fr((n - 1) ** n, n ** (n - 1))
    unlimited = {name: Fr(total(rows[name]), K) for name in rows}
    by_perms = {name: Fr(total([rows[name][index[p]] for p in perms]), K) for name in rows}
    check("N=%d, unlimited M: OPT_P = N, OPT_U = E J, OPT_S = 1, already reached by the N! permutations" % n,
          unlimited == by_perms == {"planted": n, "uniform": e_j, "simult": 1}, "E J = %s" % show(e_j))
    opt = {}
    for m in range(1, m_reduced + 1):
        reduced = {name: opt_reduced(rows[name], index, n, m) for name in rows}
        if m <= m_exhaustive:
            check("N=%d, M=%d: exhaustive search over all decoder multisets = orbit-reduced search, for P, U, S" % (n, m),
                  all(opt_exhaustive(rows[name], m) == reduced[name] for name in rows))
        v = opt[m] = {name: Fr(t, K) for name, t in reduced.items()}
        record[n, m] = v
        lo, hi = mean_over_maps(F, lower_g(m)), mean_over_maps(F, upper_g(m))
        check("N=%d, M=%d: E[1-(1-q)^M] <= OPT_S <= E[min(1,Mq)]%s" % (n, m, ", all equal at M=1" if m == 1 else ""),
              lo <= v["simult"] <= hi and (m > 1 or lo == hi == v["simult"]),
              "%s <= %s <= %s; OPT_P = %s, OPT_U = %s"
              % (show(lo), show(v["simult"]), show(hi), show(v["planted"]), show(v["uniform"])))
        check("N=%d, M=%d: both bounds again from the waiting-time law of J and multinomial loads" % (n, m),
              expect_via_occupancy(n, lower_g(m)) == lo and expect_via_occupancy(n, upper_g(m)) == hi)
        perm_rows = [S[index[p]] for p in perms]
        avg = Fr(sum(total(list(c)) for c in product(perm_rows, repeat=m)), len(perms) ** m * K)
        check("N=%d, M=%d: M iid uniform permutation decoders average exactly E[1-(1-q)^M]" % (n, m), avg == lo)
        if (n, m) in HAND:
            want = HAND[n, m]
            check("N=%d, M=%d: search equals the hand-derived optimum" % (n, m),
                  all(v[k] == w for k, w in want.items()),
                  ", ".join("OPT_%s = %s" % (k[0].upper(), show(w)) for k, w in want.items()))
    if n == 2:
        pair = [index[(0, 1)], index[(1, 0)]]
        check("N=2, M=2: the pair {identity, swap} attains all three optima",
              all(Fr(total([rows[name][j] for j in pair]), K) == opt[2][name] for name in rows))
    if n == 3:
        pair = [index[(0, 1, 2)], index[(1, 2, 0)]]
        got = {name: Fr(total([rows[name][j] for j in pair]), K) for name in rows}
        check("N=3, fixed set {y, y+1}: matches a hand enumeration of all 27 maps "
              "(P = 22/9, U = 14/9, S = 17/27), each <= OPT(3,2)",
              got == {"planted": Fr(22, 9), "uniform": Fr(14, 9), "simult": Fr(17, 27)}
              and all(got[k] <= opt[2][k] for k in rows))
    check("N=%d: OPT is nondecreasing in M and at most its unlimited-M value" % n,
          all(opt[m][k] <= opt[m + 1][k] for m in range(1, m_reduced) for k in rows)
          and all(opt[m_reduced][k] <= unlimited[k] for k in rows))


def bound_controls(record):
    print("== negative controls: perturbed bounds must fail against some exact optimum")
    maps_of = {n: all_maps(n) for n, _ in record}
    wrong = (
        ("lower bound with one message more, E[1-(1-q)^(M+1)] <= OPT_S", "lower",
         lambda F, m: mean_over_maps(F, lower_g(m + 1))),
        ("upper bound with one message less, OPT_S <= E[min(1,(M-1)q)] for M >= 2", "upper",
         lambda F, m: mean_over_maps(F, upper_g(m - 1)) if m >= 2 else None),
        ("union bound with the function-decoder law, OPT_S <= E[min(1, M prod l_y / N^J)]", "upper",
         lambda F, m: mean_over_maps(F, upper_g(m), q_func)),
        ("the lower formula is also an upper bound, OPT_S <= E[1-(1-q)^M]", "upper",
         lambda F, m: mean_over_maps(F, lower_g(m))),
    )
    for label, side, bound in wrong:
        found = None
        for (n, m), opt in sorted(record.items()):
            b = bound(maps_of[n], m)
            if b is not None and (b > opt["simult"] if side == "lower" else opt["simult"] > b):
                found = "N=%d M=%d: OPT_S = %s vs %s" % (n, m, show(opt["simult"]), show(b))
                break
        control(label, found is None, found or "no counterexample")
    found = next(("N=%d M=%d: OPT_P = %s, OPT_U = %s" % (n, m, show(v["planted"]), show(v["uniform"]))
                  for (n, m), v in sorted(record.items()) if v["planted"] != v["uniform"]), None)
    control("planted and uniform labels have the same optimum", found is None, found or "no counterexample")


def section_latin(n):
    F, rng = all_maps(n), range(n)
    shifts = [tuple((y + c) % n for y in rng) for c in rng]
    print("== N=%d: cyclic-shift decoders d_c(y) = y + c, the rows of a Latin square" % n)
    check("N=%d: each (label, input) pair is used by exactly one shift, so for every f "
          "sum_c U(f,d_c) = N and sum_c P(f,d_c) = sum_y l_y^2" % n,
          all(sum(uniform(f, d) for d in shifts) == n
              and sum(planted(f, d) for d in shifts) == sum(a * a for a in loads(f)) for f in F))
    scaled = [tuple(c * y % n for y in rng) for c in rng]
    control("N=%d: the non-Latin family d_c(y) = c*y also has sum_c U(f,d_c) = N for every f" % n,
            all(sum(uniform(f, d) for d in scaled) == n for f in F))

    def moved(f, s, t):
        return tuple((f[(x + s) % n] + t) % n for x in rng)

    check("N=%d: shift covariance score(t + f(. + s), d_c) = score(f, d_(c+s+t)) for P, U, S" % n,
          all(score(moved(f, s, t), shifts[c]) == score(f, shifts[(c + s + t) % n])
              for _, score in CRITERIA for f in F for s in rng for t in rng for c in rng))
    cond = {}  # E[score(f, d_c) | f(r) = v]; the other N-1 values of f stay uniform
    for r in rng:
        for v in rng:
            rest = [f for f in F if f[r] == v]
            for name, score in CRITERIA:
                for c in rng:
                    cond[name, r, v, c] = Fr(sum(score(f, shifts[c]) for f in rest), len(rest))
    check("N=%d: given a revealed coordinate f(r) = v, E[U(f,d_c)] = [v+c = r] + (N-1)/N, summing to N over c" % n,
          all(cond["uniform", r, v, c] == int((v + c - r) % n == 0) + Fr(n - 1, n)
              for r in rng for v in rng for c in rng)
          and all(sum(cond["uniform", r, v, c] for c in rng) == n for r in rng for v in rng))
    check("N=%d: covariance survives the revealed coordinate: "
          "E[score(f,d_c) | f(r)=v] = E[score(f,d_(c+s+t)) | f(r+s)=v-t] for P, U, S" % n,
          all(cond[name, r, v, c] == cond[name, (r + s) % n, (v - t) % n, (c + s + t) % n]
              for name, _ in CRITERIA for r in rng for v in rng for c in rng for s in rng for t in rng))
    control("N=%d: revealing f(r) leaves E[U(f,d_c)] at its unconditional value 1" % n,
            all(cond["uniform", r, v, c] == 1 for r in rng for v in rng for c in rng))
    for m in range(2, n + 1):
        val = Fr(sum(max(simult(f, d) for d in shifts[:m]) for f in F), len(F))
        hi = mean_over_maps(F, upper_g(m))
        if n == 3:
            check("N=3, M=%d: shifts d_0..d_%d agree nowhere, so they meet the union bound: "
                  "S-value = E[min(1,Mq)] = OPT_S" % (m, m - 1),
                  val == hi == HAND[3, m]["simult"], show(val))
        else:
            check("N=%d, M=%d: shifts d_0..d_%d stay within the union bound, S-value <= E[min(1,Mq)]" % (n, m, m - 1),
                  val <= hi, "%s <= %s" % (show(val), show(hi)))


def main():
    print("Inverting small uniform random maps with M advice messages: exact exhaustive checks")
    section_q()
    section_occupancy()
    record = {}
    for n, m_exhaustive, m_reduced in ((2, 3, 3), (3, 3, 3), (4, 1, 2)):
        section_optimum(n, m_exhaustive, m_reduced, record)
    bound_controls(record)
    for n in (3, 4):
        section_latin(n)
    failed = OUTCOMES.count(False)
    print("== %d checks, %d failed: %s" % (len(OUTCOMES), failed, "ALL PASS" if not failed else "FAILURES ABOVE"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
