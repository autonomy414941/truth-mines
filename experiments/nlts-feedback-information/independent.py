#!/usr/bin/env python3
# Blind exact verifier: X-check outcomes on |0000>, covering of the syndrome group C^L, and the KL cost of causal
# correction. Every quantity is an int or a Fraction: no floats, no logarithms, no external libraries.
from fractions import Fraction
from itertools import permutations, product
from math import comb

RESULTS = []


def check(label, condition):
    RESULTS.append((label, bool(condition)))


def parity(bits):
    return sum(bits) % 2


def popcount(n):
    return bin(n).count("1")


# ---------- Part 1: X-check projectors on |0000> in every order, then every Z correction ----------
NUM_QUBITS = 4
CHECK_MASKS = [
    sum(1 << q for q, ch in enumerate(s) if ch == "1") for s in ("1100", "0110", "1010")
]  # char q = qubit q
C = [
    (0, 0, 0),
    (0, 1, 1),
    (1, 0, 1),
    (1, 1, 0),
]  # the syndrome group: exactly the four even-parity 3-bit words
check(
    "C is exactly the even-parity 3-bit words",
    C == [w for w in product((0, 1), repeat=3) if parity(w) == 0],
)


def project(
    state, mask, outcome
):  # (I + (-1)^outcome X_mask) / 2 on amplitudes indexed by basis bitmasks
    sign = -1 if outcome else 1
    return [(state[b] + sign * state[b ^ mask]) / 2 for b in range(len(state))]


def apply_z(state, zmask):
    return [(-1) ** popcount(b & zmask) * amp for b, amp in enumerate(state)]


def norm2(state):
    return sum(amp * amp for amp in state)


def syndrome_of_z(
    zmask,
):  # check k flips iff the Z pattern overlaps its support an odd number of times
    return tuple(popcount(zmask & mask) % 2 for mask in CHECK_MASKS)


initial = [Fraction(1)] + [Fraction(0)] * (2**NUM_QUBITS - 1)
outcome_prob, fix_rate = {}, {}
for order in permutations(range(3)):
    for measured in product((0, 1), repeat=3):
        state, conditionals, syndrome = initial, [], [0, 0, 0]
        for k, outcome in zip(order, measured):
            before = norm2(state)
            state = project(state, CHECK_MASKS[k], outcome)
            conditionals.append(norm2(state) / before if before else Fraction(0))
            syndrome[k] = outcome
        syndrome, prob = tuple(syndrome), norm2(state)
        outcome_prob[(order, syndrome)] = prob
        check(
            f"P{order}{measured} is 1/4 on C and 0 off C",
            prob == (Fraction(1, 4) if syndrome in C else 0),
        )
        if prob == 0:
            continue
        check(
            f"conditionals {order}{measured} are 1/2, 1/2, 1",
            conditionals == [Fraction(1, 2), Fraction(1, 2), 1],
        )
        for zmask in range(
            2**NUM_QUBITS
        ):  # every Z pattern, matching the outcome or not
            corrected = apply_z(state, zmask)
            for mask in CHECK_MASKS:
                corrected = project(corrected, mask, 0)
            fix_rate[(order, syndrome, zmask)] = norm2(corrected) / prob
            expected = 1 if syndrome_of_z(zmask) == syndrome else 0
            check(
                f"Z{zmask} after {order}{syndrome} restores +1 w.p. {expected}",
                fix_rate[(order, syndrome, zmask)] == expected,
            )
    check(
        f"order {order}: probabilities sum to 1",
        sum(p for (o, _), p in outcome_prob.items() if o == order) == 1,
    )
decoder = {
    syndrome_of_z(z): z for z in reversed(range(2**NUM_QUBITS))
}  # lowest Z pattern for each syndrome
check("syndromes of Z patterns are exactly C", sorted(decoder) == C)
miswired = {}
for order in permutations(
    range(3)
):  # wrong controls: bits fed in measurement order as if canonical
    miswired[order] = sum(
        outcome_prob[(order, s)]
        * fix_rate[(order, s, decoder[tuple(s[k] for k in order)])]
        for s in C
    )
    fixed_points = sum(1 for s in C if tuple(s[k] for k in order) == s)
    check(
        f"order {order}: miswired controls succeed w.p. {fixed_points}/4",
        miswired[order] == Fraction(fixed_points, 4),
    )
perfect, worst = 0, Fraction(1)
for controls in product(
    range(8), repeat=NUM_QUBITS
):  # Z on qubit q fires on the parity of syndrome bits in controls[q]
    rate = Fraction(0)
    for s in C:
        zmask = sum(
            1 << q
            for q, subset in enumerate(controls)
            if parity(s[j] for j in range(3) if subset >> j & 1)
        )
        rate += outcome_prob[((0, 1, 2), s)] * fix_rate[((0, 1, 2), s, zmask)]
    perfect, worst = perfect + (rate == 1), min(worst, rate)
check(
    "256 = 4*4 (on C) * 2^4 (off C) of 4096 parity controls are perfect", perfect == 256
)
check(
    "worst parity control fixes only the trivial outcome (1/4)", worst == Fraction(1, 4)
)


# ---------- Part 2: covering C^L; distortion = Hamming weight of the three syndrome coordinates ----------
def syndrome_distance(word, center, coords):  # summed over the L blocks
    return sum(
        word[block][i] ^ center[block][i] for block in range(len(word)) for i in coords
    )


def coverage(L, radius, M, coords):  # targets and centers range over C^L only
    words = list(product(C, repeat=L))
    balls = {
        c: frozenset(w for w in words if syndrome_distance(w, c, coords) <= radius)
        for c in words
    }
    unions = [
        len(frozenset().union(*(balls[c] for c in centers)))
        for centers in product(words, repeat=M)
    ]
    mean, best = (
        Fraction(sum(unions), len(words) * len(unions)),
        Fraction(max(unions), len(words)),
    )
    return len(words), {len(b) for b in balls.values()}, mean, best


coverage_lines, mismatches = [], 0
for L in (1, 2):
    for radius in range(3 * L + 1):
        ball = sum(
            comb(L, k) * 3**k for k in range(L + 1) if 2 * k <= radius
        )  # distinct C words differ in 2 bits
        row = []
        for M in (1, 2):
            n, ball_sizes, mean, best = coverage(L, radius, M, (0, 1, 2))
            predicted = 1 - (1 - Fraction(ball, n)) ** M
            check(
                f"L={L} r={radius}: |C^L| = 4^L and every ball has {ball} words",
                n == 4**L and ball_sizes == {ball},
            )
            check(
                f"L={L} r={radius} M={M}: mean coverage = 1-(1-|ball|/|C|^L)^M",
                mean == predicted,
            )
            check(
                f"L={L} r={radius} M={M}: prediction <= best <= min(1, M|ball|/|C|^L)",
                predicted <= best <= min(1, Fraction(M * ball, n)),
            )
            mean_two_coords = coverage(L, radius, M, (0, 1))[
                2
            ]  # negative control: two independent coordinates
            mismatches += mean_two_coords != predicted
            row.append(
                f"M={M} mean={mean} best={best} two-coord mean={mean_two_coords}"
            )
        coverage_lines.append(
            f"  L={L} r={radius} |ball|={ball}/{n}: " + "; ".join(row)
        )
check(
    "negative control: two-coordinate weight breaks the syndrome-weight prediction",
    mismatches > 0,
)


# ---------- Part 3: causal correction y on one measured uniform bit t ----------
def log2_exact(
    r,
):  # positive rational -> {prime p: coefficient of log2 p}; key 2 holds the rational part
    coeffs = {}
    for n, sign in ((r.numerator, 1), (r.denominator, -1)):
        p = 2
        while n > 1:
            while n % p == 0:
                coeffs[p], n = coeffs.get(p, 0) + sign, n // p
            p += 1
    return coeffs


def add_scaled(
    total, weight, term
):  # total += weight * term; log2 of distinct primes are independent over Q
    for p, c in term.items():
        total[p] = total.get(p, 0) + weight * c


FLIP = Fraction(1, 4)
p_t = {
    t: norm2(project(initial, CHECK_MASKS[0], t)) for t in (0, 1)
}  # first X-check outcome on |0000>
check("measured bit t is uniform", p_t[0] == p_t[1] == Fraction(1, 2))
causal_choice = {
    (y, t): 1 - FLIP if y == t else FLIP for y in (0, 1) for t in (0, 1)
}  # policy that sees t
joint = {(t, y): p_t[t] * causal_choice[(y, t)] for t in (0, 1) for y in (0, 1)}
p_y = {
    y: joint[(0, y)] + joint[(1, y)] for y in (0, 1)
}  # also the open-loop choice law: y drawn without seeing t
kernel = {
    (y, t): p_t[t] for y in (0, 1) for t in (0, 1)
}  # K_y(t): t is measured before y acts
kl, ratios = {}, []
for (t, y), weight in joint.items():
    ratios.append(weight / (p_y[y] * kernel[(y, t)]))
    check(
        f"P(t={t},y={y}) / (P(y) K_y(t)) = causal / open-loop choice",
        ratios[-1] == causal_choice[(y, t)] / p_y[y],
    )
    add_scaled(kl, weight, log2_exact(ratios[-1]))
one_minus_h2 = {2: 1}  # 1 - h2(q) = 1 + q log2 q + (1 - q) log2(1 - q)
for q in (FLIP, 1 - FLIP):
    add_scaled(one_minus_h2, q, log2_exact(q))
check(
    "KL(P(t,y) || P(y) K_y(t)) = 1 - h2(1/4) bits, as exact log2-prime coefficients",
    kl == one_minus_h2,
)

failed = [label for label, ok in RESULTS if not ok]
print(
    "Part 1: outcome support (canonical order)",
    sorted(s for (o, s), p in outcome_prob.items() if p and o == (0, 1, 2)),
    "probabilities",
    sorted({str(p) for p in outcome_prob.values()}),
)
print(
    f"  Z corrections: {sum(r == 1 for r in fix_rate.values())} of {len(fix_rate)} cases restore +1 w.p. 1, {sum(r == 0 for r in fix_rate.values())} w.p. 0"
)
print(
    "  miswired-control success:",
    ", ".join(f"{o}: {r}" for o, r in miswired.items()),
    f"| parity controls: {perfect}/4096 perfect, worst {worst}",
)
print(
    "Part 2: covering C^L (|C| = 4) with distortion on the three syndrome coordinates\n"
    + "\n".join(coverage_lines)
)
print(
    f"  negative control (two coordinates) departs from the prediction in {mismatches} of {2 * len(coverage_lines)} cases"
)
print(
    f"Part 3: likelihood ratios {', '.join(map(str, ratios))}; KL = {kl.get(3, 0)} log2(3) + ({kl.get(2, 0)}) bits = 1 - h2(1/4)"
)
print(f"{len(RESULTS) - len(failed)}/{len(RESULTS)} checks passed")
raise SystemExit(("FAILED: " + "; ".join(failed)) if failed else 0)
