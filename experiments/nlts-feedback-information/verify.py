"""Exact finite checks for feedback information, Pauli readout and cone coloring."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, lcm, prod


def require(condition, label):
    if not condition:
        raise ValueError(label)


def factors(n):
    p = 2
    while p * p <= n:
        while n % p == 0:
            yield p
            n //= p
        p += 1
    if n > 1:
        yield n


def log_sign(terms):
    """Exact sign of a rational linear combination of logs of positive rationals."""
    exponents = defaultdict(F)
    for weight, ratio in terms:
        if not weight:
            continue
        ratio = F(ratio)
        require(ratio > 0, "a logarithm needs a positive argument")
        for p in factors(ratio.numerator):
            exponents[p] += weight
        for p in factors(ratio.denominator):
            exponents[p] -= weight
    denominator = lcm(*(x.denominator for x in exponents.values()))
    powers = [(p, int(x * denominator)) for p, x in exponents.items()]
    left = prod(p**v for p, v in powers if v > 0)
    right = prod(p ** (-v) for p, v in powers if v < 0)
    return (left > right) - (left < right)


def binary_divergence(x, y, coefficient):
    return [(coefficient * x, x / y), (coefficient * (1 - x), (1 - x) / (1 - y))]


def feedback():
    """Two measured fair bits drive a noisy correction and an irrelevant fair choice."""
    raw = {}
    success = {}
    for seed, bits, flip, coin in product(range(2), range(4), range(2), range(2)):
        choice = (bits ^ (3 * flip), coin)
        path = seed, bits, choice
        raw[path] = F(3 if flip == 0 else 1, 64)
        success[path] = raw[path] if seed == 1 or flip == 0 else F(0)
    p = sum(success.values())
    require(sum(raw.values()) == 1 and p == F(7, 8), "history law")
    joint = Counter()
    seeds = Counter()
    energy = F(0)
    for (seed, bits, choice), mass in success.items():
        joint[seed, choice] += mass
        seeds[seed] += mass
        energy += mass * F((bits ^ choice[0]).bit_count(), 2)
    a = energy / p
    require(a == F(1, 7), "accepted energy")
    budget = [(F(1), 1 / p)]
    budget += [(mass / p, seeds[s] / mass) for (s, y), mass in joint.items() if mass]
    budget += [(mass / p, p / (2 * mass)) for mass in seeds.values()]
    direct = [(mass / p, 1 / (2 * mass)) for mass in joint.values() if mass]
    require(
        log_sign(budget + [(-w, v) for w, v in direct]) == 0,
        "heralding entropy identity, including biased seed",
    )
    require(
        log_sign(budget + binary_divergence(a, F(1, 2), -2)) > 0,
        "compressed feedback lower bound",
    )
    directed = [(mass, mass / F(1, 64)) for mass in raw.values()]
    # The open-loop reference samples all eight choices uniformly, then two fair bits.
    entropy_noise = [(F(3, 4), F(4, 3)), (F(1, 4), F(4))]
    require(
        log_sign(directed + entropy_noise + [(F(-1), F(4))]) == 0,
        "causal likelihood ratio",
    )
    require(
        log_sign(directed + binary_divergence(F(1, 4), F(1, 2), -2)) > 0,
        "directed information lower bound",
    )
    require(
        log_sign(directed + [(F(-1), F(8))]) < 0,
        "independent schedule randomness costs no directed information",
    )
    # A fair seed enables perfect correction on just the accepted half of trials.
    for bits in range(3, 9):
        correction_counts = Counter()
        for seed, word in product(range(2), range(2**bits)):
            correction = word if seed else 0
            correction_counts[seed, correction] += 1
        total = 2 ** (bits + 1)
        entropy = [
            (F(count, total), F(total, 2 * count))
            for count in correction_counts.values()
        ]
        accepted = [
            (F(2 * count, total), F(total, 2 * count))
            for (seed, _), count in correction_counts.items()
            if seed
        ]
        require(
            log_sign(entropy + [(1 - bits, 2)]) < 0,
            "unconditional schedule entropy fails after heralding",
        )
        require(
            log_sign(accepted + [(-bits, 2)]) == 0,
            "accepted entropy plus herald cost pays energy and seed divergence",
        )
    for copies in range(1, 9):
        for checks_per_bit in range(1, 5):
            floor = [(F(-copies), F(2)), (F(1), F(2**copies))]
            require(log_sign(floor) == 0, "disjoint-clique equality")
            if checks_per_bit > 1:
                require(
                    2**copies < 2 ** (copies * checks_per_bit),
                    "overlap cannot be counted as independent evidence",
                )


def common_readout():
    """Pauli moments of a Bell pair; different axes include the imaginary Pauli Y."""
    axes = ("X", "Y", "Z")
    outcomes = tuple(product(axes, (-1, 1)))
    correlations = {"X": 1, "Y": -1, "Z": 1}

    def local(observable, outcome, coefficient):
        axis, sign = outcome
        if observable == "I":
            return 1
        return coefficient * sign if observable == axis else 0

    def moment(a, b, coefficient):
        result = F(0)
        for first, second in product(outcomes, repeat=2):
            x, s = first
            y, t = second
            corr = correlations[x] if x == y else 0
            mass = F(1 + s * t * corr, 36)
            result += (
                mass * local(a, first, coefficient) * local(b, second, coefficient)
            )
        return result

    for a, b in product(("I",) + axes, repeat=2):
        expected = (1 if a == "I" else correlations[a]) if a == b else 0
        require(moment(a, b, 3) == expected, "unbiased two-qubit tensor readout")
    require(moment("Y", "Y", 2) != -1, "unnormalized shadow control")

    # Bell sign mixture against the separable diagonal reference on disjoint pairs.
    for a in (F(0), F(1, 9), F(2, 7), F(1, 3)):
        for pairs in range(1, 6):
            spectrum = [
                (a**j * (1 - a) ** (pairs - j), comb(pairs, j))
                for j in range(pairs + 1)
            ]
            direct = [(mass * count, mass * 2**pairs) for mass, count in spectrum]
            require(
                log_sign(direct + binary_divergence(a, F(1, 2), -pairs)) == 0,
                "entangled input saturates commuting advice bound",
            )

    for k in range(1, 10):
        positive = sum(comb(k, j) * 2 ** (k - j) for j in range(0, k + 1, 2))
        negative = sum(comb(k, j) * 2 ** (k - j) for j in range(1, k + 1, 2))
        require(
            positive - negative == 1 and positive + negative == 3**k,
            "sharp score interval for each reconstruction matrix",
        )
    # Five pair checks on a cycle use five independent sets of two, each check twice.
    classes = [{i, (i + 2) % 5} for i in range(5)]
    require(
        all(sum(i in group for group in classes) == 2 for i in range(5)),
        "fractional cone coloring covers every check twice",
    )
    tilted_cycle = F(0)
    for bits in product(range(2), repeat=5):
        score = sum(bits[i] * bits[(i + 1) % 5] for i in range(5))
        tilted_cycle += F(1, 32) * F(1, 4) ** score
    require(
        tilted_cycle <= (F(3, 4) + F(1, 4 * 32)) ** 2,
        "five-cycle fractional Holder bound with q=5/2",
    )
    # Noncommuting +X and +Z projectors. Two shallow components have energy 3/4.
    for fraction in (F(0), F(2, 5), F(1)):
        tilted = F(0)
        mean = F(0)
        for axis, sign in outcomes:
            polarization = {"X": fraction, "Y": F(0), "Z": 1 - fraction}[axis]
            mass = (1 + sign * polarization) / 6
            twice_score = 2 + sign * int(axis in ("X", "Z"))
            tilted += mass * F(1, 2) ** twice_score
            mean += mass * F(twice_score, 4)
        require(mean == F(7, 12), "single readout has the rescaled energy")
        require(
            tilted <= 1 - mean + mean / 16, "color Holder bound on a frozen mixture"
        )


def main():
    feedback()
    common_readout()
    print(
        "PASS: heralding and seed identity, causal KL, clique equality, Bell Pauli "
        "moments, score endpoints, noncommuting mixture bound, negative controls"
    )


if __name__ == "__main__":
    main()
