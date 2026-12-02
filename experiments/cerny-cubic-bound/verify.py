#!/usr/bin/env python3
"""Verify the rational inequalities for the uniform cubic reset bound."""

import csv
from fractions import Fraction as F
from pathlib import Path


SCALE = 10_000
HALF = F(1, 2)
START = F(1, 10)
END = F(501, 1000)
WIDTH = F(1, 1000)
T = 10**17
Q = 50 * T
D = F(1, Q)
TARGET = F(1, 10**20)


class InvalidCertificate(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidCertificate(message)


def read_bands():
    with Path(__file__).with_name("corank-bands.csv").open(newline="") as source:
        return [
            tuple(F(int(row[key]), SCALE) for key in ("lower", "upper", "band_start"))
            for row in csv.DictReader(source)
        ]


def savings(bands):
    """Lower bounds on the cubic savings, before uniform quadratic remainders."""
    require(T >= 10**14 and Q == 50 * T, "near-bijective hypotheses")
    epsilon_denominator = 10**5 * Q
    stability_steps = 10**10 * Q**2
    payment = F(3, 50) * D
    require(epsilon_denominator >= 5000 and epsilon_denominator * D >= 100,
            "word-cap domain")
    require(payment <= F(1, 1600) and 100 * D < HALF, "payment domain")
    require(F(100, 1500) * D >= payment, "payment at larger corank")
    require(23 * (100 * D) <= 3 and F(1, 16) - 50 * D >= F(3, 50),
            "payment at smaller corank")
    linear_saving = payment - F(3, 10 * epsilon_denominator) - F(epsilon_denominator, stability_steps)

    require(bands and bands[0][0] == START and bands[-1][1] == END, "corank coverage")
    previous = START
    defects = []
    for lo, hi, z in bands:
        require(previous == lo < hi <= END, "corank progress")
        previous = hi
        denom = 1 + lo - 2 * (z + WIDTH)
        require(HALF <= z and z + WIDTH < 1 and denom > 0, "compression-cap domain")
        cap = min(hi**2, hi / 2)
        cap += (HALF + min(hi, HALF)) * (1 - z) / denom * (hi - lo + F(1, SCALE))
        defects.append(z**2 / 2 - cap)
    raw_margin = min(defects)
    require(raw_margin > F(1, 2000), "band compression margin")
    length_cost = F((SCALE + 1) * 2**(len(bands) - 1), T)
    require(length_cost < F(11, 100000), "dyadic word length")
    beta = F(1, 10**7)
    prefix = D / (8 * beta) + beta / 8
    return {
        "linear-scale word": linear_saving,
        "near-bijective case": F(1, 1000),
        "stable quadratic-scale word": WIDTH * (raw_margin - length_cost) - prefix,
        "escape to corank 0.501": (END**3 - HALF**3) / 6,
    }


def certify(bands, requested):
    margins = savings(bands)
    for name, margin in margins.items():
        require(margin > requested, f"insufficient saving for {name}")
    return margins


def rejects(bands, target, expected_error):
    try:
        certify(bands, target)
    except InvalidCertificate as error:
        require(expected_error in str(error), f"unexpected rejection: {error}")
        return
    raise InvalidCertificate("negative control accepted")


if __name__ == "__main__":
    bands = read_bands()
    margins = certify(bands, TARGET)
    print(f"{len(bands)} intervals; certified coefficient 7/48 - {TARGET}")
    print(f"Smallest branch saving before quadratic errors: {min(margins.values())}")
    rejects(bands[:1] + bands[2:], TARGET, "progress")
    lo, hi, _ = bands[0]
    rejects([(lo, hi, F(545, 1000))] + bands[1:], TARGET, "compression margin")
    rejects(bands, 2 * TARGET, "linear-scale word")
    print("Negative controls rejected: skipped interval, displaced band, excessive saving.")
