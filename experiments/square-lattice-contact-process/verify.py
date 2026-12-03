"""Check an extinction certificate for the nearest-neighbor contact process on Z^2."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path


def read_sites(raw):
    if not isinstance(raw, list) or any(
        not isinstance(p, list) or len(p) != 2 or any(type(v) is not int for v in p)
        for p in raw
    ):
        raise ValueError("expected a list of integer lattice sites")
    sites = frozenset(tuple(p) for p in raw)
    if len(sites) != len(raw):
        raise ValueError("repeated lattice site")
    return sites


@lru_cache(maxsize=120000)
def shape(sites):
    if not sites:
        return ()
    images = []
    for swap, sx, sy in product((False, True), (-1, 1), (-1, 1)):
        points = [(sx * y, sy * x) if swap else (sx * x, sy * y) for x, y in sites]
        left = min(x for x, y in points)
        bottom = min(y for x, y in points)
        images.append(tuple(sorted((x - left, y - bottom) for x, y in points)))
    return min(images)


def add_cylinders(coeff, entries, denominator):
    for raw_on, raw_off, weight in entries:
        on, off = read_sites(raw_on), read_sites(raw_off)
        if not on or on & off or type(weight) is not int or weight < 0:
            raise ValueError("invalid cylinder term")
        terms = [(off, denominator * weight)]
        for site in sorted(on):
            terms += [(sites | {site}, -mult) for sites, mult in terms]
        for sites, mult in terms:
            coeff[shape(sites)] += mult


def check(data, rate):
    if rate <= 0:
        raise ValueError("expected a positive infection rate")
    birth, death = rate.as_integer_ratio()
    coeff = Counter()
    for raw, weight in data["generator"]:
        sites = read_sites(raw)
        if type(weight) is not int or not sites:
            raise ValueError("invalid generator term")
        origin = shape(sites)
        for x, y in sites:
            coeff[shape(sites - {(x, y)})] += weight * death
            coeff[origin] -= weight * death
            for other in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                if other not in sites:
                    coeff[shape(sites | {other})] += weight * birth
                    coeff[origin] -= weight * birth

    add_cylinders(coeff, data["cylinders"], death)
    coeff.pop((), None)
    return sum(c if c >= 0 else c * len(s) for s, c in coeff.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--rate", type=Fraction)
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    raw_rate = data["rate"]
    if len(raw_rate) != 2 or any(type(value) is not int or value <= 0 for value in raw_rate):
        raise ValueError("expected two positive integers for the certified rate")
    rate = args.rate if args.rate is not None else Fraction(*raw_rate)
    margin = check(data, rate)
    print(f"rate={rate} generators={len(data['generator'])} "
          f"cylinders={len(data['cylinders'])} integer_lower_bound={margin}")
    return 0 if margin > 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
