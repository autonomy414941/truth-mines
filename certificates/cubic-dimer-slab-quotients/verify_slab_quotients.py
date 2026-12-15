"""Check a lower bound on the cubic-lattice close-packed dimer entropy."""

import argparse
from array import array
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from sys import byteorder


DEN = 128
A, B, C, E, F = 31, 17, 23, 41, 21
LOWER = Fraction(44970195, 100000000)


@dataclass(frozen=True)
class Site:
    monomer: int
    longitudinal: int
    forward: tuple


def section(height, width, cylinder=False):
    sites = []
    for y in range(width):
        for z in range(height):
            top = z in (0, height - 1)
            side = not cylinder and y in (0, width - 1)
            monomer = A * top + (E if top else C) * side
            edges = []
            if z + 1 < height:
                edges.append((1, DEN + F * side))
            if y + 1 < width:
                edges.append((height, DEN + B * top))
            if cylinder and y == 0:
                edges.append((height * (width - 1), DEN + B * top))
            sites.append(Site(monomer, DEN + B * top + F * side, tuple(edges)))
    return sites


def apply_transfer(sites, vector):
    """Return DEN**len(sites) times T v, using ordinary unbounded integers."""
    half = len(vector) // 2
    for site in reversed(sites):
        lower = vector[:half]
        free = [site.monomer * x + site.longitudinal * y
                for x, y in zip(lower, vector[half:])]
        for distance, weight in site.forward:
            bit = 1 << (distance - 1)
            for start in range(0, half, 2 * bit):
                for mask in range(start, start + bit):
                    free[mask] += weight * vector[mask + bit]
        row = [0] * len(vector)
        row[::2] = free
        row[1::2] = [DEN * x for x in lower]
        vector = row
    return vector


def trial_vector(sites, iterations, upward):
    """Generate a positive proposal. Only apply_transfer certifies the inequalities.

    Pack one 64-bit value per occupancy mask in a Python integer. Before visiting
    site i its bit means an outgoing bond, afterwards it means an incoming bond.
    Fixed-point smoothing here may be replaced by any source of trial vectors.
    """
    n = len(sites)
    count = 1 << n
    unit = int.from_bytes((b"\x01" + b"\x00" * 7) * count, "little")
    clear = []
    for i in range(n):
        width = 8 << i
        pattern = b"\xff" * width + b"\x00" * width
        clear.append(int.from_bytes(pattern * (count >> (i + 1)), "little"))
    division_mask = ((1 << 56) - 1) * unit
    half_mask = ((1 << 63) - 1) * unit
    bias = unit if upward else 0
    vector = unit << 39
    for _ in range(iterations):
        for i in reversed(range(n)):
            site = sites[i]
            vacant = vector & clear[i]
            occupied = (vector >> (64 << i)) & clear[i]
            summed = site.monomer * vacant + site.longitudinal * occupied
            for distance, weight in site.forward:
                j = i + distance
                summed += weight * ((vector >> (64 << j)) & clear[j])
            empty_input = ((summed + 255 * bias) >> 8) & division_mask & clear[i]
            occupied_input = ((vacant + bias) >> 1) & half_mask & clear[i]
            vector = empty_input | (occupied_input << (64 << i))
        leading = vector & ((1 << 64) - 1)
        shift = leading.bit_length() - 46
        if shift > 0:
            vector = (vector >> shift) & (((1 << (64 - shift)) - 1) * unit)
        else:
            vector <<= -shift
    values = array("Q")
    values.frombytes(vector.to_bytes(8 * count, "little"))
    if byteorder != "little":
        values.byteswap()
    if len(values) != count or min(values) <= 0:
        raise ValueError("Invalid trial vector")
    return values


def upper_radius(sites, vector, image, bound):
    scale = DEN**len(sites)
    num, den = bound.as_integer_ratio()
    if any(x * den >= num * scale * v for x, v in zip(image, vector)):
        raise ValueError("Upper spectral bound failed")


def lower_radius(sites, vector, image, bound):
    # Integer multiples of the diagonal inner-product weights for T.
    weights = [1]
    for site in sites:
        weights = ([DEN * x for x in weights]
                   + [site.longitudinal * x for x in weights])
    left = sum(w * v * x for w, v, x in zip(weights, vector, image))
    right = DEN**len(sites) * sum(w * v * v for w, v in zip(weights, vector))
    if left * bound.denominator <= right * bound.numerator:
        raise ValueError("Lower Rayleigh bound failed")


def check_exponential(lower, ratio):
    """Prove exp(20*lower) < ratio by a rational Taylor upper bound."""
    x = 20 * lower
    term = total = Fraction(1)
    for k in range(1, 65):
        term *= x / k
        total += term
    if not 0 < x < 66:
        raise ValueError("Exponential argument outside tail bound")
    tail = term * x / 65 / (1 - x / 66)
    if total + tail >= ratio:
        raise ValueError("Entropy endpoint failed")


def explicit_action(sites, vector):
    """Enumerate incoming/outgoing sets and internal tilings on a small section."""
    n = len(sites)

    @lru_cache(None)
    def tilings(free):
        if not free:
            return 1
        bit = free & -free
        i = bit.bit_length() - 1
        rest = free ^ bit
        result = sites[i].monomer * tilings(rest)
        for distance, weight in sites[i].forward:
            other = bit << distance
            if rest & other:
                result += DEN * weight * tilings(rest ^ other)
        return result

    count = 1 << n
    longitudinal = [1]
    for site in sites:
        longitudinal += [site.longitudinal * x for x in longitudinal]
    rows = []
    for incoming in range(count):
        free = count - 1 - incoming
        total = sum(vector[out] * longitudinal[out] * tilings(free ^ out)
                    for out in range(count) if not out & incoming)
        rows.append(DEN**incoming.bit_count() * total)
    return rows


def must_reject(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise ValueError("Negative control was accepted")


def check_cut_weights():
    """Compare the boundary-vector expansion and the absorbed 2 x 2 x 3 box."""
    def sums(singles, pairs):
        table = [1]
        for mask in range(1, 1 << len(singles)):
            i = mask.bit_length() - 1
            rest = mask ^ (1 << i)
            total = singles[i] * table[rest]
            for j, weight in pairs[i]:
                if rest & (1 << j):
                    total += DEN * weight * table[rest ^ (1 << j)]
            table.append(total)
        return table

    # A cut perpendicular to y has two x columns of height three.
    physical = [[] for _ in range(6)]
    auxiliary = [[] for _ in range(6)]
    exposed = [i % 3 != 1 for i in range(6)]
    for i in range(6):
        if i % 3:
            physical[i].append((i - 1, DEN))
        if i >= 3:
            physical[i].append((i - 3, DEN + B * exposed[i]))
        auxiliary[i] = [(j, F) for j, _ in physical[i]]
    base = sums([A * z for z in exposed], physical)
    face = sums([E if z else C for z in exposed], auxiliary)
    across = [1]
    for z in exposed:
        across += [x * DEN * (DEN + B * z) for x in across]
    cut_sum = 0
    for shared, bonds in enumerate(across):
        half = sum(face[ports] * base[63 ^ shared ^ ports]
                   for ports in range(64) if not ports & shared)
        cut_sum += bonds * half * half

    sites = section(3, 2)
    edges = [[] for _ in range(12)]
    for i in range(12):
        for distance, weight in sites[i % 6].forward:
            edges[i + distance].append((i, weight))
        if i < 6:
            edges[i + 6].append((i, sites[i].longitudinal))
    direct = sums([site.monomer for site in sites] * 2, edges)[-1]
    if cut_sum != direct:
        raise ValueError("Face expansion differs from the weighted prism")


def controls():
    check_cut_weights()
    for cylinder in (False, True):
        sites = section(2, 3, cylinder)
        vector = [2 + j * j for j in range(1 << len(sites))]
        image = apply_transfer(sites, vector)
        if image != explicit_action(sites, vector):
            raise ValueError("Mismatch with direct tiling enumeration")
        must_reject(upper_radius, sites, vector, image, Fraction(1, 1000))
        must_reject(lower_radius, sites, vector, image, Fraction(1000))
    must_reject(check_exponential, LOWER, Fraction(1))


def main(lower=LOWER, upper_4x4=Fraction(343913, 100)):
    controls()
    positive = Fraction(2334835, 100)
    negative = upper_4x4
    periodic = Fraction(2582346, 100)
    for h, w, cyclic, steps, test, bound in (
        (4, 4, False, 18, upper_radius, negative),
        (4, 5, False, 6, lower_radius, positive),
        (2, 10, True, 12, upper_radius, periodic),
    ):
        sites = section(h, w, cyclic)
        vector = trial_vector(sites, steps, test is upper_radius)
        image = apply_transfer(sites, vector)
        test(sites, vector, image, bound)
        print(f"{h} x {w} {'cylinder' if cyclic else 'rectangle'}: {test.__name__} {bound}")
        del vector, image

    check_exponential(lower, (positive / negative)**10 / periodic)
    print("PASS: cubic-lattice close-packed dimer entropy > 0.44970195")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lower", default="44970195/100000000")
    parser.add_argument("--upper-4x4", default="343913/100")
    args = parser.parse_args()
    main(lower=Fraction(args.lower), upper_4x4=Fraction(args.upper_4x4))
