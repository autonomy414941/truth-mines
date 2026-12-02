"""Supply exact dyadic enclosures for the finite verifier."""
import argparse
from fractions import Fraction
import subprocess


def probability(value):
    number = Fraction(value)
    if not 0 < number < 1:
        raise argparse.ArgumentTypeError("expected a rational probability in (0, 1)")
    return number


def ceil(number):
    return -((-number.numerator) // number.denominator)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("p", type=probability)
    parser.add_argument("q", type=probability)
    parser.add_argument("--shape", type=int, nargs=3, choices=(2, 3), default=(3, 3, 3))
    parser.add_argument("--minimum-sites", type=int, default=6)
    parser.add_argument("--minimum-faces", type=int, default=0)
    parser.add_argument("--corner-far-faces", type=int, choices=range(4), default=0)
    parser.add_argument("--edge-footprints", action="store_true")
    args = parser.parse_args()
    p, q = args.p, args.q
    a, b, c = args.shape
    n = a * b * c
    state_weights = [
        int((1 << 60) * p**k * (1 - p)**(n - k))
        for k in range(n + 1)
    ]
    scale = 1 << 52
    child_weights = []
    for outcome in range(32):
        k = outcome.bit_count()
        child_weights.append(ceil(scale * q**k * (1 - q)**(5 - k)))
    inputs = [*state_weights, ceil(scale * q), *child_weights]
    print(
        f"p={p}, q={q}, shape={a}x{b}x{c}, size>={args.minimum_sites}, "
        f"faces>={args.minimum_faces}, corner far faces>={args.corner_far_faces}, "
        f"restrict edge footprints={args.edge_footprints}",
        flush=True,
    )
    qualification = args.minimum_sites, args.minimum_faces, args.corner_far_faces, int(args.edge_footprints)
    command = [args.binary, "exact", *map(str, args.shape), *map(str, qualification)]
    return subprocess.run(command, input=" ".join(map(str, inputs)), text=True).returncode


if __name__ == "__main__":
    raise SystemExit(main())
