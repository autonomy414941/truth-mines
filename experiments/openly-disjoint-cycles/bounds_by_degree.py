"""Print, for each degree r, the bound on c_r that the digraphs D(b, l) give.

For a member D(b, l) of degree r0 with separators of at most t0 vertices, blow-up and deletion
of perfect matchings give c_r <= t0 * ceil(r / r0) for every r (README.md, Proposition 3). The
script takes the minimum over the members of degree at most max(3, 2N), where N is --max-degree,
and prints it next to the smallest of four earlier bounds. A member of larger degree r0 cannot
give the minimum: its bound t0 is more than 0.76 * r0 (README.md, Theorem 5), and that is more
than the bound 3 * ceil(r / 3) from D(1, 2) for every r <= N.

    r - 1                              for r >= 6 (Mader for r >= 8, Chen, Wu and Chen for 6, 7)
    5 * ceil(r / 6)                    (Chen, Wu and Chen)
    7 * ceil(r / 8)                    (Steiner)
    (2k^2 - k + 1) * ceil(r / (2k^2))  for k >= 2 (Mader, with the same two operations)

Only arithmetic is done here; verify_two_sided_digraphs.py checks the digraphs themselves.

Usage: bounds_by_degree.py [--max-degree N]
"""
import argparse

import two_sided_digraphs as family


def ceil_div(a, b):
    return -(-a // b)


def family_bound(r, members):
    """The smallest t0 * ceil(r / r0) over the members, with the member that gives it."""
    return min((par.bound * ceil_div(r, par.r), par.b, par.l) for par in members)


def members_up_to(max_degree):
    """The members whose bounds matter for the degrees up to max_degree."""
    return [family.parameters(b, l) for b, l in family.admissible(max(3, 2 * max_degree))]


def earlier_bound(r):
    """The smallest of the four earlier bounds listed in the module docstring."""
    candidates = [r - 1 if r >= 6 else r, 5 * ceil_div(r, 6), 7 * ceil_div(r, 8)]
    k = 2
    while 2 * k * k <= 2 * r + 8:
        candidates.append((2 * k * k - k + 1) * ceil_div(r, 2 * k * k))
        k += 1
    return min(candidates)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--max-degree", type=int, default=120)
    args = parser.parse_args()
    print("r\tfamily_bound\tb\tl\tearlier_bound\tsmaller")
    smaller = []
    members = members_up_to(args.max_degree)
    for r in range(1, args.max_degree + 1):
        bound, b, l = family_bound(r, members)
        earlier = earlier_bound(r)
        if bound < earlier:
            smaller.append(r)
        print(f"{r}\t{bound}\t{b}\t{l}\t{earlier}\t{'yes' if bound < earlier else 'no'}")
    print("family bound is smaller for r =", " ".join(map(str, smaller)))


if __name__ == "__main__":
    main()
