"""Compare split and dense margin checks on small skeletons."""

import argparse
from pathlib import Path

from subdivision_certificate import (
    check_tensor_margins,
    pad_coefficients,
    rooted_corner_polynomials,
    skeleton_edges,
)
from verify_enumeration import extend_by_one_leaf, unrooted_shape


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tensor_checker", type=Path)
    checker = parser.parse_args().tensor_checker.resolve()

    trees = [(0,)]
    checked = 0
    for branches in range(1, 6):
        for tree in trees:
            edges = skeleton_edges(tree, split=True)
            coefficients = pad_coefficients(rooted_corner_polynomials(edges))
            for compare_dense in (False, True):
                if not check_tensor_margins(
                    checker, len(edges), coefficients, compare_dense=compare_dense
                ):
                    raise ValueError(f"Could not certify skeleton {unrooted_shape(tree)}")
            checked += 1
        if branches < 5:
            trees = extend_by_one_leaf(trees)

    # The corner keeps its required total of 2^4 diagonals, with 1 < 8 * 7.
    edges = skeleton_edges((0,))
    coefficients = pad_coefficients(rooted_corner_polynomials(edges))
    coefficients[0] = (8, 1, 7) + (0,) * (len(coefficients[0]) - 3)
    for compare_dense in (False, True):
        if check_tensor_margins(checker, len(edges), coefficients, compare_dense=compare_dense):
            raise ValueError("Accepted a corner with a negative log-concavity margin")
    print(f"All margin coefficients agree for {checked} skeletons. Both checks reject the bad corner.")


if __name__ == "__main__":
    main()
