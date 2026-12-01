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
    fixtures = []
    for _ in range(5):
        fixtures.extend(trees)
        trees = extend_by_one_leaf(trees)
    # This six-branch skeleton needs further restrictions after the two-edge split.
    shape_with_residuals = ((), ((),), ((),))
    fixtures.append(next(tree for tree in trees if unrooted_shape(tree) == shape_with_residuals))

    for tree in fixtures:
        edges = skeleton_edges(tree, split=True)
        coefficients = pad_coefficients(rooted_corner_polynomials(edges))
        for compare_dense in (False, True):
            if not check_tensor_margins(
                checker, len(edges), coefficients, compare_dense=compare_dense
            ):
                raise ValueError(f"Could not certify skeleton {unrooted_shape(tree)}")

    # The corner keeps its required total of 2^4 diagonals, with 1 < 8 * 7.
    edges = skeleton_edges((0,))
    coefficients = pad_coefficients(rooted_corner_polynomials(edges))
    coefficients[0] = (8, 1, 7) + (0,) * (len(coefficients[0]) - 3)
    for compare_dense in (False, True):
        if check_tensor_margins(checker, len(edges), coefficients, compare_dense=compare_dense):
            raise ValueError("Accepted a corner with a negative log-concavity margin")
    print(f"All margin coefficients agree for {len(fixtures)} skeletons. Both checks reject the bad corner.")


if __name__ == "__main__":
    main()
