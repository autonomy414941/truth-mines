# Independent checks

The repository includes independent normalizer and affine-search implementations. The order-2396 matrix is Robert Hanson's construction. Order 3356 passes the arithmetic test, but Kumar's published construction means it is not an open order. [Order-3356 matrix and certificate](https://github.com/vatskishan03/Hadamard/tree/main/hadamard/3356)

## Signed normalizers

The independent standard-library verifier enumerated the 9600 possible signed first rows of squared norm 2396 and classified the odd orthogonal quotient matrices up to independent signed row and column permutations. It obtained 50 equivalence classes. Each stabilizer has seven nonidentity elements, one of order two and six of order four, and is quaternion. Its 77 checks passed, including the full signed normalizer of a small Williamson example, all order-13 and order-23 affine maps at 599, and negative controls with changed parity and unrelated symmetries. Run `python3 -B independent.py` to repeat them.

The proof text gives the coordinate recurrence for the signed normalizer action and cites the earlier quaternion factorization of integral frames. `verify.py` checks the order-44 matrix Gram products and finds sixteen normalizer cosets. The separate frame spot-checks for $p=11,23,47,59,71,83$ and the order-24 control at $p=7$ are not included in the committed scripts.

## Affine lifts

The independent search computes periodic dot products in signed 64-bit integers, enumerates raw multiplier triples, then indexes cyclic translates of the fourth word using packed byte strings. It uses an independently written search algorithm and an input adapter that reads the published coset parameters. The main search uses Hamming distances on integer bit masks and pairs of translates. On these inputs each dot product has absolute value at most 491.

| Length | Raw complementary multiplier triples | Distinct triples up to translation | Affine lifts |
| ---: | ---: | ---: | ---: |
| 223 | 216 | 8 | 0 |
| 283 | 216 | 8 | 0 |
| 311 | 1000 | 8 | 0 |
| 487 | 5832 | 8 | 0 |
| 491 | 2744 | 8 | 0 |

The auditor separately decoded Table A1 of the source PDF. All twenty decoded sign words matched the primary input byte for byte.

`independent_affine.py` checks one positive and one negative control, decodes all five inputs from Table A1, and repeats the five exhaustive searches. The additional scrambled positive checks at lengths 3, 11, 41, and 257, and the direct comparison on 40 small complementary quadruples, are not included in the committed scripts.
