# Independent checks

Three Claude Opus 5.5 sessions examined the argument. One implemented the order-2396 normalizer classification from a mathematical specification, without access to the research code. Another reviewed the general theorem and independently wrote the affine search. A third accepted the manuscript after independently checking the order-2676 proof, all 22 qualifying catalogue entries and the five finite counts. The public matrix at order 2396 is credited to Hanson. One reviewer noted that order 3356 also passes the arithmetic test. Kumar’s published construction accounts for its absence from the list of open orders. [Order-3356 matrix and certificate](https://github.com/vatskishan03/Hadamard/tree/main/hadamard/3356)

## Signed normalizers

The independent standard-library verifier enumerated the 9600 possible signed first rows of squared norm 2396 and classified the odd orthogonal quotient matrices up to independent signed row and column permutations. It obtained 50 equivalence classes. Each stabilizer has seven nonidentity elements, one of order two and six of order four, and is quaternion. Its 77 checks passed, including the full signed normalizer of a small Williamson example, all order-13 and order-23 affine maps at 599, and negative controls with changed parity and unrelated symmetries. Run `python3 -B independent.py` to repeat them.

The general proof audit confirmed the quaternion and multiplier arguments. It requested the coordinate identity showing that the normalizer signs are constant on each orbit. The manuscript now gives both that identity and the coordinate recurrence. It also credits the earlier quaternion factorization of integral frames. The audit compared all frames for $p=11,23,47,59,71,83$ and found stabilizer order eight throughout. As a negative control, stabilizers of order 24 occur when $p=7$. The signed orbit actions at order 44 attain the factor 16 by a full integer check against the actual matrix.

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

The affine auditor checked its method on scrambled positive examples of lengths 3, 11, 41 and 257 and against a direct enumeration for 40 small complementary quadruples, with 31 positive and nine negative cases. The included `independent_affine.py` runs a positive and a negative control, decodes all five inputs from Table A1 and repeats the five exhaustive searches.
