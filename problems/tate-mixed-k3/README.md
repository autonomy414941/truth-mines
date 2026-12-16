Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives the exact dimension-four result and the first-correspondence projection obstruction for a primitive sextic example. [PR 542](https://github.com/tomato414941/truth-mines/pull/542) gives separate high-Picard results.

## Latest checkpoint

For even n at least four, a rank-2n stable multiplicity-one K3 transcendental realization with full signed permutation group and height h=n has sharp minimum abelian dimension n+1 for containing the normalized roots in H^2 of a single abelian variety. This supplies, for example, a five-dimensional target in the full-signed rank-eight height-four case, smaller than the eight-dimensional signed-cube target. This is only Frobenius realization, not algebraicity.

After even base extension, multiply the normalized K3 roots by the rational square root of the field size. The resulting Weil integers have slopes 1/2 plus or minus 1/n at p, with no neutral roots. Each local field degree at p is divisible by n, by the two irreducible local factors of degree n (Ito–Ito–Koshikawa, Proposition 2.4). The denominators of both slopes divide n since n is even. Honda–Tate thus gives a simple abelian n-fold with these weight-one roots. Its product with a supersingular elliptic curve, after making its Frobenius scalar by further finite extension, contains all 2n desired weights in the mixed H^1 tensor H^1 subspace of H^2.

Conversely, in dimension m at most n, the splitting field of the abelian weights would contain the full signed K3 splitting field of order 2^n n!, since a K3 root occurs as a product of two of those weights and all its conjugates then occur. After base extension all real weights are rational; the remaining roots give a signed permutation group of order at most 2^m m!. Equality forces m=n with exactly n distinct nonreal pairs and the full signed action. Individual flips and non-torsion make the normalized abelian weights multiplicatively independent. Exterior-square products therefore have orbit size one or 2n(n-1), not 2n. This proves the sharp bound. The condition h=n avoids all neutral local factors; the argument does not treat arbitrary heights or odd n.

Draft PR 569 remains unmodified, with no review decision observed on this check. The possible extension will be compared with known smaller non-spin realizations and kept distinct from any first-correspondence claim.
