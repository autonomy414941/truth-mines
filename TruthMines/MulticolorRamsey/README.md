# Multicolor Ramsey upper bounds

For every symmetric edge coloring of the complete graph on `n` vertices, `RamseyUpperBound t n` asserts that some color `i` contains a clique on `t i` vertices. The theorems below take earlier Ramsey bounds as explicit hypotheses. Lean checks the deductions from those hypotheses, including the integer certificates.

## Four-vertex certificate bounds

The following four upper bounds improve the corresponding entries in Mouhib's v1.4.0 frontier table. The first three come from four-vertex certificates. The last uses the new bound 1014 and the parity refinement of the neighborhood recurrence. [Mouhib's comparison table](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/tree/v1.4.0)

| Ramsey number | Mouhib v1.4.0 | This package under `FrontierRamseyHypotheses` |
| --- | ---: | ---: |
| $R(4,5,5)$ | 1240 | 1201 |
| $R(3,6,6)$ | 1384 | 1330 |
| $R(3,3,4,6)$ | 2062 | 2037 |
| $R(3,4,4,5)$ | 4006 | 3979 |

`SurveyRamseyHypotheses` bundles bounds listed in DS1 revision 18 or obtained from them by recurrence. In particular, $R(5,6)\le85$ and $R(6,6)\le160$ come from Table Ib, which the survey describes as including unpublished computations. [Radziszowski, *Small Ramsey Numbers*, tables Ia and Ib](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf)

`FrontierRamseyHypotheses` includes the Table Ib bound $R(4,6)\le40$, Tatarević's $R(3,3,3,3)\le60$, Dauth's three-color bounds, and Mouhib's $R(4,4,5)\le471$. Both structures specify the individual tuples and values. [Lean hypotheses](SubBoundReductions.lean) · [Tatarević](https://arxiv.org/abs/2610.36648v2) · [Dauth's bounds and certificates](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting) · [Mouhib's frontier certificates](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/tree/v1.4.0/certificates/ramsey)

| Target tuple | Upper bound from survey inputs | Upper bound from frontier inputs |
| --- | ---: | ---: |
| (4,5,5) | 1321 | 1201 |
| (3,6,6) | 1456 | 1330 |
| (3,3,3,6) | 564 | 557 |
| (3,3,4,5) | 1053 | 1014 |
| (3,3,4,6) | 2131 | 2037 |
| (3,4,4,5) | 4105 | 3979 |
| (3,4,4,4) | 1514 | 1483 |
| (4,4,4,4) | 6053 | 5930 |
| (3,3,3,4,4) | 3083 | 3047 |

The survey-input proofs also give the intermediate upper bounds 331 for $(3,5,5)$, 496 for $(4,4,5)$, 271 for $(3,4,6)$, and 670 for $(3,5,6)$. For example, parity gives $R(4,5,5)\le331+2\cdot496-2=1321$. Dauth reports stronger computational bounds of 316, 247 and 622 for $(3,5,5)$, $(3,4,6)$ and $(3,5,6)$ respectively. [Dauth's results](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting)

## Four and five colors with fewer inputs

The certificate for $R(3,3,4,4)\le429$ assumes only $R(3,3,4)\le30$. It formalizes the repository's earlier integer certificate. The same experiment already derived 1483 and 5930 using Dauth's separate $R(4,4,4)\le198$. [Earlier certificate](../../experiments/four-colour-ramsey-star-weights/README.md) · [Codish, Frank, Itzhakov and Miller](https://doi.org/10.1007/s10601-016-9240-3)

For $R(3,3,3,4,4)\le3047$, the only additional hypothesis is $R(3,3,3,3)\le60$. The recurrence gives 147 for $(3,3,3,4)$ using parity, 297 for five triangles, and then $4\cdot147+297-3=882$ for $(3,3,3,3,4)$. At order $3\cdot429+2\cdot882-4=3047$, each vertex of an avoiding coloring would have degree 881 in either color with threshold four. An odd number of odd degrees contradicts the handshaking lemma. [Lean proof](FourColorThreshold.lean) · [Tatarević's bound](https://arxiv.org/abs/2610.36648v2)

## How the certificates work

In an avoiding coloring, the sum of the certificate scores over ordered quadruples of distinct vertices is nonpositive. The proof combines a polynomial inequality for each vertex's color degrees, bounds on common neighborhoods of three roots, and sums of squares at ordered edges. For every allowed coloring of $K_4$, the certificate also proves that the score summed over its orbit is positive. The contradiction rules out an avoiding coloring of the stated order. [Certificate soundness theorem](FourVertexEngine.lean)

For the 429 certificate, the degree check covers 5,456 profiles. The orbit check covers all 3,624 allowed labeled four-vertex patterns using 72 representatives. The packed witnesses identify the representative and permutations for each pattern. [Certificate data and checks](FourColorThreshold.lean)

Import `TruthMines.MulticolorRamsey.Questions` and run `#frontier` to see the proved implications and the two open questions at orders 428 and 59. [Registered questions](Questions.lean)
