# Multicolor Ramsey upper bounds

For every symmetric edge coloring of the complete graph on `n` vertices, `RamseyUpperBound t n` asserts that some color `i` contains a clique on `t i` vertices. The theorems below take earlier Ramsey bounds as explicit hypotheses. Lean checks the deductions from those hypotheses, including the integer certificates.

## Four-vertex certificate bounds

The following four upper bounds improve the corresponding entries in Mouhib's v1.4.0 frontier table. The first three come from four-vertex certificates. The last uses the new bound 1014 and the parity refinement of the neighborhood recurrence. [Mouhib's comparison table](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/tree/v1.4.0)

| Ramsey number | Mouhib v1.4.0 | This package under `FrontierRamseyHypotheses` |
| --- | ---: | ---: |
| $R(4,5,5)$ | 1240 | 1197 |
| $R(3,6,6)$ | 1384 | 1314 |
| $R(3,3,4,6)$ | 2062 | 2037 |
| $R(3,4,4,5)$ | 4006 | 3979 |

`SurveyRamseyHypotheses` bundles bounds listed in DS1 revision 18 or obtained from them by recurrence. In particular, $R(5,6)\le85$ and $R(6,6)\le160$ come from Table Ib, which the survey describes as including unpublished computations. [Radziszowski, *Small Ramsey Numbers*, tables Ia and Ib](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf)

`FrontierRamseyHypotheses` includes the Table Ib bound $R(4,6)\le40$, Tatarević's $R(3,3,3,3)\le60$, Dauth's three-color bounds, and Mouhib's $R(4,4,5)\le471$. Both structures specify the individual tuples and values. [Lean hypotheses](SubBoundReductions.lean) · [Tatarević](https://arxiv.org/abs/2610.36648v2) · [Dauth's bounds and certificates](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting) · [Mouhib's frontier certificates](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/tree/v1.4.0/certificates/ramsey)

| Target tuple | Upper bound from survey inputs | Upper bound from frontier inputs |
| --- | ---: | ---: |
| (4,5,5) | 1321 | 1197 |
| (3,6,6) | 1456 | 1314 |
| (3,3,3,6) | 564 | 557 |
| (3,3,4,5) | 1053 | 1014 |
| (3,3,4,6) | 2131 | 2037 |
| (3,4,4,5) | 4105 | 3979 |
| (3,4,4,4) | 1514 | 1483 |
| (4,4,4,4) | 6053 | 5930 |
| (3,3,3,4,4) | 3083 | 3047 |

The survey-input proofs also give the intermediate upper bounds 331 for $(3,5,5)$, 496 for $(4,4,5)$, 271 for $(3,4,6)$, and 670 for $(3,5,6)$. For example, parity gives $R(4,5,5)\le331+2\cdot496-2=1321$. Dauth reports stronger computational bounds of 316, 247 and 622 for $(3,5,5)$, $(3,4,6)$ and $(3,5,6)$ respectively. [Dauth's results](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting)

## Three colors through the six-clique diagonal

The eight four-vertex certificates and one recurrence below give **$R(6,6,6)\le 70{,}885$**. They require only the five two-color and eight three-color bounds listed in [`ThreeColorCliqueHypotheses`](ThreeColorOffDiagonal.lean). These include the Table Ib bounds 40 and 160 for $(4,6)$ and $(6,6)$, and Dauth's bounds 245 and 619 for $(3,4,6)$ and $(3,5,6)$ using the additional computational inputs. [Dauth's comparison of inputs](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting)

Lean derives this smaller list of hypotheses from `FrontierRamseyHypotheses`. It derives $R(5,6)\le 85$ by parity from 40 and 46, and $R(4,4,5)\le471$ from $137+137+198-1$. The chain uses no four-color input.

| Target | Previous baseline | Recurrence with updated inputs | Proved bound |
| --- | ---: | ---: | ---: |
| $(4,5,5)$ | 1201 | 1257 | **1197** |
| $(3,6,6)$ | 1330 | 1397 | **1314** |
| $(4,4,6)$ | 960 | 960 | **938** |
| $(4,5,6)$ | 2779 | 2753 | **2684** |
| $(4,6,6)$ | 6887 | 6681 | **6507** |
| $(5,5,5)$ | 3602 | 3590 | **3590** |
| $(5,5,6)$ | 9159 | 8957 | **8824** |
| $(5,6,6)$ | 25204 | 24153 | **23834** |
| $(6,6,6)$ | 75611 | 71501 | **70885** |

The previous baseline starts with the [earlier certificates](FrontierThreeColor.lean) for 1201 and 1330 and propagates them by the neighborhood recurrence with parity. The next column uses the proved bounds from preceding rows in the same recurrence. For three input bounds with sum $S$, the recurrence gives $S-1$, or $S-2$ when $S$ is odd and some input is even. For example, the last certificate saves 616 vertices beyond $3\cdot23834-1$. These comparisons use a common set of inputs. The [Ramsey Atlas catalogue](https://lachy-dauth.github.io/ramsey-atlas/data/ramsey.json) dated 2026-09-26 gives the recurrence bounds 4322 and 89906 for the two diagonals with its own inputs.

The [first four certificates](ThreeColorOffDiagonal.lean) feed into the [remaining five proofs](ThreeColorSixCliques.lean). The search used semidefinite optimization, then linear optimization with fixed edge-square directions. The Lean files contain the resulting integers, so checking the proofs requires no optimizer or floating-point arithmetic.

### Checking all degree profiles with 27 comparisons

Let $c$ be the degree caps, $d$ the actual degrees, $x=c-d$ and $D=\sum_i x_i>0$. Write $v_a=c-D e_a$. Since $\sum_a x_a v_a=Dd$, each of the three degree arguments of a star can be interpolated independently. For the ordered colors $i,j,k$, the mixed multiplicity is

$$
A_i(B_j-[i=j])(C_k-[i=k]-[j=k]).
$$

At $A=B=C=d$ this counts ordered triples of distinct neighbors. Every coordinate at every corner is at least two in these certificates, so subtraction in the naturals preserves the affine formula. Checking the sign at $(v_a,v_b,v_e)$ for all 27 choices and weighting by $x_a x_b x_e$ gives the desired inequality multiplied by $D^3$. For example, the last certificate has caps $(23833,23833,23833)$ and deficit 615. [Lean interpolation proof](ThreeColorStarProfiles.lean)

## Four and five colors with fewer inputs

The certificate for $R(3,3,4,4)\le429$ assumes only $R(3,3,4)\le30$. It formalizes the repository's earlier integer certificate. The same experiment already derived 1483 and 5930 using Dauth's separate $R(4,4,4)\le198$. [Earlier certificate](../../experiments/four-colour-ramsey-star-weights/README.md) · [Codish, Frank, Itzhakov and Miller](https://doi.org/10.1007/s10601-016-9240-3)

For $R(3,3,3,4,4)\le3047$, the only additional hypothesis is $R(3,3,3,3)\le60$. The recurrence gives 147 for $(3,3,3,4)$ using parity, 297 for five triangles, and then $4\cdot147+297-3=882$ for $(3,3,3,3,4)$. At order $3\cdot429+2\cdot882-4=3047$, each vertex of an avoiding coloring would have degree 881 in either color with threshold four. An odd number of odd degrees contradicts the handshaking lemma. [Lean proof](FourColorThreshold.lean) · [Tatarević's bound](https://arxiv.org/abs/2610.36648v2)

## How the certificates work

In an avoiding coloring, the sum of the certificate scores over ordered quadruples of distinct vertices is nonpositive. The proof combines a polynomial inequality for each vertex's color degrees, bounds on common neighborhoods of three roots, and sums of squares at ordered edges. For every allowed coloring of $K_4$, the certificate also proves that the score summed over its orbit is positive. The contradiction rules out an avoiding coloring of the stated order. [Certificate soundness theorem](FourVertexEngine.lean)

For the 429 certificate, the degree check covers 5,456 profiles. The orbit check covers all 3,624 allowed labeled four-vertex patterns using 72 representatives. The packed witnesses identify the representative and permutations for each pattern. [Certificate data and checks](FourColorThreshold.lean)

Import `TruthMines.MulticolorRamsey.ThreeColorQuestions` and run `#frontier` for the [improved three-color bounds](ThreeColorQuestions.lean). Import `TruthMines.MulticolorRamsey.Questions` for the [earlier implications and open questions](Questions.lean) at orders 428 and 59.
