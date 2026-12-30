# Repeated sites in circuit lower bounds

[Article and applications](../../../papers/repeated-sites/README.md) · [Claims](Statement.lean) · [Solutions](Solution.lean) · [Finite tests](../../../papers/repeated-sites/check.py)

These eight closed statements isolate the finite calculations in two different comparisons. They are uniform theorems over the indicated parameters, independent of any price or circuit conjecture.

| Claim | Content | Proof |
|---|---|---|
| cutting | A binary multiplication shape has a partition into connected pieces of capacity 2m using at most one cut per m slots. | [Packing](Packing.lean) |
| palette | Moving by 1/b in each present colour keeps squared norm at most 1/b and saves 1/(2b) per letter. | [Palette](Palette.lean) |
| supplier | Alternatively a normalized histogram saves at least half a unit per nonempty piece, with exactly the reciprocal-square-root length. | [Supplier](Supplier.lean) |
| regrouping | A weighted sum over bijections factors into products of local sums after fixing the profile and the supplier of every position. The entire profile may affect each slot's site. | [Regrouping](Regrouping.lean) |
| payload | For one colour, multiplying all subset-and-letter dimensions costs at most a factor e times the supplier count per position. | [Packing](Packing.lean) |
| halves | The two-half inequality for decreasing heights and submodular functions, summed over the uniform order. | [Halves](Halves.lean) |
| adaptive | Two bounds on mean threshold surplus with all group decisions allowed to see the sampled permutation. | [Variance](Balance.lean) and [adaptive choice](Adaptive.lean) |
| obstruction | A mixture of such profiles with total mass at most two cannot yield a strictly subunit exponential sum at the stated charge. | [Solution](Solution.lean) |

In the last assertion an unordered orbit of size M is averaged by permutations and the constant H is ln M. The rate w is in natural units there, so the article's value in bits is multiplied by ln 2.

The [aggregation proof](../../../papers/repeated-sites/aggregation.md) explains the construction around the lemmas. In particular, the formal regrouping lemma is for one product of weights with labels fixed. It does not assume that arbitrary central coefficients indexed by partitions factor. The [information argument](../../../papers/repeated-sites/information.md) uses external results on Euclidean prices, support entropy, Gaussian order statistics and transfer. The [full-family obstruction](../../../papers/repeated-sites/obstruction.md) additionally uses layer integration, orbit counting and, for the optional pruning extension, concentration. These reductions, the Gaussian results and the asymptotic arithmetic conclusions are paper proofs.

The deterministic checks cover 66,197 tree and capacity pairs, 14,464 histograms, 4,968 exact adaptive means and seven instances of biased pruning. A second calculation compares direct polynomial multiplication with ordered tree expansion and disjoint packets. It matches 192 selected coefficients, including 149 nonzero ones, and rejects 142,094 inconsistent choices. Of 108 modular sums, 56 vanish after reduction despite nonzero integer values. These tests are independent of the Lean proofs.
