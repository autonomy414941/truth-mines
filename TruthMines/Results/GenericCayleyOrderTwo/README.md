# Corrected folds of generic binary Cayley graphs

The single main result is `full_generic_primary_correspondence`, proving
`Claim.full_generic_primary_correspondence` in `Solution.lean`.

Let `K(w)` be the critical group of a connected weighted binary Cayley
multigraph with generator multiplicities `w`. Write `K₂(w)` for its entire
2-primary subgroup. A graph of rank `d` is generic if the sum of its
multiset of generators in `(Z/2)^d` is nonzero (Gao–Marx-Kuo–McDonald–Yuen,
Definition 2.1). The theorem gives the following exact relative classification,
for every `d ≥ 0`, every finite Abelian 2-primary group `P`,
and any `k` for which `2^k` kills `2P` (such a `k` always exists).
`P` is realizable as `K₂(w)` for a connected generic graph of rank
`d+1` **if and only if** both

* `|P/2P| = 2^(2^d-1)`, and
* `2P ≅ K₂(q)` for a connected loopless nongeneric graph `q` of rank `d`
  with **every nonzero-direction multiplicity between 1 and `2^(k+1)`**.

Consequently this is a finite realizability criterion for a prescribed
primary type without any unbounded search over smaller multiplicities:
there are at most `(2^(k+1))^(2^d-1)` smaller weight assignments to test.
Every realizable type has a connected primitive loopless representative.
This criterion is proved as an actual isomorphism-type iff in the
formal claim, not just a consequence described in prose. The same
claim gives the explicit construction in both directions:

* If `w` is connected and generic of rank `d+1`, choose any split
  aligned with its generator sum and any precision `2^(k+2)` such
  that `2^(k+1)` kills `K₂(w)`. A connected loopless graph `q` of
  rank `d` satisfying the explicit group-ring equation
  `V(U-L(q))=U²/2` modulo `2^(k+2)` always exists. **Every** connected
  solution `q` is nongeneric and has `2 K₂(w) ≅ K₂(q)` as finite
  Abelian groups. Both existence of an aligned split and existence
  of a sufficient exponent are proved. A sufficient precision can
  also be chosen from the known total number of spanning trees
  (the order of the critical group), without computing its primary
  invariant factors.
* Conversely, for every connected nongeneric `q` of rank `d` and
  every precision with `2^k K₂(q)=0`, the same explicit correction
  is realized by a connected loopless generic `w` of rank `d+1`
  with gcd-one multiplicities and `2 K₂(w) ≅ K₂(q)`.

The smaller graph is explicitly a **corrected** fold, defined by
`CorrectedFoldAt` in `Statement.lean`; it is not required to equal the
ordinary quotient graph. We do not assert that the ordinary quotient
has a different primary group, or that its primary group is always
isomorphic to the corrected one. No equality of odd-primary groups or computation of the
whole sandpile group of an arbitrary code quotient is asserted. Loops in
the input have no effect. The specification uses the genuine integral
Laplacian on vertex functions, degree-zero divisors modulo its image,
and the actual subgroup of classes killed by a power of two. It does
not identify a fixed modular quotient with the full critical group.

For a concrete distinction between the graph operators, take the rank-two
Cartesian graph with multiplicity one along its first coordinate and
multiplicity two along its second. Its generator sum is the first
coordinate. The ordinary fold has edge multiplicity two, while `V=-1`
and `U=2(1-g)` give the corrected multiplicity six, since
`U²/2=4(1-g)`. The larger graph's primary group is cyclic of order four
(for instance from its three nonzero Smith factors), while both smaller
primary groups have order two. This example illustrates the precise
operator correction, not a counterexample to an ordinary-fold group law.

## Mathematical mechanism

Split the binary group along its generator sum, with remaining group
`W`, and write the group ring in the basis `1,x`, where `x=[1]-1` and
`x²=-2x`. The true Laplacian is `U+xV`. Here `U` is the projected
Laplacian, while `V` is the negative sum of the generators crossing the
first binary coordinate. Its augmentation is odd; consequently `V` is
a unit over every finite ring of 2-power precision.

The Laplacian multiplication sends `(a,b)` to
`(Ua, Va+(U-2V)b)`. Eliminating the second coordinate gives the
augmentation-preserving cokernel isomorphism with the residual operator
`2U-U² V⁻¹`. Since the projected generator sum is zero, the reduction
of `U` belongs to the square of the binary augmentation ideal. The
integral coefficientwise half-square `U²/2` exists, and the residual is
`2D` with `D=U-(U²/2)V⁻¹`. Both `D` and its mod-two reduction have the
required augmentation properties. Every such `D` modulo a power of
2 is the Laplacian of a connected loopless nongeneric graph: lift each
negative nonzero-direction coefficient to its representative in `1`
through the modulus (replace residue zero by the modulus), and recover
the zero coefficient from augmentation.

For the converse, choose the new first direction to have multiplicity
one and all other generators within `W`. Then `V=-1`, and the residual
halved operator is `F(U)=U+U²/2`. The inverse of `F` over all finite
binary precisions is the substantial additional construction. On the
binary augmentation-square ideal `Q`, the map `u ↦ u+γ(u)`, where
`γ` is the lift-independent half-square modulo two, is surjective:
for `u=a+xb`, its components are `a+γ(a)` and `(1+a)b`, and
`(1+a)²=1`. This gives the induction on the binary group rank. At
a higher precision `m=2^k`, the exact change is

```
F(P+mH)=F(P)+m(1+P)H+m²H²/2.
```

The residual binary correction is therefore solved by the same unit
`1+P mod 2`. Induction lifts to every precision with genuine integral
augmentation-zero representatives, preserving the nongeneric parity.

Finally, the paper argument at arbitrary finite precision is promoted
to the full primary groups, not merely to matching orders or matching
mod-four ranks. The maximum principle gives that the rational kernel
of the connected Laplacian is exactly the constants, and rational
range plus denominator clearing proves finiteness of the genuine
critical group. Integral degree-zero reduction identifies its modular
quotients with the modular Laplacian quotients. Doubling the relation
subgroup loses exactly one power of two. On finite primary groups a
stable finite quotient determines the entire group: if the quotient
at precision `2^(k+1)` is already killed by `2^k`, iteration of
`2^k P=2^(k+1)P` forces `2^k P=0`. In the reverse direction this
also establishes stability of the initially unknown larger graph.

The proof files follow these steps: `Coordinates`, `Quadratic`,
`DividedSquare`, `GraphRing`, `IntegralLift`, `Residue`,
`CokernelReduction`, `FinitePrecision`, `IntegralCritical`,
`FiniteCritical`, `GenericCount`, `TypeClassification`, `Solution`.
The graph-independent finite quotient comparison and group type
classification are in `TruthMines.Core.GroupTheory.FiniteAbelianTwoPrimary`.

## External mathematical delta

* Gao, Marx-Kuo, McDonald and Yuen, [Sandpile Groups of Cayley Graphs
  of F₂ʳ](https://arxiv.org/abs/1912.06919v3), Definition 2.1,
  Theorems 1.1 and 2.9, Proposition 2.12 and Remark 2.13: the generic
  count of nontrivial even factors, a nongeneric bound and the
  mod-two folded-cube observation. The theorem here controls all
  higher exponents as a group correspondence for arbitrary mixed
  generators, rather than only the count of even factors. In particular,
  combining the known generic factor count with our two-way theorem
  characterizes the realizable generic primary group types from the
  nongeneric types of rank one less: raise every exponent by one and
  insert order-two factors until the count is `2^d-1`. Conversely every
  such type is realizable, even by primitive multiplicities. The
  criterion is a formal iff in `Statement.lean`. `FiniteAbelianTwoPrimary.lean`
  invokes Mathlib's existence of finite cyclic decompositions and
  proves that the sizes of all iterated doubling images determine
  the multiplicities by finite differences. Thus a group's doubled
  type together with its first quotient cardinal determines its
  whole type. The known count is used in this iff proof, not bundled
  as a separate headline or an independent new result. In addition,
  the smaller multiplicities can be bounded by the known doubled
  target exponent: replace a smaller realizing graph by positive
  representatives modulo `2^(k+1)` and use the same actual degree-zero
  modular reduction and one-digit stabilization to prove that its full
  primary group is unchanged. Thus the criterion is finite for each
  candidate `P`, not merely a reduction to unbounded existence.
* Hua Bai, [On the critical group of the n-cube](https://www-users.cse.umn.edu/~reiner/REU/REU2018notes/BaiOnCubeSandpileGroup.pdf), Lemmas 2.1–2.2: integrality of `L(L+2)/2` and the cube block elimination reducing to `L(L+2)`. Our formula in the single independent direction case has that same polynomial form. The mixed-generator case with general unit `V`, and the inverse half-square lifting realizing every nongeneric type, extend beyond that recurrence.
* Gao, Marx-Kuo and McDonald, [2018 REU report](https://www-users.cse.umn.edu/~reiner/REU/GaoMarxKuoMcDonald2018.pdf), Section 7 and Theorem 8.2: rank two is treated there, and a formula for generic rank three is stated. One case of the latter formula is incorrect as printed (see the explicit illustration below); it does not appear in the published 2024 arXiv v3 text. Our all-rank result does not claim novelty from merely treating small ranks.
* Luengo, [The Dancing Sand Theorem, v12](https://github.com/tretoef-estrella/dancing-sand-theorem/blob/main/paper/THE_DANCING_SAND_THEOREM_v12.md),
  version 12, Theorem DW and Section 10.8: the exact full-primary
  fold law for ordinary hypercubes and their antipodal folds.
  Section 11.1 asks about computing the two-parts of other cube
  quotients, noting the special nature of the antipode. We neither
  claim the already-proved hypercube result nor solve that full
  computation question. Instead we establish an all-rank corrected
  quotient theorem for arbitrary generic binary multigraphs, with a
  constructive converse covering every connected nongeneric graph.
  Lemma 10.5 already uses the related quadratic operator
  `τ(τ+2)/2` for hypercube families. The new content is the
  arbitrary mixed-generator operator correction and the
  inverse-lifting realization for every nongeneric target.
* Reiner and Tseng, [Critical groups of covering, voltage and signed
  graphs](https://arxiv.org/abs/1301.2977), Theorems 1.1–1.2: their ordinary
  double-cover exact sequence and odd-primary splitting do not
  determine the two-primary extension. The degree-preserving
  elimination here gives a quotient operator in every binary
  precision and the corrected graph realization; it does not
  identify the ordinary fold or settle the stated signed-graph proof
  question of Luengo, Section 11.3.
* Betzer, [Sandpile groups of Cayley graphs over F₂ʳ: Sylow-2
  structure, isospectral counterexamples, and Boolean incidence
  algebra](https://doi.org/10.5281/zenodo.22065778) ([direct PDF](https://zenodo.org/api/records/22065778/files/Betzer_Sandpile_Groups_Cayley_Graphs_F2r.pdf/content)), Theorems 11.5–11.9 and Proposition 11.10 (Section 11.3):
  isospectral nongeneric examples and the behavior of the parity
  rank. No isospectral or fixed-rank bound is claimed here.
* Cox–Steib, [The Strong Watanabe–Yoshida Conjecture for Hilbert–Kunz Multiplicity (2612.01138v1)](https://hexagonmath.org/pdf/2612.01138v1),
  Lemmas 14.2–14.5 and Example 3.12: binary augmentation-algebra rank
  bounds. These concern binary-rank information, not an isomorphism
  of full primary groups or realization of every nongeneric graph
  by an inverse half-square transformation.

The directly inspected sources include the published Gao et al. paper,
Luengo's version-12 theorem and open-questions text, Betzer's manuscript,
the Reiner–Tseng theorem, and the Cox–Steib preprint. Topic-scoped literature and public
formalization searches were refreshed on 26 December 2026. No
external code is used. Search coverage is not an assertion of exhaustive
bibliographic novelty; in particular unpublished results may exist.

## A concrete application and scope check

The 2018 report's Theorem 8.2, in the case of unequal two largest
2-adic eigenvalue valuations, predicts a group type which fails for
some generic rank-three graphs. For example, number the binary vectors
by `0,...,7` with independent directions `1,2,4`, and take weights
`(0,1,3,0,1,0,5,0)`. The nonzero eigenvalues are
`2,16,18,12,14,8,10`, hence the sorted valuations are
`1,1,1,1,2,3,4`. The printed formula predicts cyclic factors of
orders `4,8,32`. But the reduced Laplacian (remove vertex zero) has
Smith factors `1,1,1,1,2,48,10080`, so the primary factors have orders
`2,16,32`. These factors can be checked by the gcds of its minors of
orders one through seven: `1,1,1,1,2,96,967680`. The reduced matrix is
given directly by the weight vector and the Laplacian formula in
`Statement.lean`, so this calculation is independently reproducible.
Our correspondence gives the same type by eliminating the independent
edge direction and using the explicit corrected rank-two operator with
signed multiplicities `(25,-5,47)` before taking positive residues.
The ordinary rank-two projection happens to give the same primary type
as the corrected operator here. This is an illustration of the full
correspondence, not an additional formal headline or a counterexample
to the ordinary-fold group law. No assertion is made about that law
for every generic multigraph.
