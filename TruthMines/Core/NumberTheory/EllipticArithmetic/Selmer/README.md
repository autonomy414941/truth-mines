# Primary elliptic Selmer comparison

This package uses actual Mathlib Weierstrass points and native continuous
Galois cohomology over Core number fields and every finite and infinite
completion. The local and global group maps use the algebraic closure maps
chosen in the construction. Downstream localization at a fixed place
reuses `gkPlaceRestriction` and `placeQbarMap`; the compatibility lemmas
use these same choices at every level. An independence-of-choices
theorem is not included. No ordinary-reduction assumption, finite set of places, or assumption on the order of the Tate–Shafarevich group
is made.

For a prime p, the package identifies continuous H¹ with geometric
p-primary point coefficients with the filtered direct limit of the
finite-level p-power H¹ groups, as additive groups. It identifies the all-place p-primary Selmer
group with the finite-level Selmer direct limit and proves the short
exact sequence with target Sha[p∞]. The left term is presented by the
standard direct limit of the actual rational point quotients E(F)/p^r E(F),
with transition multiplication by p^{s-r} from r to s. The Lean theorem
uses this presentation and does not require a separate identification
with a tensor-product presentation.

The key compactness step uses the Krull topology: a locally constant cocycle with
p-primary geometric-point coefficients has finite image, so one power
of p kills all of its values. Conversely, a finite-level class that
becomes zero in p-primary cohomology has a p-primary cochain primitive,
so it vanishes at some later finite level. The comparison carries the genuine local conditions
because the projection to full local point H¹ is the same at every
level. At a place the primary Kummer image is the union of the images
of the actual finite-level local Kummer maps in primary point H¹. The
Kummer compatibility on rational points uses naturality for
multiplication sequences with identity on the middle geometric module.

- `ellipticNativePrimaryH1Comparison` is the comparison on native H¹.
- `primarySelmerLimitEquiv` is the all-place Selmer comparison.
- `mem_selmer_iff_localKummer` and `mem_primarySelmer_iff_localKummer` are the finite and primary local Kummer-image criteria.
- `primarySelmerLimitEquiv_of` and `primarySelmerLimitEquiv_toSha_of` compute on finite representatives.
- `pointPrimarySelmer_shortExact` is the rational Kummer/Selmer/Sha exact sequence.

The finite [n] layer follows [Silverman, The Arithmetic of Elliptic Curves,
X.4.2(a)](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=346).
For the finite/infinite-level comparison see
[Bertolini, Section 1](https://www.numdam.org/item/JTNB_2001__13_1_1_0.pdf#page=4).
The primary short exact sequence is `(Seq_E)` in [Bhargava, Kane, Lenstra,
Poonen and Rains, Section 1.1](https://arxiv.org/pdf/1304.3971#page=1).
[Greenberg, Section 1](https://sites.math.washington.edu/~greenber/ICM.pdf#page=2)
describes the Kummer-image local conditions, including at archimedean places.
[Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Selmer/Basic.lean)
already implements the finite-level Kummer/Selmer/Sha exact sequence.
The finite layer here is integrated directly with the existing Core
point Kummer maps as part of the p-primary comparison, not a mathematical
novelty or an independent finite-level submission. No dependency change,
finiteness of the whole Tate–Shafarevich group, or Cassels–Tate pairing is
claimed.

[Unramified.lean](Unramified.lean) proves that the finite-level groups
`Sel_n(W/F)` and `Ш(W/F)[n]` are finite for `n ≠ 0` (Silverman, Theorem
X.4.2(b)). [KummerBound.lean](KummerBound.lean),
[TrivialCoefficients.lean](TrivialCoefficients.lean),
[RationalTorsionBound.lean](RationalTorsionBound.lean) and
[TwoSelmerBound.lean](TwoSelmerBound.lean) bound `#Sel_n(W/F)` and
`#Ш(W/F)[n]` explicitly when `F` contains the `n`-th roots of unity and every
geometric `n`-torsion point is rational, and in particular `#Sel_2(W/F)` and
`#Ш(W/F)[2]` for curves with full rational two-torsion.
[DivisionFieldBound.lean](DivisionFieldBound.lean) bounds `#Sel_n(W/F)` for
every elliptic curve and every `n` in terms of a number field that
trivializes `W[n]`; see the [package README](../README.md).

[Control.lean](Control.lean) proves the finite-layer control theorem for the
all-place `p`-primary Selmer group `pointPrimarySelmer` across any finite
Galois extension `L / F` of Core number fields (Mazur, *Invent. Math.* 18
(1972), §4–§6; Greenberg, *Iwasawa theory for elliptic curves*, LNM 1716
(1999), §3, finite-layer analogues of Lemmas 3.1–3.3 and 3.5, the finiteness
aspect of Lemma 3.4, and Proposition 3.8). It equips `Sel_{p^∞}(W/L)`
with its covariant `Gal(L/F)` action (`primarySelmerGalAct`), constructs the
restriction map
`primarySelmerRestrict : Sel_{p^∞}(W/F) →+ Sel_{p^∞}(W/L)^{Gal(L/F)}`, and
proves unconditional finiteness of both its kernel
(`finite_primarySelmerRestrict_ker`) and its cokernel
(`finite_primarySelmerRestrict_coker`). Outside the finite set of exceptional
places (`exceptionalControlPlace`, `finite_exceptionalControlPlaces`: places
above `p`, places ramified in `L/F`, places where the given Weierstrass
equation `W` is not an integral good model (`¬ integralGoodModelAt W v`),
and for `p = 2` real places that complexify in `L`), the local control
obstruction vanishes (`placePointH1Map_eq_zero_of_not_exceptionalControlPlace`).
When `Gal(L/F)` is a `p`-group and `W(F)[p] = 0`, restriction is injective
(`primarySelmerRestrict_injective`), and if in addition each exceptional place
`v` of `F` has a place `w` of `L` above it with vanishing `p`-primary torsion in
`H¹(Gal(w.Completion / v.Completion), W(w.Completion))`, restriction is
bijective (`primarySelmerRestrict_bijective`). Infinite `ℤ_p`-tower limits and
local norm-surjectivity at deeply ramified places above `p` are not formalized
here.

[CompletionFidelity.lean](CompletionFidelity.lean) reconciles the global
algebraic-closure coefficient formulation of local Kummer theory and
Mathlib's `ContinuousCohomology.tateShafarevich` with the classical
completion-closure definitions (Milne, *Arithmetic Duality Theorems*,
Remark I.3.10; Silverman, *The Arithmetic of Elliptic Curves*, Ch. IV &
X §4). For any characteristic-zero field `K`, any elliptic Weierstrass curve
`W / K`, and any complete nontrivially normed extension `L / K` in which
`algebraMap K L` has dense range (using
[LocalReduction/FormalGroupBanachDivisibility.lean](../LocalReduction/FormalGroupBanachDivisibility.lean)
to show that `m • W(L)` is open in `W(L)` for every `m > 0`), it proves:

- `localKummerQuotientCompletionEquiv`:
  `(W(K̄)^{G_L} ⧸ m • W(K̄)^{G_L}) ≃+ (W(L) ⧸ m • W(L))` for every `m > 0`;
- `localCohomologyCompletionEquiv`:
  `H¹_cont(G_L, W(K̄)) ≃+ H¹_cont(G_L, W(AlgebraicClosure L))`;
- `ellipticSelmer_eq_classicalCompletionSelmer`: exact equality of the
  global-closure and completion-closure `m`-Selmer subgroups of
  `H¹_cont(G_K, W[m](K̄))` across any family of dense complete normed
  completions;
- `ellipticTateShafarevich_eq_classicalCompletionTateShafarevich`: exact
  equality `_root_.ContinuousCohomology.tateShafarevich f (ellipticTopRep W) 1 = classicalCompletionTateShafarevich f W`.

While Milne's Remark I.3.10 is formulated for an excellent Henselian discrete
valuation ring with finite residue field, the Banach formal-group argument used
here covers elliptic curves over characteristic-zero fields at both archimedean
(`ℝ`, `ℂ`) and non-archimedean completions as well as arbitrary complete
nontrivially normed extensions with dense `K`-image. Direct instantiations are
provided for all places `v : Place K` of any number field (`numberField_*`) and
for `ℚ` across `ℝ` and all `ℚ_[p]` (`rat_*`). In contrast to `pointSha` and
`pointSelmerN` in [Finite.lean](Finite.lean) (which work for
`F : IntermediateField ℚ ℂ` using Core's `absRestrict`),
`CompletionFidelity.lean` works directly over arbitrary characteristic-zero
fields `K` and Mathlib's `Field.absoluteGaloisGroup.map` and
`ContinuousCohomology.tateShafarevich`; an explicit transport bridge between
the two formulations is left for downstream consolidation. Positive-characteristic
fields and higher-degree cohomology (`H^i`, `i ≥ 2`) are not covered here.
