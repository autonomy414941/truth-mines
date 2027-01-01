# Elliptic arithmetic, modular symbols and Iwasawa theory

Maintainer-approved Core foundation track: **elliptic-iwasawa**.
No new open-problem result is claimed.

## First interface: arithmetic descent

- **ContinuousCohomology.lean** proves inflation–restriction on Mathlib's
  native `continuousCohomology 1`, with its native induced maps. The public
  `topologicalCocycles`, `topologicalClasses`, and `topologicalH1Comparison`
  compare native H¹ with inhomogeneous classes continuous for the actual
  coefficient topology, under joint continuity of the action on the product
  of the group and coefficient module. For discrete coefficients, locally
  constant orbit maps imply this hypothesis, and the original comparison reuses
  Mathlib's abstract exact sequence. `mapTopological` respects the native
  induced maps; `underlyingHom` forgets the topology of the equivariant
  coefficient map after restriction. Native continuous cohomology remains
  the cohomology group used by the arithmetic statements.
  `nativeH1_map_eq_zero_iff` reads the vanishing of an induced class on a
  locally constant cocycle representing it.
- **GaloisPoints.lean** supplies the discrete coefficient module of
  nonsingular Mathlib Weierstrass points over the algebraic numbers,
  with the absolute Galois action from Core Arith. The point at infinity
  is preserved, and the base-field points identify with the invariants.
- **Descent.lean** applies the continuous exact sequence to the actual
  point module. Future Selmer local conditions can use this H¹. No local
  comparison, Kummer sequence, or Selmer exact sequence is claimed here.

Classical reference: Jean-Marc Fontaine and Yi Ouyang,
[*Theory of p-adic Galois Representations*, Proposition 0.107](https://math.stanford.edu/~conrad/252Page/handouts/galoisrep.pdf#page=49).
The continuous coefficient action means each orbit map is locally
constant when points have the discrete topology. No finiteness of that
module is assumed. Quotient groups use the quotient topology. For the
homogeneous and inhomogeneous formulas, see Neukirch–Schmidt–Wingberg,
[*Cohomology of Number Fields*, Chapter I, §2](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=27).

## Degree-two continuous Galois cohomology

[Cohomology/BrauerDirectLimit.lean](Cohomology/BrauerDirectLimit.lean)
proves the cohomological Brauer group comparison of Milne,
[*Class Field Theory*, II Propositions 1.34 and 4.2](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
for every characteristic-zero field in universe `Type`. With the Krull topology on its absolute
Galois group and the discrete topology on algebraic-closure units,
`relativeBrauerLimitEquiv` identifies Mathlib's native continuous degree-two
cohomology with the directed limit of the actual finite relative unit
cohomology groups `H²(Gal(E/B), Eˣ)` over all finite Galois subfields
of the chosen algebraic closure. The transitions are native cohomological inflations and the canonical map
is induced by explicit continuous cocycle inflation. Each finite-stage map is injective
(`stageH2Inflation_injective`), and every continuous class has a finite-stage
representative (`absoluteH2_exists_relative`).

- [Cohomology/FiniteInflation.lean](Cohomology/FiniteInflation.lean)
  and [Cohomology/FieldUnitInflation.lean](Cohomology/FieldUnitInflation.lean)
  prove degree-two exactness and injectivity of inflation in Mathlib's
  existing `groupCohomology.HInfRes` for a representation with vanishing
  subgroup H¹. The theorem specializes to the actual finite Galois
  field-unit action using Mathlib's Hilbert 90, with the ordinary
  `towerH2Inflation` induced by actual field inclusion and automorphism
  restriction.
- [Cohomology/ContinuousTwo.lean](Cohomology/ContinuousTwo.lean)
  compares Mathlib's continuous cohomology resolution in degree two with
  continuous cocycles and coboundaries.
- [Cohomology/FiniteStageCochains.lean](Cohomology/FiniteStageCochains.lean)
  descends each continuous cochain to actual finite Galois fields through
  compactness and the Krull-topological Galois correspondence.
- [Cohomology/AbsoluteBrauer.lean](Cohomology/AbsoluteBrauer.lean)
  constructs the induced maps, proves injectivity and exhaustion, and
  verifies naturality in every finite tower.

These are known results. A related external formalization is
[Dubon 2026, ContinuousGaloisUnitH2FiniteStage](https://github.com/smccolm/Lean/blob/fded10f393e413f8505b43f41d2e514678446a3c/Riemann%20Zeta/9.%20Zero%20Density%2C%20Large%20Values%20and%20Prime%20Transfer/83%20Dubon%2C%202026/Extension/Dubon2026/ContinuousGaloisUnitH2FiniteStage.lean),
using a separate quotient of continuous cocycles. Here the comparison
lands in Mathlib's `continuousCohomology` with the native representation
and finite `groupCohomology.H2`, and reuses the Core discrete representation
from the degree-one theory. No comparison with central simple algebras,
local or global Brauer invariant, or Cassels–Tate pairing is asserted yet.

## Kummer sequence

**Kummer.lean** proves the canonical sequence
`0 → E(K)/nE(K) → H¹(K,E[n]) → H¹(K,E)[n] → 0`
for every positive integer `n` and elliptic Weierstrass curve over a Core
number field. Both cohomology groups are Mathlib's native continuous H¹ on
the discrete geometric point or torsion representation. The maps are the
connecting map and the one induced by coefficient inclusion.

The geometric argument proves surjectivity of multiplication over
algebraically closed characteristic-zero fields on Mathlib points.
It is used in the coefficient short exact sequence, not assumed in the
number-field theorem. The classical reference is Silverman,
*The Arithmetic of Elliptic Curves*, 2nd ed., III.4.2 and X.4, sequence (*).
The theorem does not identify completions, impose Selmer local conditions,
or assert finiteness of Selmer or Tate–Shafarevich groups.

[Kummer/GeometricTorsion.lean](Kummer/GeometricTorsion.lean) proves that
over an algebraically closed characteristic-zero field the points of an
elliptic Weierstrass curve killed by a positive integer form a finite set.
Consequently the geometric `n`-torsion module `E[n]` of an elliptic curve
over a Core number field is finite (the finiteness part of Silverman,
III.6.4(b)). A point with nonconstant abscissa over an extension field is
the image of the generic point under an embedding of the function field.
The shifts of the Laurent point by `n`-torsion points have a common `n`-th
multiple, so their abscissae are roots of the norm of one fixed element of
the coordinate ring. The structure `E[n] ≅ (ℤ/n)²` is not proved.

## Changes of Weierstrass point coordinates

[AffinePointChange.lean](AffinePointChange.lean) supplies the actual
additive equivalence on nonsingular Weierstrass points under a change of
variables, the equality transport for affine equations, and the short model
constructor. The original multiplicative BSD module re-exports these
declarations and continues to use them. The minimal local polynomial module
uses and re-exports the same coordinate proofs and field-only point
bijection, so its point count requires no extra decidable equality.

## Mordell–Weil theorem

[MordellWeil.lean](MordellWeil.lean) proves `mordellWeil`: for every
elliptic Weierstrass curve over every number field `K`, Mathlib's group of
`K`-rational points (including the point at infinity) is finitely generated
(Silverman, *The Arithmetic of Elliptic Curves*, VIII.6.7). The proof is the
classical complete `2`-descent followed by the height descent.

- [MordellWeil/TwoDescent.lean](MordellWeil/TwoDescent.lean) defines the
  `x - e` descent homomorphism `E(F) → Fˣ/(Fˣ)²` for a split model
  `y² = (x - e₁)(x - e₂)(x - e₃)` over any field, with values in the existing
  Core square classes `SingleFold.Descent.Classes`. It halves explicitly every
  point in the common kernel of the maps for `e₁` and `e₂` when `2 ≠ 0`
  (Silverman X.1.4).
- [MordellWeil/PowerClasses.lean](MordellWeil/PowerClasses.lean) proves
  `finite_selmerGroup`: Mathlib's Selmer group `K⟮S, n⟯`
  (`IsDedekindDomain.selmerGroup` over `𝓞 K`) is finite for every finite set
  `S` of primes and every `n > 0` (Silverman VIII.1.6). Mathlib lists this
  finiteness as a TODO. `mk_mem_selmerGroup_iff` expresses membership through
  the Core `ordPlace`, and the proof uses the finiteness of the class group and
  Dirichlet's unit theorem.
- [MordellWeil/SplitModel.lean](MordellWeil/SplitModel.lean) shows that
  every descent value has even order at each finite place where the three
  root differences have a common even order, in particular where they are
  units. So the descent values lie in `L⟮S, 2⟯` when `S` contains the other
  primes. Hence `2 E(L)` has finite index, at most `#L⟮S, 2⟯²`, for a split
  model over a number field `L` (`IsSplitModel.index_two_nsmul_le`). Mathlib's naive
  height, approximate parallelogram law and Northcott property then give
  finite generation through `AddCommGroup.fg_of_descent'`.
- `mordellWeil` completes the square over `K` and passes to the splitting
  field of the two-division cubic, whose roots are distinct because `Δ ≠ 0`.
  The injective Core map `baseChangePointHom` embeds `E(K)` into the finitely
  generated group over that field.

### Rank, torsion and regulator

[MordellWeil/Invariants.lean](MordellWeil/Invariants.lean) records the
invariants of `W(K)` that enter the Birch–Swinnerton-Dyer formula, for every
elliptic curve `W` over every number field `K` (Silverman VIII.6.7, VIII.9):

- `PointsModTorsion W` is a free `ℤ`-module of finite rank
  `r = Module.finrank ℤ W(K)`, and `nonempty_addEquiv_prod_torsion` gives
  `W(K) ≃ ℤ^r × W(K)_tors`, where the torsion subgroup is finite by Mathlib's
  `WeierstrassCurve.Affine.finite_torsion`. `index_two_nsmul_eq` is
  `[W(K) : 2 W(K)] = 2^r · #W(K)[2]`, and `index_nsmul_eq` in
  [MordellWeil/IndexFormula.lean](MordellWeil/IndexFormula.lean) is
  `[W(K) : n W(K)] = n^r · #W(K)[n]` for every `n ≠ 0`, by the Core lemma
  `Arith.nsmul_index_of_finite_coker`.
- `mordellWeilRegulator W` is the Gram determinant of the Core Néron–Tate
  pairing on a basis of `W(K)` modulo torsion. It is positive
  (`mordellWeilRegulator_pos`), so the pairing is nondegenerate modulo
  torsion, and it does not depend on the basis or on the lifts to points
  (`numberFieldBsdRegulator_eq_mordellWeilRegulator`). For any `r` independent
  points `Q`, `numberFieldBsdRegulator_eq_index_sq_mul` gives
  `det ⟨Qᵢ, Qⱼ⟩ = [W(K)/tors : ⟨Q⟩]² · Reg(W/K)`. The normalization is the
  `K`-relative one of `Heights/CanonicalHeight.lean`.

[MordellWeil/SelmerBound.lean](MordellWeil/SelmerBound.lean) bounds the order
of Mathlib's Selmer group of a number field:
`#K⟮S, n⟯ ≤ n^(#S + r_K + 1) · #Cl(K)[n]` (`card_selmerGroup_le`), where `r_K`
is the unit rank. The factors come from the valuations at `S`, the units
modulo `n`-th powers, and the classes of the ideals `𝔞` with `𝔞ⁿ = (x)`.

[MordellWeil/RankBound.lean](MordellWeil/RankBound.lean) combines the three
statements into the rank bound from complete 2-descent
(`IsSplitModel.finrank_add_two_le`): for a split model
`y² = (x - e₁)(x - e₂)(x - e₃)` over `L` and a finite set `S` of primes such
that at every prime outside `S` the three differences `eᵢ - eⱼ` have a common
even order, `rank W(L) + 2 ≤ 2 · (#S + r_L + 1 + dim_{𝔽₂} Cl(L)[2])`. The
infinite places account for `r_L + 1`.

This is a variant of Silverman's Exercise 8.1 for `m = 2`, not that
statement. Silverman's `S` consists of the places of bad reduction, the places
above `2` and the infinite places. The `S` used here is read off from the
given equation. Its defining condition does not change under `x ↦ u² x + r`,
but its comparison with the places of bad reduction and the places above `2`
is not formalized.

[Selmer/MordellWeilCount.lean](Selmer/MordellWeilCount.lean) combines the
index formula with the Core exact sequence
`0 → W(F)/n W(F) → Sel_n(W/F) → Ш(W/F)[n] → 0` of
[Selmer/Finite.lean](Selmer/Finite.lean), for `n ≠ 0` and `r = rank W(F)`:

- `card_pointSelmerN`: `#Sel_n(W/F) = n^r · #W(F)[n] · #Ш(W/F)[n]`;
- `finite_pointSelmerN_iff`: `Sel_n(W/F)` is finite if and only if
  `Ш(W/F)[n]` is finite;
- `pow_finrank_mul_card_ker_le_card_pointSelmerN`: if `Sel_n(W/F)` is
  finite, then `n^r · #W(F)[n] ≤ #Sel_n(W/F)`.

Cardinalities are `Nat.card`, which is `0` for an infinite type. Both
groups are finite by [Selmer/Unramified.lean](Selmer/Unramified.lean) below.
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) documents a proof of
that finiteness for its own Selmer group; it is not a dependency and no
comparison with it is made.

[Selmer/RestrictedRamification.lean](Selmer/RestrictedRamification.lean)
proves the Galois-cohomological input of that finiteness (Silverman, Lemma
X.4.3). For a number field `K`, a finite set `s` of rational primes and a
finite discrete `G_K`-module `A`:

- `finite_galChar_unramifiedOutside`: `K` has finitely many Galois
  characters `χ` with `χ^e = 1` that are unramified at every finite place
  above a prime outside `s`. Core class field theory turns them into Hecke
  characters that are trivial on an open subgroup of the idele group
  containing the principal ideles, and such a subgroup has finite index;
- `unramifiedOutside A s`: the classes in `H¹(G_K, A)` whose restriction to
  the inertia subgroup of every embedding `ℚ̄ → ℚ̄_p` with `p ∉ s` is zero;
- `finite_unramifiedOutside`: this group is finite. The kernel `N` of the
  action is `G_L` for a number field `L`. Restriction to `N` has finite
  kernel by inflation–restriction, and an unramified class restricts to a
  homomorphism `G_L → A`, which the characters of `A` turn into characters
  of the first kind.

The set `s` consists of rational primes, so the condition is imposed only at
the places of `K` above the primes outside `s`. This file does not mention
elliptic curves. The geometric `n`-torsion module is finite by
[Kummer/GeometricTorsion.lean](Kummer/GeometricTorsion.lean), and
[LocalReduction/FormalDiscTorsion.lean](LocalReduction/FormalDiscTorsion.lean)
proves the local fact behind unramifiedness at places of good reduction prime
to `n`.

[Selmer/Unramified.lean](Selmer/Unramified.lean) assembles these inputs and
proves that the Core `n`-Selmer group is finite (Silverman, Theorem X.4.2(b)).
For `n ≠ 0`:

- `nativeRestriction_inertiaAt_eq_zero`: let `ι : ℚ̄ → ℚ̄_p` be an embedding
  with `p ∤ n` such that the given equation has integral coefficients and
  unit discriminant at the place of `F` defined by `ι`. Every class of
  `Sel_n(W/F)` restricts to zero on the inertia subgroup at `ι` (Silverman,
  Corollary X.4.4 and the proof of Theorem X.4.2(b); Proposition VIII.1.5(b)
  is the analogous argument for the points of `[n]⁻¹ W(F)`);
- `pointSelmerN_le_unramifiedOutside`: `Sel_n(W/F)` lies in
  `unramifiedOutside (WTorsion W n) s` for every `s` that contains the prime
  divisors of `n` and the primes below the places where the equation is not
  integral with unit discriminant;
- `finite_pointSelmerN` and `finite_pointShaN`: `Sel_n(W/F)` and
  `Ш(W/F)[n]` are finite;
- `pow_finrank_mul_card_ker_le_card_pointSelmerN_of_ne_zero` and
  `pow_finrank_le_card_pointSelmerN`: `n^r · #W(F)[n] ≤ #Sel_n(W/F)` and
  `n^r ≤ #Sel_n(W/F)`, with no finiteness hypothesis.

The local condition of the Selmer package lives on an abstract algebraic
closure of the completion `F_v`, while `unramifiedOutside` uses the embeddings
`ι`. The proof extends `F → ℚ̄_p` isometrically to `F_v`, so that `ℚ̄_p` is
an algebraic closure of `F_v`. An element of `G_F` relates `ι` to the
Selmer package's embedding of `ℚ̄`, and conjugation by it turns the local
coboundary into one for the inertia element. The inertia lemma of
`FormalDiscTorsion.lean` then applies.

[Selmer/KummerBound.lean](Selmer/KummerBound.lean) makes
`finite_galChar_unramifiedOutside` quantitative when `K` contains a primitive
`n`-th root of unity. Let `S` be the set of primes of `𝓞 K` above `s`:

- `exists_symbol_eq`: every Galois character `χ` with `χ^n = 1` is a Kummer
  symbol `σ ↦ σ(t^{1/n}) / t^{1/n}`, by Core class field theory;
- `dvd_ord_of_isUnramified`: if the Kummer symbol of `t` is unramified at a
  finite place `v`, then `n` divides `ord_v(t)`, with no condition on the
  residue characteristic of `v`;
- `card_galChar_unramifiedOutside_le` and
  `card_galChar_unramifiedOutside_le_pow`: there are at most
  `#K⟮S, n⟯ ≤ n^(#S + r_K + 1) · #Cl(K)[n]` characters `χ` with `χ^n = 1`
  unramified at every finite place above a prime outside `s`.

[Selmer/TrivialCoefficients.lean](Selmer/TrivialCoefficients.lean) counts
unramified classes whose coefficients are trivialized by a finite extension.
Let `K ≤ L` be number fields, let `G_K` act on a finite module `A` through a
locally constant action that is trivial on `G_L`, and let `C_L` be the number
of characters `χ` of `L` with `χ^n = 1` unramified at every finite place
above a prime outside `s`:

- `card_unramifiedOutside_le_of_le`: for an embedding `A ↪ (ℤ/n)^ι`, the
  classes of `unramifiedOutside A s` are at most
  `#A^([G_K : G_L] - 1) · C_L^#ι`;
- `card_unramifiedOutside_le_of_injective`: the case `L = K`, the bound
  `C_K^#ι` when `G_K` acts trivially;
- `exists_injective_pi_zmod`: if `#A ≤ p^d` for the least prime factor `p`
  of `n` (`p = 1` for `n = 1`) and `n` kills `A`, such an embedding exists
  with `#ι ≤ d`.

Restricted to `G_L`, a cocycle is a homomorphism, and its coordinates under
the embedding, composed with a primitive `n`-th root of unity in `ℚ̄`, are
characters of `L` of exponent `n`; they are unramified outside `s` since
inertia of `L` at an embedding lies in inertia of `K`. Two classes with the
same characters have cocycles that agree on `G_L`, so they are determined by
the values on representatives of the nontrivial cosets of `G_L` in `G_K`.

[Selmer/RationalTorsionBound.lean](Selmer/RationalTorsionBound.lean) bounds
`Sel_n(W/F)` when `F` contains a primitive `n`-th root of unity and every
geometric `n`-torsion point of `W` is rational. Let `s` be a finite set of
primes that contains the prime divisors of `n` and the primes below the
finite places where the equation is not integral with unit discriminant, let
`S` be the set of primes of `𝓞 F` above `s`, and let `#W(F)[n] ≤ p^d` for the
least prime factor `p` of `n` (`p = 1` for `n = 1`):

- `card_wTorsion_eq_of_rational`: `#W[n] = #W(F)[n]`;
- `card_pointSelmerN_le_of_injective`: `#Sel_n(W/F) ≤ #F⟮S, n⟯^#ι` for
  every embedding `W[n] ↪ (ℤ/n)^ι`;
- `card_pointSelmerN_le` and `card_pointSelmerN_le_pow`:
  `#Sel_n(W/F) ≤ #F⟮S, n⟯^d ≤ (n^(#S + r_F + 1) · #Cl(F)[n])^d`;
- `pow_finrank_mul_card_mul_card_pointShaN_le`:
  `n^rank W(F) · #W(F)[n] · #Ш(W/F)[n] ≤ (n^(#S + r_F + 1) · #Cl(F)[n])^d`.

The root of unity is a hypothesis; the Weil pairing, which would supply it,
is not used. The factor `n^rank` bounds the rank only for `n ≥ 2`. Core does
not prove `#W[n] = n²`, so `d` is not expressed in terms of `n` alone. For
prime `n = p` and `#W(F)[p] ≤ p²`, the case `d = 2` is a variant of
Silverman's Exercise 8.1, not that statement. The exercise uses the infinite
places, counted here by `r_F + 1`, the places of bad reduction and the places
above `p`. The set `S` contains the last two but can be strictly larger: it
consists of all primes above the rational primes in `s`, including primes of
good reduction above the same rational prime as a bad one, and it is defined
by the given equation, which need not be minimal. So the bound can be
strictly weaker than the exercise. For composite `n`, `#W(F)[n] = n²` only
gives `d ≥ 2 · log_p n`, and `card_pointSelmerN_le_of_injective` gives the
exponent `2` once an embedding `W[n] ↪ (ℤ/n)²` is available.

[Selmer/DivisionFieldBound.lean](Selmer/DivisionFieldBound.lean) removes
both hypotheses by working over a number field `L ⊇ F` that contains a
primitive `n`-th root of unity and over which `G_L` fixes `W[n]`. Let `S_L`
be the set of primes of `𝓞 L` above `s`, and let `#W[n] ≤ p^d` for the least
prime factor `p` of `n` (`p = 1` for `n = 1`):

- `exists_le_trivializing`: such a field `L` exists for every curve and
  every `n`;
- `card_pointSelmerN_le_of_le` and `card_pointSelmerN_le_of_le_pow`:
  `#Sel_n(W/F) ≤ #W[n]^([L : F] - 1) · #L⟮S_L, n⟯^d` and
  `#L⟮S_L, n⟯ ≤ n^(#S_L + r_L + 1) · #Cl(L)[n]`;
- `pow_finrank_mul_card_mul_card_pointShaN_le_of_le`: the same bound for
  `n^rank W(F) · #W(F)[n] · #Ш(W/F)[n]`.

The degree `[L : F]` appears as the index `[G_F : G_L]` (`index_GKrel`). For
`L = F` the bound is that of `card_pointSelmerN_le`. The classes are counted
by `card_unramifiedOutside_le_of_le`. The field `L` is the fixed field of an
open subgroup (`exists_GKrel_eq`) and is not constructed explicitly; it need
not be Galois over `F`.

[Selmer/TwoSelmerBound.lean](Selmer/TwoSelmerBound.lean) bounds the
2-Selmer group of a split model `y² = (x - e₁)(x - e₂)(x - e₃)` over `F`.
Let `s` be a finite set of primes that contains `2` and the primes below the
finite places where the equation is not integral with unit discriminant, and
let `S` be the set of primes of `𝓞 F` above `s`:

- `card_pointSelmerN_two_le` and `card_pointSelmerN_two_le_pow`:
  `#Sel_2(W/F) ≤ #F⟮S, 2⟯² ≤ (2^(#S + r_F + 1) · #Cl(F)[2])²`;
- `two_pow_finrank_add_two_mul_card_pointShaN_le`:
  `2^(rank W(F) + 2) · #Ш(W/F)[2] ≤ (2^(#S + r_F + 1) · #Cl(F)[2])²`.

The geometric two-torsion points of a split model are `0` and the points
`(eᵢ, 0)`, so they are rational and `#W(F)[2] ≤ 4`; the Selmer bound is the
case `n = 2`, `d = 2` of `card_pointSelmerN_le`. Unlike
`IsSplitModel.two_pow_finrank_add_two_le`, this bound also controls
`Ш(W/F)[2]`; its set `S` is defined by the reduction of the equation and the
primes above `2`, not by the orders of the root differences.

No computation of generators or of the torsion subgroup, no bound for
`Sel_n(W/F)` in terms of `F` alone when the `n`-th roots of unity or the
`n`-torsion points are not rational over `F` (the general bound is stated
over a field `L` that trivializes `W[n]`, which is not constructed
explicitly; its factor `#W[n]^([L : F] - 1)` counts all values on the
nontrivial cosets, and for Galois `L/F` no comparison with
`#H¹(Gal(L/F), W[n])` from inflation–restriction is made), no proof of
`#W[n] = n²` or of the Weil pairing, no rank bound in terms of the places of
bad reduction, no finiteness of the whole Tate–Shafarevich group, and no
identification of the descent image of `MordellWeil/SplitModel.lean` with the
Core 2-Selmer group is claimed.

## Rational short-Weierstrass denominators

[ShortRationalDenominators.lean](ShortRationalDenominators.lean) shares the canonical
denominator of a rational point on an integral short Weierstrass curve: the reduced
x- and y-coordinate denominators are its square and cube, respectively. It provides
the exact doubling arithmetic, including growth of an even denominator and the
resulting non-torsion criterion. The existing regulator packages use these
declarations directly.

## Odd-order Vélu coordinate identities

[ShortAffineCoordinates.lean](ShortAffineCoordinates.lean) supplies the x- and y-projections of
the native affine coordinate pair on a short Weierstrass curve, together with its cubic equation.
[OddVeluCoordinates.lean](OddVeluCoordinates.lean) provides the explicit Vélu rational coordinate
formulas and polynomial identities, translation invariance on a finite subgroup with no nonzero
2-torsion, the residual-polynomial and actual affine curve equations over an algebraically closed
characteristic-zero field, and the exact two-element fibres of the kernel x-coordinate set. This
coordinate calculus is used by the local Tate torsion and rational-CM endomorphism constructions.
It does not assert a new general isogeny morphism or a complete arbitrary-characteristic
uniformization theorem.

## Tate curves and coordinate series

[TateCurve/README.md](TateCurve/README.md) contains the shared integral Lambert coefficients,
ultrametric Tate Weierstrass curve and unique $j$-inversion, explicit scaling and bilateral coordinate series, the short Weierstrass model, the Roquette–Tate zeta addition formula, and the exact Tate parameter point group law and kernel.
The previously verified multiplicative arithmetic and complex period calculations import these directly.

## Néron–Tate heights and regulator lattices

[Heights/CanonicalHeight.lean](Heights/CanonicalHeight.lean) contains the
existing relative Néron–Tate height and positive definite Gram matrices on
Mathlib's Weierstrass points over number fields. The previous BSD regulator
package now uses these same Core declarations. We retain its relative
normalization and the factor of one half in the canonical height.

[Heights/LocalTateHeight.lean](Heights/LocalTateHeight.lean) identifies that
same relative canonical height and its BSD polarization with the sum of their
local terms over all places of the number field. It uses Tate's geometric
duplication series in the Weierstrass normalization of
[Müller–Stoll, §3](https://arxiv.org/abs/1509.08748). Mathlib's symmetric-square
map gives the actual Kummer quartics and a homogeneous inverse certificate.
It supplies a uniform local bound and a finite exceptional set depending only
on the curve. Infinite places use their usual multiplicities and the finite
absolute values already incorporate the local weight. Each local term is
halved to match the relative height above; the extension at the identity is
zero, not a continuity claim at the pole. The normalized theorem
`numberFieldNeronTateHeight_div_degree_eq_sum_places` uses Core's `Place.abv`,
`Place.weight` and product formula directly. In its finite terms the degree
is carried by the weight, rather than being applied a second time to the
Mathlib finite-place absolute value.

[Heights/LocalNeronHeight.lean](Heights/LocalNeronHeight.lean) subtracts the
logarithmic discriminant term from the local Tate series. It proves
invariance under every admissible Weierstrass change on nonidentity points,
the duplication identity \`localNeronHeight_double_affine\`, and the weighted
place sum \`numberFieldNeronTateHeight_eq_sum_localNeronHeight\`.
[Heights/LocalNeronHeightCompletion.lean](Heights/LocalNeronHeightCompletion.lean)
transports the local term to the actual point group over each completion.
[Heights/LocalNeronHeightSmooth.lean](Heights/LocalNeronHeightSmooth.lean)
proves Silverman's smooth-reduction formula for the actual subgroup
\`E₀\` of any minimal elliptic model over \`ℚ_[p]\`, for every prime, and
connects it to finite-place terms of the all-place sum over \`ℚ\`. Smooth
affine specialization keeps at least one duplication quartic nonzero; at
infinity the normalized numerator is a unit. These formulas cover smooth
points at bad reduction, not only good reduction. The local-function
characterization is proved in the analytic modules below.

[LocalReduction/NumberFieldSmoothReduction.lean](LocalReduction/NumberFieldSmoothReduction.lean)
gives the actual short exact sequence E₁ → E₀ → Ẽₙₛ(k) at every finite
completion of a number field (Silverman VII.2.1), not just at good places
or over the rational p-adic fields. It preserves the earlier rational
p-adic interfaces and uses the native completion, formal disc and
Hensel-lifted reduction map.
[Heights/LocalNeronHeightFinitePlace.lean](Heights/LocalNeronHeightFinitePlace.lean)
uses it to compute the normalized local height on E₀ over any finite
completion, including the unweighted local term of a global model after a
specified change to a minimal local equation. In the global sum this
local value is multiplied by the existing place weight.
[Heights/LocalNeronMultiplicativeHeight.lean](Heights/LocalNeronMultiplicativeHeight.lean)
proves [Silverman's explicit coordinate formula](https://cr.yp.to/bib/1997/silverman.pdf#page=3)
at every finite number-field completion of multiplicative reduction,
including split and nonsplit reduction in residue characteristics 2
and 3. On the singular branch let $M=-\log|\Delta|$ and
$n=-\log\max(|2y+a_1x+a_3|,\sqrt{|\Delta|})$. The existing normalized
height is $M/12-n(M-n)/(2M)$ there, and the existing smooth-reduction
formula still applies on $E_0$. The proof lifts the residual node to
a critical point by a unit-scale integral translation, compares the
genuine Kummer quartics, and telescopes the resulting bounded potential
in the local Tate series. No Tate uniformization or numbering of
components is assumed.

[Heights/LocalNeronFiniteFormula.lean](Heights/LocalNeronFiniteFormula.lean)
also computes both additive-reduction branches of the same coordinate
formula. At a singular specialization let $b=|2y+a_1x+a_3|$ and
$c=|\Psi_3(x)|$, where $\Psi_3$ is Mathlib's usual third division polynomial.
The normalized answer is $-\log|\Delta|/12+\log b/3$ if $c\le b^3$, and
$-\log|\Delta|/12+\log c/8$ otherwise. The weak norm comparison handles
the zero values at torsion without evaluating a logarithm of zero in
the selected branch. For minimal equations, the proof uses an integral
cusp-centered change of coordinates, the exact Kummer orbit, and
minimality to force uniformizer depth in the shallow tangent branch.
It includes residue characteristics 2 and 3. The formula is Silverman's
finite-place coordinate formula as restated in
[*Computing Canonical Heights with Little (or No) Factorization*, p. 789](https://cr.yp.to/bib/1997/silverman.pdf#page=3),
with the discriminant term for the normalization used here. The module
combines the additive formula with the smooth and multiplicative ones,
and evaluates the actual local term of a global elliptic point after any
admissible minimalizing change. Such a change exists by Mathlib's
`WeierstrassCurve.exists_isMinimal` over the completion's DVR.

[Heights/LocalNeronHeightCertified.lean](Heights/LocalNeronHeightCertified.lean)
gives the two-sided Tate–Silverman enclosure for the degree-normalized
canonical height at any nonidentity point over a number field. The height
is half the canonical x-height of [Müller–Stoll, §3](https://arxiv.org/pdf/1509.08748#page=4).
The finite terms are exact on minimal equations, and the existing
homogeneous Tate series is truncated separately at each real or complex
place. At finite places only nonintegral coefficients or x-coordinates
or a nonunit discriminant can force terms into the support cover.
In particular primes dividing only the numerator of the x-coordinate
need no local model when the other good-integrality conditions hold.
A caller may supply any finite cover of this support and its minimalizing
changes; the result does not depend on the choices of minimal model.

For a place with absolute value $v$, let
$M=1+v(b_2)+v(b_4)+v(b_6)+v(b_8)$ and
$B=\max(1,192M^3/v(\Delta))$.
[Heights/LocalTateModelBounds.lean](Heights/LocalTateModelBounds.lean)
bounds the genuine duplication ratio by the existing homogeneous
certificate. These bounds depend on the Weierstrass equation, even though
the enclosed height does not. The signed tail after $N$ terms lies between
$-4^{-N}\log(3B)/6$ and $4^{-N}\log(20M)/6$.
The theorem sums these bounds with the existing place weights.
`numberFieldBsdHeightMatrix_certified_coordinate_enclosure` combines
three such enclosures to bound each actual BSD height-matrix entry divided
by $[K:\mathbf Q]$, including when an input or sum is the identity.
Multiplying by $[K:\mathbf Q]$ recovers the relative convention used in
the regulator. The estimates do not require optimal extrema
(compare [Cremona–Prickett–Siksek, Proposition 7](https://johncremona.github.io/papers/CPS.pdf#page=14)).
The enclosure is an exact-real statement, not an executable
implementation or a bit-complexity bound.

[Heights/LocalNeronHeightRealAGM.lean](Heights/LocalNeronHeightRealAGM.lean)
proves real Bost–Mestre correctness and certified truncation, following
[Müller–Stoll, §5](https://doi.org/10.1112/S1461157016000139) and
[Bradshaw, §6.1](https://www.sagemath.org/files/thesis/bradshaw-thesis-2010.pdf#page=54).
`IsBostMestreSeed` records actual roots, changes of Weierstrass coordinates,
and the homogeneous isogeny and doubling equations for the supplied
point. It never refers to the unknown height. A constant seed requires
doubling to the identity; otherwise the nonnegative x-coordinate and
both logarithmic scales come from those equations. The formalization
doubles every point, not only on the second connected component, using
the exact native homogeneous scale (for an affine split point with
nonidentity double, `4y²`); it does not use the logarithmic term printed
in (5.2). Every real point has
a seed and every such seed gives valid intervals.

For the positive split chart, the finite upper endpoint has lower allowance
`(4/3) * 2^N * (a_N / b_N - 1)`. If the initial ratio is at most
`2^(2^m)`, the width at step `m+n` is bounded by an explicit multiple of
`2^(m+n) * (1/8)^(2^n)`. This differs from the linear Tate-series
truncation above and does not use the unrestricted initial-gap estimate
displayed before (5.5) of the paper's arXiv v2. The normalized real-place
entries certify the existing number-field local Néron-height summand
from any admissible seed and guarantee that such a seed exists.
Their width is divided by two. The rate depends on the initial ratio,
not a proved bound on that ratio or on the step count in terms of the
Weierstrass coefficients. No bit-complexity bound, certified
floating-point implementation, or complex-place AGM is asserted.

[Heights/LocalTateReconstruction.lean](Heights/LocalTateReconstruction.lean)
formalizes exact finite-place reconstruction for a specified completion of
a number field, following [Müller–Stoll, Algorithm 4.4 and Proposition 4.5](https://arxiv.org/pdf/1509.08748#page=6).
On any integral Weierstrass equation, `finitePlaceTateCorrection_reconstruct_correct`
recovers the rational Tate correction from the equation coefficients and
the primitive Kummer vector modulo the `N*d+1` power of the maximal ideal,
when `d` is the discriminant order and `d^3 < 3*4^N`. It uses the actual
Kummer quartics and exact division in finite quotient rings. The loop
drops surplus digits at each step and omits the optional early return
when the duplication loss is zero. A finite search recovers the whole
fraction; no runtime bound or executable local-field representation is
asserted. The proof uses the shared Silverman formulas to bound
denominators, including the shallow additive case at depth three, then
transports the bound through an integral model change. The ordinary
affine pole order is still needed for the normalized local Néron height.
`numberField_localNeronHeight_eq_of_reconstructedFiniteTateCorrection`
feeds this local result directly into the existing number-field height
summand by base change, with no minimalizing change.

[LocalReduction/AffinePointCoordinates.lean](LocalReduction/AffinePointCoordinates.lean)
defines the topology from the affine equation locus with the identity
adjoined as the point at infinity.
[LocalReduction/FinitePlacePointTopology.lean](LocalReduction/FinitePlacePointTopology.lean)
proves that the formal parameter is an isometry on the identity disc.
[LocalReduction/FinitePlacePointCharts.lean](LocalReduction/FinitePlacePointCharts.lean)
identifies its range with the open unit ball of the completion and
compares the full metric topology with the affine-coordinate
compactification, including at points with singular reduction.
[LocalReduction/ProjectivePointChart.lean](LocalReduction/ProjectivePointChart.lean)
identifies the infinity neighborhood filter with the usual projective
coordinates $z=-x/y$, $w=-1/y$, on the chart containing the identity.
[Heights/LocalNeronFunction.lean](Heights/LocalNeronFunction.lean) proves the
duplication characterization of
[Silverman, C.18, Proposition 18.1(i)–(iii)](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=465)
over every completion of a number field, for every elliptic Weierstrass
equation, with no minimality assumption. Continuity away from the identity,
a finite logarithmic remainder there, and duplication at points with
nonzero double uniquely characterize the existing normalized height. The
remainder for this normalization is $-\log |\Delta|/12$. The existing
weighted all-place height sum can be evaluated using any family of local
functions satisfying these clauses. The alternate quasi-parallelogram
condition is treated in
[Heights/LocalNeronQuasiCharacterization.lean](Heights/LocalNeronQuasiCharacterization.lean).
[LocalReduction/CompactifiedAffineX.lean](LocalReduction/CompactifiedAffineX.lean)
controls the reciprocal x-coordinate through properness of the affine projection;
[LocalReduction/LocalPointArcs.lean](LocalReduction/LocalPointArcs.lean)
uses the ordinary projective chart to approach the exceptional points.
[Heights/LocalNeronDoubling.lean](Heights/LocalNeronDoubling.lean) proves doubling
is continuous there as well, and
[Heights/LocalNeronAnalytic.lean](Heights/LocalNeronAnalytic.lean) controls the
uniformly summable correction.
The finite-place compatibility interfaces
[Heights/LocalNeronHeightAnalytic.lean](Heights/LocalNeronHeightAnalytic.lean)
and [Heights/LocalNeronHeightUniqueness.lean](Heights/LocalNeronHeightUniqueness.lean)
use the proven metric comparison. Independently, the finite-place formal
parameter is an isometry onto the open unit ball, as recorded by the chart
modules above; those are geometric interfaces rather than height estimates.

[Heights/LocalNeronQuasiParallelogram.lean](Heights/LocalNeronQuasiParallelogram.lean)
proves the exact local quasi-parallelogram law (Silverman C.18.1(iii′)).
The genuine addition–subtraction lift, applied twice to a symmetric pair,
is homogeneous doubling in both factors. Comparing its even and odd orbits
gives the correction $-\log|x(P)-x(Q)|+\log|\Delta|/6$ for actual points
with $P,Q,P+Q,P-Q\ne O$.
[Heights/LocalNeronQuasiCharacterization.lean](Heights/LocalNeronQuasiCharacterization.lean)
proves that the same analytic regularity plus this law is equivalent to
the duplication characterization. The difference of candidates extends
continuously over the identity; along suitable translates or multiples of a
point its constant second difference vanishes by compact boundedness.
The result applies over every finite and infinite number-field completion,
without a model restriction. The equivalence lets the existing weighted
all-place height formula use the same functions through either characterization.
The archimedean formula (C.18.3(a)) and the component-index description
(C.18.3(c)) are separate. The finite-place formulas above use coordinates
rather than assigning a component number.

[Heights/RegulatorLattice.lean](Heights/RegulatorLattice.lean) proves the
square-index comparison for two same-rank lattices of points modulo torsion:
the regulator of the smaller lattice is the actual subgroup index squared
times the regulator of the larger lattice. The main statement needs only
independent generating families and the inclusion of their generated
lattices; it constructs the integer coordinate matrix and uses the same
independence hypothesis as the height positivity theorem. Equal lattices
therefore have the same regulator regardless of basis or of the torsion
representatives chosen. The proof uses the native height pairing and
Mathlib's determinant-index theorem.

References: [Silverman, *The Arithmetic of Elliptic Curves*, VIII.9](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=268)
and [Connell, *Elliptic Curve Handbook*, Proposition 3.5.2(d), p. 327](https://www.math.rug.nl/~top/ian.pdf).
This does not assert finite generation or the BSD leading-term formula.

## Quadratic extensions and regulators

[AffinePointBaseChange.lean](AffinePointBaseChange.lean) supplies the
existing native point-group map under base extension. The scalar
[relative Weil height comparison](../Arith/AlgHeight/NumberFieldExtension.lean)
is obtained by clearing denominators in Core's normalized-height
embedding invariance. The comparison,
[canonical height variable changes](Heights/VariableChange.lean) and
[canonical height base-field transport](Heights/Transport.lean) retain their
existing number-field BSD callers.

[QuadraticTwistPoints.lean](QuadraticTwistPoints.lean) identifies the
fixed and anti-fixed point images and proves that their full-image
quotient is annihilated by two. For specified nested lattices,
[Heights/QuadraticRegulator.lean](Heights/QuadraticRegulator.lean) gives the
exact regulator comparison. On each of the two orthogonal Gram blocks
the relative Néron–Tate pairing is multiplied by the extension degree
(two), giving the determinant factor 2^(r+n) for block sizes r and n.
Separately, passing from the joined lattice to the ambient lattice
divides its regulator by the square of the actual subgroup index.
See [Dokchitser–Evans–Wiersema, Lemma 36(2)–(3)](https://doi.org/10.1515/crelle-2020-0036)
for the relative pairing and index correction. This does not assert
finite generation or the BSD leading-term formula.

With the Mordell–Weil theorem,
[MordellWeil/QuadraticBaseChange.lean](MordellWeil/QuadraticBaseChange.lean)
turns these family-level statements into statements about the curves. Let
`L = K(√e)` be a quadratic extension of number fields, `W` an elliptic curve
over `K` with short model `y² = x³ + A x + B`, and
`Wᵉ : y² = x³ + e² A x + e³ B` its quadratic twist.

- `finrank_quadratic_baseChange`: `rank W(L) = rank W(K) + rank Wᵉ(K)`
  (Silverman, Exercise 10.16; related work: Kramer, *Arithmetic of elliptic
  curves upon quadratic extension*, Trans. Amer. Math. Soc. 264 (1981)).
- `mordellWeilRegulator_quadratic_baseChange`: with `ρ = rank W(L)`, there
  is `k ≤ ρ` such that `4^k · Reg(W/L) = 2^ρ · Reg(W/K) · Reg(Wᵉ/K)`. In the
  proof `2^k` is the index of the image of `W(K) ⊕ Wᵉ(K)` in `W(L)` modulo
  torsion; the statement records only the existence of `k`. The factor `2^ρ`
  comes from the relative normalization of the heights.
- `exists_quadraticTwist_baseChange`: every elliptic curve over `K` and
  every quadratic extension `L/K` admit such a model and such an `e`.

The actual quadratic Euler identity with a finite analytic-unit correction
and central-order additivity are proved in
[BSD/QuadraticAnalyticDescent.lean](BSD/QuadraticAnalyticDescent.lean). The
uncorrected equality at bad primes, the quadratic torsion and Tamagawa
comparisons, the full strong-BSD quotient, and the value of `k` are not
asserted here. The actual Sha splitting is in
[Selmer/ShaBaseChange.lean](Selmer/ShaBaseChange.lean).

## Agreed boundary for the modular side

The following paths give the shared organization for follow-up PRs;
they do not declare unfinished results in Lean.

- **ModularCurves/Gamma0Cusps.lean** will use Mathlib's cusp orbits for
  Gamma0 at positive integral level, in the existing real GL₂ action.
  Its classical target is the standard classification of cusp labels
  and the cusp-width formula.
- **ModularSymbols/** will use those same cusps and Mathlib's modular
  forms, not a second cusp or modular form model.
- **LFunction/** will use Mathlib's WeierstrassCurve.LSeries and
  cusp-form Mellin transforms. A continuation must agree with the
  original L-series on its half-plane of convergence. It must not use
  a raw evaluation of that series at the central point as a proxy.

The arithmetic and modular modules do not import one another to define
their basic objects. Both use Mathlib's Weierstrass model when a curve
appears. Later compatibility can use the existing Core places, adele,
and local/global arithmetic interfaces, and the Automorphic namespace
once available.

## Weight-two rational additive twists

[WeightTwoAdditiveTwist.lean](LFunction/WeightTwoAdditiveTwist.lean)
identifies the Mellin continuation of the rational additive twist of a
Mathlib weight-two cusp form and proves equality to its phased Fourier
Dirichlet series on the certified range `Re(s) > 2`. The vertical limit
of the normalized primitive at each rational point is the central
value of the corresponding twist times the strict width, which is one
on Gamma0. The completed additive twist at `a/c` satisfies the
functional equation with the slashed form at `-d/c`, with the
explicit denominator factor and weight-two sign. For an integral Γ₀(N)
cusp representative, the companion is on the existing real cusp
coordinate, with its Fourier expansion measured using the proven cusp
width. The shift uses the same slash-translation identity as Core's
Weil converse theorem. No modularity,
algebraic period, or p-adic comparison is assumed or asserted.

## Rational local Euler factors

[LocalMinimalPolynomials.lean](LFunction/LocalMinimalPolynomials.lean)
proves invariance of the local polynomial under changes of minimal
Weierstrass coordinates. [RationalEuler.lean](LFunction/RationalEuler.lean)
transports the polynomial, power series and Euler factor under compatible
DVR equivalences. For a rational elliptic curve it identifies the
finite-place Euler factor with the corresponding p-adic factor.

These are the unconditional theorems previously proved in
`SprungChromaticConjectures.EllipticModularLFunctionBridge`. The existing
Sprung coefficient comparison now imports these results. The global
coefficient construction stays with that caller. Its modular-form matching
hypothesis, signed interpolation and nonvanishing conclusions stay
problem-local. No analytic continuation or modularity claim is added.

Before the extraction, importing just the local transport theorem required
the entire Sprung bridge and its five Sprung dependency modules, including
`CuspFormSignedExistence` and its signed-interpolation prerequisites. The
Core entry point now has one repository dependency,
`LocalMinimalPolynomials`, and no Sprung dependencies. The existing
coefficient proof still uses these theorems, but changes to signed
interpolation no longer invalidate their separate Lean modules.

### Smooth reduction mass

[LocalEulerMass.lean](LFunction/LocalEulerMass.lean) identifies the local
Euler polynomial evaluated at the inverse residue cardinality with the
number of nonsingular points of the actual reduced minimal curve divided
by that cardinality. The theorem covers every finite residue field and
all four reduction types. This is the geometric factor in the normalized
local Tamagawa measure, separate from the index of the nonsingular
reduction subgroup in the local point group.

### Rational Euler-product coefficients

`LFunction/RationalEulerCoefficients.lean` consolidates the existing
multiplicativity and prime-power coefficient identity for Mathlib's
`WeierstrassCurve.LFunction`, using the canonical p-adic factor proved
in `LFunction.RationalEuler`. The original Sprung definition
`EulerBounds.globalCoeff` and theorem `WeierstrassSigned.local_product`
remain in `SprungChromaticConjectures/EllipticModularLFunctionBridge.lean`;
the latter now invokes these two Core results. The shared p-adic
integer residue cardinality used by both this bridge and the existing
Sprung Hasse inequality is transported from `Core.NumberTheory.Arith.Local.card_res_qp`
via the canonical `equivZp`. Finiteness of the set of places
with bounded residue-field size is obtained from Mathlib's
Northcott instance for absolute ideal norms, via the quotient equivalence
induced by `𝓞 ℚ ≃+* ℤ`.

These coefficient results are unconditional and import no Sprung module.
They do not provide analytic continuation or assume equality to the
Fourier coefficients of a modular form; that hypothesis remains with
signed interpolation.

### Real gauge measure and the real period

[Archimedean/RealGauge.lean](Archimedean/RealGauge.lean) constructs the measure
of the absolute invariant differential on the native real point group,
using the coordinate Borel space also used by the finite-place comparison.
The two sign charts have density `1/√(Ψ₂Sq(x))` and together give exactly
the usual real-period integral. The actual affine addition formulas
give the signed Jacobian in each chart. The resulting Borel measure has
no atoms and is invariant under every translation.

[Archimedean/RealGaugeFinite.lean](Archimedean/RealGaugeFinite.lean) proves
positive finite mass. The density is locally dominated by an inverse
square root at simple real roots and by an inverse three-halves power
at positive infinity. The existing rational real period
`UniversalBsdRegulatorAndPeriods.realPeriod` agrees with the total mass
after real base change in
[RealGaugeComparison.lean](../../../Results/UniversalBsdRegulatorAndPeriods/RealGaugeComparison.lean). The differential is attached to the chosen
equation; the mass is the BSD real factor when it is a Néron differential,
for example for a global minimal model over the rationals.

[Archimedean/RealPointHaar.lean](Archimedean/RealPointHaar.lean)
makes the original real Weierstrass point group a compact Hausdorff
topological group in its affine one-point compactification, identifies
its Borel structure with the existing coordinate Borel structure, and
shows that the differential measure is Haar. Addition is continuous
also at the identity and at inverse pairs, including the vertical
tangents at two-torsion. The normalized measure is the unique
translation-invariant probability. After rational real base change,
`realGaugeMeasure_eq_realPeriod_smul_probability` identifies the original
measure with that probability scaled by the real period. This follows
the real-group and invariant-differential descriptions in
[Husemöller, §7](https://people.math.rochester.edu/faculty/doug/otherpapers/Husemoller.pdf#page=42)
and [Conrad, §6](https://math.stanford.edu/~conrad/BSDseminar/Notes/L3.pdf#page=19);
no analytic uniformization or global BSD identity is required.

### Complex gauge measure and the complex period

[Archimedean/ComplexGaugeHaar.lean](Archimedean/ComplexGaugeHaar.lean)
gives the classical local Haar measure on the native complex Weierstrass
point group, in its existing compactification topology and Borel space.
The two square-root cuts cover the regular abscissas, with finite null
exceptions at branched or vertical fibres. On each measurable piece the
real Jacobian of the native holomorphic translation cancels the
invariant-differential density. The common signed secant derivative
is shared with the real measure in
[InvariantDifferentialChord.lean](Archimedean/InvariantDifferentialChord.lean).

The mass is positive and finite, and is exactly
`4 * ∫ x : ℂ, ‖W.Ψ₂Sq.eval x‖⁻¹` in ordinary planar Lebesgue measure.
The factor is two for the complex normalization and two for the actual
affine sheets. Mathlib's `Complex.volume_preserving_equiv_real_prod`
identifies the ambient measure with real planar Lebesgue measure.
The public `complexGaugeMeasure_apply` gives the value on every
native Borel set by the two measurable sheet preimages.
[Conrad, §6](https://math.stanford.edu/~conrad/BSDseminar/Notes/L3.pdf#page=19)
specifies this `|ω ∧ ω̄|` normalization. Dokchitser--Dokchitser's convention
has a further factor of two at each complex place; it is not used here.
The scalar formulas in
[NumberFieldBsdRegulatorAndPeriods](../../../Results/NumberFieldBsdRegulatorAndPeriods/ComplexGaugeComparison.lean)
and [CyclicCubicTwoPartBsd](../../../Results/CyclicCubicTwoPartBsd/ArchimedeanGaugeComparison.lean)
are identified with the actual measure's mass in their own packages.
The
[Formal Conjectures scalar complex period](https://google-deepmind.github.io/formal-conjectures/src/FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod/)
uses the same integral without constructing the point-group Haar
measure. This is a local measure identity, not complex uniformization
or a global BSD identity.

### Adelic Tamagawa gauge and volume

[Adelic/NativePoints.lean](Adelic/NativePoints.lean) uses the native
Weierstrass point group over each actual number-field completion, with
the ordinary compact topology, and takes their topological product.
[Adelic/FiniteChoice.lean](Adelic/FiniteChoice.lean) proves that the
finite chart normalization and the choice of minimal equation give the
same corrected Haar measure. The identity formal disk has mass one
divided by the residue cardinality before Euler correction.

[Adelic/ProductGauge.lean](Adelic/ProductGauge.lean) gives the product
of the Euler-corrected local gauges, including its Haar property and
finite-coordinate box formula. The real and complex factors are the
existing differential gauges transported to the completions. Almost
all finite factors have mass one: the ordinary integral model has
good reduction and unit discriminant there. At the remaining finite
places the exact mass is the smooth-reduction index times the inverse
local modulus of the minimalizing coefficient. The modulus uses the
local degree, since the field norm extends the rational p-adic norm.

The normalized volume is the archimedean product times the product
of finite smooth-reduction indices and the product of local
differential scales, divided by the square root of the absolute
number-field discriminant. This is the minimal-Weierstrass form of
[Conrad, §6, (6.1)–(6.3)](https://math.stanford.edu/~conrad/BSDseminar/Notes/L3.pdf#page=19):
the discriminant factor is the classical normalization. Its identification
with the actual additive quotient covolume is proved below in
Adelic/HaarNormalization.lean.
[Adelic/DifferentialScaling.lean](Adelic/DifferentialScaling.lean)
proves that any nonzero global scalar multiple of the fixed invariant
differential gives the same normalized measure by the product formula.
[AdelicGaugeVolume.lean](../../../Results/CyclicCubicTwoPartBsd/AdelicGaugeVolume.lean)
identifies the archimedean factors with the existing BSD scalar
periods. The theorem does not identify schematic Néron component
groups, compare the functor of points over the adele ring, or assert
the conjectural BSD formula.

[LocalReduction/TamagawaIndex.lean](LocalReduction/TamagawaIndex.lean)
contains the classical smooth-reduction subgroup and Tamagawa indices for
Mathlib's adic completions. The cyclic-cubic BSD package re-exports these
definitions. [Adelic/AdicTamagawaVolume.lean](Adelic/AdicTamagawaVolume.lean)
identifies the actual native indices with the adic ones and proves the volume
formula with their finite product. The comparison uses the normed and adic
completion equivalence moved to Core from the cyclic-cubic development.

[Archimedean/PeriodScaling.lean](Archimedean/PeriodScaling.lean)
is the shared scaling proof for the real and complex completed-square
integrals used by the gauge masses and the existing scalar period APIs.
[Adelic/DifferentialIdeal.lean](Adelic/DifferentialIdeal.lean) realizes
the product of the finite differential scales as the absolute norm of
the fractional ideal of minimal invariant differentials, on the
existing idèle and ideal types. Its primewise exponent is independent
of the chosen local minimalizing change. Its principal-ideal transformation
does not assume an integral or minimal global equation.
[Adelic/ModelChange.lean](Adelic/ModelChange.lean) proves actual
pushforward equality of the corrected local Haar measures up to the
normalized differential modulus, and exact global equality of the
adelic Tamagawa measures under the induced point-group equivalence.
These are the elliptic model-independence assertions of Tate's
coordinate change and Conrad's volume normalization, not an
invariance claim under arbitrary isogenies.

[Adelic/HaarNormalization.lean](Adelic/HaarNormalization.lean) establishes
Conrad's (6.2) for the actual elliptic point groups under arbitrary
compatible local and ambient additive Haar choices. The corrected
product gauge divided by the counting-compatible additive quotient mass
always gives the existing Tamagawa measure, as equality of measures.
The additive quotient and product choices use
[Arith/Thesis/AdditiveCovolume.lean](../Arith/Thesis/AdditiveCovolume.lean)
and [Arith/Thesis/AdditiveHaarChoice.lean](../Arith/Thesis/AdditiveHaarChoice.lean).
The self-dual quotient has mass one; the finite-unit-normalized quotient
has mass the square root of the absolute discriminant.
[Adelic/ArchimedeanHaarCalibration.lean](Adelic/ArchimedeanHaarCalibration.lean)
and [Adelic/FiniteHaarCalibration.lean](Adelic/FiniteHaarCalibration.lean)
identify the arbitrarily normalized gauges in the genuine real, complex
and finite-place charts. The local trace conductor and finite mass are
computed from the codifferent in
[Arith/Thesis/CodifferentHaar.lean](../Arith/Thesis/CodifferentHaar.lean).
No general abelian-variety or Weil-restriction formula is asserted.

The downstream [AdelicTamagawaComparison.lean](../../../Results/CyclicCubicTwoPartBsd/AdelicTamagawaComparison.lean)
expresses those archimedean factors in the existing BSD period convention.
The correction there is written as a product of local scales. The
Core fractional-ideal formula above identifies that same product
with the absolute norm of the minimal differential ideal; it equals
one when a globally minimal equation is given.

### Gauge measure on the smooth specialization locus

[LocalReduction/InfinityChart.lean](LocalReduction/InfinityChart.lean) proves
the formal residue chart and its differential on the native points.
[LocalReduction/SmoothSpecialization.lean](LocalReduction/SmoothSpecialization.lean)
constructs the actual specialization map onto the smooth points of the
minimal reduction. Its two finite charts use the existing Core simple-root
Hensel lifting and uniqueness; the non-monic infinity equation is handled
by the formal disk contraction.
[LocalReduction/GaugeMeasure.lean](LocalReduction/GaugeMeasure.lean)
uses the charts to transport normalized additive Haar to that domain. On
every measurable chart subset, the measure of its image is the integral
of the invariant differential density in those coordinates. Each smooth
specialization fiber has mass $1/q$ and the total mass is the existing
local Euler polynomial at $1/q$, for every reduction type.

[LocalReduction/AffineChartTransition.lean](LocalReduction/AffineChartTransition.lean)
proves that the two affine chart choices, where both partial derivatives
are units, are isometric and preserve the normalized additive measures
on the parameter disks.

[LocalReduction/PadicGaugeMeasure.lean](LocalReduction/PadicGaugeMeasure.lean)
specializes the construction to Mathlib’s p-adic field and its integer
ring; the residue cardinality there is $p$.

The gauge module uses the measurable structure transported from the residue
atlas. For the comparison with the independently constructed ambient
Borel structure and the invariant measure formula in terms of the genuine
Tamagawa subgroup index over `ℚ_[p]`, see
[Native translations and the local Haar comparison](#native-translations-and-the-local-haar-comparison).

## Finite-character interpolation of the ordinary symbol measure

**LFunction/OrdinaryCharacterInterpolation.lean** evaluates the native
measure on all Mathlib Dirichlet characters of positive p-power level,
independently of the chosen residue depth. At exact conductor p^k > 1
the moment is the finite sum of the original modular symbols against the
primitive character, multiplied by the inverse unit root to the k-th power.
At conductor one, one tests on the units, obtaining the two unit-root
factors. Comparison with complex L-values requires algebraic period
normalization. See [Pollack, §2.12](https://swc-math.github.io/aws/2011/2011PollackNotes.pdf#page=13)
and [Pollack–Weston, Proposition 2.3](https://math.bu.edu/people/rpollack/Papers/Mazur-Tate_elements_of_modular_forms.pdf#page=8).

Over an algebraic closure of the p-adic field, native finite character
orthogonality recovers every cylinder on the units from its character
moments. Thus the measure supported on the units is uniquely determined
by the symbolic interpolation identities, without fixing any cylinder
masses in its uniqueness statement. See
[Pollack–Stevens, §6.2](https://math.bu.edu/people/rpollack/Papers/Overconvergent_modular_symbols_and_padic_Lfunctions.pdf) for the classical uniqueness context.

## Forward primitive Dirichlet twists

**LFunction/WeightTwoPrimitiveTwist.lean** constructs the existing
`WeilConverse.PairedTwists` data directly from a native weight-two cusp form
on Gamma0(N) and its normalized Fricke companion. At all primitive character
conductors coprime to N it supplies entire completions, vertical-strip
bounds and the exact Gauss-sum root factor. The explicitly certified
series range is `Re(s) > 2` in `normalizedCompletion_eq_dirichletCompletion`;
`normalizedCompletion_functionalEquation` states the exact reflection
without unpacking `PairedTwists`. The scale `N*q²` in that reflection
does not assert a least conductor. The weighted reflection works for
arbitrary characters prime to the level; dividing by the Gauss sum
to normalize the series uses primitivity. The proof reuses the
determinant-one Fricke factorization and the completed rational additive twists.

## Cyclotomic Mellin power series

[CyclotomicCoordinate.lean](LFunction/CyclotomicCoordinate.lean) proves the
classical principal-unit coordinate $x \mapsto \gamma^x$, with
$\gamma = 1 + p$ at odd primes and $\gamma = 5$ at $p = 2$.
It uses Mathlib's continuous additive character and lifting-the-exponent
valuations to show that the normalized coordinate is a self-isometry of the
compact $p$-adic integers and hence surjective, giving the topological group
isomorphism (`bijective_principalHom`, `principalMulEquiv`,
`principalHomeomorph`) and topological generation
(`generator_topologically_generates`), not just dense generation at each fixed
conductor. Continuous additive-character evaluation uses Mathlib's Amice
transform with convergence of the actual series (`hasSum_amiceTransform_character`).

[UnitsMellin.lean](LFunction/UnitsMellin.lean) translates the coordinate to
each finite unit coset in $(\mathbb{Z}/p^{\mathrm{depth}(p)}\mathbb{Z})^\times$
(`residueHomeomorph`) and proves the Iwasawa power-series
expression for the integral of an arbitrary continuous multiplicative character
$\kappa : \mathbb{Z}_p^\times \to R$ against an intrinsic Mathlib measure
$\mu \in D(\mathbb{Z}_p^\times, R)$ over a complete nonarchimedean normed
$\mathbb{Z}_p$-algebra $R$ (`hasSum_residueAmice`, `mellin_eq_sum_residueAmice`):
for each residue representative $\widehat{a}$, the Amice power series of the
transported measure `residueMeasure` is evaluated at $\kappa(\gamma) - 1$ and
weighted by $\kappa(\widehat{a})$ before summing over the finite residue unit
group. See Serre, *A Course in Arithmetic*, Ch. II, §3.2, Proposition 8;
Washington, *Introduction to Cyclotomic Fields*, §§5.1, 7.1, 12.1–12.2 (Theorem 12.4); Amice (1964)
and Colmez, *Astérisque* 330 (2010), §II.2; and Mazur–Tate–Teitelbaum,
*Invent. Math.* 84 (1986), §§I.11–I.13. This does not identify an algebraically
normalized period or compare a $p$-adic moment with a complex special value.

## Complex periods of weight-two cusp forms

[WeightTwoComplexPeriods.lean](LFunction/WeightTwoComplexPeriods.lean)
constructs the unique integral-symbol functional of a native weight-two
cusp form at each positive Gamma0 level. On an oriented edge it is the
difference of the endpoint periods; from infinity to a finite rational
cusp it gives the analytically continued additive L-value at one. The map
is complex-linear and injective. The proof uses the Mathlib constancy
theorem for weight-zero modular forms when all endpoint periods vanish.
The source of the functional is the existing integral coinvariant module,
not a torsion-free replacement.

[WeightTwoPrimitiveTransport.lean](LFunction/WeightTwoPrimitiveTransport.lean)
shares the primitive-transport calculation with the existing Sprung proof.
The ordinary p-adic modules use the same rational cusp embedding. No
algebraic period comparison, modularity, or p-adic interpolation of
complex values is asserted here.

### Unramified Hecke action and complex periods

[WeightTwoHeckePeriods.lean](LFunction/WeightTwoHeckePeriods.lean)
constructs the classical `T_n` on Mathlib weight-two cusp forms for
every `n > 0` coprime to the positive Gamma0 level. It uses exactly the
same normalized Hermite representatives as the integral modular-symbol
operator. The complex period map intertwines the cusp-form action with
precomposition on the integral symbols. In particular this compares the
two actions on every rational oriented edge with its analytically
continued endpoint values, not just on formal or approximate integrals.

By injectivity it also identifies the native cusp-form product
`T_m T_n = ∑_{d ∣ gcd(m,n)} d T_{mn/d²}`, including the identity
operator and commutativity, without repeating the integral-symbol
double-coset proof. The classical references are
[Stein, Theorem 1.42](https://www.wstein.org/books/modform/modform/modular_symbols.html)
for period equivariance and
[Voight, Proposition 40.5.10](https://jvoight.github.io/quat-book.pdf)
for the multiplication formula. The ramified operator and algebraic
period normalization are not part of this result.

### Positive-determinant rational period covariance and Fricke compatibility

[WeightTwoCuspTransport.lean](LFunction/WeightTwoCuspTransport.lean) proves
change-of-variables covariance (`cuspPeriodValue_rationalTranslate`,
`cuspPeriodValue_diff_rationalTranslate`) for the weight-two period pairing
under every rational matrix in $\mathrm{GL}_2^+(\mathbb{Q})$, including
nonsquare determinants (Stein, *Modular Forms: A Computational Approach*,
Proposition 1.38).
[WeightTwoFrickePeriods.lean](LFunction/WeightTwoFrickePeriods.lean) applies
this to the Fricke matrix $W_N$ to intertwine the analytic Fricke companion
`frickeMate` with the integral modular-symbol involution `weightTwoFricke`
(`complexPeriodSymbol_frickeMate`), yielding eigenvalue equivalence
(`complexPeriodSymbol_fricke_eigenvalue_iff`) and `frickeMate_frickeMate`
via period injectivity.

### Classical weight-two p-stabilization

[WeightTwoPStabilization.lean](LFunction/WeightTwoPStabilization.lean)
uses the native weight-two cusp forms at levels N and Np. The second
degeneracy map is `f ↦ p f(pz)` in the weight-two differential
normalization. The ramified `U_p` uses exactly the p
upper-triangular prime representatives. If `T_p f = a f` and
`α² − aα + p = 0`, then `f_α = f − α⁻¹ p f(pz)` is
nonzero when `f` is nonzero, satisfies `U_p f_α = α f_α`,
and keeps the Hecke eigenvalues away from the raised level. The sparse
q-expansion formula includes preservation of the first coefficient.

For every rational r its additive central value is the original value at r
minus `α⁻¹` times the original value at pr. The matching integral
modular-symbol evaluation and p-fold distribution relation are proved with
the same rational cusp action. This is the classical construction in
[Pollack, §§3.7 and 5.1](https://swc-math.github.io/aws/2011/2011PollackNotes.pdf).
It identifies the complex analogue of the correction in
[OrdinarySymbolMeasure.lean](LFunction/OrdinarySymbolMeasure.lean), not a
comparison between complex numbers and the p-adic measure. Algebraic period
normalization remains separate.

## Mazur–Tate elements over the full finite unit groups

[MazurTateElements.lean](LFunction/MazurTateElements.lean) uses the native
group ring over the units of the residue ring modulo each power of p.
For a weight-two integral eigensymbol its coefficient at a unit is the
symbol from infinity to the corresponding rational cusp. Projection
sums coefficients over a reduction fiber. Corestriction pulls coefficients
back, equivalently sending each basis unit to the sum of its lifts.

At an unramified prime, projection of the higher theta element equals the
Hecke eigenvalue times the middle theta element minus corestriction of
the lower theta element. This is the weight-two case of
[Pollack–Weston, Proposition 2.5](https://math.bu.edu/people/rpollack/Papers/Mazur-Tate_elements_of_modular_forms.pdf#page=8)
before decomposition into tame characters. No ordinarity is needed for
this relation. Both the prime p = 2 and the n = 0 relation with lower
conductor one are extensions of the cited statement proved here. The
finite norm uses the same rational cusp reduction as character interpolation
and the same finite Hecke digit sum as the ordinary measure. We use the reverse
overall orientation for symbols, which leaves the relation unchanged.

The bottom projection has the factor a_p − 2 and a fiber of size p − 1.
Unit-root stabilization is compatible at every positive conductor, gives
the two trivial-character Euler factors at the bottom, and recovers
exactly the cylinder masses of the existing ordinary-symbol measure on
the units. This is a comparison of a finite group ring and a p-adic
measure of the same eigensymbol. There is no comparison to complex
periods or claim about a Selmer group.

### Fricke functional equation

[ModularSymbols/Fricke.lean](ModularSymbols/Fricke.lean) descends the
integral matrix $W_N = \left(\begin{smallmatrix}0&-1\\N&0\end{smallmatrix}\right)$
to an involution on the same weight-two cusp-divisor coinvariants.
The primitive-twist module and the two existing Sprung reciprocity arguments
share its integral determinant-one witness, residue lift, and reciprocal
residue unit.

For every positive conductor $m$ coprime to the positive level $N$,
[LFunction/MazurTateFricke.lean](LFunction/MazurTateFricke.lean) identifies
the transformed edge as the negative of the edge at the reciprocal
residue $(-Nu)^{-1}$. On the full finite group ring this gives
$\Theta_m(\varphi\circ W_N)=-[(-N)^{-1}]\iota(\Theta_m(\varphi))$,
where $\iota$ inverts group elements. It holds for every integral
symbol functional over any commutative coefficient ring. The same
identity holds for each member of the unit-root stabilized family,
since reciprocal residues commute with reduction. The classical
comparison is [Ota, §2.3, (2.4) and Proposition 2.5](https://numdam.org/item/10.5802/aif.3557.pdf#page=10).
There is no comparison between complex and p-adic periods or claim
about the rank of a Selmer group.

### General-conductor norm laws, Birch interpolation, and analytic character reduction

[ModularSymbols/RamifiedHecke.lean](ModularSymbols/RamifiedHecke.lean)
constructs the integral ramified Hecke operator `weightTwoUp` ($U_p$, $p \mid N$)
on `WeightTwoSymbols (Gamma0Projective N)` and
[LFunction/WeightTwoPStabilization.lean](LFunction/WeightTwoPStabilization.lean)
intertwines it with the analytic `cuspFormUp` under `complexPeriodMap`
(`complexPeriodMap_cuspFormUp`).
[LFunction/MazurTateConductorNorms.lean](LFunction/MazurTateConductorNorms.lean)
extends the Mazur–Tate norm laws from prime powers to arbitrary positive
conductors $m \mid M$ at both good primes (`projectTheta_good_coprimeConductor`,
`projectTheta_good_dvdConductor`) and ramified primes
(`projectTheta_ramified_coprimeConductor`, `projectTheta_ramified_dvdConductor`)
without requiring an eigenrelation (Mazur–Tate 1987, §1.2; Ota 2018,
Proposition 2.2(1)).
[LFunction/MazurTateBirch.lean](LFunction/MazurTateBirch.lean) proves Birch's
complex interpolation formula (`complexCharacterEvaluation_thetaAtConductor_eq_gauss_mul`)
relating primitive character evaluations of `thetaAtConductor` to Gauss sums and
central twisted completed $L$-values (Mazur–Tate–Teitelbaum 1986, §I.8 (8.6)).
[LFunction/MazurTateCharacterFunctorial.lean](LFunction/MazurTateCharacterFunctorial.lean),
[LFunction/MazurTateImprimitive.lean](LFunction/MazurTateImprimitive.lean),
[LFunction/MazurTatePrimitiveReduction.lean](LFunction/MazurTatePrimitiveReduction.lean),
and [LFunction/MazurTateAnalyticReduction.lean](LFunction/MazurTateAnalyticReduction.lean)
combine these norm laws and Birch's formula to reduce every finite (possibly
imprimitive) Dirichlet character evaluation of a weight-two cusp form's
Mazur–Tate element through a uniform operator in the analytic prime Hecke
algebra to a primitive inverse twist at the character's conductor
(`exists_symbolPrimeAlgebra_reduce_to_conductor`,
`complexCharacterEvaluation_theta_eq_primitive_twist_of_analytic_transform`).

### Augmentation-filtration parity

[LFunction/MazurTateParity.lean](LFunction/MazurTateParity.lean) uses the
kernel of the usual augmentation of Mathlib's group algebra as the
augmentation ideal $I$. Inversion acts on $I^j/I^{j+1}$ by $(-1)^j$,
and multiplication by a basis unit acts as the identity. If 2 is
invertible and the symbol has Fricke eigenvalue $(-1)^j$, the theta
element in $I^j$ has zero image in this layer, because its functional
equation has the opposite sign. This applies to arbitrary abelian
group quotients, with the filtration hypothesis on the image, and to
the stabilized elements at every positive level. It is the algebraic
step in [Ota, §7.2](https://numdam.org/item/10.5802/aif.3557.pdf#page=45),
not a Selmer rank or parity theorem.

## Primary elliptic Selmer comparison

[Selmer/Primary.lean](Selmer/Primary.lean) is the single import for native
continuous cohomology and the all-place p-primary Selmer comparison. It
identifies the genuine filtered limits and proves the p-primary Kummer,
Selmer, and Sha exact sequence, with the rational term presented as the
direct limit of actual rational point quotients.
[Selmer/Control.lean](Selmer/Control.lean) proves the finite-layer Galois
control theorem for `pointPrimarySelmer` across any finite Galois extension of
Core number fields (unconditional kernel and cokernel finiteness, vanishing of
local obstructions outside the finite exceptional set, and `p`-group
injectivity/bijectivity criteria). See [the scope and
references](Selmer/README.md).


## Native translations and the local Haar comparison

[LocalReduction/AffineTranslation.lean](LocalReduction/AffineTranslation.lean)
uses Mathlib's secant addition on actual Weierstrass points. In the invariant
infinity coordinate, translation by an integral affine point reaches the
entire free coordinate residue disk and preserves distances in either
unit-Jacobian direction. The proof factors the secant poles through a
denominator with unit norm, so it works in residue characteristics 2 and 3.

[LocalReduction/FormalDiscSubgroup.lean](LocalReduction/FormalDiscSubgroup.lean)
constructs the actual identity reduction subgroup, with translation isometric
in the native parameter for every prime. The auxiliary affine point is taken
in the completed algebraic closure, so the proof also covers curves with no
smooth affine point over the original residue field.
[LocalReduction/SmoothReductionGroup.lean](LocalReduction/SmoothReductionGroup.lean)
proves additivity of the native specialization relation and constructs the
actual smooth reduction subgroup.
[LocalReduction/FormalDiscFiniteIndex.lean](LocalReduction/FormalDiscFiniteIndex.lean)
proves finiteness of the quotient by the identity residue subgroup using the
compact integral affine locus, including lifts of singular special points.
[LocalReduction/ShortFinitePlaceFormalDisk.lean](LocalReduction/ShortFinitePlaceFormalDisk.lean)
specializes the ultrametric formal-disc addition theorem to actual global
short Weierstrass points at a number-field finite place. It provides their
formal-disc subgroup and positive-multiple clearing at every finite place via
the native completion's finite quotient, including simultaneous clearing at
the finitely many bad places.
[LocalReduction/FormalDiscTorsion.lean](LocalReduction/FormalDiscTorsion.lean)
proves that the formal parameter is additive to first order on the identity
residue disc of an integral equation over a complete field, given an integral
affine point over that field with a unit partial derivative. Over a complete
algebraically closed field of characteristic zero such a point exists, and the
disc has no nonzero point killed by an integer of norm one (Silverman,
Proposition IV.3.2(b)). Under good reduction, an isometric automorphism `g`
that fixes the coefficients and acts trivially on the residue field fixes
every point `P` with `m • (g P - P) = 0`, and in particular every point killed
by `m`, for such an integer `m` (Silverman, Propositions VII.3.1 and VII.4.1).
The base field of this statement need not be complete, but it must embed
isometrically into a complete algebraically closed field of characteristic
zero.

[LocalReduction/TamagawaHaar.lean](LocalReduction/TamagawaHaar.lean) equips
the native affine Weierstrass chart and its complement at infinity with
their ambient Borel structure. It proves measurability of native
translations and identifies the measurable smooth residue atlas with
the induced ambient measurable subspace.
[LocalReduction/FinitePlacePointTopology.lean](LocalReduction/FinitePlacePointTopology.lean)
uses the norm of the formal parameter at the identity to give the actual
point group at each finite completion a compact group metric. Its Borel
structure agrees with the affine-coordinate Borel structure above.

[LocalReduction/TamagawaMeasureComparison.lean](LocalReduction/TamagawaMeasureComparison.lean)
proves the minimal Weierstrass gauge-volume formula of
[Morgan, *BSD and L-functions*, Lemma 1.5](https://amorgan516.github.io/files/pdfs/trieste_notes/trieste_lecture_notes.pdf#page=5)
and [(2.6)](https://amorgan516.github.io/files/pdfs/trieste_notes/trieste_lecture_notes.pdf#page=13).
For a chosen minimal model over any finite completion $K_v$ of any
number field, let $q$ be the actual residue-field cardinality and
$c_v=[E(K_v):E_0(K_v)]$ the positive index of the actual smooth reduction
subgroup. The theorem gives an additive Haar measure for the compact
formal-parameter metric, with $\mu(E_1(K_v))=1/q$, restriction to the existing smooth gauge,
and $\mu(E(K_v))=c_v P_v(1/q)$ for the existing local Euler polynomial
$P_v$. Isometric residue-chart transport gives invariance on the smooth
subgroup, and the finite coset partition extends it to the whole group.
The same proof supplies the existing rational $p$-adic interface.
The Haar theorem compares Borel structures. The independent comparison
of topologies uses the affine-coordinate compactification above. [Tate, Bourbaki exposé 306,
§1 (1.4)](https://www.numdam.org/article/SB_1964-1966__9__415_0.pdf#page=4)
instead counts the whole special fiber of the Néron model. We do not formalize
that component-group comparison, an index algorithm, or the global BSD formula.

[LocalReduction/LangTheorem.lean](LocalReduction/LangTheorem.lean) proves
Lang's theorem (`langPointEndo_surjective`: surjectivity of `Frob_q - id` on
geometric points of an elliptic Weierstrass curve over any finite field `k`,
following Lang, *Amer. J. Math.* 78 (1956), Corollary to Theorem 1), together
with the resulting vanishing of `H¹(Gal(L/k), W(L))` (`frobCyclicH1_subsingleton`,
`finiteFieldPointH1_subsingleton`) and surjectivity of the Galois point trace
(`finiteFieldPointTrace_surjective`) for every finite Galois extension `L / k`
of finite fields, sharing `nativeAffinePointFinite` from
[LocalReduction/FiniteFieldPoints.lean](LocalReduction/FiniteFieldPoints.lean)
with `LocalReduction/GaugeMeasure.lean`.

[LocalReduction/PrimeToPDivisibility.lean](LocalReduction/PrimeToPDivisibility.lean)
proves first-order ultrametric Newton divisibility on the native formal
identity disc (`nativeFormalDisc_exists_nsmul_of_norm_lt_sq`,
`nativeFormalDiscMulEquiv_of_algClosed`, `placeNativeFormalDiscMulEquiv`:
multiplication by `n` is an additive automorphism of `E₁(K_v)` whenever the
residue characteristic does not divide `n`, Silverman Propositions IV.2.3,
IV.3.2(b), and VII.2.2), finiteness of `[W(K_v) : n W(K_v)]` at every finite
completion for `n ≠ 0` (`place_finite_quotient_nsmul`), unconditional
finiteness of `H¹(Gal(L_w / K_v), W(L_w))` at every finite or archimedean
place of a finite Galois extension of number fields
(`finite_localCompletionH1`), vanishing of odd-order archimedean local `H¹`
torsion (`archimedean_localCompletionH1_odd_torsion_eq_zero`), and vanishing
of `p`-primary torsion in `H¹(Gal(L_w / K_v), W(L_w))` at every unramified
finite place of residue characteristic prime to `p` where the given Weierstrass
equation has integral coefficients and unit discriminant (`integralGoodModelAt`;
`unramifiedGoodReduction_localCompletionH1_primaryTorsion_eq_zero`, Mazur,
*Invent. Math.* 18 (1972), Proposition 4.3 and Corollary 4.4; Milne,
*Arithmetic Duality Theorems*, Proposition I.3.8).

## Characteristic-free Hasse bound and number-field Hasse–Weil L-series

[LocalReduction/HasseBound.lean](LocalReduction/HasseBound.lean) proves Hasse's
theorem (`hasse_bound_finiteField`) on the Frobenius trace of an elliptic
Weierstrass curve over any finite field $F$, including characteristics $2$ and
$3$:
`((Nat.card F : ℤ) + 1 - (Nat.card W₀.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (Nat.card F : ℤ)`.
The proof works directly on Mathlib's `WeierstrassCurve` via the
characteristic-free projective $F[X]$ height parallelogram law on
$\sigma$-anti-invariant function-field points, following H. Hasse, *Zur Theorie
der abstrakten elliptischen Funktionenkörper. I–III*, J. Reine Angew. Math.
175 (1936), 55–62, 69–88, 193–208, and J. H. Silverman, *The Arithmetic of
Elliptic Curves*, 2nd ed., GTM 106, Ch. V, Theorem 1.1. It also derives
`four_mul_prime_ne_sq` and the strict prime-field bound
`hasse_bound_primeField_strict` ($a_p^2 < 4 p$).

[LFunction/HasseWeilLSeries.lean](LFunction/HasseWeilLSeries.lean) builds the
unconditional local and global Hasse–Weil $L$-series theory for an arbitrary
Weierstrass curve `W : WeierstrassCurve K` over any number field $K$, directly
on Mathlib's `WeierstrassCurve.LFunction` and `WeierstrassCurve.LSeries`
(Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Ch. V,
Theorem 1.1 and Appendix C, §16; Serre, *Facteurs locaux des fonctions zêta des
variétés algébriques*, Séminaire Delange–Pisot–Poitou 1969/70, Exp. 19). It establishes:
- canonical residue-field identification
  `(A ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)`
  (`adicCompletionResidueFieldEquiv`, `adicCompletionResidueFieldEquiv_mk`),
  residue cardinality `card_residueField_adicCompletionIntegers_eq_absNorm`, and
  the `Northcott` property (`northcott_card_residueField_adicCompletionIntegers`);
- uniform local DVR Euler power-series coefficient bounds
  `abs_localPowerSeries_coeff_le` across good, multiplicative, and additive
  reduction, with Hasse-disk convergence and non-vanishing
  (`summable_localPowerSeries_eval`,
  `tsum_localPowerSeries_mul_localPolynomial_eval`,
  `localPolynomial_eval_ne_zero`, `hasSum_localPowerSeries_eval`);
- global multiplicativity and prime-power place factorization of `W.LFunction`
  (`numberField_LFunction_isMultiplicative`,
  `numberField_LFunction_prime_pow_eq_prod_pPlaces`), the uniform coefficient
  bound `abs_numberField_LFunction_le_zeta_pow_mul_sqrt` (and rational
  specialization `abs_LFunction_le_card_divisors_mul_sqrt`), abscissa bound
  `abscissaOfAbsConv_numberField_LFunction_le`, complex analyticity
  `analyticOnNhd_numberField_LSeries`, absolutely convergent Euler product
  (`numberFieldEulerFactor`, `summable_norm_numberFieldEulerFactor_sub_one`,
  `multipliable_numberFieldEulerFactor`,
  `hasProd_numberFieldEulerFactor_LSeries`,
  `weierstrassLSeries_eq_tprod_numberFieldEulerFactor`), and non-vanishing
  `weierstrassLSeries_ne_zero` on `{s : ℂ | (3 : ℝ) / 2 < s.re}`.

## Explicit Vélu `2`-isogeny, Kummer descent, and good-odd local Euler invariance

[TwoIsogeny.lean](TwoIsogeny.lean) formalizes explicit descent by `2`-isogeny
and finite-field / good-odd local Euler polynomial invariance for elliptic curves
with a rational `2`-torsion point written in Silverman's normal form
`E_{a, b} : y² = x³ + a x² + b x` over any field of characteristic `≠ 2`
(`b ≠ 0`, `a² - 4 b ≠ 0`), following J. H. Silverman, *The Arithmetic of
Elliptic Curves*, 2nd ed., GTM 106, Ch. III §4.5, Ch. X §4 Proposition 4.9,
Ch. V Exercise 5.4, and Ch. V §2:

- **Explicit Vélu `2`-isogeny and dual `2`-isogeny**: defines
  `twoIsogenyCurve K a b`, the codomain
  `twoIsogenyCodomain K a b` (`Y² = X³ - 2 a X² + (a² - 4 b) X`), the additive
  group homomorphism `twoIsogenyHom : E_{a, b}(K) →+ E'_{a, b}(K)` with kernel
  `{0, (0, 0)}` (`mem_ker_twoIsogenyHom_iff`), and the dual `2`-isogeny
  `dualTwoIsogenyHom : E'_{a, b}(K) →+ E_{a, b}(K)` (constructed via
  [AffinePointChange.lean](AffinePointChange.lean)) with kernel `{0, (0, 0)}`
  (`mem_ker_dualTwoIsogenyHom_iff`) and composition identities
  `φ̂(φ(P)) = 2 • P` (`dualTwoIsogenyHom_comp_twoIsogenyHom`) and
  `φ(φ̂(Q)) = 2 • Q` (`twoIsogenyHom_comp_dualTwoIsogenyHom`). `twoIsogenyY`
  uses `y (1 - b / x²)` (`[-1]` composed with Silverman's formula
  `y (b - x²) / x²`), with the dual flipped correspondingly so compositions,
  kernels, and images are unchanged.
- **Exact Kummer descent sequence**: constructs the connecting homomorphisms
  `twoIsogenyKummerHom : E'_{a, b}(K) →+ Additive (SingleFold.Descent.Classes K)`
  (`δ_φ`) and
  `dualTwoIsogenyKummerHom : E_{a, b}(K) →+ Additive (SingleFold.Descent.Classes K)`
  (`δ_{φ̂}`) into the existing Core square-class quotient
  `SingleFold.Descent.Classes K` (`Kˣ ⧸ (powMonoidHom 2).range`, shared with
  [MordellWeil/TwoDescent.lean](MordellWeil/TwoDescent.lean)), and proves
  exactness in both directions over every field of characteristic `≠ 2`:
  `(twoIsogenyKummerHom h2 hb hdisc).ker = (twoIsogenyHom h2 hb hdisc).range`
  (`ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom`) and
  `(dualTwoIsogenyKummerHom h2 hb hdisc).ker = (dualTwoIsogenyHom h2 hb hdisc).range`
  (`ker_dualTwoIsogenyKummerHom_eq_range_dualTwoIsogenyHom`).
- **Finite-field point count and Kummer surjectivity**: proves
  `#E'_{a, b}(F) = #E_{a, b}(F)` (`card_twoIsogenyCodomain_point_eq`, via
  Mathlib's `quadraticChar`) and surjectivity of both `twoIsogenyKummerHom` and
  `dualTwoIsogenyKummerHom` onto `Additive (SingleFold.Descent.Classes F)`
  (`twoIsogenyKummerHom_surjective_of_finite`,
  `dualTwoIsogenyKummerHom_surjective_of_finite`, reusing
  [LocalReduction/FiniteFieldPoints.lean](LocalReduction/FiniteFieldPoints.lean))
  over every finite field `F` of characteristic `≠ 2`.
- **Good-odd local Euler polynomial invariance**: over any discrete valuation
  ring `R` with finite residue field of characteristic `≠ 2` and fraction field
  `K`, if `b₀` and `a₀² - 4 b₀` are units in `R`, then
  `localPolynomial_twoIsogeny_eq_of_good_odd` proves
  `(twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)).localPolynomial R = (twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀)).localPolynomial R`
  via [LFunction/LocalMinimalPolynomials.lean](LFunction/LocalMinimalPolynomials.lean).

This module does not cover characteristic `2`, arbitrary-degree Vélu isogenies,
local Euler invariance at bad or dyadic places, or global `2`-isogeny Selmer
groups.

## Formal-group Banach divisibility and local completion Kummer/Sha fidelity

[LocalReduction/FormalGroupBanachDivisibility.lean](LocalReduction/FormalGroupBanachDivisibility.lean)
proves uniform `[m]`-divisibility on a formal neighborhood of the identity
for every short Weierstrass curve `y² = x³ + A x + B` over any complete
normed field `K` of characteristic `0` (archimedean or non-archimedean,
without assuming integral coefficients or good reduction; Silverman,
*The Arithmetic of Elliptic Curves*, Ch. IV §2–§6). Working in the
invariant formal parameter `z = -x/y`, it proves a quantitative Lipschitz
bound for the formal-group addition law and `[m]`-multiplication series and
applies Banach's contraction principle to obtain
`exists_formalNsmul_neighborhood` (together with `exists_banach_sqrt_near`
for Hensel/Newton square roots near nonzero elements).

[Selmer/CompletionFidelity.lean](Selmer/CompletionFidelity.lean) applies
this openness of `m • W(L)` in `W(L)` together with the finiteness of
geometric torsion ([Kummer/GeometricTorsion.lean](Kummer/GeometricTorsion.lean))
and positive-degree profinite cohomology torsion
([Cohomology/StrictCohomologicalDimension.lean](Cohomology/StrictCohomologicalDimension.lean))
to prove the completion-closure comparison (Silverman, Ch. X §4; extending
[Milne, *Arithmetic Duality Theorems*, Remark I.3.10](https://www.jmilne.org/math/Books/ADTnot.pdf#page=55),
which treats excellent Henselian DVRs with finite residue field, to elliptic
curves over any characteristic-zero field `K` and any complete nontrivially
normed extension `L / K` with dense `K`-image, including archimedean completions):

- `localKummerQuotientCompletionEquiv`:
  `(W(K̄)^{G_L} ⧸ m • W(K̄)^{G_L}) ≃+ (W(L) ⧸ m • W(L))` for `m > 0`;
- `localCohomologyCompletionEquiv`:
  `H¹_cont(G_L, W(K̄)) ≃+ H¹_cont(G_L, W(AlgebraicClosure L))`;
- `ellipticSelmer_eq_classicalCompletionSelmer` and
  `ellipticTateShafarevich_eq_classicalCompletionTateShafarevich`: exact
  equality of the global-closure `m`-Selmer group and Mathlib's
  `ContinuousCohomology.tateShafarevich` with the classical
  completion-closure `Sel_m` and `Ш` across any family of dense complete
  normed completions, instantiated both for all places `v : Place K` of any
  number field (`numberField_*`) and for `ℚ` across `ℝ` and all `ℚ_[p]`
  (`rat_*`).

This work covers elliptic curves in characteristic `0` and degree-one
continuous cohomology; positive-characteristic fields, general abelian
varieties, and higher-degree `H^i` (`i ≥ 2`) are not formalized here.

## Number-field BSD comparison

[BSD/](BSD/README.md) links the model-independent BSD vocabulary to
Weierstrass model invariance, restriction and quadratic splitting of the actual
Tate–Shafarevich group, degree-two isogeny height and regulator identities,
and quadratic central-order and weak BSD synthesis/cancellation, using
the genuine arithmetic normalizations. No general conjecture is assumed or asserted.
