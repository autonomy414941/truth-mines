module


public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.Defs
public
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public
import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public
import Mathlib.NumberTheory.NumberField.ClassNumber
public
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public
import Mathlib.NumberTheory.Cyclotomic.Basic
public
import Mathlib.FieldTheory.Galois.Basic
public
import Mathlib.NumberTheory.Height.EllipticCurve
public
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public
import Mathlib.MeasureTheory.Integral.Bochner.Set
public
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public
import TruthMines.Core.NumberTheory.SingleFold.QuadraticHeight
public
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.TamagawaIndex
/-!
# Canonical Definitions for Weak and `p`-Part Strong BSD Over Number Fields and Cyclic Cubic Fields

Defines the canonical arithmetic and analytic invariants of the Weak and `p`-part Strong
Birch–Swinnerton-Dyer formulas for an elliptic curve `W : WeierstrassCurve K`
(`[W.IsElliptic]`) over an algebraic number field `K` (`[Field K] [NumberField K]`), grounded
directly in Mathlib's `WeierstrassCurve.LSeries`, `WeierstrassCurve.IsMinimal`,
`WeierstrassCurve.reduction`, `WeierstrassCurve.Affine.Point.naiveHeight`,
`ContinuousCohomology.tateShafarevich`, `NumberField.InfinitePlace`,
`IsDedekindDomain.HeightOneSpectrum`, and `NumberField.classNumber`, together with
`TruthMines.Core.NumberTheory.SingleFold.QuadraticLimit`:

* `IsNumberFieldGlobalMinimalModel` & `IsNumberFieldGlobalMinimalModelFor`: global `𝓞 K`-integral
  Weierstrass equation whose base change to `v.adicCompletion K` is minimal over
  `v.adicCompletionIntegers K` at every prime ideal `v : HeightOneSpectrum (𝓞 K)`.
* `IsNumberFieldMordellWeilBasisModTorsion` & `numberFieldTorsionCard`: `ℤ`-linearly independent
  `r`-tuple `P : Fin r → W.toAffine.Point` spanning `W(K)` modulo `W(K)_tors` and cardinality
  `#W(K)_tors`.
* `nonsingularReductionSet`, `nonsingularReductionSubgroup`, `numberFieldLocalTamagawa`, and
  `numberFieldGlobalTamagawa`: local nonsingular-reduction subgroup `W_0(K_v) ≤ W(K_v)` on the
  `v`-minimal model, local Tamagawa index `c_v(W/K) = [W(K_v) : W_0(K_v)]`, and global product
  `∏' v, c_v(W/K)`.
* `realWeierstrassPeriod`, `complexWeierstrassPeriod`, `infinitePlacePeriod`, and
  `globalMinimalArchimedeanPeriod`: multi-place archimedean BSD period
  `(∏_{w ∣ ∞} Ω_w(W_min)) / √|discr K|`, where `complexWeierstrassPeriod` integrates
  `|ω_E ∧ ω̄_E| = 2 covol(Λ_E)` at complex places (note that T. Dokchitser & V. Dokchitser,
  *Ann. of Math.* **172** (2010), Conjecture 2.1, and *Doc. Math.* **18** (2013), Definition 7.2,
  print an additional factor of `2` per complex place, `2 ∫_{E(ℂ)} |ω_E ∧ ω̄_E| =
  2 * complexWeierstrassPeriod E`, shifting the `2`-adic valuation by `1` per complex place;
  `r₂(K) = 0` for `ℚ` and all totally real fields `CyclicCubicField p`).
* `NumberFieldPlace`, `numberFieldCompletion`, `numberFieldEllipticTopRep`,
  `numberFieldTateShafarevich`, `numberFieldShaPrimary`, and `numberFieldShaPrimaryCard`:
  Mathlib's `ContinuousCohomology.tateShafarevich` across all infinite completions `w.Completion`
  and finite completions `v.adicCompletion K`, together with its `p`-primary torsion subgroup
  `Ш(W/K)[p^∞]`.
* `HasEntireNumberFieldHasseWeilL`, `NumberFieldWeakBsdFor`, and `NumberFieldStrongBsdAtPrimeFor`:
  entire analytic continuation `L_an : ℂ → ℂ` of Mathlib's native number-field Hasse–Weil
  `L`-series `W.LSeries` on `{3 / 2 < s.re}`, Weak BSD order-of-vanishing identity
  `analyticOrderAt L_an 1 = r`, and `p`-part Strong BSD (`padicValRat p` leading-coefficient
  equality with finite `Ш(W/K)[p^∞]`) over `K`.
* `CyclicCubicField p`, `IsInertPrimeInNumberField K ℓ`, `cubicTwoTorsionCurve`, `x024Curve`, and
  `x024Twist q`: the canonical degree-`3` Galois totally real subfield `K_p ⊂ ℚ(ζ_p)` of prime
  conductor `p ≡ 1 (mod 3)`, prime inertness in `𝓞 K`, the modular curve `X₀(24) = 24a1`
  (`y² = (x + 2)(x - 1)(x - 2)`), and its quadratic twist family `x024Twist q`
  (`y² = (x + 2q)(x - q)(x - 2q)`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField MeasureTheory
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.SingleFold

namespace TruthMines.CyclicCubicTwoPartBsd

export TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
  (nonsingularReductionSet nonsingularReductionSubgroup
    numberFieldLocalTamagawa numberFieldGlobalTamagawa)

/-! ## Section 1: Global Minimal Models, Mordell–Weil Bases, and Torsion Over Number Fields -/

section GlobalMinimalAndMordellWeil

variable {K : Type} [Field K] [NumberField K]

end GlobalMinimalAndMordellWeil

/-! ## Section 3: Number-Field Canonical Heights, Regulators, and Multi-Place Archimedean Periods -/

section HeightsRegulatorsAndPeriods

end HeightsRegulatorsAndPeriods

/-! ## Section 4: Places, Completions, and Continuous Cohomology Tate–Shafarevich Group `Ш(W/K)` -/

section TateShafarevich

end TateShafarevich

/-! ## Section 5: Number-Field Weak BSD and `p`-Part Strong BSD -/

section BsdPredicates

variable {K : Type} [Field K] [NumberField K]

end BsdPredicates

/-! ## Section 6: Canonical Cyclic Cubic Fields `K_p ⊂ ℚ(ζ_p)` and the `X₀(24)` Twist Family -/

section CyclicCubicAndX024Family

theorem x024Twist_j (q : ℕ) [NeZero q] : (x024Twist q).j = (35152 : ℚ) / 9 := by
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hc4 : (x024Twist q).c₄ = 208 * (q : ℚ) ^ 2 := by
    simp only [x024Twist, cubicTwoTorsionCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hc4, x024Twist_Δ]
  field_simp [hq]
  norm_num

end CyclicCubicAndX024Family

end TruthMines.CyclicCubicTwoPartBsd

end
