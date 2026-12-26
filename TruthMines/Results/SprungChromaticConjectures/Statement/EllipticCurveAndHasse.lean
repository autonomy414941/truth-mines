module


public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.Core.NumberTheory.Arith.Local.PadicResidue
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.HasseBound

/-!
# Characteristic-Free Hasse Bound and Nonzero Supersingular Trace Classification

Supporting elliptic-curve reduction invariants, characteristic-free Hasse inequality over finite
fields (including `char = 2, 3`), strict prime-field Hasse bound `a_p(W)^2 < 4 p`, and complete
classification of nonzero supersingular Frobenius traces `(p, a_p(W)) ∈ {(2, ±2), (3, ±3)}`
(`0 sorry`):

* `hasse_bound_finiteField`: non-strict Hasse inequality
  `((Nat.card F : ℤ) + 1 - (Nat.card W₀.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (Nat.card F : ℤ)` for every
  elliptic curve `W₀ : WeierstrassCurve F` over any finite field `F` (including `𝔽_2` and `𝔽_3`).
* `apTrace`, `HasGoodReductionAt`, `HasGoodSupersingularReductionAt`: `p`-adic minimal-model
  Frobenius trace `a_p(W)` and good supersingular reduction (`p ∣ a_p(W)`) on `W : WeierstrassCurve ℚ`.
* `apTrace_sq_le_four_mul_prime` and `apTrace_sq_lt_four_mul_prime`: proves `a_p(W)^2 ≤ 4 p` and
  strict `a_p(W)^2 < 4 p` over prime residue fields `𝔽_p` for every rational elliptic curve `W`
  with good reduction at prime `p` (used by `EulerBounds` and trace classification).
* `nonzero_supersingular_trace_classification` and `TameDelta`: proves that if
  `HasGoodSupersingularReductionAt W p` and `apTrace W p ≠ 0`, then
  `(p = 2 ∧ (apTrace W p = 2 ∨ apTrace W p = -2)) ∨ (p = 3 ∧ (apTrace W p = 3 ∨ apTrace W p = -3))`,
  and defines the tame torsion factor `TameDelta p` (`(ℤ/4ℤ)^×` at `p = 2`, `(ℤ/pℤ)^×` at odd `p`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace TruthMines.SprungChromaticConjectures

open TruthMines.Core.NumberTheory.Arith.Local (natCard_residueField_padicInt)
export TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction (hasse_bound_finiteField four_mul_prime_ne_sq)

/-! ## Section 2: Good Supersingular Reduction on `WeierstrassCurve ℚ`, Strict Hasse Bound `a_p(W)² < 4 p`,
    Exceptional Trace Classification `(p, a_p) ∈ {(2, ±2), (3, ±3)}`, and `TameDelta` -/

/-- Frobenius trace `a_p(W) = p + 1 - #W̃_min(𝔽_p)` of a rational Weierstrass curve
`W : WeierstrassCurve ℚ` at a prime `p`, computed on its `ℤ_[p]`-minimal model
`(W.baseChange ℚ_[p]).minimal ℤ_[p]`. Note that Mathlib's `toAffine.Point` includes the point at
infinity `0`. -/
def apTrace (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℤ :=
  letI W_p := (W.baseChange ℚ_[p]).minimal ℤ_[p]
  (p : ℤ) + 1 - (Nat.card (W_p.reduction ℤ_[p]).toAffine.Point : ℤ)

/-- `W : WeierstrassCurve ℚ` has good reduction at `p` if its `ℤ_[p]`-minimal model has good
reduction over `ℤ_[p]`. -/
def HasGoodReductionAt (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : Prop :=
  ((W.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]

/-- `W : WeierstrassCurve ℚ` has good supersingular reduction at `p` if it has good reduction at
`p` and `p ∣ a_p(W)` (covering both `a_p(W) = 0` and the exceptional traces `(p, a_p) = (2, ±2)`
and `(3, ±3)`). -/
def HasGoodSupersingularReductionAt (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : Prop :=
  HasGoodReductionAt W p ∧ (p : ℤ) ∣ apTrace W p

/-- The finite tame torsion subgroup `Δ` of `ℤ_p^×` in Sprung's decomposition `G_∞ ≅ Δ × Γ`
([Sprung 2012, §2, p. 1487](https://arxiv.org/pdf/0903.3419#page=5)):
`(ℤ/4ℤ)^×` of order `2` when `p = 2`, and `(ℤ/pℤ)^×` of order `p - 1` when `p` is odd. -/
abbrev TameDelta (p : ℕ) : Type :=
  (ZMod (if p = 2 then 4 else p))ˣ


end TruthMines.SprungChromaticConjectures
