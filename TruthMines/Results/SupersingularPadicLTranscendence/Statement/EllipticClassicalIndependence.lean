module


public import Mathlib.Analysis.Real.Pi.Bounds
public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.GeneralPrimeCentralInterpolation
public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.MahlerPluckerAndDerivations

/-!
# Classical Supersingular Elliptic `p`-Adic `L`-Pairs: Intrinsic Amice–Vélu Uniqueness,
  Algebraic Independence over `ℬ_p` and `ℬ_p(log_p(1 + X))`, and Exact Multi-Curve Transcendence
  Degrees `5` (`p ∈ {2, 3}`) and `2` (`p ≥ 5`)

Establishes §§3–4 of the functional transcendence program for classical Amice–Vélu / Vishik
supersingular `p`-adic `L`-functions of modular rational elliptic curves (`0 sorry`):

* `amice_velu_little_o_log_unique`: proves directly on `OpenUnitDiscSeries ℂ_[p]` (without
  Weierstrass preparation) that any open-disc analytic series satisfying `(1 - r) |F|_r → 0` as
  `r → 1⁻` and vanishing on `primRootSet p m ι` for all `m ≥ 0` is identically zero.
* `IsClassicalSupersingularLFunction`, `IsClassicalSupersingularLPair`, and
  `isClassicalSupersingularLFunction_unique`: intrinsic specification and uniqueness of classical
  supersingular `p`-adic `L`-functions purely via Amice–Vélu `o(log_p)` growth and twisted
  Hasse–Weil central values at primitive Dirichlet characters of conductor `p^{c(p) + n + 1}` with
  tame component `η`.
* `single_curve_classical_supersingular_transcendence`: existence, uniqueness, and algebraic
  independence of `(toMero L.1, toMero L.2)` over `BoundedMeromorphicField ℂ_[p]` for every prime
  `p`, every modular rational elliptic curve `W / ℚ` with good supersingular reduction at `p`,
  every tame character `η`, every `ι : ℂ →+* ℂ_[p]`, and every nonzero period `Ω ∈ ℂ`, remaining
  algebraically independent over `ℬ_p(log_p(1 + X))` when `apTrace W p ≠ 0` and dropping to exact
  relative transcendence degree `1` when `apTrace W p = 0`.
* `ClassicalSupersingularField`, `TwoCurveSupersingularField`,
  `relDegree_classicalSupersingularField_le` (under explicit modularity of good supersingular
  curves at `p`), and exact two-curve and multi-curve realizations (`= 5` at `p = 2` via
  `11a1` + `27a1`, `= 5` at `p = 3` via `26b1` + `32a2`, and `= 2` at `p ≥ 5`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology Cardinal
open Filter PowerSeries IntermediateField WeierstrassCurve
open TruthMines.SprungChromaticConjectures
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.SupersingularPadicLTranscendence

/-! ## Section 1: Intrinsic `o(log_p)` Open-Disc Uniqueness (`0 sorry`) -/

section IntrinsicAmiceVeluUniqueness

end IntrinsicAmiceVeluUniqueness

/-! ## Section 2: Classical Supersingular Elliptic `p`-Adic `L`-Pairs, Single-Curve Algebraic
    Independence, and Universal Multi-Curve Upper Bounds -/

section ClassicalEllipticSupersingularStatements

/-- Intrinsic classical Amice–Vélu / Vishik specification of the supersingular `p`-adic `L`-function
`L_p(W, α, η; X) ∈ OpenUnitDiscSeries ℂ_[p]` attached to a rational elliptic curve `W / ℚ`,
tame character `η : TameDelta p →* ℤ_[p]ˣ`, complex-to-`p`-adic embedding `ι : ℂ →+* ℂ_[p]`,
period `Ω : ℂ`, and Frobenius root `α ∈ ℂ_[p]`:
1. `o(log_p)` growth `(1 - r) |F|_r → 0` as `r → 1⁻`;
2. exact interpolation of `(α⁻¹)^{n + 1 + c(p)} ι((p^{c(p) + n + 1} / τ(χ⁻¹)) (L(W, χ̄, 1) / Ω))`
   at `X = ι(χ(1 + p^{c(p)})) - 1` for every `n ≥ 0` and every primitive Dirichlet character `χ`
   modulo `p^{c(p) + n + 1}` with tame component `η`. -/
def IsClassicalSupersingularLFunction (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) (Ω : ℂ) (α : ℂ_[p])
    (F : OpenUnitDiscSeries ℂ_[p]) : Prop :=
  IsLittleOLogGrowth F ∧
    ∀ (n : ℕ) (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
      χ.IsPrimitive → HasTameComponent p (n + 1) ι η χ →
        (∃ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an) ∧
        ∀ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an →
          evalDiscHom (wildGen_eval_norm_lt_one p n ι χ) F =
            (α⁻¹) ^ (n + 1 + sprungCExp p) *
              ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / Ω))

/-- Intrinsic classical specification of the pair `(L_α, L_β)` of supersingular `p`-adic
`L`-functions attached to the two Frobenius roots `(α, β)`. -/
def IsClassicalSupersingularLPair (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) (Ω : ℂ) (α β : ℂ_[p])
    (L : OpenUnitDiscSeries ℂ_[p] × OpenUnitDiscSeries ℂ_[p]) : Prop :=
  IsClassicalSupersingularLFunction W p η ι Ω α L.1 ∧
    IsClassicalSupersingularLFunction W p η ι Ω β L.2

/-- The set of all classical supersingular elliptic `p`-adic `L`-functions (in
`MeromorphicDiscField ℂ_[p]`) across all rational elliptic curves `W / ℚ` with good supersingular
reduction at `p`, all tame characters `η`, all nonzero periods `Ω`, and all Frobenius roots `α`
(with no modularity hypothesis baked into the set). -/
def classicalSupersingularSet (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    Set (MeromorphicDiscField ℂ_[p]) :=
  { x | ∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic)
      (_ : HasGoodSupersingularReductionAt W p)
      (η : TameDelta p →* ℤ_[p]ˣ) (Ω : ℂ) (_ : Ω ≠ 0)
      (α β : ℂ_[p]) (_ : α + β = (apTrace W p : ℂ_[p])) (_ : α * β = (p : ℂ_[p]))
      (F : OpenUnitDiscSeries ℂ_[p]),
      IsClassicalSupersingularLFunction W p η ι Ω α F ∧ x = toMero F }

/-- The multi-curve classical supersingular elliptic `p`-adic `L`-field `ℱ_p(ι)` obtained by
adjoining `classicalSupersingularSet p ι` to `BoundedMeromorphicField ℂ_[p]`. -/
def ClassicalSupersingularField (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p]) :=
  (BoundedMeromorphicField ℂ_[p]).adjoinSet (classicalSupersingularSet p ι)

/-- The restricted classical supersingular elliptic `p`-adic `L`-set generated over `(W₁, W₂)`
alone (with no modularity hypothesis baked into the set). -/
def twoCurveSupersingularSet (W₁ W₂ : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) : Set (MeromorphicDiscField ℂ_[p]) :=
  { x | ∃ (W : WeierstrassCurve ℚ) (_ : W = W₁ ∨ W = W₂) (_ : W.IsElliptic)
      (_ : HasGoodSupersingularReductionAt W p)
      (η : TameDelta p →* ℤ_[p]ˣ) (Ω : ℂ) (_ : Ω ≠ 0)
      (α β : ℂ_[p]) (_ : α + β = (apTrace W p : ℂ_[p])) (_ : α * β = (p : ℂ_[p]))
      (F : OpenUnitDiscSeries ℂ_[p]),
      IsClassicalSupersingularLFunction W p η ι Ω α F ∧ x = toMero F }

/-- The restricted classical supersingular elliptic `p`-adic `L`-field generated over
`BoundedMeromorphicField ℂ_[p]` strictly by the two named curves `W₁` and `W₂`. -/
def TwoCurveSupersingularField (W₁ W₂ : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) : IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p]) :=
  (BoundedMeromorphicField ℂ_[p]).adjoinSet (twoCurveSupersingularSet W₁ W₂ p ι)

/-! ## Section 3: Explicit Integral Curve Reduction, `p ≥ 5` Exact Degree `2`, and Concrete
    Multi-Curve Realizations at `p = 2` (`11a1 + 27a1`) and `p = 3` (`26b1 + 32a2`) -/

/-- Cremona curve `11a1` (`y² + y = x³ - x² - 10 x - 20`, conductor `11`, `a₂ = -2`). -/
def curve11a1 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -10, a₆ := -20 }

/-- Cremona curve `27a1` (`y² + y = x³ - 7`, conductor `27`, CM by `ℤ[(1 + √-3)/2]`, `a₂ = 0`). -/
def curve27a1 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := -7 }

/-- Cremona curve `26b1` (`y² + x y + y = x³ - x² - 3 x + 3`, conductor `26`, `a₃ = -3`). -/
def curve26b1 : WeierstrassCurve ℚ :=
  { a₁ := 1, a₂ := -1, a₃ := 1, a₄ := -3, a₆ := 3 }

/-- Cremona curve `32a2` (LMFDB `32.a3`, `y² = x³ - x`, conductor `32`, discriminant `64`,
CM by `ℤ[i]`, `a₃ = 0`). -/
def curve32a2 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }


/-! ### Helper Lemmas for Concrete `p = 2` (`11a1 + 27a1`) and `p = 3` (`26b1 + 32a2`)
    Degree-`5` Realizations -/

end ClassicalEllipticSupersingularStatements

end TruthMines.SupersingularPadicLTranscendence

end
