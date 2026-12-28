/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions
public import TruthMines.Results.KerrDeSitterUniqueness.Statement.FlagshipDefinitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Overlap Modular Bridge Interface (`D1`–`D6`) for Flagship Kerr–de Sitter / Kerr–Nariai Uniqueness

Defines the exact module-boundary data structures and predicates connecting the six parallel
proof modules (`D1`–`D6`) above the frozen flagship 4D definitions (`d09765d294`):

* **`D1` (`DotsRicciToRouthianBridge.lean`)**:
  `S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4 ⟹ Nonempty (ReducedConformalRouthianPackage S)`
* **`D2` (`DotsTypeDAndModelRealization.lean`)**:
  `SatisfiesPetrovTypeDOnExterior S Y lam ⟹ FlagshipClassificationConclusion S`, plus constructive
  realization of every `SubextremalKerrDeSitterParams` and `KerrNariaiParams`.
* **`D3` (`DotsSmallSpinNonCollapse.lean`)**:
  Modulus-independent conformally reparametrized Nariai entropy comparison (`Theorems 1–3`),
  `Λ min(A_0, A_π) ≥ 4 π C_* (C_* / 3)^{e^{2 |σ|}} > 0`, and uniform entry into `slowRotationThresholdJ0`.
* **`D4` (`DotsAreaMetricSlowRotation.lean`)**:
  Unconditional area-metric slow-rotation rigidity (`|J| ≤ slowRotationThresholdJ0 ⟹ SatisfiesPetrovTypeDOnExterior`).
* **`D5` (`DotsAllSpinCompactnessProperness.lean`)**:
  Strict sub-ultracold spin ceiling `S.Λ * |J| < ultracoldMaxSpin` and compact-subset properness of
  `Φ = (J, σ)` on `((-J_max, 0) ∪ (0, J_max)) × ℝ`.
* **`D6` (`DotsConformalLinearizedContinuation.lean`)**:
  Conformal pullback second-variation coercivity, holomorphic `γ`-Killing Wronskian `W^X + i W^y`
  (`ker 𝐇 = {0}` across all `(J, σ)` including Nariai `σ = 0`), proper local homeomorphism
  degree-`1` continuation, and master flagship assembly.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open MeasureTheory Set
open scoped ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

/-! ### 1. Horizon Flux Log-Ratio `σ = (1 / 2) ln(m_b / m_c)` (`σ = 0 ↔` Equal-Flux Nariai Locus) -/

/-- Horizon flux log-ratio `σ = (1 / 2) ln(m_b / m_c) ∈ ℝ`, parameterizing the horizon asymmetry
from `σ → -∞` (`m_b / m_c → 0`) through the equal-flux Kerr–Nariai locus `σ = 0` (`m_b = m_c`)
to `σ → +∞` (`m_b / m_c → +∞`). -/
def fluxLogRatioSigma (m_b m_c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (m_b / m_c)

theorem exp_two_fluxLogRatioSigma {m_b m_c : ℝ} (hb : 0 < m_b) (hc : 0 < m_c) :
    Real.exp (2 * fluxLogRatioSigma m_b m_c) = m_b / m_c := by
  unfold fluxLogRatioSigma
  have hlin : 2 * ((1 / 2 : ℝ) * Real.log (m_b / m_c)) = Real.log (m_b / m_c) := by ring
  rw [hlin, Real.exp_log (div_pos hb hc)]

theorem exp_neg_two_fluxLogRatioSigma {m_b m_c : ℝ} (hb : 0 < m_b) (hc : 0 < m_c) :
    Real.exp (-(2 * fluxLogRatioSigma m_b m_c)) = m_c / m_b := by
  rw [Real.exp_neg, exp_two_fluxLogRatioSigma hb hc, inv_div]

theorem fluxLogRatioSigma_eq_zero_iff {m_b m_c : ℝ} (hb : 0 < m_b) (hc : 0 < m_c) :
    fluxLogRatioSigma m_b m_c = 0 ↔ m_b = m_c := by
  constructor
  · intro h0
    have hexp := exp_two_fluxLogRatioSigma hb hc
    rw [h0, mul_zero, Real.exp_zero] at hexp
    exact (div_eq_one_iff_eq hc.ne').mp hexp.symm
  · intro heq
    unfold fluxLogRatioSigma
    rw [heq, div_self hc.ne', Real.log_one, mul_zero]

theorem flux_ratio_bounds_of_abs_sigma_le {m_b m_c S₀ : ℝ}
    (hb : 0 < m_b) (hc : 0 < m_c) (hS : |fluxLogRatioSigma m_b m_c| ≤ S₀) :
    Real.exp (-(2 * S₀)) ≤ m_b / m_c ∧ m_b / m_c ≤ Real.exp (2 * S₀) ∧
    Real.exp (-(2 * S₀)) ≤ m_c / m_b ∧ m_c / m_b ≤ Real.exp (2 * S₀) := by
  have habs := abs_le.mp hS
  have h1 : -(2 * S₀) ≤ 2 * fluxLogRatioSigma m_b m_c := by linarith [habs.1]
  have h2 : 2 * fluxLogRatioSigma m_b m_c ≤ 2 * S₀ := by linarith [habs.2]
  have h3 : -(2 * S₀) ≤ -(2 * fluxLogRatioSigma m_b m_c) := by linarith [habs.2]
  have h4 : -(2 * fluxLogRatioSigma m_b m_c) ≤ 2 * S₀ := by linarith [habs.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(2 * S₀)) ≤ Real.exp (2 * fluxLogRatioSigma m_b m_c) :=
          Real.exp_le_exp.mpr h1
    _ = m_b / m_c := exp_two_fluxLogRatioSigma hb hc
  · calc m_b / m_c = Real.exp (2 * fluxLogRatioSigma m_b m_c) :=
          (exp_two_fluxLogRatioSigma hb hc).symm
    _ ≤ Real.exp (2 * S₀) := Real.exp_le_exp.mpr h2
  · calc Real.exp (-(2 * S₀)) ≤ Real.exp (-(2 * fluxLogRatioSigma m_b m_c)) :=
          Real.exp_le_exp.mpr h3
    _ = m_c / m_b := exp_neg_two_fluxLogRatioSigma hb hc
  · calc m_c / m_b = Real.exp (-(2 * fluxLogRatioSigma m_b m_c)) :=
          (exp_neg_two_fluxLogRatioSigma hb hc).symm
    _ ≤ Real.exp (2 * S₀) := Real.exp_le_exp.mpr h4

/-! ### 2. `D1` Output Contract & `D2`/`D4`/`D6` Interface Predicates -/

theorem closedOrbitRect2_eq_orbitRect :
    closedOrbitRect2 = orbitRect 0 Real.pi 0 Real.pi := rfl

theorem horizonAreaLeft_eq_horizonAreaFromConformal
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) :
    S.horizonAreaLeft = horizonAreaFromConformal 0 Real.pi 0 S.V S.a := rfl

theorem horizonAreaRight_eq_horizonAreaFromConformal
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) :
    S.horizonAreaRight = horizonAreaFromConformal 0 Real.pi Real.pi S.V S.a := rfl

/-- Complete 2D reduced conformal-Einstein and dual-Routhian data package extracted by `D1` from
`S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4` (`ricci4 S.metric4 = S.Λ • S.metric4`). -/
structure ReducedConformalRouthianPackage
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) where
  J : ℝ
  κ_b : ℝ
  κ_c : ℝ
  m_b : ℝ
  m_c : ℝ
  Y : OrbitPlane → ℝ
  lam : OrbitPlane → ℝ
  komar_const : ∀ x ∈ Ioo (0 : ℝ) Real.pi, S.komarAngularMomentumSlice x = J
  twist_dy :
    ∀ p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi,
      dyConformal Y p = -(S.μ⁻¹ * (S.V p) ^ 3 / S.U p) * dxConformal S.drag p
  twist_dx :
    ∀ p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi,
      S.μ⁻¹ * dxConformal Y p = ((S.V p) ^ 3 / S.U p) * dyConformal S.drag p
  twist_axes :
    ∀ x ∈ Icc (0 : ℝ) Real.pi, Y (x, 0) = -4 * J ∧ Y (x, Real.pi) = 4 * J
  κ_b_pos : 0 < κ_b
  κ_c_pos : 0 < κ_c
  m_b_pos : 0 < m_b
  m_c_pos : 0 < m_c
  m_b_eq : m_b = κ_b * S.horizonAreaLeft / (4 * Real.pi)
  m_c_eq : m_c = κ_c * S.horizonAreaRight / (4 * Real.pi)
  smooth_conformal : SmoothTwoHorizonConformalEinstein S.μ S.Λ S.U S.V S.a Y lam

/-- Global exterior Petrov Type-D predicate (`T₁ = T₂ = 0`, `E ≠ 0`, `N_± / E = -1`) bridging
`D4` / `D6` to `D2`'s 4D equivariant Kerr–de Sitter / Kerr–Nariai metric classification. -/
def SatisfiesPetrovTypeDOnExterior
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4)
    (Y lam : OrbitPlane → ℝ) : Prop :=
  ∀ p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi,
    coulombFrameDefectT1 S.μ S.U S.V S.a Y lam p = 0 ∧
    coulombFrameDefectT2 S.μ S.U S.V S.a Y lam p = 0 ∧
    coulombTypeDDefectMp S.μ S.Λ S.U S.V S.a Y lam p = 0 ∧
    coulombTypeDDefectMm S.μ S.Λ S.U S.V S.a Y lam p = 0 ∧
    wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a Y p ≠ 0 ∧
    coulombWeylNp S.μ S.U S.V S.a Y lam p /
      wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a Y p = -1 ∧
    coulombWeylNm S.μ S.U S.V S.a Y lam p /
      wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a Y p = -1

/-- Exact classification conclusion for an individual spacetime `S` in part (1) of the frozen
flagship claim `Claim.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness` (`d09765d294`). -/
def FlagshipSpacetimeClassification
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) : Prop :=
  ∃ J : ℝ,
    (∀ x ∈ Ioo (0 : ℝ) Real.pi, S.komarAngularMomentumSlice x = J) ∧
    S.Λ * |J| < (1 / 4 : ℝ) * Real.sqrt (2 * Real.sqrt 3 - 3) ∧
    (S.horizonAreaLeft ≠ S.horizonAreaRight →
      (¬ ∃ Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
      (∃! P : SubextremalKerrDeSitterParams,
        Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P)) ∧
      (∀ P : SubextremalKerrDeSitterParams,
        Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P) →
        P.Λ = S.Λ ∧
        min S.horizonAreaLeft S.horizonAreaRight = P.blackHoleArea ∧
        max S.horizonAreaLeft S.horizonAreaRight = P.cosmologicalArea ∧
        (if S.horizonAreaLeft < S.horizonAreaRight
          then P.komarAngularMomentum
          else -P.komarAngularMomentum) = J)) ∧
    (S.horizonAreaLeft = S.horizonAreaRight →
      (¬ ∃ P : SubextremalKerrDeSitterParams,
        Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P)) ∧
      (∃! Q : KerrNariaiParams,
        Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
      (∀ Q : KerrNariaiParams,
        Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q) →
        Q.Λ = S.Λ ∧
        S.horizonAreaLeft = Q.horizonArea ∧
        Q.komarAngularMomentum = |J|))

end TruthMines.Results.KerrDeSitterUniqueness
end
