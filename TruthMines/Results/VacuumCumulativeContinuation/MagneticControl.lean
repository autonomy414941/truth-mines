module

public import TruthMines.Results.VacuumCumulativeContinuation.MagneticIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The magnetic term costs only one power of deformation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

def magConstant (Λ : ℝ) := Λ^3 *
  (288*Λ^5 * (9 + 9*(576*Λ^2*2)) + Λ^3 * (342+1476))

theorem magConstant_nn (hΛ : 2 ≤ Λ) : 0 ≤ magConstant Λ := by
  have hl : 0 < Λ := by linarith
  unfold magConstant
  positivity

private theorem cancel_magnetic (hΛ : 2 ≤ Λ) {H A X B : ℝ}
    (hh : 0 ≤ H) (hx : 0 ≤ X) (hb : 0 ≤ B)
    (hs : (-t)⁻¹ * A ≤ X) (hg : H*A ≤ X)
    (h : (Λ^3)⁻¹ * B^2 ≤
      288 * Λ^5 * H * (3 * (-t)⁻¹ * (3*A*B) + 9 * (B * gradientScale Λ H A X)) +
      Λ^3 * (342 * H * (B * X) + 1476 * H^2 * (B * A))) :
    B ≤ magConstant Λ * H * X := by
  have hl : 0 < Λ := by linarith
  rcases hb.eq_or_lt with h0 | hp
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (magConstant_nn hΛ) hh) hx
  have h₁ : 3 * (-t)⁻¹ * (3*A*B) ≤ 9 * X * B :=
    (by ring : 3 * (-t)⁻¹ * (3*A*B) = 9 * ((-t)⁻¹*A) * B).trans_le (by gcongr)
  have h₂ : gradientScale Λ H A X ≤ 576*Λ^2*(2*X) := by
    unfold gradientScale
    gcongr
    linarith only [hg]
  have h₃ : 1476 * H^2 * (B * A) ≤ 1476 * H * (B * X) :=
    (by ring : 1476 * H^2 * (B * A) = 1476 * H * (B * (H*A))).trans_le (by gcongr)
  have he : (Λ^3)⁻¹ * B^2 ≤
      288 * Λ^5 * H * (9 * X * B + 9 * (B * (576*Λ^2*(2*X)))) +
      Λ^3 * (342 * H * (B * X) + 1476 * H * (B * X)) := h.trans (by gcongr)
  rw [inv_mul_le_iff₀ (by positivity : 0 < Λ^3)] at he
  apply le_of_mul_le_mul_right _ hp
  exact (sq B).symm.trans_le (he.trans_eq (by unfold magConstant;ring))

theorem magnetic_control (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {A X : ℝ}
    (ha : (body t).ltwo (curv (dev.pullbackMetric Φ) 0 t) ≤ A)
    (hx : (body t).ltwo (curv (dev.pullbackMetric Φ) 1 t) ≤ X)
    (hs : (-t)⁻¹ * A ≤ X) (hg : high (dev.pullbackMetric Φ) t * A ≤ X) :
    let g := dev.pullbackMetric Φ
    quarticB g t ≤ magConstant Λ * high g t * X :=
  cancel_magnetic hΛ (high_nn W ht)
    (((body t).ltwo_nn _).trans hx) (fourth_nn _ _) hs hg (magnetic_integral hΛ W ht ha hx)

end TruthMines.Results.VacuumCumulativeContinuation
