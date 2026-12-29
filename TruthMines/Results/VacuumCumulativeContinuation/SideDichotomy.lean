module

public import TruthMines.Results.VacuumCumulativeContinuation.SliceDichotomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Switching between the null flux estimate and an absolute cubic trace -/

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

variable {A X : ℝ}

theorem quiet_boundary (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (h : SafeSlice (dev.pullbackMetric Φ) t A X)
    (he : high (dev.pullbackMetric Φ) t * A ≤ X) :
    let g := dev.pullbackMetric Φ
    (-radiation g (corrected g) t) ≤ quietCost Λ * Real.sqrt (escaping g t) * X^2 := by
  intro g
  have hx := h.nonneg
  have hc := euclidean_nonneg
  have hi := gradient_ltwo W ht h.base h.first
  have ht' := (full_gradient hΛ W ht).trace ht.2 h.base hi
  have hn := ((body _).ltwo_nn _).trans hi
  have hA := h.positive
  have hp := neg_pos.mpr ht.2
  have hscale : traceScale t A (gradientScale Λ (high g t) A X) ≤
      (36 * (576 * Λ^2 * 2) + 3) * X := by
    unfold traceScale gradientScale
    linarith only [h.radius,mul_le_mul_of_nonneg_left he (sq_nonneg Λ)]
  have h₁ := ht'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold traceScale;positivity) hscale 2) hc)
  exact (side_cost_sharp hΛ W ht).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)) (by positivity)).trans_eq
      (by unfold quietCost g;ring))

theorem spike_boundary (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (h : SafeSlice (dev.pullbackMetric Φ) t A X)
    (he : X ≤ high (dev.pullbackMetric Φ) t * A) :
    let g := dev.pullbackMetric Φ
    (-radiation g (corrected g) t) ≤ spikeCost Λ * high g t * X^2 := by
  intro g
  have hl : 0 < Λ := by linarith
  have hh : 0 ≤ high g t := high_nn W ht
  have hy : 0 ≤ quartic g t := fourth_nn _ _
  have hi := gradient_ltwo W ht h.base h.first
  have hc := (full_gradient hΛ W ht).cubic_trace ht.2 h.base hi
  have h₁ := mul_le_mul_of_nonneg_right (h.radius.trans he) hy
  have h₂ := mul_le_mul_of_nonneg_left h.small hh
  have h₃ := mul_le_mul_of_nonneg_right he hy
  have h₄ : areaPower t (curv g 0 t) 3 ≤ (3+9*(576*Λ^2*2)) * high g t * X^2 := by
    refine hc.trans ?_
    change 3*(-t)⁻¹ * (A * quartic g t) + 9*(quartic g t * gradientScale Λ (high g t) A X) ≤ _
    unfold gradientScale
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg Λ),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg Λ)]
  exact (side_cost_rough hΛ W ht).trans
    ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans_eq (by unfold spikeCost g; ring))

def directCost (Λ : ℝ) := interiorCost Λ + spikeCost Λ

theorem directCost_nn (hΛ : 2 ≤ Λ) : 0 ≤ directCost Λ :=
  add_nonneg (interiorCost_nn hΛ) (spikeCost_nn hΛ)

theorem cost_all (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (h : SafeSlice (dev.pullbackMetric Φ) t A X) :
    let g := dev.pullbackMetric Φ
    deriv (improved g) t ≤
      (directCost Λ * high g t + quietCost Λ * Real.sqrt (escaping g t)) * X^2 := by
  intro g
  rw [(improved_law W ht).deriv,sub_eq_add_neg]
  have hn : 0 ≤ high g t := high_nn W ht
  have hc := mul_nonneg (mul_nonneg (quietCost_nn Λ)
    (Real.sqrt_nonneg (escaping g t))) (sq_nonneg X)
  have hh := mul_nonneg (mul_nonneg (spikeCost_nn hΛ) hn) (sq_nonneg X)
  refine (add_le_add (interior_all hΛ W ht h)
    (show -radiation g (corrected g) t ≤
      spikeCost Λ * high g t * X^2 + quietCost Λ * Real.sqrt (escaping g t) * X^2 from ?_)).trans_eq
      (by unfold directCost g; ring)
  rcases le_total (high g t * A) X with he | he
  · exact (quiet_boundary hΛ W ht h he).trans (le_add_of_nonneg_left hh)
  · exact (spike_boundary hΛ W ht h he).trans (le_add_of_nonneg_right hc)

end TruthMines.Results.VacuumCumulativeContinuation
