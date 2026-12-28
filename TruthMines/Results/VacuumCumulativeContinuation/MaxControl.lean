module

public import TruthMines.Results.VacuumCumulativeContinuation.WeightedAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pointwise control with initial-slab energies and a past half-power envelope -/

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

variable {r K a d e : ℝ}

def endCost (Λ K r a d : ℝ) :=
  (averageCost*(Λ*a)*r^(-3/2:ℝ) + K*r*(averageCost*(Λ*d)*r^(-3/2:ℝ))) / diskVol

def integralCost (Λ K r : ℝ) :=
  K^2 * (averageCost*Λ) * (r^(1/8:ℝ)/(1/8)) / diskVol

theorem max_control (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hr : Reach R t r) (j : ℕ) (hk : rateFactor Λ (j+1) ≤ K)
    (ha : energy (dev.pullbackMetric Φ) j (t-r) ≤ a)
    (hd : energy (dev.pullbackMetric Φ) (j+1) (t-r) ≤ d)
    (he : Trial R (energy (dev.pullbackMetric Φ) (j+2)) e t) (he' : 0 ≤ e) :
    let g := dev.pullbackMetric Φ
    sliceCurvMax4 g j t ≤ (endCost Λ K r a d + e * integralCost Λ K r * (-t)^(-1/8:ℝ)) *
      growth g R K t := by
  intro g
  let B := growth g R K t
  have hb : 0 ≤ B := (growth_pos _ _ _ _).le
  have hv := disk_pos
  have hk' := (rateFactor_nn _ _).trans hk
  have hp := hr.radius
  have hm : r ∈ Ioc 0 r := ⟨hp,le_rfl⟩
  refine csSup_le ⟨_,⟨0,Metric.mem_closedBall_self (neg_nonneg.mpr hr.tip.le),rfl⟩⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  apply le_of_mul_le_mul_left _ hv
  have hi := gather_twice hΛ W hr j hk hx
  have h₁ := gather_cap hΛ W hr ha hx hm
  have h₂ := gather_cap hΛ W hr hd hx hm
  have h₃ := gather_integral hΛ W hr he he' hx
  refine hi.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₁
      (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hk' hp.le))) hb)
    (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hb (sq_nonneg K)))).trans_eq ?_)
  unfold B endCost integralCost
  field_simp

theorem half_reach (hR : 0 < R) (ht : t ∈ Ico (-R/2) 0) : Reach R t (R/2) :=
  ⟨ht.2,half_pos hR,by linarith [ht.1]⟩

theorem half_order (hR : 0 < R) (hΛ : 2 ≤ Λ)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ) :
    let g := dev.pullbackMetric Φ
    ∃ a : ℝ, ∀ t ∈ Ico (-R/2) 0, energy g j (t-R/2) ≤ a := by
  intro g
  have ht : -R/2 ∈ times R := ⟨by linarith,by linarith⟩
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (energy_cont hΛ W ht j)
  refine ⟨A,fun t h => (le_abs_self _).trans (hA _ ?_)⟩
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end TruthMines.Results.VacuumCumulativeContinuation
