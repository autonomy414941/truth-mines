module

public import TruthMines.Results.VacuumCumulativeContinuation.MaxControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The highest of three slice energies controls the maximum of the lowest -/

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

variable {K α : ℝ} {F f : ℝ → ℝ}

theorem relative_late (ha : α ≤ 0) (hf : ContinuousOn f (Icc (-R) (-R/2)))
    {C : ℝ} (hc : ∀ m : ℝ, 1 ≤ m → ∀ t ∈ Ico (-R/2) 0, Trial R F m t →
      f t ≤ m * (C * (-t)^α)) : Relative R F α f := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨D,_,hd⟩ := ((order_const R A).weaken ha).relative F
  refine relative_bound (C := max C D) fun m hm t ht h => ?_
  have hn := zero_le_one.trans hm
  have hp := Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) α
  rcases le_total (-R/2) t with hh|hh
  · exact (hc m hm t ⟨hh,ht.2⟩ h).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) hn)
  have hh' : f t ≤ A := (le_abs_self _).trans (hA _ ⟨ht.1,hh⟩)
  exact (hh'.trans (hd m hm t ht h)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hp) hn)

private theorem relative_product {p q D : ℝ} {B : ℝ → ℝ}
    (hp : ∀ m : ℝ, 1 ≤ m → ∀ t ∈ times R, Trial R F m t → p ≤ m*(D*(-t)^(-1/8:ℝ)))
    (hd : 1 ≤ D) (hb : OrderBound R (-1/100) B) (hn : ∀ t ∈ times R, 0 ≤ B t)
    (hR : 0 < R) (hf : ContinuousOn f (Icc (-R) (-R/2)))
    (he : ∀ m : ℝ, 1 ≤ m → ∀ t ∈ Ico (-R/2) 0, Trial R F m t →
      f t ≤ (p + m*q*(-t)^(-1/8:ℝ))*B t) : Relative R F (-27/200) f := by
  obtain ⟨A,_,hA⟩ := hb
  refine relative_late (by norm_num) hf (C := (D+|q|)*A) ?_
  intro m hm t ht h
  have hu := (half_reach hR ht).present
  have hh := neg_pos.mpr ht.2
  have hm' := zero_le_one.trans hm
  have hd' := zero_le_one.trans hd
  have h₁ := add_le_add (hp m hm t hu h)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self q) hm')
      (Real.rpow_nonneg hh.le (-1/8)))
  refine (he _ hm t ht h).trans ((mul_le_mul h₁ (hA _ hu) (hn _ hu) (by positivity)).trans_eq ?_)
  rw [show (-27:ℝ)/200 = (-1/8)+(-1/100) by norm_num,Real.rpow_add hh]
  ring

theorem maximum_order (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hs : slow (dev.pullbackMetric Φ) R K)
    {j : ℕ} (hj : j ≤ 2)
    (he : Relative R F (-1/2) (energy (dev.pullbackMetric Φ) (j+2))) :
    Relative R F (-27/200) (sliceCurvMax4 (dev.pullbackMetric Φ) j) := by
  obtain ⟨a,ha⟩ := half_order hR hΛ W j
  obtain ⟨d,hd⟩ := half_order hR hΛ W (j+1)
  obtain ⟨A,hA,he⟩ := he
  have h₀ := continuousOn_sliceCurvMax4 dev W j (half_pos hR) (half_le_self hR.le)
  rw [← neg_div] at h₀
  obtain ⟨D,hD,hp⟩ := ((order_const R (endCost Λ K (R/2) a d)).weaken
    (by norm_num : (-1:ℝ)/8 ≤ 0)).relative F
  refine relative_product hp hD hs (fun _ _ => (growth_pos _ _ _ _).le) hR h₀
    (q := A*integralCost Λ K (R/2)) ?_
  intro m hm t ht h
  have hr := half_reach hR ht
  have h' : Trial R (energy (dev.pullbackMetric Φ) (j+2)) (m*A) t := by
    intro s hu
    rw [mul_assoc]
    exact he m hm s (in_past hr.present hu) (h.earlier hu.2)
  have hma := mul_nonneg (zero_le_one.trans hm) (zero_le_one.trans hA)
  simpa only [mul_assoc] using max_control hΛ W hr j (drive_rate hΛ hk (by omega))
    (ha t ht) (hd t ht) h' hma

end TruthMines.Results.VacuumCumulativeContinuation
