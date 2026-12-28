module

public import TruthMines.Results.VacuumCumulativeContinuation.FirstMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Arbitrarily late small rescaled peaks and the three curvature bounds -/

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

theorem late_anchor (hR : 0 < R) (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hb : LogBudget (dev.pullbackMetric Φ) R (threshold Λ))
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ R) :
    ∃ a : ℝ, 0 < a ∧ a < r ∧
      a * windowDeformationMax4 dev Φ (-a) ≤ 1 / normalRate Λ := by
  let g := dev.pullbackMetric Φ
  let K := normalRate Λ
  have hk : 0 < K := normal_pos hΛ
  have h₁ : OrderBound R (-1/100) (growth g R K) :=
    growth_order W (budget_slow hΛ hb) (le_max_right _ _)
  have h₂ := (order_power R 1).mul h₁ (fun _ _ => (growth_pos _ _ _ _).le)
  let v (t : ℝ) := (-t) * growth g R K t
  have hp : 0 < v (-r) := by
    unfold v; rw [neg_neg];exact mul_pos hr (growth_pos _ _ _ _)
  obtain ⟨b,hbt,hb'⟩ := h₂.late hR (by norm_num) (half_pos hp)
  let u := max b (-r)
  have hu : u ∈ times R :=
    ⟨hbt.1.trans (le_max_left _ _),max_lt hbt.2 (neg_lt_zero.mpr hr)⟩
  have hur : -r ≤ u := le_max_right _ _
  have hlow : v u ≤ v (-r) / 2 := by
    simpa only [Real.rpow_one] using hb' u ⟨le_max_left _ _,hu.2⟩
  by_contra! hn
  have hc : ContinuousOn v (Icc (-r) u) :=
    continuousOn_id.neg.mul ((growth_cont W hu K).mono (Icc_subset_Icc_left (neg_le_neg hr')))
  have hm : MonotoneOn v (Icc (-r) u) := by
    apply interval_increase hc
    intro t ht
    have ht' : t ∈ Ioo (-R) 0 :=
      ⟨(neg_le_neg hr').trans_lt ht.1, ht.2.trans hu.2⟩
    have h := hn (-t) (neg_pos.mpr ht'.2) (by linarith [ht.1])
    rw [neg_neg,div_lt_iff₀ hk] at h
    have hh : 1 < (-t)*high g t * K := h
    refine ⟨_,(hasDerivAt_id' t).neg.mul (growth_deriv W ht' K),?_⟩
    simp only [Pi.neg_apply]
    change 0 ≤ -1 * growth g R K t + -t * (growth g R K t * (K * high g t))
    linarith only [mul_le_mul_of_nonneg_left hh.le (growth_pos g R K t).le]
  have hh := hm (left_mem_Icc.mpr hur) (right_mem_Icc.mpr hur) hur
  linarith only [hlow,hh,hp]

theorem top_three (hR : 0 < R) (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hb : LogBudget (dev.pullbackMetric Φ) R (threshold Λ)) :
    let g := dev.pullbackMetric Φ
    OrderBound R (-16/100) (fun t =>
      sliceCurvMax4 g 0 t + sliceCurvMax4 g 1 t + sliceCurvMax4 g 2 t) := by
  intro g
  have hk : driveRate Λ ≤ fullRate Λ := le_max_left _ _
  have hs := budget_slow hΛ hb
  have h (j : ℕ) (hj : j ≤ 2) : OrderBound R (-27/200) (sliceCurvMax4 g j) :=
    (maximum_order hR hΛ hk W hs hj (relative_self _ _)).close
      (higher_order hR hΛ hk W hs (by omega) (by omega))
  exact (((h 0 (by decide)).add (h 1 (by decide))).add (h 2 le_rfl)).weaken (by norm_num)

end TruthMines.Results.VacuumCumulativeContinuation
