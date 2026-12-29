module

public import TruthMines.Results.VacuumCumulativeContinuation.ComparisonDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exclusion of a first contact with the comparison scale -/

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

theorem no_contact {a b u : ℝ} {F : ℝ → ℝ} (h₀ : a ≤ b) (hb : b ≤ u)
    (hc : ContinuousOn F (Icc a u)) (hi : ∀ s ∈ Icc a b, F s < 0)
    (hs : ∀ s ∈ Icc b u, (∀ x ∈ Icc a s, F x ≤ 0) → F s < 0) :
    F u < 0 := by
  have ha := hi a (left_mem_Icc.mpr h₀)
  have hu := h₀.trans hb
  have cross (v : ℝ) (hv : v ∈ Icc a u) (he : 0 ≤ F v) :
      ∃ x ∈ Icc a v, F x = 0 :=
    intermediate_value_Icc hv.1 (hc.mono (Icc_subset_Icc_right hv.2)) ⟨ha.le,he⟩
  by_contra! h
  let S := {s | s ∈ Icc a u ∧ F s = 0}
  have hp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc continuousOn_const) (fun _ h => h.1)
  obtain ⟨v,hv,he⟩ := cross u (right_mem_Icc.mpr hu) h
  obtain ⟨s,⟨h₁,h₂⟩,h₃⟩ := hp.exists_isLeast ⟨v,hv,he⟩
  have hsb : b ≤ s := by
    by_contra! hh
    exact (hi s ⟨h₁.1,hh.le⟩).ne h₂
  apply (hs s ⟨hsb,h₁.2⟩ ?_).ne h₂
  intro x hx
  by_contra! hgt
  obtain ⟨y,hy,heq⟩ := cross x ⟨hx.1,hx.2.trans h₁.2⟩ hgt.le
  have hm : s ≤ y := h₃ ⟨⟨hy.1,hy.2.trans (hx.2.trans h₁.2)⟩,heq⟩
  exact hgt.ne (by rw [le_antisymm hx.2 (hm.trans hy.2),h₂])

variable {K μ b : ℝ}

theorem strict_trial (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hμ : amplitude (dev.pullbackMetric Φ) R Λ ≤ μ)
    (hl : Late (dev.pullbackMetric Φ) R Λ K t)
    (hb : Below (dev.pullbackMetric Φ) R Λ K μ t)
    (hm : 0 ≤ margin (dev.pullbackMetric Φ) R Λ K μ t) :
    let g := dev.pullbackMetric Φ
    Λ * energy g 1 t < allowance g R K μ t := by
  intro g
  let X := allowance g R K μ t
  let A := baseline g R Λ K t
  have hx : 0 < X := allowance_pos hl.reach.tip
    ((zero_lt_one.trans_le (amp_one hΛ _ _)).trans_le hμ) _ _ _
  obtain ⟨h,hc⟩ := late_bound hR hΛ hk W hμ hl hb
  have he' := neg_le_of_abs_le (correction_le hΛ W hl.reach.present h.base)
  have hi : unitCost Λ * improved g t ≤ X^2 :=
    (sub_nonneg.mp hm).trans (ceiling_bounds W hl μ).2
  have hq : 0 ≤ A * quartic g t := mul_nonneg h.positive.le (fourth_nn _ _)
  have hh := mul_le_mul_of_nonneg_left he' (unitCost_nn Λ)
  change (1 + unitCost Λ * (216*Λ^2)) * (A * quartic g t) ≤ X^2 at hc
  change unitCost Λ * (-(216*Λ^2 * (A * quartic g t))) ≤
    unitCost Λ * (improved g t - 1/16 * energy g 1 t ^ 2) at hh
  unfold unitCost at hi hc hh
  by_contra! hh'
  have hx' := pow_le_pow_left₀ hx.le hh' 2
  linarith only [hx',hi,hc,hh,hq,pow_pos hx 2]

theorem energy_cont (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (j : ℕ) :
    ContinuousOn (energy (dev.pullbackMetric Φ) j) (Icc (-R) t) := by
  have h := continuousOn_sliceCurvEnergy4 dev hΛ W j (neg_pos.mpr ht.2) (neg_le.mpr ht.1)
  rwa [neg_neg] at h

end TruthMines.Results.VacuumCumulativeContinuation
