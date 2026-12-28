module

public import TruthMines.Results.VacuumCumulativeContinuation.FirstContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # First derivative energy at the inverse-radius scale times cumulative amplification -/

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

variable {K μ b : ℝ}

theorem initial_comparison (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hl : Late (dev.pullbackMetric Φ) R Λ K b) :
    let g := dev.pullbackMetric Φ
    ∃ μ, amplitude g R Λ ≤ μ ∧ 0 ≤ margin g R Λ K μ b ∧
      ∀ s ∈ Icc (-R) b, Λ * energy g 1 s < allowance g R K μ s := by
  intro g
  have hb := hl.reach.present
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((energy_cont hΛ W hb 1).const_mul Λ)
  let Z := unitCost Λ * improved g b
  let L := max (N+1) (Real.sqrt (2*|Z|))
  let μ := max (amplitude g R Λ) (L*R)
  have hμ : amplitude g R Λ ≤ μ := le_max_left _ _
  have hp := zero_le_one.trans ((amp_one hΛ g R).trans hμ)
  have hlo : L ≤ allowance g R K μ (-R) := by
    have h₀ : growth g R K (-R) = 1 := by simp [growth,spent]
    rw [allowance,h₀,mul_one,neg_neg,← div_eq_mul_inv,le_div_iff₀ hR]
    exact le_max_right _ _
  have hi (s : ℝ) (hs : s ∈ Icc (-R) b) : L ≤ allowance g R K μ s :=
    hlo.trans (allowance_mono W hb (drive_pos hΛ hk).le hp
      (left_mem_Icc.mpr hb.1) hs hs.1)
  refine ⟨μ,hμ,sub_nonneg.mpr ?_,fun s hs => ?_⟩
  · have hh := (le_max_right (N+1) (Real.sqrt (2*|Z|))).trans (hi b (right_mem_Icc.mpr hb.1))
    have hh' := (Real.sqrt_le_iff.mp hh).2
    refine le_trans ?_ (ceiling_bounds W hl μ).1
    change Z ≤ allowance g R K μ b ^ 2 * (1/2)
    linarith only [hh',le_abs_self Z]
  · have hh := (le_max_left (N+1) (Real.sqrt (2*|Z|))).trans (hi s hs)
    have hh' : Λ * energy g 1 s ≤ N := (le_abs_self _).trans (hN s hs)
    linarith only [hh,hh']

theorem first_energy (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hb : b ∈ times R)
    (hl : ∀ s ∈ Ico b 0, Late (dev.pullbackMetric Φ) R Λ K s) :
    let g := dev.pullbackMetric Φ
    ∃ μ, 0 < μ ∧ ∀ t ∈ times R, energy g 1 t ≤ allowance g R K μ t := by
  intro g
  obtain ⟨μ,hμ,hq,hi⟩ := initial_comparison hR hΛ hk W (hl b (left_mem_Ico.mpr hb.2))
  refine ⟨μ,(zero_lt_one.trans_le (amp_one hΛ _ _)).trans_le hμ,fun t ht => ?_⟩
  refine (le_mul_of_one_le_left (energy_nn g 1 t) (by linarith : 1 ≤ Λ)).trans ?_
  rcases le_total t b with hh|hh
  · exact (hi t ⟨ht.1,hh⟩).le
  let F (s : ℝ) := Λ * energy g 1 s - allowance g R K μ s
  have hc : ContinuousOn F (Icc (-R) t) :=
    ((energy_cont hΛ W ht 1).const_mul Λ).sub (allowance_cont W ht K μ)
  apply le_of_lt
  apply sub_neg.mp
  refine no_contact (u := t) (F := F) hb.1 hh hc (fun s hs => sub_neg.mpr (hi _ hs)) ?_
  intro s hs hp
  have ht' : s ∈ times R := ⟨hb.1.trans hs.1,hs.2.trans_lt ht.2⟩
  have hbelow : Below g R Λ K μ s := fun u hu => sub_nonpos.mp (hp _ hu)
  have hm := (margin_cont W ht' K μ).mono (Icc_subset_Icc_left hb.1)
  have hh' := interval_increase hm (fun u hu =>
    margin_increase hR hΛ hk W hμ (hl u ⟨hu.1.le,hu.2.trans ht'.2⟩)
      (fun v hv => hbelow v ⟨hv.1,hv.2.trans hu.2.le⟩) (hb.1.trans_lt hu.1))
  have hq' := hq.trans (hh' (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1)
  exact sub_neg.mpr (strict_trial hR hΛ hk W hμ (hl s ⟨hs.1,ht'.2⟩) hbelow hq')

end TruthMines.Results.VacuumCumulativeContinuation
