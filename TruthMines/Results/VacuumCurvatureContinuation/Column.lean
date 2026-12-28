module

public import TruthMines.Results.VacuumCurvatureContinuation.Dilate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control of every concentration scale by vertical transport -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Average

variable {R t r C : ℝ} {f g : V → ℝ}

theorem trace_cont {P : Type*} [MetricSpace P] {K : Set P} {v a u : P → ℝ}
    (hk : IsCompact K) (hg : ContinuousOn g (cone R)) (hv : ContinuousOn v K)
    (ha : ContinuousOn a K) (hu : ContinuousOn u K) (hm : MapsTo u K (Time.span R))
    (ht : ∀ p ∈ K, v p < 0) (hr : ∀ p ∈ K, 0 < a p) :
    ContinuousOn (fun p => traceRms g (v p) (a p) (u p)) K := by
  refine peak_cont (F := fun p => profile g (u p)) (r := fun p => ratio (v p) (u p)*a p)
    hk (on_profile hg hu hm) ?_ ?_
  · exact (hv.neg.div hu.neg fun _ h => (neg_pos.mpr (hm h).2).ne').mul ha
  exact fun p h => mul_pos (div_pos (neg_pos.mpr (ht _ h)) (neg_pos.mpr (hm h).2)) (hr _ h)

theorem first_bound (hf : ContinuousOn f (cone R)) (ht : t ∈ Time.span R)
    (hc : 0 ≤ C) (hh : ∀ x ∈ ball, |profile f (-R) x| ≤ C) (hr : 0 < r) (z : Space) :
    two (masked r z (past f t (-R))) ≤ coverCost*C * Real.sqrt (r^3) := by
  have hv := left_mem_Icc.mpr ht.1
  have ha := ratio_mem ht.2 ht.1
  have hp := ht.1.trans_lt ht.2

  have h₁ : ContinuousOn (past f t (-R)) ball :=
    (past_cont hf ht).comp (f := fun x => (-R,x)) (by fun_prop) fun _ h => ⟨hv,h⟩
  have h₂ (x : Space) (hx : x ∈ ball) : |past f t (-R) x| ≤ C := by
    rw [past_eq _ _ hp]
    exact hh _ (shrink_into hx ⟨ha.1.le,ha.2⟩)
  have h := rms_sup h₁ hc h₂ hr z
  rw [rms_eq] at h
  exact (div_le_iff₀ (by positivity)).mp h

theorem column_estimate (hf : ContinuousOn f (cone R)) (hn : ∀ p ∈ cone R, 0 ≤ f p)
    (hg : ContinuousOn g (cone R)) (ht : t ∈ Time.span R)
    (hc : 0 ≤ C) (hh : ∀ x ∈ ball, |profile f (-R) x| ≤ C)
    (he : ∀ x ∈ ball, profile f t x ≤ past f t (-R) x + ∫ s in (-R)..t, past g t s x)
    (hr : 0 < r) :
    peakRms (profile f t) r ≤ coverCost*C + ∫ s in (-R)..t, traceRms g t r s := by
  obtain ⟨z,hz,hm,_⟩ := rms_peak (profile_cont hf ht) r
  rw [hm,rms_eq,div_le_iff₀ (by positivity),add_mul,← intervalIntegral.integral_mul_const]
  let G := fun s => masked r z (past g t s)
  have hG : ContinuousOn G.uncurry (Icc (-R) t ×ˢ ball) := by
    refine ContinuousOn.mul ?_ (past_cont hg ht)
    unfold cutoff
    fun_prop
  have hk : ContinuousOn (past f t (-R)) ball :=
    (past_cont hf ht).comp (f := fun x => (-R,x)) (by fun_prop)
      fun _ h => ⟨left_mem_Icc.mpr ht.1,h⟩
  have hq : ContinuousOn (traceRms g t r) (Icc (-R) t) :=
    trace_cont (v := fun _ => t) (a := fun _ => r) (u := id) isCompact_Icc hg
      continuousOn_const continuousOn_const continuousOn_id (fun _ h => Time.earlier ht h)
      (fun _ _ => ht.2) (fun _ _ => hr)
  refine le_trans ?_ (add_le_add (first_bound hf ht hc hh hr z) le_rfl)
  refine vertical ht.1 hG (masked_cont (profile_cont hf ht) r z)
    (fun x hx => mul_nonneg (cutoff_le _ _ _).1 (hn _ (scaled_mem ht hx))) (masked_cont hk r z)
    (hq.mul_const _) (fun _ hs => past_mask hg ht hs hr hz) ?_
  intro x hx
  unfold G masked
  rw [intervalIntegral.integral_const_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (he x hx) (cutoff_le _ _ _).1

end Average

end TruthMines.Results.VacuumCurvatureContinuation
