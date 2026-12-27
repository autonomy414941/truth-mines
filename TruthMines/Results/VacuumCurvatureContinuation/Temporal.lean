module

public import TruthMines.Results.VacuumCurvatureContinuation.Cost
public import TruthMines.Results.VacuumCurvatureContinuation.IterBound
public import TruthMines.Results.VacuumCurvatureContinuation.ScaleTransfer
public import TruthMines.Results.VacuumCurvatureContinuation.BulkTransfer
public import TruthMines.Results.VacuumCurvatureContinuation.Strip
public import TruthMines.Results.VacuumCurvatureContinuation.NearEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vertical primitives in a temporal gauge -/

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

namespace Average

theorem time_deriv (x : Space) (s : ℝ) :
    HasDerivAt (fun u => event u x) timeUnit s := by
  simpa only [event_sum,one_smul] using
    (((hasDerivAt_id' s).smul_const timeUnit).add_const (includeSpace x))

theorem line_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {R t : ℝ} {x : Space} (ht : t ∈ Time.span R) (hx : x ∈ ball)
    {A : V → Y} {F : V → ℝ}
    (ha : ∀ p ∈ cone R, ContDiffAt ℝ 1 A p)
    (hc : ContinuousOn F (cone R))
    (hd : ∀ p ∈ cone R, ‖fderiv ℝ A p timeUnit‖ ≤ F p) :
    ‖A (location t x)‖ ≤ ‖A (event (-R) ((-t) • x))‖ +
        ∫ s in (-R)..t, F (event s ((-t) • x)) := by
  let q := fun s => event s ((-t) • x)
  let d := fun s => fderiv ℝ A (q s) timeUnit
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun s =>
    (time_deriv _ s).continuousAt
  have hm : MapsTo q (Icc (-R) t) (cone R) := fun _ hs => scaled_early ht hx hs
  have hi : ContinuousOn d (Icc (-R) t) := by
    intro s hs
    exact (((ha _ (hm hs)).continuousAt_fderiv one_ne_zero).comp
      (hq.continuousAt (x := s)) |>.clm_apply continuousAt_const).continuousWithinAt
  have hh : (∫ s in (-R)..t, d s) = A (q t) - A (q (-R)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A ∘ q)
      ?_ (hi.intervalIntegrable_of_Icc ht.1)
    rw [uIcc_of_le ht.1]
    intro s hs
    exact ((ha _ (hm hs)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      (time_deriv _ s)
  apply (norm_le_norm_sub_add (A (q t)) (A (q (-R)))).trans
  rw [add_comm,← hh]
  exact add_le_add le_rfl (intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall (fun _ hs => hd _ (hm (Ioc_subset_Icc_self hs))))
    ((hc.comp hq.continuousOn hm).intervalIntegrable_of_Icc ht.1))

structure Temporal (A : Gauge) (F : V → ℝ) (R : ℝ) : Prop where
  reg : ∀ p ∈ cone R, ContDiffAt ℝ 1 A p
  cont : ContinuousOn F (cone R)
  sign : ∀ p ∈ cone R, 0 ≤ F p
  field_le : ∀ p ∈ cone R, ∀ v u : V, ‖field A p v u‖ ≤ F p * ‖v‖ * ‖u‖
  time_le : ∀ p ∈ cone R, ‖fderiv ℝ A p timeUnit‖ ≤ F p
  finite : Time.Budget R (cost F)

def magnitude (A : Gauge) (p : V) := ‖A p‖

variable {A : Gauge} {R t : ℝ} {F : V → ℝ}

theorem Temporal.mag (h : Temporal A F R) : ContinuousOn (magnitude A) (cone R) :=
  by
    unfold magnitude
    have hc : ContinuousOn (fun p => (A p : V →L[ℝ] End)) (cone R) :=
      fun p hp => (h.reg p hp).continuousAt.continuousWithinAt
    exact (continuous_norm (E := V →L[ℝ] End)).comp_continuousOn hc

theorem Temporal.trim (h : Temporal A F R) {r : ℝ} (hr : 0 < r) (hs : r ≤ R) :
    Temporal A F r :=
  ⟨fun _ hp => h.reg _ (cone_subset hs hp), h.cont.mono (cone_subset hs),
    fun _ hp => h.sign _ (cone_subset hs hp), fun _ hp => h.field_le _ (cone_subset hs hp),
    fun _ hp => h.time_le _ (cone_subset hs hp), h.finite.cut hr hs⟩

theorem Temporal.column (h : Temporal A F R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Time.span R, ∀ r : ℝ, 0 < r →
      peakRms (profile (magnitude A) t) r ≤ C + ∫ s in (-R)..t, traceRms F t r s := by
  obtain ⟨K,hK⟩ := ball_compact.exists_bound_of_continuousOn
    (profile_cont h.mag (Time.initial h.finite.positive))
  refine ⟨coverCost * |K|,mul_nonneg cover_pos.le (abs_nonneg _),fun t ht r =>
    column_estimate (r := r) h.mag (fun p _ => norm_nonneg (A p)) h.cont ht (abs_nonneg K)
      (fun x hx => ?_) (fun _ hx => line_integral ht hx h.reg h.cont h.time_le)⟩
  rw [← Real.norm_eq_abs]
  exact (hK _ hx).trans (le_abs_self _)

theorem Temporal.bound (h : Temporal A F R) : Time.Budget R (bulk (magnitude A)) := by
  obtain ⟨_,hc,he⟩ := h.column
  exact bulk_transfer h.mag h.cont hc h.finite (fun t ht => he t ht 1 zero_lt_one)

theorem Temporal.small (h : Temporal A F R) {D : ℝ} (hd : 0 < D) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ t ∈ Time.span r, D * (-t) * moment (magnitude A) t ≤ 1 := by
  obtain ⟨u,hu,hl⟩ := h.finite.small (half_pos (one_div_pos.mpr hd))
  have h' := h.trim (neg_pos.mpr hu.2) (neg_le.mp hu.1)
  obtain ⟨C,hc,he⟩ := h'.column
  have hm : Tendsto (fun t : ℝ => 2*((-t)*C)) Time.edge (𝓝 0) := by
    have h₀ : ContinuousAt (fun t : ℝ => 2*((-t)*C)) 0 := by fun_prop
    simpa using (h₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0)))
  apply Time.choose_tail h.finite.positive
  filter_upwards [Time.on_tail (neg_pos.mpr hu.2),
    hm.eventually (gt_mem_nhds (half_pos (one_div_pos.mpr hd)))] with t ht hs
  have hi := scale_transfer h'.mag h'.cont ht hc (he _ ht)
  have hlt : u ≤ t := by simpa only [neg_neg] using ht.1
  have hj := hl t ⟨hu.1.trans hlt,ht.2⟩ hlt
  rw [mul_assoc,mul_comm D,← le_div_iff₀ hd]
  refine hi.trans ?_
  rw [Time.total,neg_neg]
  change 2*((-t)*C) < _ at hs
  linarith

end Average

end TruthMines.Results.VacuumCurvatureContinuation
