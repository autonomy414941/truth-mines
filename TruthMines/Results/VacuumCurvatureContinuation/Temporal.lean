module

public import TruthMines.Results.VacuumCurvatureContinuation.Cost
public import TruthMines.Results.VacuumCurvatureContinuation.IterBound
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

def initialSize (A : Gauge) (R : ℝ) := Time.weight (3/4) (-R) * moment (magnitude A) (-R)

variable {A : Gauge} {R t : ℝ} {F : V → ℝ}

theorem Temporal.mag (h : Temporal A F R) : ContinuousOn (magnitude A) (cone R) :=
  by
    unfold magnitude
    have hc : ContinuousOn (fun p => (A p : V →L[ℝ] End)) (cone R) :=
      fun p hp => (h.reg p hp).continuousAt.continuousWithinAt
    exact (continuous_norm (E := V →L[ℝ] End)).comp_continuousOn hc

theorem Temporal.column (h : Temporal A F R) (ht : t ∈ Time.span R) :
    moment (magnitude A) t ≤ Time.envelope R (initialSize A R) (cost F) t :=
  column_estimate h.mag (fun p _ => norm_nonneg (A p)) h.cont ht
    (fun _ hx => line_integral ht hx h.reg h.cont h.time_le)

theorem Temporal.bound (h : Temporal A F R) : Time.Budget R (moment (magnitude A)) := by
  have hp : 0 ≤ initialSize A R := mul_nonneg
    (Time.weight_pos (neg_neg_of_pos h.finite.positive) _).le (four_nn _)
  exact (h.finite.hardy hp).dominate (moment_cont h.mag) (fun t _ => four_nn (profile (magnitude A) t))
    (fun _ ht => h.column ht)

end Average

end TruthMines.Results.VacuumCurvatureContinuation
