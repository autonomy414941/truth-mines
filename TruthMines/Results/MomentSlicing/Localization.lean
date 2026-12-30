module

public import TruthMines.Results.MomentSlicing.Passage
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced

/-!
# Adapt the spatial support to each transport scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d : ℕ} {R r H : ℝ} {f : Test d}

def window (d : ℕ) (R : ℝ) : Test d :=
  ⟨fun x => min 1 (max 0 ((3*R-‖x‖)/R)), by fun_prop⟩

lemma window_eval (R : ℝ) (x : Space d) :
    window d R x = min 1 (max 0 ((3*R-‖x‖)/R)) := rfl

lemma window_bounds (R : ℝ) (x : Space d) : window d R x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

lemma window_one (hR : 0 < R) {x : Space d} (h : ‖x‖ ≤ 2*R) : window d R x = 1 := by
  rw [window_eval,min_eq_left (le_max_of_le_right ((one_le_div hR).mpr (by linarith)))]

lemma window_support (hR : 0 < R) (f : Test d) : vanishes (window d R * f) (5*R) := by
  intro x hx
  rw [ContinuousMap.mul_apply,window_eval,max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (by linarith) hR.le),min_eq_right zero_le_one,zero_mul]

lemma window_lip (hR : 0 < R) (x y : Space d) :
    |window d R x - window d R y| ≤ dist x y / R := by
  refine (Envelope.clipped_change ..).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hR,abs_sub_comm,dist_eq_norm_sub]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le ..) hR.le

lemma local_lip (hr : 0 < r) (hR : r ≤ R) (hH : 0 < H)
    (hf : ∀ x, |f x| ≤ H) (hl : ∀ x y, |f x - f y| ≤ H/r * dist x y) (x y : Space d) :
    |(window d R * f) x - (window d R * f) y| ≤ 2*H/r * dist x y := by
  have hp := hr.trans_le hR
  simp only [ContinuousMap.mul_apply]
  rw [show ∀ a b c e : ℝ, a*b-c*e = a*(b-e)+(a-c)*e by intros;ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (window_bounds R x).1]
  refine (add_le_add (mul_le_mul (window_bounds R x).2 (hl x y) (abs_nonneg _) zero_le_one)
    (mul_le_mul (window_lip hp x y) (hf y) (abs_nonneg _)
      (div_nonneg dist_nonneg hp.le))).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left dist_nonneg hr hR) hH.le)).trans_eq ?_
  ring

variable (A : Averages d)

lemma average_size (hr : 0 < r) (hf : ∀ x, |f x| ≤ H) (x : Space d) :
    |A.smooth r f x| ≤ H := abs_le.mpr <| A.smooth_mem hr fun _ _ => abs_le.mp (hf _)

lemma local_size (R : ℝ) (hf : ∀ x, |f x| ≤ H) (x : Space d) :
    |(window d R * f) x| ≤ H := by
  rw [ContinuousMap.mul_apply,abs_mul,abs_of_nonneg (window_bounds R x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (window_bounds R x).2).trans (hf _)

lemma local_eq (hr : 0 < r) (hR : r ≤ R) (f : Test d) {x : Space d} (hx : ‖x‖ ≤ R) :
    A.smooth r f x = A.smooth r (window d R * f) x := by
  have he (z : Space d) (hz : ‖z‖ ≤ r) : f (x+z) = (window d R * f) (x+z) := by
    rw [ContinuousMap.mul_apply,window_one (hr.trans_le hR) (by
      linarith [norm_add_le x z]),one_mul]
  exact le_antisymm (A.smooth_mono hr fun z hz => (he z hz).le)
    (A.smooth_mono hr fun z hz => (he z hz).ge)

variable [NeZero d] {L : ℝ}

lemma local_loss (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hL : 0 < L)
    (hr : 0 < r) (hR : r ≤ R) (hu : R ≤ 1) (hf : ∀ x, |f x| ≤ H) :
    |(∫ z, A.smooth r f z.val ∂trunc μ L) - read μ L (A.smooth r (window d R * f))| ≤
      μ.real {x | L*R ≤ ‖x‖} * (2*H) := by
  let F (x : Space d) := A.smooth r f (clip L x).val
  let G (x : Space d) := A.smooth r (window d R * f) (L⁻¹ • x)
  let s := {x : Space d | L*R ≤ ‖x‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const (by fun_prop)
  have he (x : Space d) : |F x - G x| ≤ s.indicator (fun _ => 2*H) x := by
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
      refine ((abs_sub ..).trans (add_le_add (average_size A hr hf _)
        (average_size A hr (local_size R hf) _))).trans_eq ?_
      ring
    rw [indicator_of_notMem h]
    have h' : ‖x‖ < L*R := lt_of_not_ge h
    have ha := h'.trans_le (mul_le_of_le_one_right hL.le hu)
    have hx : ‖L⁻¹ • x‖ ≤ R := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hL]
      exact h'.le
    unfold F G
    rw [clip_inside ha,local_eq A hr hR f hx,sub_self,abs_zero]
  have hi : Integrable F μ := Integrable.of_bound (by unfold F; fun_prop) H
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact average_size A hr hf _)
  have hj : Integrable G μ := Integrable.of_bound (by unfold G; fun_prop) H
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact average_size A hr (local_size R hf) _)
  rw [trunc_integral μ L (by fun_prop)]
  change |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| ≤ _
  rw [← integral_sub hi hj]
  refine (abs_integral_le_integral_abs ..).trans
    ((integral_mono (hi.sub hj).abs ((integrable_const _).indicator hs) he).trans_eq ?_)
  rw [integral_indicator_const _ hs,smul_eq_mul]

end TruthMines.MomentSlicing
