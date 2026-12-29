/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Orders of vanishing and radial derivative estimates

The order predicates are abbreviations of Mathlib's asymptotic notation,
not independent notions of order. The radial and Euler estimates use
actual Fréchet derivatives on a real normed space.
-/

@[expose] public section
noncomputable section
open Filter Set Real Asymptotics
open scoped ContDiff Topology

namespace TruthMines.Core.Analysis.VanishingOrder

variable {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]
  {n : ℕ} {F : X → E}

/-- Convenient specialization of Mathlib's Big-O relation to powers of distance
from the origin. -/
abbrev Order (n : ℕ) (F : X → E) : Prop :=
  F =O[𝓝 0] (fun w => ‖w‖ ^ n)

/-- Infinite-order vanishing in the sense of asymptotic bounds. -/
abbrev Flat (F : X → E) : Prop := ∀ n, Order n F

/-- Explicit nonnegative-constant form of the native Big-O relation. -/
theorem order_bound_iff : Order n F ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝 0, ‖F w‖ ≤ C * ‖w‖ ^ n := by
  constructor
  · intro h
    obtain ⟨C,hc,hs⟩ := h.exists_pos
    exact ⟨C,hc.le,by simpa using hs.bound⟩
  · rintro ⟨C,_,hs⟩
    exact isBigO_iff.mpr ⟨C,by simpa using hs⟩

theorem order_zero (hc : ContinuousAt F 0) : Order 0 F := by
  simpa only [Order, pow_zero] using (hc.isBigO :
    F =O[𝓝 0] (fun _ : X => (1 : ℝ)))

/-- Multiplication adds vanishing orders. This is the native Big-O
multiplication law with the power convention for the comparison function. -/
theorem order_mul {R : Type*} [NormedRing R] {f g : X → R} {k : ℕ}
    (h : Order n f) (hg : Order k g) : Order (n+k) (fun w => f w * g w) := by
  simpa only [Order, pow_add] using h.mul hg

theorem order_mul_continuous_right {R : Type*} [NormedRing R] {f g : X → R}
    (h : Order n f) (hg : ContinuousAt g 0) : Order n (fun w => f w * g w) := by
  simpa only [Nat.add_zero] using order_mul h (order_zero hg)

theorem order_mul_continuous_left {R : Type*} [NormedRing R] {f g : X → R}
    (hf : ContinuousAt f 0) (h : Order n g) : Order n (fun w => f w * g w) := by
  simpa only [Nat.zero_add] using order_mul (order_zero hf) h

theorem order_weaken {k : ℕ} (h : Order n F) (hk : k ≤ n) : Order k F := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact h.trans (isLittleO_norm_pow_norm_pow hlt).isBigO
  · exact h

theorem order_eq_zero (h : Order (n+1) F) : F 0 = 0 := by
  have h' : F =O[𝓝 (0 : X)] (fun x => ‖x - 0‖ ^ (n+1)) := by
    simpa only [sub_zero] using h
  exact h'.eq_zero_of_norm_pow (Nat.succ_ne_zero n)

variable [NormedSpace ℝ X]

theorem segment_small {P : X → Prop} (h : ∀ᶠ v in 𝓝 (0 : X), P v) :
    ∀ᶠ w in 𝓝 (0 : X), ∀ t ∈ Icc (0 : ℝ) 1, P (t • w) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : X) hr] with w hw t ht
  apply hs
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hw

variable [NormedSpace ℝ E]

theorem segment_deriv (w : X) {s : ℝ} (hd : DifferentiableAt ℝ F (s • w)) :
    HasDerivAt (fun t : ℝ => F (t • w)) (fderiv ℝ F (s • w) w) s := by
  have hu : HasDerivAt (fun t : ℝ => t • w) w s := by
    simpa using (hasDerivAt_id' s).smul_const w
  exact hd.hasFDerivAt.comp_hasDerivAt s hu

theorem radial_order {f : X → ℝ} (hf : ∀ᶠ w in 𝓝 (0 : X), DifferentiableAt ℝ f w)
    (hz : f 0 = 0) (he : Order (n+1) (fun w => fderiv ℝ f w w)) :
    Order (n+1) f := by
  obtain ⟨C,hc,hs⟩ := order_bound_iff.mp he
  refine order_bound_iff.mpr ⟨C,hc,?_⟩
  filter_upwards [segment_small (hf.and hs)] with w hw
  let d := fun t : ℝ => fderiv ℝ f (t • w) w
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => f (x • w)) (d t) t := segment_deriv w (hw t ht).1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ d zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  simp only [one_smul, zero_smul, hz, sub_zero, div_one] at he
  have ha : fderiv ℝ f (t • w) (t • w) = t * d t := map_smul _ t w
  have hb := (hw t (Ioo_subset_Icc_self ht)).2
  change ‖fderiv ℝ f (t • w) (t • w)‖ ≤ _ at hb
  rw [ha, he, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mul_pow] at hb
  apply le_of_mul_le_mul_left _ ht.1
  have hn : t^(n+1) ≤ t := by
    rw [pow_succ]
    exact mul_le_of_le_one_left ht.1.le (pow_le_one₀ ht.1.le ht.2.le)
  exact hb.trans (by
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (by positivity))

/-- The extra zeroth-order term is the derivative of the radial factor. -/
theorem euler_order (hf : ∀ᶠ w in 𝓝 (0 : X), DifferentiableAt ℝ F w)
    (he : Order n (fun w => fderiv ℝ F w w + F w)) : Order n F := by
  obtain ⟨C,hc,hs⟩ := order_bound_iff.mp he
  refine order_bound_iff.mpr ⟨C,hc,?_⟩
  filter_upwards [segment_small (hf.and hs)] with w hw
  let d := fun t : ℝ => fderiv ℝ F (t • w) (t • w) + F (t • w)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => x • F (x • w)) (d t) t := by
    simpa only [d, map_smul, one_smul, add_comm] using
      (hasDerivAt_id' t).fun_smul (segment_deriv w (hw t ht).1)
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖d t‖ ≤ C * ‖w‖ ^ n := by
    apply (hw t (Ico_subset_Icc_self ht)).2.trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  simpa only [one_smul, zero_smul, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hd t ht).hasDerivWithinAt) hb

/-- The common induction step for an Euler defect controlled by two
vanishing fields. No differential equation for the controlling field is needed. -/
theorem euler_order_of_bound {A : Type*} [NormedAddCommGroup A]
    {u : X → A} {z : X → E} {K : ℝ}
    (hd : ∀ᶠ w in 𝓝 (0 : X), DifferentiableAt ℝ z w)
    (hu : Order n u) (hz : Order n z)
    (hbound : ∀ᶠ w in 𝓝 (0 : X),
      ‖fderiv ℝ z w w + z w‖ ≤ ‖w‖ * (K * (‖u w‖ + ‖z w‖))) :
    Order (n+1) z := by
  apply euler_order hd
  obtain ⟨C,hC,hh⟩ := order_bound_iff.mp hz
  obtain ⟨B,hB,hv⟩ := order_bound_iff.mp hu
  refine order_bound_iff.mpr ⟨|K| * (B+C),by positivity,?_⟩
  filter_upwards [hh,hv,hbound] with w hw hw' hq
  apply hq.trans
  have he := mul_le_mul (le_abs_self K) (add_le_add hw' hw) (by positivity) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg w)).trans
    (by rw [pow_succ]; exact le_of_eq (by ring))

end TruthMines.Core.Analysis.VanishingOrder
end
