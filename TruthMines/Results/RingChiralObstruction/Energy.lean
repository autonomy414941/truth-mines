module

public import TruthMines.Results.RingChiralObstruction.Rotor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Real
open scoped RealInnerProductSpace

/-! Softening the norm at zero lets us discard the skew term completely.
An estimate on the full velocity of the error would charge the fast rotation. -/

private lemma soft_bound {f g : ℝ → V} {v : V} {C : ℝ} (hc : 0 ≤ C)
    (d : ∀ t, HasDerivAt f ((2 : ℝ) • cross v (f t) + g t) t)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖f t‖ ≤ ‖f 0‖ + C := by
  apply le_of_forall_pos_le_add
  intro ε he
  let u := fun s => √(‖f s‖^2 + ε^2)
  let u' := fun s => 2 * ⟪f s, g s⟫ / (2 * u s)
  have pos (s : ℝ) : 0 < u s := by unfold u; positivity
  have low (s : ℝ) : ‖f s‖ ≤ u s := by
    unfold u
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (sq_nonneg _)))
  have high : u 0 ≤ ‖f 0‖ + ε := by
    unfold u
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg (f 0)]⟩
  have du (s : ℝ) : HasDerivAt u (u' s) s := by
    have m := ((d s).norm_sq.add_const (ε^2)).sqrt
      (by change ‖f s‖^2 + ε^2 ≠ 0; positivity)
    rw [inner_add_right,real_inner_smul_right,cross_orth_right,mul_zero,zero_add] at m
    exact m
  have b (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖u' s‖ ≤ C := by
    unfold u'
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos zero_lt_two (pos s)),abs_mul,
      abs_of_pos zero_lt_two,div_le_iff₀ (mul_pos zero_lt_two (pos s))]
    have m := (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul (low s) (h s (Ico_subset_Icc_self hs)) (norm_nonneg _) (pos s).le
    linarith
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (du x).hasDerivWithinAt) b t ht
  rw [Real.norm_eq_abs,sub_zero] at e
  linarith [le_abs_self (u t-u 0),low t,mul_le_of_le_one_right hc ht.2]

/-- Frame velocity of the variation. Its error is relative to that velocity. -/
structure Motion (v b : V) (W : ℝ → V) : Prop where
  rate : ∀ t, ∃ e : V, HasDerivAt W (b + (2 : ℝ) • cross v (W t) + e) t ∧
    ‖e‖ ≤ ‖v‖ / 48 * ‖W t‖

namespace Motion

variable {v b : V} {W : ℝ → V} (h : Motion v b W)
include h

theorem estimate {k m : ℝ} (hk : ‖v‖ / 48 ≤ k) (hm : 0 ≤ m) (small : k < 1)
    {M : ℝ → V} (sol : Rotor.Solution v b M)
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ‖M t‖ ≤ m) :
    (1-k)*‖W 1 - M 1‖ ≤ ‖W 0‖ + k*m := by
  choose g d e using h.rate
  let f := fun t => W t - M t
  have df (t : ℝ) : HasDerivAt f ((2 : ℝ) • cross v (f t) + g t) t := by
    convert (d t).sub (sol.rate t) using 1
    unfold f
    rw [cross_sub]
    module
  have pos : 0 ≤ k := (by positivity : 0 ≤ ‖v‖/48).trans hk
  obtain ⟨s,hs,maxi⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (fun t _ => (df t).continuousAt.norm.continuousWithinAt)
  have norm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖g t‖ ≤ k * (‖f s‖ + m) := by
    apply (e t).trans
    refine mul_le_mul hk ?_ (norm_nonneg _) pos
    have z : W t = f t + M t := (sub_add_cancel _ _).symm
    rw [z]
    exact (norm_add_le ..).trans (add_le_add (maxi ht) (bound t ht))
  have r := soft_bound (by positivity) df norm hs
  have f0 : f 0 = W 0 := by simp [f,sol.init]
  rw [f0] at r
  have r1 : ‖f 1‖ ≤ ‖f s‖ := maxi (right_mem_Icc.mpr zero_le_one)
  change (1-k)*‖f 1‖ ≤ _
  nlinarith

/-- At fixed endpoint, the compensating velocity is controlled by the base variation. -/
theorem inner_bound (hv : ‖v‖ ≤ radius) (z : W 1 = 0) :
    49 * ‖b‖ ≤ 160 * ‖W 0‖ := by
  obtain ⟨M,d,m,l⟩ := Rotor.inside hv b
  have k : ‖v‖/48 ≤ 1/20 := by unfold radius at hv; linarith [pi_upper]
  have a := h.estimate k (norm_nonneg _) (by norm_num) d m
  rw [z,zero_sub,norm_neg] at a
  linarith

/-- Opposite endpoints almost focus, with uniform control in angular directions. -/
theorem outer_bound (hv : ‖v‖ = π) (o : ⟪v,b⟫ = 0) (z : W 0 = 0) :
    ‖W 1‖ ≤ ‖b‖/44 := by
  obtain ⟨M,d,m,l⟩ := Rotor.pole hv o
  have k : ‖v‖/48 ≤ 1/12 := by linarith [pi_lt_four]
  have a := h.estimate (k := ‖v‖/48) le_rfl (show 0 ≤ ‖b‖/π by positivity)
    (by linarith) d m
  rw [l,sub_zero,z,norm_zero,zero_add,hv] at a
  rw [show π/48 * (‖b‖/π) = ‖b‖/48 by field_simp] at a
  rw [hv] at k
  nlinarith [norm_nonneg (W 1)]

end Motion

end TruthMines.Results.RingChiralObstruction
