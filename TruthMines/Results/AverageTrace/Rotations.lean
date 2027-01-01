module

public import TruthMines.Results.AverageTrace.Relative

/-!
# Propagating phase agreement by halving rotations
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {a b c t u δ E B L : ℝ} {z v q w α β γ : ℂ}
variable {M : ℂ → Prop} {φ F G : ℂ → ℂ} {n : ℕ}

/-- Simultaneous hits for any two short rotations. -/
structure Abundant (M : ℂ → Prop) (a : ℝ) : Prop where
  unit : ∀ {z}, M z → ‖z‖ = 1
  triple : ∀ {v w : ℂ}, ‖v‖ = 1 → ‖1-v‖ ≤ 10*a → ‖w‖ = 1 → ‖1-w‖ ≤ 10*a →
    ∃ z, M z ∧ ‖1-z‖ ≤ 5*a ∧ M (v*z) ∧ M (w*z)

/-- Phase consistency conditions forced by small errors in products
of two, three, and four Fourier values. -/
structure Matches (M : ℂ → Prop) (φ : ℂ → ℂ) (b t : ℝ) : Prop where
  unit : ∀ {z}, M z → ‖φ z‖ = 1
  nearby : ∀ {z w}, M z → M w → ‖z-w‖ ≤ b → ‖1-φ z*conj (φ w)‖ ≤ t
  three : ∀ {z w v}, M z → M w → M v → z*w = v → ‖1-φ z*φ w*conj (φ v)‖ ≤ t
  four : ∀ {z w v q}, M z → M w → M v → M q → z*q = w*v →
    ‖1-φ z*conj (φ w)*conj (φ v)*φ q‖ ≤ t

lemma Matches.transport (h : Matches M φ b t)
    (hz : M z) (hw : M w) (hv : M v) (hq : M q) (he : z*q = w*v) :
    ‖φ z-φ w‖ ≤ t + ‖φ v-φ q‖ := by
  have hh := h.four hz hw hv hq he
  rw [show φ z*conj (φ w)*conj (φ v)*φ q =
      (φ z*conj (φ w))*conj (φ v*conj (φ q)) by rw [map_mul,starRingEnd_self_apply]; ring,
    unit_dist (by rw [norm_mul,Complex.norm_conj,h.unit hv,h.unit hq,one_mul])] at hh
  have hl := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (φ v*conj (φ q)) (φ z*conj (φ w))
  rw [unit_dist (h.unit hw),unit_dist (h.unit hq),norm_sub_rev (φ w),norm_sub_rev (φ q)] at hl
  linarith

lemma Matches.dilate (h : Matches M φ b t) (ha : 10*a ≤ 1) (hm : Abundant M a)
    (ht : 0 ≤ t) (hz : M z) (hw : M w) (hd : ‖z-w‖ ≤ 10*a)
    (hn : ‖z-w‖ ≤ (4/3)^n*b) : ‖φ z-φ w‖ ≤ 3^n*t := by
  induction n generalizing z w with
  | zero =>
    simp only [pow_zero,one_mul] at hn ⊢
    have hh := h.nearby hz hw hn
    rwa [unit_dist (h.unit hw),norm_sub_rev] at hh
  | succ n ih =>
    let r := w*conj z
    have hr : ‖r‖ = 1 := by rw [show r = w*conj z from rfl,norm_mul,Complex.norm_conj,
      hm.unit hz,hm.unit hw,one_mul]
    have hr' : ‖1-r‖ = ‖z-w‖ := unit_dist (hm.unit hz) w
    obtain ⟨u,hu,hu',hu''⟩ := half_rotation hr ((hr'.le.trans hd).trans ha)
    rw [hr'] at hu''
    have hs : ‖1-u‖ ≤ 10*a := by linarith [norm_nonneg (z-w)]
    have hl : ‖1-u‖ ≤ (4/3)^n*b := by rw [pow_succ] at hn; linarith
    obtain ⟨v,hv,_,hm₁,hm₂⟩ := hm.triple hu hs hr (hr'.le.trans hd)
    have h₁ := turn_dist (hm.unit hv) u
    have h₂ : ‖u*v-r*v‖ = ‖1-u‖ := by
      conv_lhs => arg 1; rhs; rw [← hu',mul_assoc]
      exact turn_dist (hm.unit hm₁) u
    have hh₁ := ih hv hm₁ (h₁.le.trans hs) (h₁.le.trans hl)
    have hh₂ := ih hm₁ hm₂ (h₂.le.trans hs) (h₂.le.trans hl)
    have he : z*(r*v) = w*v := by
      unfold r
      rw [← mul_assoc z, mul_left_comm z w, mul_conj_unit (hm.unit hz),mul_one]
    rw [pow_succ]
    have hh := h.transport hz hw hv hm₂ he
    linarith only [hh,hh₁,hh₂,norm_sub_le_norm_sub_add_norm_sub (φ v) (φ (u*v)) (φ (r*v)),
      le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := n))]

private lemma halving_count (hL : 10 ≤ L) (hb : exp (-L) ≤ b) :
    ∃ n : ℕ, 1 ≤ (4/3)^n*b ∧ (3:ℝ)^n ≤ exp (10*L) := by
  let k := ⌈L⌉₊
  have hk : L ≤ k := Nat.le_ceil L
  have hk' : (k:ℝ) < L+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨4*k,?_,?_⟩
  · have hh : exp L ≤ ((4/3:ℝ)^4)^k := by
      refine (exp_le_exp.mpr (show L ≤ k*1 by linarith)).trans ?_
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) k
    rw [pow_mul]
    exact (by rw [← exp_add,add_neg_cancel,exp_zero] : (1:ℝ) ≤ exp L*exp (-L)).trans
      (mul_le_mul hh hb (exp_pos _).le (by positivity))
  · have he : 3 ≤ exp (2:ℝ) := by linarith [add_one_le_exp (2:ℝ)]
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) he (4*k)).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith

lemma Matches.anchor (h : Matches M φ b (exp (-(100*L)))) (ha : 0 < a) (ha' : 10*a ≤ 1)
    (hm : Abundant M a) (hL : 10 ≤ L) (hb : exp (-L) ≤ b) :
    ∃ z, M z ∧ ‖1-φ z‖ ≤ exp (-(3*L)) := by
  have h₀ : ‖1-(1:ℂ)‖ ≤ 10*a := by simp [ha.le]
  obtain ⟨z,hz,hf,_⟩ := hm.triple norm_one h₀ norm_one h₀
  obtain ⟨w,hw,_,hv,_⟩ := hm.triple (hm.unit hz) (by linarith) norm_one h₀
  obtain ⟨n,hn,hn'⟩ := halving_count hL hb
  have hw' : ‖w-z*w‖ ≤ 10*a := by rw [turn_dist (hm.unit hw)]; linarith
  have hu := h.dilate ha' hm (exp_pos _).le hw hv hw' (hw'.trans (ha'.trans hn))
  have ht := h.three hz hw hv rfl
  rw [unit_dist (h.unit hv)] at ht
  have hh := norm_sub_le_norm_sub_add_norm_sub (φ w) (φ (z*w)) (φ z*φ w)
  rw [turn_dist (h.unit hw)] at hh
  refine ⟨z,hz,hh.trans ((add_le_add (hu.trans
    (mul_le_mul_of_nonneg_right hn' (exp_pos _).le)) ht).trans ?_)⟩
  rw [← exp_add]
  have h₁ := exp_le_exp.mpr (show -(100*L) ≤ 10*L+ -(100*L) by linarith)
  exact (add_le_add le_rfl h₁).trans (exp_twice (by linarith))

end

end TruthMines.Results.AverageTrace
