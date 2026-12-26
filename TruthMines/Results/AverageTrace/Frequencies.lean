module

public import TruthMines.Results.AverageTrace.LargeTriple

/-!
# Quantitative propagation around a small Fourier arc
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real
open scoped ComplexConjugate

open Polynomial

variable {a E : ℝ} {u v t : ℂ}

lemma radial_gap (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a/2 ≤ 1 - exp (-a) ∧ 1-exp (-a) ≤ a := by
  constructor
  · rw [exp_neg]
    have h := one_div_le_one_div_of_le (by positivity) (add_one_le_exp a)
    rw [one_div,one_div] at h
    have hh : (a+1)⁻¹ ≤ 1-a/2 := by
      rw [← one_div,div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith [add_one_le_exp (-a)]

lemma norm_damped (x : ℂ) (hx : ‖x‖ = 1) (a : ℝ) :
    ‖(exp (-a):ℂ)*x‖ = exp (-a) := by
  rw [norm_mul,hx,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

lemma freq_mul {x y : ℂ} (hx : ‖x‖ = 1) :
    ‖1-x*y‖ ≤ ‖1-x‖ + ‖1-y‖ := by
  rw [show 1-x*y = (1-x) + x*(1-y) by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul,hx,one_mul])

lemma freq_conj (x : ℂ) : ‖1-conj x‖ = ‖1-x‖ := by
  rw [← map_one (starRingEnd ℂ),← map_sub,RCLike.norm_conj,map_one]

lemma arc_ratio (ha : 0 < a) (ha' : a ≤ 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu' : ‖1-u‖ ≤ 32*a) (hv' : ‖1-v‖ ≤ 10^7*a)
    (z : ℂ) (hz : ‖z‖ = 1) :
    poissonKernel 0 (u*exp (-a)) z ≤
      (1+10^8)^2 * poissonKernel 0 ((exp (-a):ℂ)*v) z := by
  have he : ‖u*(exp (-a):ℂ)‖ = exp (-a) := by rw [mul_comm,norm_damped u hu]
  have hr : exp (-a) < 1 := exp_lt_one_iff.mpr (by linarith)
  apply pk_ratio (he.trans_lt hr) ((norm_damped v hv _).trans he.symm) _ (by norm_num) _ hz
  rw [he,mul_comm u,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have hh := norm_sub_le_norm_sub_add_norm_sub u 1 v
  rw [norm_sub_rev u 1] at hh
  linarith [mul_le_of_le_one_left (norm_nonneg (u-v)) hr.le,(radial_gap ha.le ha').1]

/-- For two prescribed small rotations, three corresponding values are large. -/
lemma arc_triple (ha : 0 < a) (ha' : a ≤ 1) (hE : 1 ≤ E) (hu : ‖u‖ = 1)
    (ht : ‖t‖ = 1) (ht' : ‖1-t‖ ≤ 32*a)
    (hv : ‖v‖ = 1) (hu' : ‖1-u‖ ≤ 32*a) (hv' : ‖1-v‖ ≤ 10^7*a)
    (P : ℂ[X]) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ exp E)
    (hs : exp (-E) ≤ ‖P.eval ((exp (-a):ℂ)*v)‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖1-z‖ ≤ 5*a ∧ exp (-(10^20*E)) ≤ ‖P.eval z‖ ∧
      exp (-(10^20*E)) ≤ ‖P.eval (u*z)‖ ∧ exp (-(10^20*E)) ≤ ‖P.eval (t*z)‖ := by
  have hr : exp (-a) < 1 := exp_lt_one_iff.mpr (by linarith)
  have he := arc_ratio ha ha' norm_one hv (by simp [ha.le]) hv'
  rw [one_mul] at he
  obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := large_triple (exp_pos _).le hr hu ht
    ((norm_damped v hv a).trans_lt hr) hE (by norm_num : (1:ℝ) ≤ (1+10^8)^2)
    he (arc_ratio ha ha' hu hv hu' hv') (arc_ratio ha ha' ht hv ht' hv') P hP hs
  have hl := exp_le_exp.mpr (show -(10^20*E) ≤ -(100*((1:ℝ)+10^8)^2*E) by linarith)
  exact ⟨z,hz,h₁.trans (by linarith [(radial_gap ha.le ha').2]),hl.trans h₂,
    hl.trans h₃,hl.trans h₄⟩

lemma arc_base (ha : 0 < a) (ha' : a ≤ 1) (hE : 1 ≤ E)
    (P : ℂ[X]) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ exp E)
    (hs : exp (-E) ≤ ‖P.eval 0‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖1-z‖ ≤ 5*a ∧ exp (-(400*E/a)) ≤ ‖P.eval z‖ := by
  have hr : exp (-a) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hn : ‖(exp (-a):ℂ)‖ = exp (-a) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have hL : 1 ≤ 2/(1-‖(exp (-a):ℂ)‖) := by
    rw [hn,le_div_iff₀ (by linarith)]
    linarith [exp_pos (-a)]
  have hh := pk_center (hn.trans_lt hr)
  obtain ⟨z,hz,h₁,h₂,_⟩ := large_triple (exp_pos _).le hr (norm_one (α := ℂ))
    (norm_one (α := ℂ))
    (by norm_num : ‖(0:ℂ)‖ < 1) hE hL hh (by rwa [one_mul]) (by rwa [one_mul]) P hP hs
  have hu := radial_gap ha.le ha'
  refine ⟨z,hz,h₁.trans (by linarith),le_trans (exp_le_exp.mpr ?_) h₂⟩
  rw [hn,neg_le_neg_iff]
  have he : 2/(1-exp (-a)) ≤ 4/a := by
    rw [div_le_div_iff₀ (by linarith) ha]
    linarith
  rw [show 400 * E / a = 100 * (4/a) * E by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by linarith)

end

end TruthMines.Results.AverageTrace
