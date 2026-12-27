module

public import TruthMines.Results.RingSpinMoments.LocalOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Only the extremal ring has a multiple root and its multiplicity is two. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


namespace RingData

variable (r : RingData) {a : ℂ}

def factor : ℂ[X] := 1 + C (r.l:ℂ)*X + C (r.nu:ℂ)*X^2

lemma not_joint (he : (1-X^2 : ℂ[X]).eval a = 0) :
    r.factor.eval a ≠ 0 := by
  simp only [eval_sub, eval_one, eval_pow, eval_X] at he
  have h := show (1-a)*(1+a) = 0 by linear_combination he
  rcases mul_eq_zero.mp h with h | h
  · rw [show a = 1 from (sub_eq_zero.mp h).symm]
    simp only [factor, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_pow, one_pow, mul_one]
    exact_mod_cast (show 1 + r.l + r.nu ≠ 0 by unfold nu; nlinarith [r.l_pos])
  · rw [show a = -1 by linear_combination h]
    simp only [factor, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    exact_mod_cast (show 1 + r.l * (-1) + r.nu * (-1)^2 ≠ 0 by unfold nu; nlinarith [r.upper])

lemma common (h : r.G.eval a = 0) (hd : (derivative r.G).eval a = 0) :
    (1-X^2 : ℂ[X]).eval a ≠ 0 ∧ r.factor.eval a = 0 ∧ (derivative r.factor).eval a = 0 := by
  change ((1-X^2)*r.factor).eval a = 0 at h
  change (derivative ((1-X^2)*r.factor)).eval a = 0 at hd
  rw [eval_mul] at h
  rw [derivative_mul, eval_add, eval_mul, eval_mul] at hd
  have he : (1-X^2 : ℂ[X]).eval a ≠ 0 := by
    intro he
    have ha : a ≠ 0 := by intro hz; simp [hz] at he
    have hx := r.not_joint he
    rw [he, zero_mul, add_zero] at hd
    have hv := (mul_eq_zero.mp hd).resolve_right hx
    simp [ha] at hv
  have hf := (mul_eq_zero.mp h).resolve_left he
  rw [hf, mul_zero, zero_add] at hd
  exact ⟨he,hf,(mul_eq_zero.mp hd).resolve_left he⟩

lemma double_root (h : r.G.eval a = 0) (hd : (derivative r.G).eval a = 0) :
    r.l = 2*r.z ∧ 0 < r.z ∧ 1 + (r.z:ℂ)*a = 0 ∧
      (derivative (derivative r.G)).eval a ≠ 0 := by
  obtain ⟨he,hf,hf'⟩ := r.common h hd
  have hf₀ : 1 + r.l*a + (r.z:ℂ)^2*a^2 = 0 := by
    simpa [factor,nu] using hf
  have hf₁ : r.l + 2*(r.z:ℂ)^2*a = 0 := by
    simp [factor,derivative_mul] at hf'
    simp [nu] at hf'
    linear_combination hf'
  have hh : (r.l:ℂ)^2 = 4*(r.z:ℂ)^2 := by
    linear_combination ((r.l:ℂ)+2*(r.z:ℂ)^2*a)*hf₁ - 4*(r.z:ℂ)^2*hf₀
  have heq : r.l^2 = 4*r.z^2 := by exact_mod_cast hh
  have hl : r.l = 2*r.z := by nlinarith [r.z_nonneg,r.l_pos]
  have hz : 0 < r.z := by linarith [r.l_pos]
  have hn : (r.z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  refine ⟨hl,hz,?_,?_⟩
  · rw [hl] at hf₁
    push_cast at hf₁
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) hn)
    linear_combination hf₁
  · change (derivative (derivative ((1-X^2)*r.factor))).eval a ≠ 0
    simp only [derivative_mul, map_add, eval_add, eval_mul, hf, hf', mul_zero, add_zero, zero_add]
    apply mul_ne_zero he
    simp [factor, derivative_mul]
    norm_num [nu, hz.ne']

end RingData

end TruthMines.Results.RingSpinMoments
