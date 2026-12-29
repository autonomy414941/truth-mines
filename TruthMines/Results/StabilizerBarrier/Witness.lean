module

public import TruthMines.Results.StabilizerBarrier.Completion

/-!
# Exact scalar compression on the common sign space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Model

variable (M : Model Ω l m) {T : Finset (Label l)} {v : Vec Ω}

structure Outcome (T : Finset (Label l)) (v : Vec Ω) : Prop where
  selected : M.Selection T
  unit : ‖v‖ = 1
  sign : ∀ p ∈ T, M.frame.definite p v

theorem local_words (hv : M.Outcome T v) (i : Fin m) :
    ∀ x ∈ M.frame.fixed v T, ∀ a ∈ M.block i,
      ⟪x, M.frame.W a x⟫_ℂ = ⟪v, M.frame.W a v⟫_ℂ * (‖x‖ : ℂ)^2 := by
  intro x hx a ha
  by_cases ht : a ∈ T
  · have hd := hx a ht
    have he : ∃ c : ℂ, M.frame.W a v = c • v ∧ M.frame.W a x = c • x := by
      have hs := M.frame.sign_self (hv.sign a ht)
      rcases M.frame.signed_cases v a with h|h <;> rw [h] at hs hd
      · exact ⟨1,by simpa using hs,by simpa using hd⟩
      · exact ⟨-1,by simpa using neg_eq_iff_eq_neg.mp hs,by simpa using neg_eq_iff_eq_neg.mp hd⟩
    obtain ⟨c,hv',hx'⟩ := he
    rw [hx',hv',inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,hv.unit]
    simp
  · have hn := mt (hv.selected.complete a ((M.mem_words _).mpr ⟨i,ha⟩)) ht
    push Not at hn
    obtain ⟨p,hp,hj⟩ := hn
    have hf := M.frame.fixed_definite (hx p hp)
    rw [M.frame.anti_zero hj hf,M.frame.anti_zero hj (hv.sign p hp),zero_mul]

theorem witness (hv : M.Outcome T v) (i : Fin m) :
    ∀ x ∈ M.frame.fixed v T,
      energy (diag (M.h i)) x = energy (diag (M.h i)) v * ‖x‖^2 := by
  intro x hx
  have h : ⟪x, diag (M.h i) x⟫_ℂ = ⟪v, diag (M.h i) v⟫_ℂ * (‖x‖ : ℂ)^2 := by
    have h := M.local_term i
    generalize diag (M.h i) = A at h ⊢
    induction h using Submodule.span_induction with
    | mem A ha =>
      obtain ⟨a,ha,rfl⟩ := ha
      exact M.local_words hv i x hx a ha
    | zero => simp
    | add A B _ _ hA hB =>
      simp only [LinearMap.add_apply, inner_add_right, hA, hB, add_mul]
    | smul c A _ hA =>
      simp only [LinearMap.smul_apply, inner_smul_right, hA, mul_assoc]
  rw [energy,energy,h,← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

end Model

end TruthMines.Results.StabilizerBarrier
