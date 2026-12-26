module

public import TruthMines.Results.AdaptiveOverlap.Guard
public import TruthMines.Results.AdaptiveOverlap.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A linear score propagated through the whole measurement tree
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AdaptiveOverlap

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {F : Frame Ω}
variable {P G R U Q : Op Ω} {x y : Vec Ω} {ε M b l : ℝ}

theorem Guard.score (h : Guard F Q ((1 - ε) * M) l x) (hs : Q.IsSymmetric) (hq : Q * Q = Q)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hf : FewLarge F Q ε M) (t : ℝ) :
    (2 * t - ε) * ‖Q x‖^2 ≤ t^2 * ‖x‖^2 + l^2 := by
  by_cases hx : x = 0
  · simp [hx, sq_nonneg]
  have hb := fixed_bound hs hq hε hε' hf x
  have hu := h 1 (clifford_one F)
  rw [Module.End.one_apply] at hu
  have hc : (‖Q x‖^2 - ε * ‖x‖^2) * ‖Q x‖^2 ≤ l^2 * ‖x‖^2 := by
    apply le_of_mul_le_mul_left _ (fixed_pos F x)
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Q x‖),
      mul_le_mul_of_nonneg_right hu (sq_nonneg ‖x‖)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  linarith only [hc, sq_nonneg (‖Q x‖^2 - t * ‖x‖^2)]

theorem total_zero (F : Frame Ω) (Q : Op Ω) (T : Protocol F) : total Q T 0 = 0 := by
  induction T with
  | accept | reject => simp [total]
  | gate _ _ _ ih => simp [total, ih]
  | measure _ _ _ _ ih₁ ih₂ => simp [total, project, ih₁, ih₂]

theorem tree_score (hs : Q.IsSymmetric) (hq : Q * Q = Q)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hm : 0 ≤ M) (hf : FewLarge F Q ε M)
    (T : Protocol F) (h : Guard F Q ((1 - ε) * M) l x) (t : ℝ) :
    (2 * t - ε) * total Q T x ≤ t^2 * ‖x‖^2 + l^2 := by
  induction T generalizing x l with
  | accept => exact h.score hs hq hε hε' hf t
  | reject =>
    rw [total, mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  | gate U hU _ ih =>
    rw [total]
    exact (ih (h.gate hU)).trans (by rw [hU.1])
  | measure P hP a b ih₁ ih₂ =>
    rw [total]
    by_cases h₁ : P x = x
    · rw [project_same h₁, project_other h₁, total_zero, add_zero]
      exact ih₁ h
    by_cases h₂ : (-P) x = x
    · have he := project_other h₂
      rw [neg_neg] at he
      rw [he, total_zero, zero_add, project_same h₂]
      exact ih₂ h
    have hn := mul_nonneg (sub_nonneg.mpr hε') hm
    have ht := add_le_add (ih₁ (h.branch hn hP h₁)) (ih₂ (h.branch hn (F.neg P hP) h₂))
    rw [mul_add]
    apply ht.trans
    rw [mul_pow l, halfRoot_sq, ← born hP x]
    exact le_of_eq (by ring)


end TruthMines.Results.AdaptiveOverlap
