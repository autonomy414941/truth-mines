module

public import TruthMines.Results.AlphabetReduction.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Second moment of the ordered off-diagonal signs, including reversed pairs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D : Type}

def phase (h : D → Bool) (x : D) : ℂ := if h x then -1 else 1

def pairSign (h : D → Bool) (p : D × D) : ℂ := phase h p.1 * phase h p.2

theorem phase_sq (h : D → Bool) (x : D) : phase h x * phase h x = 1 := by
  unfold phase
  split <;> simp

theorem phase_star (h : D → Bool) (x : D) : star (phase h x) = phase h x := by
  unfold phase
  split <;> simp

theorem phase_norm (h : D → Bool) (x : D) : ‖phase h x‖ = 1 := by
  unfold phase
  split <;> simp

private def flip (x : D) : (D → Bool) ≃ (D → Bool) where
  toFun h i := if i = x then !h i else h i
  invFun h i := if i = x then !h i else h i
  left_inv h := by ext i; by_cases e : i = x <;> simp [e]
  right_inv h := by ext i; by_cases e : i = x <;> simp [e]

private theorem phase_flip (h : D → Bool) (x i : D) :
    phase (flip x h) i = if i = x then -phase h i else phase h i := by
  by_cases e : i = x
  · subst i; cases ht : h x <;> simp [phase,flip,ht]
  simp [phase,flip,e]

variable [Fintype D]

private theorem cancel {p u : D × D} (hp : p.1 ≠ p.2)
    (hd : u ≠ p) (hr : u ≠ p.swap) :
    ∑ h, pairSign h p * pairSign h u = 0 := by
  have hex : ∃ x, (x = p.1 ∨ x = p.2) ∧ u.1 ≠ x ∧ u.2 ≠ x := by
    by_contra! h
    have h1 := h p.1 (Or.inl rfl)
    have h2 := h p.2 (Or.inr rfl)
    by_cases he : u.1 = p.1
    · exact hd (Prod.ext he (h2 (he.symm ▸ hp)))
    have hk := h1 he
    by_cases hf : u.1 = p.2
    · exact hr (Prod.ext hf hk)
    exact hp (hk.symm.trans (h2 hf))
  obtain ⟨x,hx,h1,h2⟩ := hex
  have ha : (∑ h, pairSign h p * pairSign h u) =
      -∑ h, pairSign h p * pairSign h u := by
    conv_lhs => rw [← (flip x).sum_comp (fun h => pairSign h p * pairSign h u)]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro h _
    simp only [pairSign, phase_flip, ite_eq_right h1, ite_eq_right h2]
    rcases hx with rfl|rfl <;> simp [hp,hp.symm]
  apply (mul_eq_zero.mp (show (2:ℂ) * (∑ h, pairSign h p * pairSign h u) = 0 from
    (two_mul _).trans (eq_neg_iff_add_eq_zero.mp ha))).resolve_left two_ne_zero

omit [Fintype D] in
def chaos (s : Finset D) (f : D × D → ℂ) (h : D → Bool) : ℂ :=
  ∑ p ∈ s.offDiag, pairSign h p * f p

omit [Fintype D] in
private theorem reversed {s : Finset D} {p : D × D} (hp : p ∈ s.offDiag) :
    p.swap ∈ s.offDiag := by
  obtain ⟨h1,h2,h⟩ := mem_offDiag.mp hp
  exact mem_offDiag.mpr ⟨h2,h1,h.symm⟩

theorem project_chaos (s : Finset D) (f : D × D → ℂ) {p : D × D} (hp : p ∈ s.offDiag) :
    ∑ h, pairSign h p * chaos s f h =
      Fintype.card (D → Bool) * (f p + f p.swap) := by
  have he := (mem_offDiag.mp hp).2.2
  simp only [chaos, Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ u ∈ s.offDiag, ((if u = p then Fintype.card (D → Bool) * f u else 0) +
        (if u = p.swap then Fintype.card (D → Bool) * f u else 0)) := by
      apply sum_congr rfl
      intro u _
      rw [← Finset.sum_mul]
      have hn : p ≠ p.swap := fun e => he (congrArg Prod.fst e)
      have hs (h : D → Bool) : pairSign h p * pairSign h p = 1 := by
        unfold pairSign
        rw [mul_mul_mul_comm, phase_sq, phase_sq, one_mul]
      have hr (h : D → Bool) : pairSign h p.swap = pairSign h p := mul_comm _ _
      by_cases a : u = p
      · subst u; simp [hs,hn]
      by_cases b : u = p.swap
      · subst u; simp [hr,hs,hn.symm]
      simp [cancel he a b, a,b]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left hp, ite_eq_left (reversed hp), mul_add]

private theorem bound_re (z w : ℂ) :
    (star z * (z+w)).re ≤ (3 * ‖z‖^2 + ‖w‖^2) / 2 := by
  rw [mul_add, complex_star_mul_eq_norm_sq, Complex.add_re, Complex.ofReal_re]
  have h := Complex.re_le_norm (star z * w)
  rw [norm_mul, norm_star] at h
  linarith [sq_nonneg (‖z‖ - ‖w‖)]

theorem chaos_sq (s : Finset D) (f : D × D → ℂ) :
    ∑ h, ‖chaos s f h‖ ^ 2 ≤
      (Fintype.card (D → Bool) : ℝ) * (2 * ∑ p ∈ s.offDiag, ‖f p‖ ^ 2) := by
  have hid (h : D → Bool) :
      ‖chaos s f h‖^2 = ∑ p ∈ s.offDiag, (star (f p) * (pairSign h p * chaos s f h)).re := by
    rw [← Complex.re_sum]
    apply Eq.trans (Complex.ofReal_re (‖chaos s f h‖ ^ 2)).symm
    rw [← complex_star_mul_eq_norm_sq]
    conv_rhs => simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 2
    simp only [chaos, star_sum, star_mul, pairSign, phase_star, mul_comm]
  simp_rw [hid]
  rw [sum_comm, Finset.mul_sum]
  have hs : ∑ p ∈ s.offDiag, ‖f p.swap‖^2 = ∑ p ∈ s.offDiag, ‖f p‖^2 :=
    sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) (fun _ h => reversed h)
      (fun _ h => reversed h) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  calc
    _ ≤ ∑ p ∈ s.offDiag, (Fintype.card (D → Bool) : ℝ) *
        ((3 * ‖f p‖^2 + ‖f p.swap‖^2)/2) := by
      refine sum_le_sum fun p hp => ?_
      rw [← Complex.re_sum, ← Finset.mul_sum, project_chaos s f hp, mul_left_comm,
        Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (bound_re _ _) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, ← sum_div, sum_add_distrib, hs, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

end TruthMines.Results.AlphabetReduction
