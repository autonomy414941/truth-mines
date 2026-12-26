module

public import TruthMines.Results.LiftComposition.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite conditioning, including null fibres. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {Ω Γ Δ X Y U T I J : Type} [Fintype Ω] [Fintype Γ] [Fintype Δ]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype T] [Fintype I] [Fintype J]

variable (p : Law Ω) (g : Ω → Γ)

/-- Choosing a representative law even at null outcomes simplifies finite averaging. -/
def given (y : Γ) : Law Ω :=
  if h : 0 < p.cell g y then
    ⟨fun w => if g w = y then p.w w / p.cell g y else 0, by
      intro w
      split
      · exact div_nonneg (p.nonneg w) h.le
      exact le_rfl, by
      rw [← sum_filter,← sum_div]
      exact div_self h.ne'⟩
  else p

omit [Fintype Γ] in
theorem given_weight {y : Γ} (hy : 0 < p.cell g y) (w : Ω) :
    (given p g y).w w = if g w = y then p.w w / p.cell g y else 0 := by
  rw [given,dite_eq_left hy]

omit [Fintype Γ] in
theorem given_support {y : Γ} (hy : 0 < p.cell g y)
    {w : Ω} (hw : 0 < (given p g y).w w) : 0 < p.w w ∧ g w = y := by
  rw [given_weight p g hy] at hw
  split at hw
  · exact ⟨(div_pos_iff_of_pos_right hy).mp hw,by assumption⟩
  exact (lt_irrefl _ hw).elim

theorem tower (f : Ω → ℝ) :
    (p.observe g).mean (fun y => (given p g y).mean f) = p.mean f := by
  unfold Law.mean
  conv_rhs => rw [← sum_fiberwise univ g (fun w => p.w w * f w)]
  apply sum_congr rfl
  intro y _
  change p.cell g y * _ = _
  rcases (p.cell_nonneg g y).eq_or_lt with h|h
  · rw [← h,zero_mul]
    symm
    refine sum_eq_zero fun w hw => ?_
    have hy := (mem_filter.mp hw).2
    have hz : p.w w = 0 := (p.nonneg w).eq_or_lt.resolve_right (by
      intro hp
      have hh := p.cell_pos g hp
      rw [hy,← h] at hh
      exact lt_irrefl _ hh) |>.symm
    rw [hz, zero_mul]
  rw [mul_sum,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  rw [given_weight p g h]
  split
  · rw [← mul_assoc, mul_div_cancel₀ _ h.ne']
  rw [zero_mul,mul_zero]

theorem exchange_mean (q : Law Γ) (f : Ω → Γ → ℝ) :
    p.mean (fun x => q.mean (f x)) = q.mean (fun y => p.mean fun x => f x y) := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm ..

theorem choose_le (f : Ω → ℝ) :
    ∃ w, 0 < p.w w ∧ f w ≤ p.mean f := by
  have hp : ∃ w, 0 < p.w w := by
    by_contra! h
    have he := sum_nonpos (s := univ) fun w _ => h w
    rw [p.total] at he
    exact one_pos.not_ge he
  obtain ⟨w,hw⟩ := hp
  by_contra! hc
  have hh : p.mean (fun _ => p.mean f) < p.mean f := by
    refine sum_lt_sum (fun a _ => ?_) ⟨w,mem_univ _,mul_lt_mul_of_pos_left (hc _ hw) hw⟩
    rcases (p.nonneg a).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hc a h).le h.le
  rw [p.const] at hh
  exact lt_irrefl _ hh

theorem info_nn (f : Ω → Γ) : 0 ≤ p.info f := by
  apply p.mean_nonneg
  intro w
  have hl : p.cell f (f w) ≤ 1 := by
    exact (single_le_sum (f := (p.observe f).w) (fun a _ =>
      (p.observe f).nonneg a) (mem_univ (f w))).trans_eq (p.observe f).total
  exact neg_nonneg.mpr (Real.log_nonpos (p.cell_nonneg ..) hl)

theorem info_le [Nonempty Γ] (f : Ω → Γ) : p.info f ≤ Real.log (Fintype.card Γ) := by
  have h := p.code f (Law.uniform Γ).w (Law.uniform Γ).nonneg
    (Law.uniform Γ).total.le (by intro a _; unfold Law.uniform; dsimp; positivity)
  simpa [Law.uniform] using h

end TruthMines.Results.LiftComposition
