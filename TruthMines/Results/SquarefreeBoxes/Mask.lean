module

public import TruthMines.Results.SquarefreeBoxes.Axis

/-!
# Removing a fixed hypersurface

In each direction a line is either discarded in its entirety, or
the operation changes the count on that line by at most the degree.
-/

@[expose] public section

open Finset MvPolynomial Real
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α τ : Type}

def mask (F : MvPolynomial α ℤ) (P : MvPolynomial α ℚ) (x : α → ℕ) : ℝ :=
  if aeval (point x) P = 0 then 0 else test F x

lemma mask_error (F : MvPolynomial α ℤ) (P : MvPolynomial α ℚ) {β : Type}
    (s : Finset β) (u : β → α → ℕ) :
    |(∑ i ∈ s, mask F P (u i)) - ∑ i ∈ s, test F (u i)| ≤
      (#(s.filter (fun i => aeval (point (u i)) P = 0)) : ℝ) := by
  rw [← sum_sub_distrib, ← sum_boole]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  by_cases h : aeval (point (u i)) P = 0
  · simp only [mask, test, h, ite_true]
    split <;> norm_num
  · simp only [mask, ite_eq_right h, sub_self, abs_zero, le_refl]

lemma mask_roots {P : MvPolynomial (Option τ) ℚ} {t : τ → ℕ}
    (h : ∃ n : ℕ, aeval (point (liftTuple t n)) P ≠ 0) (N : ℕ) :
    #((range N).filter (fun i => aeval (point (liftTuple t i)) P = 0)) ≤
      (optionEquivLeft ℚ τ P).natDegree := by
  let f := (optionEquivLeft ℚ τ P).map (eval (point t))
  have he (n : ℕ) : aeval (point (liftTuple t n)) P = f.eval (n : ℚ) := by
    have hh : point (liftTuple t n) = fun i : Option τ => i.elim (n : ℚ) (point t) := by
      funext i; cases i <;> rfl
    rw [aeval_eq_eval, hh, optionEquivLeft_elim_eval]
  have hf : f ≠ 0 := by
    obtain ⟨i,hi⟩ := h
    rw [he i] at hi
    intro hz
    simp [hz] at hi
  refine le_trans (b := #f.roots.toFinset) ?_
    (f.roots.toFinset_card_le.trans (f.card_roots'.trans Polynomial.natDegree_map_le))
  apply card_le_card_of_injOn (fun i : ℕ => (i : ℚ))
  · intro i hi
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    exact (he i).symm.trans (mem_filter.mp hi).2
  · exact Nat.cast_injective.injOn

lemma one_le_scale {H : ℕ} (hh : 0 < H) {ε : ℝ} (he : 0 < ε) :
    1 ≤ (H : ℝ) * (H : ℝ)^(ε-1/2) := by
  have hh' : (1 : ℝ) ≤ H := by exact_mod_cast hh
  have hp := rpow_le_rpow_of_exponent_le hh' (show (0 : ℝ) ≤ 1 + (ε-1/2) by linarith)
  rwa [rpow_zero, rpow_add (by positivity : 0 < (H : ℝ)), rpow_one] at hp

lemma mask_line (F : MvPolynomial (Option τ) ℤ) {P : MvPolynomial (Option τ) ℚ}
    {t : τ → ℕ} (h : ∃ n : ℕ, aeval (point (liftTuple t n)) P ≠ 0)
    {H N : ℕ} (hh : 0 < H) (hl : H ≤ 2*N) {ε : ℝ} (he : 0 < ε) :
    |mean (mask F P ∘ liftTuple t) N - mean (test F ∘ liftTuple t) N| ≤
      2 * (optionEquivLeft ℚ τ P).natDegree * (H : ℝ)^(ε-1/2) := by
  let d := (optionEquivLeft ℚ τ P).natDegree
  have hn : 0 < N := by omega
  have hl' : (H : ℝ) ≤ 2 * N := by exact_mod_cast hl
  simp only [mean, Function.comp_apply, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
  apply (mask_error F P (range N) (liftTuple t)).trans
  apply (Nat.cast_le.mpr (mask_roots h N)).trans
  calc
    _ ≤ (d : ℝ) * ((H : ℝ) * (H : ℝ)^(ε-1/2)) :=
      le_mul_of_one_le_right (by positivity) (one_le_scale hh he)
    _ ≤ (d : ℝ) * ((2 * N : ℝ) * (H : ℝ)^(ε-1/2)) := by gcongr
    _ = _ := by ring

end SquarefreeBoxes
