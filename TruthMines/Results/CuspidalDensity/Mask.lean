module

public import TruthMines.Results.CuspidalDensity.Modes
public import TruthMines.Results.CuspidalDensity.Statement
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Cancellation in the product with a short inverse -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

/-- Truncate by the size, including equality. -/
def Scale.box (q : Scale) (X : ℝ) : Finset Mode :=
  (q.locallyFinite ⌊X⌋₊).toFinset

@[simp] theorem Scale.mem_box (q : Scale) (X : ℝ) (a : Mode) :
    a ∈ q.box X ↔ (q.size a : ℝ) ≤ X := by
  simp only [Scale.box, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  by_cases h : 0 ≤ X
  · exact Nat.le_floor_iff h
  rw [Nat.floor_of_nonpos (le_of_not_ge h)]
  exact iff_of_false (not_le.mpr (q.size_pos a)) (not_le.mpr (lt_trans
    (lt_of_not_ge h) (q.size_cast a)))

theorem Scale.left {q : Scale} {a : Mode} {p : Mode × Mode}
    (h : p ∈ antidiagonal a) : q.size p.1 ≤ q.size a := by
  rw [← mem_antidiagonal.mp h, q.mul]
  exact Nat.le_mul_of_pos_right _ (q.size_pos p.2)

/-- The inverse has sign depending on the total number of coordinates.
It has the very same absolute values as the original terms. -/
def sign (a : Mode) : ℝ := (-1) ^ degree a

@[simp] theorem abs_sign (a : Mode) : |sign a| = 1 := by simp [sign]

def cut (q : Scale) (X : ℝ) (a : Mode) : ℝ :=
  if a ∈ q.box X then sign a else 0

theorem abs_cut (q : Scale) (X : ℝ) (a : Mode) : |cut q X a| ≤ 1 := by
  unfold cut
  split <;> simp

/-- Normalized coefficient after multiplication by a series weighted by w. -/
def mask (w : Mode → ℝ) (a : Mode) : ℝ :=
  (∑ p ∈ antidiagonal a, mass p.1 * mass p.2 * w p.1) / mass a

theorem mask_mul (w : Mode → ℝ) (a : Mode) :
    mask w a * mass a = ∑ p ∈ antidiagonal a, mass p.1 * mass p.2 * w p.1 :=
  div_mul_cancel₀ _ (mass_pos a).ne'

theorem abs_mask {w : Mode → ℝ} (hw : ∀ a, |w a| ≤ 1) (a : Mode) :
    |mask w a| ≤ 2 ^ degree a := by
  apply le_of_mul_le_mul_right _ (mass_pos a)
  rw [← abs_of_pos (mass_pos a), ← abs_mul, mask_mul, abs_of_pos (mass_pos a), mul_comm]
  have h := mode_mass_sum (1:ℝ) 1 a
  norm_num at h
  rw [← h]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p _ => ?_
  rw [abs_mul, abs_of_pos (mul_pos (mass_pos _) (mass_pos _))]
  exact mul_le_of_le_one_right (mul_pos (mass_pos _) (mass_pos _)).le (hw _)

theorem mask_sign (a : Mode) : mask sign a = if a = 0 then 1 else 0 := by
  have h := mode_mass_sum (-1:ℝ) 1 a
  simp only [one_pow, mul_one, neg_add_cancel] at h
  unfold mask sign
  rw [h]
  split
  · subst a; simp
  · rename_i ha
    simp [zero_pow (degree_ne ha)]

theorem mask_cut {q : Scale} {X : ℝ} {a : Mode} (ha : a ∈ q.box X) :
    mask (cut q X) a = if a = 0 then 1 else 0 := by
  rw [← mask_sign]
  unfold mask
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have ht : p.1 ∈ q.box X := (q.mem_box _ _).2
    ((Nat.cast_le.mpr (Scale.left (q := q) hp)).trans ((q.mem_box _ _).1 ha))
  rw [cut, ite_eq_left ht]

variable {q : Scale} {u v : ℕ → ℂ} {s : ℂ}

@[simp] theorem pair_zero : pairTerm q u v s 0 = 1 := by
  simp [pairTerm, q.unit]

theorem mask_pair (w : Mode → ℝ) (a : Mode) :
    (mask w a : ℂ) * pairTerm q u v s a =
      ∑ p ∈ antidiagonal a, ((w p.1 : ℂ) * pairTerm q u v s p.1) * pairTerm q u v s p.2 := by
  unfold pairTerm
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mask_mul, Complex.ofReal_sum,
    Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← mem_antidiagonal.mp hp, monomial_add, monomial_add, size_power, map_mul,
    Complex.ofReal_mul, Complex.ofReal_mul]
  ring

private theorem modes_cauchy {A B : Mode → ℂ} {f g : ℂ} (hf : HasSum A f) (hg : HasSum B g)
    (hf' : Summable fun a => ‖A a‖) (hg' : Summable fun a => ‖B a‖) :
    HasSum (fun a => ∑ p ∈ antidiagonal a, B p.1 * A p.2) (g * f) := by
  have h := summable_mul_of_summable_norm (f := B) (g := A) hg' hf'
  rw [← hg.tsum_eq, ← hf.tsum_eq, hg.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hf.summable h]
  exact (summable_sum_mul_antidiagonal_of_summable_mul (f := B) (g := A) h).hasSum

theorem mask_hasSum {w : Mode → ℝ} {f g : ℂ} (hf : HasSum (pairTerm q u v s) f)
    (hg : HasSum (fun a => (w a : ℂ) * pairTerm q u v s a) g)
    (hf' : Summable fun a => ‖pairTerm q u v s a‖)
    (hg' : Summable fun a => ‖(w a : ℂ) * pairTerm q u v s a‖) :
    HasSum (fun a => (mask w a : ℂ) * pairTerm q u v s a) (g * f) := by
  have he : (fun a => (mask w a : ℂ) * pairTerm q u v s a) =
      (fun a => ∑ p ∈ antidiagonal a,
          ((w p.1 : ℂ) * pairTerm q u v s p.1) * pairTerm q u v s p.2) :=
    funext fun a => mask_pair w a
  rw [he]
  exact modes_cauchy (A := pairTerm q u v s) (B := fun a => (w a : ℂ) * pairTerm q u v s a)
    hf hg hf' hg'

end TruthMines.Results.CuspidalDensity
