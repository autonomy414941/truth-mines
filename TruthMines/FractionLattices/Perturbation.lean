module

public import TruthMines.FractionLattices.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.FractionLattices
open Matrix

namespace Bohman


/-- The subdiagonal shift from the perturbation conjecture. -/
def C (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => if i.val = j.val + 1 then 1 / 2 else 0

def truncated (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => if i.val + 1 = d then 0 else C d i j

private def geometric (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => if j ≤ i then (1 / 2 : ℝ) ^ (i.val - j.val) else 0

private theorem shift_entry {d : ℕ} (i j : Fin d) :
    (C d * geometric d) i j =
      if j < i then (1 / 2 : ℝ) ^ (i.val - j.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j < i
  · rw [ite_eq_left h]
    let r : Fin d := ⟨i.val - 1, by omega⟩
    rw [sum_eq_single_of_mem r (mem_univ _) (fun l _ hl => by
      have hh : i.val ≠ l.val + 1 := by
        intro he
        apply hl
        apply Fin.ext
        change l.val = i.val - 1
        omega
      simp [C, hh])]
    have hr : i.val = r.val + 1 := by unfold r; simp; omega
    have hj : j ≤ r := by omega
    simp only [C, geometric, of_apply, hr, hj, ↓reduceIte]
    rw [show r.val + 1 - j.val = r.val - j.val + 1 from by omega, pow_succ, mul_comm]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro l _
    simp only [C, geometric, of_apply]
    split_ifs <;> first | omega | simp

private theorem inverse (d : ℕ) : (1 - C d)⁻¹ = geometric d := by
  apply Matrix.inv_eq_right_inv
  rw [sub_mul, one_mul]
  ext i j
  rw [Matrix.sub_apply, shift_entry, one_apply]
  simp only [geometric, of_apply]
  split_ifs <;> first | omega | subst j; simp | simp

/-- Definition 3.11 specialized to (d,ℓ,2,1,2^(d−2)), before perturbation. -/
def initial (k ℓ : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  .of fun i j =>
    if i = j then half k ℓ
    else if j < i then (ℓ : ℝ) * 2 ^ (k + 3 - (i.val - j.val + 1))
    else -(2 : ℝ) ^ (j.val - i.val - 1)

def perturbed (k ℓ : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  initial k ℓ + (2 : ℝ) ^ (k + 1) •
    (truncated (k + 3) * (1 - C (k + 3))⁻¹)

private theorem correction {d : ℕ} (i j : Fin d) :
    (truncated d * (1 - C d)⁻¹) i j =
      if i.val + 1 = d then 0 else
        if j < i then (1 / 2 : ℝ) ^ (i.val - j.val) else 0 := by
  rw [inverse, ← shift_entry]
  by_cases h : i.val + 1 = d <;> simp [Matrix.mul_apply, truncated, h]

private theorem general_row (k ℓ : ℕ) (i j : Fin (k + 3))
    (h : j < i) (hi : i.val + 1 ≠ k + 3) :
    (↑(half k ℓ / 2 ^ i.val) : ℝ) * 2 ^ j.val =
      ℓ * (2 : ℝ) ^ (k + 3 - (i.val - j.val + 1)) +
      2 ^ (k + 1) * (1 / 2) ^ (i.val - j.val) := by
  have he : half k ℓ / 2 ^ i.val = 2 ^ (k + 1 - i.val) * (2 * ℓ + 1) := by
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
    rfl
  have hf : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (i.val - j.val) =
      2 ^ (k + 1 - i.val) * 2 ^ j.val := by
    rw [one_div, inv_pow, ← pow_sub₀ _ (by norm_num) (by omega), ← pow_add,
      show k + 1 - (i.val - j.val) = k + 1 - i.val + j.val from by omega]
  rw [he, hf, show k + 3 - (i.val - j.val + 1) = k + 1 - i.val + j.val + 1 from by omega,
    pow_succ, pow_add]
  push_cast
  ring

/-- The authors' inverse-matrix perturbation equals the row-quotient construction. -/
theorem perturbed_eq (k ℓ : ℕ) :
    perturbed k ℓ = overR (basis (half k ℓ) 2 1 (k + 3)) := by
  ext i j
  rw [perturbed, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, correction]
  simp only [initial, overR, basis, of_apply, map_apply]
  rcases lt_trichotomy j i with h | h | h
  · simp only [h, h.ne', ↓reduceIte, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_ofNat]
    split_ifs with hi
    · have he : i.val = k + 2 := by omega
      rw [he, (last_div k ℓ).1, show k + 3 - (k + 2 - j.val + 1) = j.val from by omega]
      ring
    · exact (general_row k ℓ i j h hi).symm
  · subst j
    simp
  · simp [h.ne, h.not_gt]

end Bohman
end TruthMines.FractionLattices
