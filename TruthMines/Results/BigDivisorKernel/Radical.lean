module

public import TruthMines.Results.BigDivisorKernel.Statement
import TruthMines.Results.BigDivisorKernel.Blocks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Eliminating the exceptional coordinates, with a separate pole calculation. -/

public section

namespace TruthMines.Results.BigDivisorKernel

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {ι : Type*} [Fintype ι] {n : ℕ}


lemma base_sum (n : ℕ) (x : ι → ℚ) (t : ℚ) (y : ι → ℕ → ℚ)
    (hy : ∀ i, y i = column n (x i) (x i * t / (x i-1))) :
    ∑ i, x i * y i n = (∑ i, value n (x i)) * t := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [hy i, column_last, value, pow_add]
  ring

lemma eliminate (n : ℕ) (x : ι → ℚ) (hx : ∀ i, x i ≠ 1)
    (z : V) (f : V →ₗ[ℚ] ℚ) (v : V) (y : ι → ℕ → ℚ) :
    Kernel n x z f v y ↔
      v = ((∑ i, value n (x i)) * f v) • z ∧
        ∀ i, y i = column n (x i) (x i * f v / (x i-1)) := by
  constructor
  · rintro ⟨hv, hy⟩
    have h := fun i => (solve_regular n _ _ _ (hx i)).mp (hy i)
    exact ⟨by rw [← base_sum n x (f v) y h]; exact hv, h⟩
  · rintro ⟨hv, hy⟩
    refine ⟨?_, fun i => (solve_regular n _ _ _ (hx i)).mpr (hy i)⟩
    rwa [base_sum n x (f v) y hy]

lemma single_pole (n : ℕ) (z : V) (f : V →ₗ[ℚ] ℚ) (v : V) (y : Fin 1 → ℕ → ℚ) :
    Kernel n (fun _ => 1) z f v y ↔
      ∃ c : ℚ, c * f z = 0 ∧ v = c • z ∧ ∀ i, y i = column n 1 c := by
  constructor
  · rintro ⟨hv, hy⟩
    obtain ⟨b, hb, he⟩ := (solve_block n _ _ _).mp (hy 0)
    have hc : v = b • z := by
      simpa [Fin.sum_univ_one, he, column_last] using hv
    refine ⟨b, ?_, hc, ?_⟩
    · simpa [hc, smul_eq_mul] using hb.symm
    · intro i
      rw [Subsingleton.elim i 0]
      exact he
  · rintro ⟨b, hb, rfl, hy⟩
    refine ⟨by simp [hy, column_last], ?_⟩
    intro i
    exact (solve_block n _ _ _).mpr ⟨b, by simp [smul_eq_mul, hb], hy i⟩

lemma unique_column {x : ι → ℚ} {z v : V} {f : V →ₗ[ℚ] ℚ}
    (hx : ∀ i, x i ≠ 1)
    (hv : v = ((∑ i, value n (x i)) * f v) • z) :
    ∃! y, Kernel n x z f v y := by
  refine ⟨fun i => column n (x i) (x i * f v / (x i-1)),
    (eliminate n x hx z f v _).mpr ⟨hv, fun _ => rfl⟩, ?_⟩
  exact fun y hy => funext ((eliminate n x hx z f v y).mp hy).2

lemma trivial_away {x : ι → ℚ} {z v : V} {f : V →ₗ[ℚ] ℚ} {y : ι → ℕ → ℚ}
    (hx : ∀ i, x i ≠ 1) (h : (∑ i, value n (x i)) * f z ≠ 1)
    (hk : Kernel n x z f v y) : v = 0 ∧ y = 0 := by
  obtain ⟨hv, hy⟩ := (eliminate n x hx z f v y).mp hk
  have h0 : f v = 0 := by
    have he := congrArg f hv
    rw [map_smul, smul_eq_mul, mul_right_comm] at he
    by_contra hn
    exact h (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))
  rw [h0, mul_zero, zero_smul] at hv
  refine ⟨hv, ?_⟩
  funext i j
  rw [hy i, h0]
  simp [column, sequence]

end TruthMines.Results.BigDivisorKernel
