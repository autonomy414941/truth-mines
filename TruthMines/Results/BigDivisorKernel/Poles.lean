module

public import TruthMines.Results.BigDivisorKernel.Statement
import TruthMines.Results.BigDivisorKernel.Blocks

/-! The kernel when some exceptional parameters equal one. -/

public section

namespace TruthMines.Results.BigDivisorKernel

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {ι : Type*} [Fintype ι] {n : ℕ}


lemma at_pole {x b : ι → ℚ} {y : ι → ℕ → ℚ}
    (h : ∀ i, x i ≠ 1 → b i = 0)
    (hy : ∀ i, y i = column n (x i) (b i)) :
    ∑ i, x i * y i n = ∑ i, b i := by
  refine sum_congr rfl fun i _ => ?_
  rw [hy i, column_last]
  by_cases hi : x i = 1
  · simp [hi]
  · simp [h i hi]

lemma multiple_poles (n : ℕ) (x : ι → ℚ) (hx : ∃ i, x i = 1)
    (z : V) (f : V →ₗ[ℚ] ℚ) (v : V) (y : ι → ℕ → ℚ) :
    Kernel n x z f v y ↔
      ∃! b : ι → ℚ, (∀ i, x i ≠ 1 → b i = 0) ∧ (∑ i, b i) * f z = 0 ∧
        v = (∑ i, b i) • z ∧ ∀ i, y i = column n (x i) (b i) := by
  constructor
  · rintro ⟨hv, hy⟩
    obtain ⟨j, hj⟩ := hx
    have hf : f v = 0 := by simpa [hj] using (hy j).base.symm
    let b i := suffixSum n (y i) 0
    have hb : ∀ i, x i ≠ 1 → b i = 0 := by
      intro i hi
      have he := (hy i).base
      rw [hf, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hi)
    have hy' : ∀ i, y i = column n (x i) (b i) := fun i => (hy i).eq_column
    rw [at_pole hb hy'] at hv
    refine ⟨b, ⟨hb, ?_, hv, hy'⟩, ?_⟩
    · simpa [hv, smul_eq_mul] using hf
    · rintro b' ⟨_, _, _, he⟩
      funext i
      unfold b
      rw [he i, column_suffix _ _ (Nat.zero_le _), pow_zero, one_mul]
  · rintro ⟨b, ⟨hb, hf, hv, hy⟩, _⟩
    refine ⟨by rwa [at_pole hb hy], ?_⟩
    intro i
    refine (solve_block n _ _ _).mpr ⟨b i, ?_, hy i⟩
    rw [hv, map_smul, smul_eq_mul, hf, mul_zero]
    by_cases hi : x i = 1
    · simp [hi]
    · simp [hb i hi]

end TruthMines.Results.BigDivisorKernel
