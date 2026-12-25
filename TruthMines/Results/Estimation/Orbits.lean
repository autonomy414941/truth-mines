module

public import TruthMines.Results.Estimation.DoubleBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-dimensional orbits under commutation

An infinite sequence of nonzero successive leading terms would
force the orbit to be linearly independent. -/

@[expose] public noncomputable section

open scoped Classical
open Finset LieAlgebra Module LinearMap
namespace TruthMines.Results.Estimation


variable {G U : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
  [AddCommGroup U] [Module ℝ U]

theorem finite_orbit (f : ℕ → G) (p : ℕ → G →ₗ[ℝ] U)
    (ht : ∀ i j, i < j → p j (f i) = 0) : ∃ n, p n (f n) = 0 := by
  by_contra! h
  have hi : LinearIndependent ℝ f := by
    apply linearIndependent_iff'.mpr
    intro s g he i hi
    by_contra hn
    let t := s.filter (fun j => g j ≠ 0)
    have hne : t.Nonempty := ⟨i, mem_filter.mpr ⟨hi, hn⟩⟩
    let k := t.max' hne
    obtain ⟨hk, hkg⟩ := mem_filter.mp (show k ∈ t from max'_mem _ _)
    have hh := congrArg (p k) he
    rw [map_sum, map_zero, sum_eq_single_of_mem k hk] at hh
    · rw [map_smul] at hh
      exact (smul_ne_zero hkg (h k)) hh
    intro j hj hjk
    by_cases hz : g j = 0
    · simp [hz]
    have hjk' : j < k := lt_of_le_of_ne (le_max' t j (mem_filter.mpr ⟨hj, hz⟩)) hjk
    rw [map_smul, ht j k hjk', smul_zero]
  exact Infinite.not_finite hi.finite


variable {A : Type*} [LieRing A] [LieAlgebra ℝ A]

theorem lower_commutator (X L : A) (hc : ∀ a : A, ⁅⁅X, ⁅X, L⁆⁆, a⁆ = 0)
    (n : ℕ) (u : A) :
    (ad ℝ A X ^ (n + 1)) ⁅L, u⁆ =
      ⁅L, (ad ℝ A X ^ (n + 1)) u⁆ + (n + 1 : ℝ) • ⁅⁅X, L⁆, (ad ℝ A X ^ n) u⁆ := by
  induction n with
  | zero =>
    simp only [pow_one, pow_zero, End.one_apply, Nat.cast_zero, zero_add, one_smul,
      ad_apply]
    rw [leibniz_lie]
    exact add_comm ..
  | succ n ih =>
    rw [pow_succ' _ (n + 1), End.mul_apply, ih, map_add, map_smul,
      ad_apply, leibniz_lie, ad_apply, leibniz_lie X ⁅X, L⁆, hc, zero_add,
      Nat.cast_succ, add_smul, one_smul, End.mul_apply, ad_apply]
    have he : ⁅X, (ad ℝ A X ^ n) u⁆ = (ad ℝ A X ^ (n + 1)) u := by
      rw [pow_succ', End.mul_apply, ad_apply]
    simp only [he, add_smul, one_smul]
    abel

end TruthMines.Results.Estimation
