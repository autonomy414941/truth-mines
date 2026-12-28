module

public import TruthMines.Results.JacobianDegreeSparsity.Size
public import TruthMines.Core.NumberTheory.Sieve.DivisorSubpower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# The uniform square-root estimate
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeSparsity

open Finset

/-- The constant is independent of the field and the maximum degree. -/
theorem count_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ((cover N).card : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ)/2 + ε) := by
  obtain ⟨A,hA,hd⟩ :=
    TruthMines.Core.NumberTheory.Sieve.card_divisors_le_rpow (ε := ε/3) (by positivity)
  have ha : 0 < A := by linarith
  refine ⟨4*A^3,by positivity,fun N hN => ?_⟩
  have hv : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : (N.sqrt : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.le_sqrt'.mp (le_refl N.sqrt)
  have hM : (peak N : ℝ) ≤ A * (N : ℝ)^(ε/3) := by
    obtain ⟨d,hd',he⟩ := exists_mem_eq_sup (Icc 1 N) ⟨N,mem_Icc.mpr ⟨hN,le_rfl⟩⟩
      (fun d => d.divisors.card)
    rw [peak,he]
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd'
    exact (hd d hl).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by positivity)) ha.le)
  calc
    _ ≤ 4*(N.sqrt : ℝ)*(peak N : ℝ)^3 := by exact_mod_cast count_cover hN
    _ ≤ 4*((N : ℝ)^((1 : ℝ)/2))*(A*(N : ℝ)^(ε/3))^3 := by gcongr
    _ = _ := by
      rw [Real.rpow_add hv, mul_pow, ← Real.rpow_mul_natCast hv.le,
        show ε/3*((3 : ℕ) : ℝ) = ε by norm_num]
      ring

end TruthMines.JacobianDegreeSparsity
