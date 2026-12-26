module

public import TruthMines.Results.LefschetzPrimitiveLifting.TraceRank
public import TruthMines.Results.LefschetzPrimitiveLifting.Orbits
import Mathlib.Tactic.Positivity

/-!
# Trace rank of place permutations

The rational Gram matrix is indexed by permutations. Burnside's lemma
bounds its sum of squares without decomposing the symmetric group algebra.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open Matrix Fintype Equiv
open scoped Matrix

variable {m : ℕ}

def permGram (K ι : Type*) [Field K] (m : ℕ) : Matrix (Perm (Fin m)) (Perm (Fin m)) K :=
  Matrix.of fun σ τ => (wordCount ι (σ⁻¹ * τ) : K)

theorem gram_trace (ι : Type*) [Fintype ι] (m : ℕ) :
    (permGram ℚ ι m).trace =
      (card (Perm (Fin m)) : ℚ) * ((card ι : ℚ) ^ m) := by
  simp [Matrix.trace, permGram, wordCount_one]

theorem gram_sq (ι : Type*) [Fintype ι] (m : ℕ) :
    (∑ x : Perm (Fin m) × Perm (Fin m), (permGram ℚ ι m x.1 x.2) ^ 2) ≤
      (card (Perm (Fin m)) : ℚ) ^ 2 * ((card ι ^ 2 + m - 1).choose m : ℚ) := by
  have row (σ : Perm (Fin m)) :
      (∑ τ, (permGram ℚ ι m σ τ) ^ 2) =
        ∑ ξ : Perm (Fin m), (wordCount ι ξ : ℚ) ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (fun ξ => (wordCount ι ξ : ℚ) ^ 2)
  simp only [Fintype.sum_prod_type, row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbound :
      (∑ ξ : Perm (Fin m), (wordCount ι ξ : ℚ) ^ 2) ≤
        ((card ι ^ 2 + m - 1).choose m : ℚ) * (card (Perm (Fin m)) : ℚ) := by
    exact_mod_cast sum_wordCount_sq ι m
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)

/-- A lower bound for the trace rank of the place permutation algebra
in tensor exponent m. -/
theorem gram_bound (K ι : Type*) [Field K] [CharZero K] [Fintype ι] (m : ℕ) :
    card ι ^ (2*m) ≤ (permGram K ι m).rank * (card ι ^ 2 + m - 1).choose m := by
  have hsym : (permGram ℚ ι m)ᵀ = permGram ℚ ι m := by
    ext σ τ
    simp only [transpose_apply, permGram, Matrix.of_apply]
    rw [← wordCount_inv ι (τ⁻¹ * σ), _root_.mul_inv_rev, inv_inv]
  have hmap : (permGram ℚ ι m).map (Rat.castHom K) = permGram K ι m := by
    ext
    simp only [Matrix.map_apply, permGram, Matrix.of_apply, map_natCast]
  have h := trace_rank_bound (K := K) (permGram ℚ ι m) hsym
  rw [gram_trace, hmap, mul_pow, ← pow_mul, mul_comm m] at h
  have hc := h.trans (mul_le_mul_of_nonneg_left (gram_sq ι m) (by positivity))
  rw [mul_left_comm (↑(permGram K ι m).rank : ℚ)] at hc
  have hn : 0 < (card (Perm (Fin m)) : ℚ) ^ 2 := by positivity
  exact_mod_cast (le_of_mul_le_mul_left hc hn)

end
end TruthMines.Results.LefschetzPrimitiveLifting
