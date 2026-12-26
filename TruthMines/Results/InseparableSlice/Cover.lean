module

public import TruthMines.Results.InseparableSlice.Price
public import TruthMines.Results.InseparableSlice.Shear
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A common subspace for the three legs after extending the field. -/

open Finset Matrix Module TruthMines.Core.Algebra.TensorStrength

@[expose] public section

namespace TruthMines.Results.InseparableSlice

noncomputable section

variable {m : ℕ} {K : Type} [Field K]

def High (x : Word (3*m) → K) : Prop := ∀ a, degree a ≤ m → x a = 0

theorem high_zero (x y z : Word (3*m) → K) (hx : High x) (hy : High y) (hz : High z) :
    form (tensor (0 : Fin (3*m) → K)) x y z = 0 := by
  unfold form dotProduct
  apply sum_eq_zero
  intro b _
  by_cases hb : degree b ≤ m
  · rw [hy b hb, mul_zero]
  suffices (contraction (tensor (0 : Fin (3*m) → K)) x *ᵥ z) b = 0 by rw [this, zero_mul]
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro c _
  by_cases hc : degree c ≤ m
  · rw [hz c hc, mul_zero]
  suffices contraction (tensor (0 : Fin (3*m) → K)) x b c = 0 by simp only [this, zero_mul]
  rw [contraction, Matrix.sum_apply]
  apply sum_eq_zero
  intro a _
  rw [Matrix.smul_apply, smul_eq_mul, of_apply]
  by_cases ha : degree a ≤ m
  · rw [hx a ha, zero_mul]
  exact mul_eq_zero_of_right _ (by
    by_contra ht
    have := supported a b c ht
    omega)

def detect (r : Fin (3*m) → K) : (Word (3*m) → K) →ₗ[K] (↥(low m) → K) where
  toFun x a := (shift r).mulVecLin x a.val
  map_add' x y := by funext a; simp [mulVec_add]
  map_smul' t x := by funext a; simp

theorem detect_cost (r : Fin (3*m) → K) :
    codim (LinearMap.ker (detect r)) ≤ (low m).card := by
  simpa only [Fintype.card_coe] using
    TruthMines.Core.Algebra.TensorStrength.codim_ker_le (detect r)

theorem high_of_ker (r : Fin (3*m) → K) (x : Word (3*m) → K)
    (hx : x ∈ LinearMap.ker (detect r)) : High (shift r *ᵥ x) := by
  intro a ha
  exact congrFun (LinearMap.mem_ker.mp hx) ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩

theorem extension_bound [CharP K 2] [IsAlgClosed K] (t : Fin (3*m) → K) :
    sliceRank (tensor t) ≤ 3 * (low m).card := by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (t i) (show 0 < 2 by decide)
  let U := LinearMap.ker (detect r)
  apply sliceRank_le
  refine ⟨U, U, U, ?_, ?_⟩
  · intro x hx y hy z hz
    have he := change_form t r hr (shift r *ᵥ x) (shift r *ᵥ y) (shift r *ᵥ z)
    have hv (u : Word (3*m) → K) : shift r *ᵥ (shift r *ᵥ u) = u := by
      rw [mulVec_mulVec, shift_square, one_mulVec]
    rw [hv, hv, hv] at he
    exact he.trans (high_zero _ _ _ (high_of_ker r x hx) (high_of_ker r y hy)
      (high_of_ker r z hz))
  · have := detect_cost r
    unfold U
    omega

end

end TruthMines.Results.InseparableSlice
