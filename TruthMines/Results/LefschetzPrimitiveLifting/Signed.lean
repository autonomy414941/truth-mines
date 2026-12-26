module

public import TruthMines.Results.LefschetzPrimitiveLifting.Norm
public import TruthMines.Results.LefschetzPrimitiveLifting.Witness

/-!
# The negative definite space and its separation from ambient lifts

Over the rationals each nonzero combination has negative signed square.
The very same norm is detected by a test annihilating all ambient lifts.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv
open scoped Matrix TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {m : ℕ}
  {C : Subalgebra K (End K (Power K ι m))}
  {z u h e f : End K (ι → K)} {s x : End K (Power K ι m)}
  {D : End K (End K (Power K ι m))}

local notation "P" => place K ι
local notation "T" => trace K (Power K ι m)
local notation "L" => ambientLifts C (total m e)

/-- A rational combination factors through one rational matrix. The
transpose and the test against all ambient lifts use the very same matrix. -/
theorem rational_factor [DecidableEq ι]
    (he : ⁅e, f⁆ = h) (hh : TensorProduct.map h 1 ∈ C)
    (hp : ∀ σ : Perm (Fin m), TensorProduct.map 1 (P σ) ∈ C)
    (hs : s ∈ C) (hss : s*s = 1) (hse : s * total m e = -(total m e * s))
    (hd : ∀ σ : Perm (Fin m), D (TensorProduct.map z (P σ)) = TensorProduct.map u (P σ⁻¹))
    (hx : x ∈ Submodule.span ℚ (Set.range fun σ : Perm (Fin m) =>
      s * TensorProduct.map z (P σ))) :
    ∃ M : Matrix (Fin m → ι) (Fin m → ι) ℚ,
      s*x = TensorProduct.map z (rationalMatrix K M) ∧
      D (s*x) = TensorProduct.map u (rationalMatrix K Mᵀ) ∧
      ∀ y ∈ L, T (TensorProduct.map h (rationalMatrix K Mᵀ) * (s*y)) = 0 := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨σ, rfl⟩ := ha
    refine ⟨LinearMap.toMatrix' (place ℚ ι σ), ?_⟩
    rw [place_matrix, place_transpose, place_matrix, ← mul_assoc, hss, one_mul]
    exact ⟨rfl, hd σ, fun y hy => detect_ambient he hh hp hs hse hy σ⁻¹⟩
  | zero =>
    refine ⟨0, ?_⟩
    simp only [Matrix.transpose_zero, rationalMatrix_zero, TensorProduct.map_zero_right,
      mul_zero, zero_mul, map_zero, and_self, implies_true]
  | add a b _ _ ha hb =>
    obtain ⟨M, ha, ha', hma⟩ := ha
    obtain ⟨N, hb, hb', hmb⟩ := hb
    refine ⟨M+N, ?_, ?_, ?_⟩
    · rw [mul_add, ha, hb, rationalMatrix_add, TensorProduct.map_add_right]
    · rw [mul_add, map_add, ha', hb', Matrix.transpose_add, rationalMatrix_add,
        TensorProduct.map_add_right]
    · intro y hy
      rw [Matrix.transpose_add, rationalMatrix_add, TensorProduct.map_add_right, add_mul,
        map_add, hma y hy, hmb y hy, add_zero]
  | smul c a _ ha =>
    obtain ⟨M, ha, ha', hma⟩ := ha
    refine ⟨c • M, ?_, ?_, ?_⟩
    · rw [← Rat.cast_smul_eq_qsmul K, mul_smul_comm, ha, rationalMatrix_smul,
        TensorProduct.map_smul_right]
    · rw [← Rat.cast_smul_eq_qsmul K, mul_smul_comm, map_smul, ha', Matrix.transpose_smul,
        rationalMatrix_smul, TensorProduct.map_smul_right]
    · intro y hy
      rw [Matrix.transpose_smul, rationalMatrix_smul, TensorProduct.map_smul_right,
        smul_mul_assoc, map_smul, hma y hy, smul_zero]

theorem negative_span
    (he : ⁅e, f⁆ = h) (hh : TensorProduct.map h 1 ∈ C)
    (hp : ∀ σ : Perm (Fin m), TensorProduct.map 1 (P σ) ∈ C)
    (hs : s ∈ C) (hss : s*s = 1) (hse : s * total m e = -(total m e * s))
    (hd : ∀ σ : Perm (Fin m), D (TensorProduct.map z (P σ)) = TensorProduct.map u (P σ⁻¹))
    {q : ℚ} (hq : 0 < q) (hz : trace K _ (h*z) = (q : K)) (hu : trace K _ (u*z) = -(q : K))
    (hx : x ∈ Submodule.span ℚ (Set.range fun σ : Perm (Fin m) =>
      s * TensorProduct.map z (P σ))) (hne : x ≠ 0) :
    x ∉ L ∧ ∃ r : ℚ, r < 0 ∧ signedSquare D s x = (r : K) := by
  classical
  obtain ⟨M, hm, hd', ht⟩ := rational_factor he hh hp hs hss hse hd hx
  have hm0 : M ≠ 0 := by
    intro h0
    rw [h0, rationalMatrix_zero, TensorProduct.map_zero_right] at hm
    apply hne
    rw [← one_mul x, ← hss, mul_assoc, hm, mul_zero]
  obtain ⟨r, hr, hnorm⟩ := rationalMatrix_norm K M hm0
  constructor
  · intro hl
    have h0 := ht x hl
    rw [hm, ← TensorProduct.map_mul, trace_tensorProduct', hz, hnorm, ← Rat.cast_mul] at h0
    exact (mul_pos hq hr).ne' (Rat.cast_eq_zero.mp h0)
  · refine ⟨-(q*r), neg_neg_of_pos (mul_pos hq hr), ?_⟩
    rw [signedSquare, hd', hm, ← TensorProduct.map_mul, trace_tensorProduct', hu, hnorm,
      neg_mul, Rat.cast_neg, Rat.cast_mul]

end
end TruthMines.Results.LefschetzPrimitiveLifting
