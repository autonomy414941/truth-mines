module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Forms
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# From integral congruences to rational and local isometries

The change of basis need not preserve the integral lattices. We apply this
construction over ℚ and also over ℚ₃ and ℚ₅, where the denominators may have
positive valuation.
-/

@[expose] public section

namespace TruthMines.MixedRamification

open Matrix
open scoped Matrix

noncomputable section

variable {n : ℕ} (K : Type) [Field K]

/-- Scalar extension of an integral Gram matrix. -/
def scalar (A : Sq n) : Matrix (Fin n) (Fin n) K := (Int.castRingHom K).mapMatrix A

def form (A : Sq n) : QuadraticForm K (Fin n → K) := (scalar K A).toQuadraticForm'

theorem form_apply (A : Sq n) (x : Fin n → K) :
    form K A x = x ⬝ᵥ scalar K A *ᵥ x :=
  Matrix.toLinearMap₂'_apply' (scalar K A) x x

theorem scalar_apply (A : Sq n) (i j : Fin n) : scalar K A i j = (A i j : K) := rfl

theorem scalar_diagonal (a : Fin n → ℤ) :
    scalar K (diagonal a) = diagonal (fun i => (a i : K)) := by
  ext i j
  by_cases h : i = j <;> simp [scalar_apply, h]

theorem form_diagonal (a : Fin n → ℤ) (x : Fin n → K) :
    form K (diagonal a) x = ∑ i, x i * ((a i : K) * x i) := by
  rw [form_apply, scalar_diagonal]
  simp [dotProduct, mulVec_diagonal]

variable [CharZero K]

theorem change_scalar {d : ℤ} {A B X : Sq n} (hd : d ≠ 0)
    (he : Xᵀ * A * X = d^2 • B) :
    ((d : K)⁻¹ • scalar K X)ᵀ * scalar K A * ((d : K)⁻¹ • scalar K X) = scalar K B := by
  have h : (scalar K X)ᵀ * scalar K A * scalar K X = (d : K)^2 • scalar K B := by
    have f := congrArg (Int.castRingHom K).mapMatrix he
    rw [map_mul, map_mul] at f
    change (scalar K X)ᵀ * scalar K A * scalar K X = scalar K (d^2 • B) at f
    rw [f]
    ext i j
    simp only [scalar_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow]
  have hK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h,
    smul_smul, smul_smul, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hK), one_smul]

/-- Invert the change of coordinates using the determinant of its
diagonalized form. -/
theorem isometry {d : ℤ} {A B X : Sq n} (hd : d ≠ 0) (he : Xᵀ * A * X = d^2 • B)
    (hb : (scalar K B).det ≠ 0) : Nonempty ((form K B).IsometryEquiv (form K A)) := by
  let Y := (d : K)⁻¹ • scalar K X
  have hy : Yᵀ * scalar K A * Y = scalar K B := change_scalar K hd he
  have hdet : Y.det ≠ 0 := by
    intro h
    apply hb
    rw [← hy, det_mul, h, mul_zero]
  have hi : Function.Injective Y.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Y).mpr
      (isUnit_iff_ne_zero.mpr hdet))
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective Y.mulVecLin
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  refine ⟨⟨e, fun x => ?_⟩⟩
  change form K A (Y *ᵥ x) = form K B x
  rw [form_apply, form_apply, ← hy, dotProduct_mulVec, vecMul_mulVec,
    ← mulVec_mulVec]
  exact (dotProduct_mulVec x (Yᵀ * scalar K A) (Y *ᵥ x)).symm

end

end TruthMines.MixedRamification
