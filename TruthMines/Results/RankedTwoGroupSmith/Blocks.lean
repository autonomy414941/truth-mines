module

public import TruthMines.Results.RankedTwoGroupSmith.Algebra
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

/-! Exact noncommuting block eliminations without cancellation of scalar powers. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open Matrix
open scoped Classical BigOperators Matrix

variable {R : Type*} [CommRing R] [Finite R]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def upper (B : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks 1 B 0 1

private def lower (B : Matrix κ ι R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks 1 0 B 1

private theorem upper_unit (B : Matrix ι κ R) : IsUnit (upper B) := by
  refine ⟨⟨upper B, upper (-B), ?_, ?_⟩, rfl⟩ <;>
    simp [upper, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private theorem lower_unit (B : Matrix κ ι R) : IsUnit (lower B) := by
  refine ⟨⟨lower B, lower (-B), ?_, ?_⟩, rfl⟩ <;>
    simp [lower, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private theorem isUnit_inv_mul_self {P : Matrix ι ι R} (hP : IsUnit P) :
    P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)

private theorem isUnit_mul_inv_self {P : Matrix ι ι R} (hP : IsUnit P) :
    P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)

/-- Split off a diagonal block even when it is not invertible. Both
factorizations of the upper left block are required. -/
theorem kernelCard_split_top (D P P' : Matrix ι ι R)
    (Q : Matrix ι κ R) (S : Matrix κ ι R) (W : Matrix κ κ R)
    (hP : IsUnit P) (hP' : IsUnit P') (hD : D * P = P' * D) :
    kernelCard (Matrix.fromBlocks (D * P) (D * Q) (S * D) W) =
      kernelCard D * kernelCard (W - S * D * P⁻¹ * Q) := by
  let A := Matrix.fromBlocks (D * P) (D * Q) (S * D) W
  let H := W - S * D * P⁻¹ * Q
  let E := upper (-(P⁻¹ * Q))
  let F := lower (-(S * P'⁻¹))
  have hE : IsUnit E := upper_unit _
  have hF : IsUnit F := lower_unit _
  have hAE : A * E = Matrix.fromBlocks (D * P) 0 (S * D) H := by
    have hcancel : D * P * (P⁻¹ * Q) = D * Q := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc P P⁻¹ Q, isUnit_mul_inv_self hP, Matrix.one_mul]
    simp [A, E, upper, H, Matrix.fromBlocks_multiply, hcancel,
      sub_eq_add_neg, Matrix.mul_assoc, add_comm, isUnit_mul_inv_self hP]
  have hFAE : F * (A * E) = Matrix.fromBlocks (D * P) 0 0 H := by
    rw [hAE]
    have hcancel : S * P'⁻¹ * (D * P) = S * D := by
      rw [hD, ← Matrix.mul_assoc (S * P'⁻¹) P' D, Matrix.mul_assoc S P'⁻¹ P',
        isUnit_inv_mul_self hP', Matrix.mul_one]
    simp [F, lower, Matrix.fromBlocks_multiply, hcancel]
  change kernelCard A = _
  rw [← kernelCard_mul_unit_right A E hE, ← kernelCard_unit_mul_left F (A * E) hF,
    hFAE, kernelCard_fromBlocks, kernelCard_mul_unit_right D P hP] <;> rfl

/-- Ordinary Schur elimination at a genuinely invertible block, with
an arbitrary external scalar retained throughout. -/
theorem kernelCard_scaled_schur (c : R)
    (V : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R)
    (hV : IsUnit V) :
    kernelCard (c • Matrix.fromBlocks V B C D) =
      kernelCard (c • V) * kernelCard (c • (D - C * V⁻¹ * B)) := by
  let A := Matrix.fromBlocks V B C D
  let E := upper (-(V⁻¹ * B))
  let F := lower (-(C * V⁻¹))
  let H := D - C * V⁻¹ * B
  have hE : IsUnit E := upper_unit _
  have hF : IsUnit F := lower_unit _
  have hAE : A * E = Matrix.fromBlocks V 0 C H := by
    have hc : V * (V⁻¹ * B) = B := by
      rw [← Matrix.mul_assoc, isUnit_mul_inv_self hV, Matrix.one_mul]
    simp [A, E, upper, H, Matrix.fromBlocks_multiply, hc,
      sub_eq_add_neg, Matrix.mul_assoc, add_comm, isUnit_mul_inv_self hV]
  have hFAE : F * (A * E) = Matrix.fromBlocks V 0 0 H := by
    rw [hAE]
    have hc : C * V⁻¹ * V = C := by
      rw [Matrix.mul_assoc, isUnit_inv_mul_self hV, Matrix.mul_one]
    simp [F, lower, Matrix.fromBlocks_multiply, hc]
  change kernelCard (c • A) = _
  have hscale := kernelCard_scaled_mul c F A E hF hE
  rw [Matrix.mul_assoc, hFAE, Matrix.fromBlocks_smul, smul_zero, smul_zero,
    kernelCard_fromBlocks] at hscale
  exact hscale.symm

private def swapBlocks : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 1 1 0

private theorem swapBlocks_unit : IsUnit (swapBlocks (R := R) (ι := ι)) := by
  refine ⟨⟨swapBlocks, swapBlocks, ?_, ?_⟩, rfl⟩ <;>
    simp [swapBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- The binary group-ring pivot. All identities keep the exact order of
the noncommuting matrices. The power of two is retained externally. -/
theorem kernelCard_binary_pivot (c : R)
    (U U₁ V : Matrix ι ι R)
    (hU : U = (2 : R) • U₁) (hV : IsUnit V)
    (hq : IsUnit (1 - V⁻¹ * U₁)) :
    kernelCard (c • Matrix.fromBlocks U 0 V (U - (2 : R) • V)) =
      kernelCard (c • (1 : Matrix ι ι R)) *
        kernelCard ((2 * c) • U) := by
  let A := Matrix.fromBlocks U 0 V (U - (2 : R) • V)
  let E := swapBlocks (R := R) (ι := ι)
  have hE : IsUnit E := swapBlocks_unit
  have heq : E * A = Matrix.fromBlocks V (U - (2 : R) • V) U 0 := by
    simp [E, A, swapBlocks, Matrix.fromBlocks_multiply]
  have hk : kernelCard (c • A) = kernelCard (c • (E * A)) := by
    rw [← Matrix.mul_smul, kernelCard_unit_mul_left _ _ hE]
  rw [hk, heq, kernelCard_scaled_schur _ _ _ _ _ hV]
  have hs : 0 - U * V⁻¹ * (U - (2 : R) • V) =
      (2 : R) • (U * (1 - V⁻¹ * U₁)) := by
    calc
      _ = U * V⁻¹ * ((2 : R) • V) - U * V⁻¹ * U := by
        rw [zero_sub, mul_sub, neg_sub]
      _ = (2 : R) • U - (2 : R) • (U * V⁻¹ * U₁) := by
        rw [Matrix.mul_smul, Matrix.mul_assoc U V⁻¹ V, isUnit_inv_mul_self hV, Matrix.mul_one]
        have hU' : U * V⁻¹ * U = (2 : R) • (U * V⁻¹ * U₁) := by
          calc
            _ = (U * V⁻¹) * ((2 : R) • U₁) := congrArg (fun z => U * V⁻¹ * z) hU
            _ = _ := Matrix.mul_smul _ _ _
        rw [hU']
      _ = _ := by rw [mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, smul_sub]
  rw [hs, smul_smul, mul_comm c, ← Matrix.smul_mul, kernelCard_mul_unit_right _ _ hq]
  have hv : kernelCard (c • V) = kernelCard (c • (1 : Matrix ι ι R)) := by
    simpa [← Matrix.smul_mul] using
      (kernelCard_mul_unit_right (c • (1 : Matrix ι ι R)) V hV)
  rw [hv]

end TruthMines.Results.RankedTwoGroupSmith
