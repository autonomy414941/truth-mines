/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.SplitRepresentation
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Divisibility of splitting-field degrees

For a finite-dimensional division algebra, every finite splitting
field has degree divisible by the degree of the division algebra.
Restriction of the standard split representation gives a genuine
vector space over the division algebra; its tower dimension formula
implies the divisibility, including inseparable splitting fields.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module

namespace TruthMines.Core.Algebra.BrauerGroup

variable {K L D : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [DivisionRing D] [Algebra K D]

/-- The degree of the division algebra divides the degree of every
finite splitting field. -/
theorem splittingField_degree_dvd {n : ℕ} (hn : n ≠ 0)
    (e : L ⊗[K] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) : n ∣ Module.finrank K L := by
  let V := Fin n → L
  let f := splitRepresentation e
  let : Module D V := Module.compHom V f.toRingHom
  let : IsScalarTower K D V := {
    smul_assoc k a x := by
      change f (k • a) x = k • f a x
      rw [map_smul]; rfl }
  have hD := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hD
  have hV : Module.finrank K V = n * Module.finrank K L := by
    simp [V,Module.finrank_pi_fintype]
  have h := Module.finrank_mul_finrank K D V
  rw [hD,hV] at h
  refine ⟨Module.finrank D V,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
  rw [← h,mul_assoc]

end TruthMines.Core.Algebra.BrauerGroup
