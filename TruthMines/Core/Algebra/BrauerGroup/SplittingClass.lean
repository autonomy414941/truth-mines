/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.StableSplitting
public import TruthMines.Core.Algebra.BrauerGroup.MaximalFieldSplitting

/-!
# Splitting and the genuine relative Brauer class

The actual field-extension algebra is split precisely when the native
Brauer class is neutral after base change. A Brauer-equivalent
representative containing a field of full degree therefore suffices
for splitting the original algebra, including inseparable extensions.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open CategoryTheory Module

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Neutrality after native Brauer base change is equivalent to an
actual matrix splitting of the scalar-extension algebra. -/
theorem brauerBaseChange_eq_one_iff_split (A : CSA.{u,u} K) :
    brauerBaseChange (K := K) (L := L) (Quotient.mk _ A) = 1 ↔
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :=
  brauerClass_eq_one_iff_split (baseChangeCSA (L := L) A)

/-- Splitting depends only on the actual Brauer equivalence class. -/
theorem split_iff_brauerEquivalent (A B : CSA.{u,u} K) (h : IsBrauerEquivalent A B) :
    (∃ n : ℕ, n ≠ 0 ∧ Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)) ↔
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (L ⊗[K] B ≃ₐ[L] Matrix (Fin n) (Fin n) L) := by
  rw [← brauerBaseChange_eq_one_iff_split A,← brauerBaseChange_eq_one_iff_split B]
  rw [show (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) = Quotient.mk _ B from Quotient.sound h]

/-- A Brauer-equivalent representative with an embedded field of full
degree gives an actual splitting of the original algebra. -/
theorem split_of_brauerEquivalent_embedded_full_degree [FiniteDimensional K L]
    (A B : CSA.{u,u} K) (h : IsBrauerEquivalent A B) (j : L →ₐ[K] B)
    (hdeg : Module.finrank K B = Module.finrank K L ^ 2) :
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :=
  (split_iff_brauerEquivalent A B h).2 (split_of_embedded_full_degree j hdeg)

end TruthMines.Core.Algebra.BrauerGroup
