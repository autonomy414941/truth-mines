/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.LocalResidue

/-!
# Integral transport across a minuscule diagonal

For k in the standard integer subgroup, conjugation by a minuscule diagonal
reintroduces a single inverse uniformizer in exactly one off-diagonal block.
This is the arithmetic bridge from the actual double coset to its residue
stabilizer.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem minusculeDiagonal_matrix (v : FinPlace K) (I : Finset (Fin n)) :
    (minusculeDiagonal v I).val =
      Matrix.diagonal (fun i => if i ∈ I then (v.uniformizer : (Place.fin v).Completion) else 1) := by
  change Matrix.diagonal (fun i => (((if i ∈ I then v.uniformizer else 1) :
    ((Place.fin v).Completion)ˣ) : (Place.fin v).Completion)) = _
  congr 1
  funext i
  by_cases hi : i ∈ I <;> simp [hi]

theorem minusculeDiagonal_inv_matrix (v : FinPlace K) (I : Finset (Fin n)) :
    ((minusculeDiagonal v I)⁻¹).val =
      Matrix.diagonal (fun i => if i ∈ I then
        ((v.uniformizer⁻¹ : ((Place.fin v).Completion)ˣ) : (Place.fin v).Completion) else 1) := by
  change Matrix.diagonal (fun i => ((((if i ∈ I then v.uniformizer else 1)⁻¹) :
    ((Place.fin v).Completion)ˣ) : (Place.fin v).Completion)) = _
  congr 1
  funext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- The matrix whose integrality tests the residue stabilizer. -/
def minusculeConjugate (v : FinPlace K) (I : Finset (Fin n))
    (k : finitePlaceIntegralSubgroup n v) : FinitePlaceGL n v :=
  (minusculeDiagonal v I)⁻¹ * k.val * minusculeDiagonal v I

theorem minusculeConjugate_inv (v : FinPlace K) (I : Finset (Fin n))
    (k : finitePlaceIntegralSubgroup n v) :
    (minusculeConjugate v I k)⁻¹ = minusculeConjugate v I k⁻¹ := by
  unfold minusculeConjugate
  simp only [Subgroup.coe_inv]
  group

theorem minusculeConjugate_apply (v : FinPlace K) (I : Finset (Fin n))
    (k : finitePlaceIntegralSubgroup n v) (i j : Fin n) :
    minusculeConjugate v I k i j =
      ((if i ∈ I then ((v.uniformizer⁻¹ : ((Place.fin v).Completion)ˣ) :
        (Place.fin v).Completion) else 1) * k.val i j) *
      (if j ∈ I then (v.uniformizer : (Place.fin v).Completion) else 1) := by
  change (((minusculeDiagonal v I)⁻¹).val * k.val.val * (minusculeDiagonal v I).val) i j = _
  rw [minusculeDiagonal_inv_matrix,minusculeDiagonal_matrix,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem finitePlaceIntegralEquiv_symm_apply_entry (v : FinPlace K)
    (k : finitePlaceIntegralSubgroup n v) (i j : Fin n) :
    (((finitePlaceIntegralEquiv n v).symm k i j :
      Local.integers (Place.fin v).Completion) : (Place.fin v).Completion) = k.val i j := by
  have h := (finitePlaceIntegralEquiv n v).apply_symm_apply k
  exact congrArg (fun g : finitePlaceIntegralSubgroup n v => g.val i j) h

@[simp] theorem reduceIntegralGroup_apply_entry (v : FinPlace K)
    (k : finitePlaceIntegralSubgroup n v) (i j : Fin n) :
    reduceIntegralGroup n v k i j =
      IsLocalRing.residue _ ((finitePlaceIntegralEquiv n v).symm k i j) := rfl

private theorem minusculeConjugate_entries_integral_iff (v : FinPlace K) (I : Finset (Fin n))
    (k : finitePlaceIntegralSubgroup n v) :
    (∀ i j, minusculeConjugate v I k i j ∈ Local.integers (Place.fin v).Completion) ↔
      ∀ i ∈ I, ∀ j ∉ I, reduceIntegralGroup n v k i j = 0 := by
  constructor
  · intro h i hi j hj
    have he := h i j
    rw [minusculeConjugate_apply,ite_eq_left hi,ite_eq_right hj,mul_one,
      ← finitePlaceIntegralEquiv_symm_apply_entry v k i j] at he
    rw [reduceIntegralGroup_apply_entry, residue_eq_zero_iff_div_uniformizer_mem]
    simpa [div_eq_mul_inv,Units.val_inv_eq_inv_val,mul_comm] using he
  · intro h i j
    let x : Local.integers (Place.fin v).Completion := (finitePlaceIntegralEquiv n v).symm k i j
    rw [minusculeConjugate_apply, ← finitePlaceIntegralEquiv_symm_apply_entry v k i j]
    change _ ∈ Local.integers (Place.fin v).Completion
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · have hp : ((v.uniformizer⁻¹ : ((Place.fin v).Completion)ˣ) : (Place.fin v).Completion) *
        (x : (Place.fin v).Completion) * (v.uniformizer : (Place.fin v).Completion) = x := by
        rw [mul_comm _ (x : (Place.fin v).Completion),mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
      rw [ite_eq_left hi,ite_eq_left hj,hp]
      exact x.property
    · rw [ite_eq_left hi,ite_eq_right hj,mul_one]
      have hz := h i hi j hj
      rw [reduceIntegralGroup_apply_entry, residue_eq_zero_iff_div_uniformizer_mem] at hz
      simpa [div_eq_mul_inv,Units.val_inv_eq_inv_val,mul_comm,x] using hz
    · rw [ite_eq_right hi,ite_eq_left hj,one_mul]
      exact (Local.integers (Place.fin v).Completion).toSubring.mul_mem x.property (integerUniformizer v).property
    · rw [ite_eq_right hi,ite_eq_right hj,one_mul,mul_one]
      exact x.property

/-- Right-coset equality is controlled by the forward and inverse residue
off-diagonal block, not by any assumed Cartan decomposition. -/
theorem minusculeConjugate_mem_integralSubgroup_iff (v : FinPlace K) (I : Finset (Fin n))
    (k : finitePlaceIntegralSubgroup n v) :
    minusculeConjugate v I k ∈ finitePlaceIntegralSubgroup n v ↔
      (∀ i ∈ I, ∀ j ∉ I, reduceIntegralGroup n v k i j = 0) ∧
      (∀ i ∈ I, ∀ j ∉ I, reduceIntegralGroup n v k⁻¹ i j = 0) := by
  change minusculeConjugate v I k ∈ integralSubgroup n (Place.fin v).subring ↔ _
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff]
  change ((∀ i j, minusculeConjugate v I k i j ∈ Local.integers (Place.fin v).Completion) ∧
    (∀ i j, (minusculeConjugate v I k)⁻¹ i j ∈ Local.integers (Place.fin v).Completion)) ↔ _
  rw [minusculeConjugate_inv,minusculeConjugate_entries_integral_iff,
    minusculeConjugate_entries_integral_iff]

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
