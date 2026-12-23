module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FrobeniusFields
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.MatrixHilbert90

/-!
# Fixed matrices are the actual finite-field matrices

The equivalence is entrywise with its inverse also entrywise. This
identifies the fixed groups in the general group proof with the true
finite matrix groups, rather than assuming a finite group proxy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable (k E : Type*) [Field k] [Fintype k] [Field E] [Algebra k E]
variable [Algebra.IsAlgebraic k E]

abbrev glFrobenius (n : ℕ) : MulAut (GeneralLinearGroup (Fin n) E) :=
  glCoefficients n (FiniteField.frobeniusAlgEquivOfAlgebraic k E)

section CoefficientEmbeddings

variable {k E} {L : Type*} [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]

/-- Coefficient embeddings commute with the actual arithmetic Frobenius. -/
theorem map_glFrobenius (n : ℕ) (e : L →+* E) (A : GeneralLinearGroup (Fin n) L) :
    GeneralLinearGroup.map e (glFrobenius k L n A) =
      glFrobenius k E n (GeneralLinearGroup.map e A) := by
  apply Units.ext
  ext i j
  change GeneralLinearGroup.map e (glFrobenius k L n A) i j =
    glFrobenius k E n (GeneralLinearGroup.map e A) i j
  simp only [glFrobenius, glCoefficients_entry, GeneralLinearGroup.map_apply,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic, map_pow]

end CoefficientEmbeddings

/-- The fixed-point subgroup is the general linear group over the actual
fixed field, including the inverse-matrix condition. -/
def matrixFixedGroupEquiv (n m : ℕ) :
    GeneralLinearGroup (Fin n) (frobFixedField k E m) ≃*
      fixedGroup ((glFrobenius k E n) ^ m) := by
  let S := frobFixedField k E m
  let g := glFrobenius k E n
  let f : GeneralLinearGroup (Fin n) S →* GeneralLinearGroup (Fin n) E :=
    GeneralLinearGroup.map (algebraMap S E)
  have hf (A : GeneralLinearGroup (Fin n) S) : (g ^ m) (f A) = f A := by
    apply Units.ext
    ext i j
    change (glFrobenius k E n ^ m) (f A) i j = f A i j
    rw [glCoefficients_pow_entry, GeneralLinearGroup.map_apply]
    exact (mem_frobFixedField_iff k E m _).mp (A i j).property
  let f' : GeneralLinearGroup (Fin n) S →* fixedGroup (g ^ m) := f.codRestrict _ hf
  refine MulEquiv.ofBijective f' ⟨?_, ?_⟩
  · intro A B he
    have hAB := congrArg Subtype.val he
    apply Units.ext
    apply Matrix.ext
    intro i j
    have h := congrArg (fun C : GeneralLinearGroup (Fin n) E ↦ C i j) hAB
    change f A i j = f B i j at h
    rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply] at h
    exact (algebraMap S E).injective h
  · intro A
    let a : GeneralLinearGroup (Fin n) E := A
    have ha : (g ^ m) a = a := A.property
    have ha' : (g ^ m) a⁻¹ = a⁻¹ := by rw [map_inv, ha]
    have entry (v : GeneralLinearGroup (Fin n) E) (hv : (g ^ m) v = v) (i j : Fin n) :
        v i j ∈ S := by
      change v i j ∈ frobFixedField k E m
      rw [mem_frobFixedField_iff]
      have he := congrArg (fun u : GeneralLinearGroup (Fin n) E ↦ u i j) hv
      simpa only [g, glFrobenius, glCoefficients_pow_entry] using he
    let b : Matrix (Fin n) (Fin n) S := fun i j ↦ ⟨a i j, entry a ha i j⟩
    let bi : Matrix (Fin n) (Fin n) S := fun i j ↦ ⟨a⁻¹ i j, entry a⁻¹ ha' i j⟩
    let ι : Matrix (Fin n) (Fin n) S →+* Matrix (Fin n) (Fin n) E :=
      (algebraMap S E).mapMatrix
    have hι : Function.Injective ι := by
      intro U V h
      apply Matrix.ext
      intro i j
      exact (algebraMap S E).injective (congrFun (congrFun h i) j)
    have hb : ι b = (a : Matrix (Fin n) (Fin n) E) := rfl
    have hbi : ι bi = ((a⁻¹ : GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) := rfl
    have hri : b * bi = 1 := by
      apply hι
      rw [map_mul, hb, hbi, map_one]
      exact a.val_inv
    have hli : bi * b = 1 := by
      apply hι
      rw [map_mul, hb, hbi, map_one]
      exact a.inv_val
    let B : GeneralLinearGroup (Fin n) S := ⟨b, bi, hri, hli⟩
    refine ⟨B, Subtype.ext ?_⟩
    change f B = a
    exact Units.ext hb

/-- The fixed-group equivalence is the native coefficient embedding. -/
theorem matrixFixedGroupEquiv_apply (n m : ℕ)
    (A : GeneralLinearGroup (Fin n) (frobFixedField k E m)) :
    (matrixFixedGroupEquiv k E n m A : GeneralLinearGroup (Fin n) E) =
      GeneralLinearGroup.map (algebraMap (frobFixedField k E m) E) A :=
  rfl

end TruthMines.Core.NumberTheory.Automorphic.Shintani
