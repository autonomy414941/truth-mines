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

section FixedMatrices

variable {R S : Type*} [CommRing R] [CommRing S]

/-- An injective coefficient map remains injective on genuine matrix units. -/
theorem glMap_injective (i : R →+* S) (hi : Function.Injective i) (n : ℕ) :
    Function.Injective (GeneralLinearGroup.map (n := Fin n) i) := by
  intro X Y h
  apply Units.ext
  exact Matrix.map_injective hi (congrArg Units.val h)

/-- A matrix unit over the larger ring lifts along an injective coefficient
homomorphism if both the matrix and its inverse lift entrywise. -/
theorem gl_mem_range_of_entries {n : ℕ} (i : R →+* S) (hi : Function.Injective i)
    (x : GeneralLinearGroup (Fin n) S)
    (ha : ∀ p q, x p q ∈ Set.range i)
    (hb : ∀ p q, x⁻¹ p q ∈ Set.range i) :
    x ∈ Set.range (GeneralLinearGroup.map (n := Fin n) i) := by
  classical
  choose a ha using ha
  choose b hb using hb
  let A : Matrix (Fin n) (Fin n) R := a
  let B : Matrix (Fin n) (Fin n) R := b
  have hA : i.mapMatrix A = x.val := Matrix.ext ha
  have hB : i.mapMatrix B = x.inv := Matrix.ext hb
  have hAB : A * B = 1 := by
    apply Matrix.map_injective (f := i) hi
    change i.mapMatrix (A * B) = i.mapMatrix 1
    rw [map_mul, hA, hB, map_one]
    exact x.val_inv
  have hBA : B * A = 1 := by
    apply Matrix.map_injective (f := i) hi
    change i.mapMatrix (B * A) = i.mapMatrix 1
    rw [map_mul, hA, hB, map_one]
    exact x.inv_val
  exact ⟨⟨A,B,hAB,hBA⟩, Units.ext hA⟩

/-- Descent of fixed scalars gives descent of actual invertible matrices;
apply it to the entries of both a matrix and its inverse. -/
def matrixFixedGroupEquivOfScalar {n : ℕ}
    (i : R →+* S) (hi : Function.Injective i)
    (F : MulAut (GeneralLinearGroup (Fin n) S)) (σ : S ≃+* S)
    (hentry : ∀ (X : GeneralLinearGroup (Fin n) S) (p q : Fin n), F X p q = σ (X p q))
    (hσ : ∀ x : S, σ x = x ↔ ∃ a : R, i a = x) :
    GeneralLinearGroup (Fin n) R ≃* fixedGroup F := by
  classical
  let f := GeneralLinearGroup.map (n := Fin n) i
  have hf (A : GeneralLinearGroup (Fin n) R) : F (f A) = f A := by
    apply Units.ext
    apply Matrix.ext
    intro p q
    exact (hentry (f A) p q).trans ((hσ (i (A p q))).mpr ⟨A p q, rfl⟩)
  let f' := f.codRestrict (fixedGroup F) hf
  refine MulEquiv.ofBijective f' ⟨fun X Y h => glMap_injective i hi n (congrArg Subtype.val h), ?_⟩
  intro X
  let x : GeneralLinearGroup (Fin n) S := X
  have hx : F x = x := X.property
  have hxi : F x⁻¹ = x⁻¹ := by rw [map_inv, hx]
  have hfix (A : GeneralLinearGroup (Fin n) S) (hA : F A = A) (p q : Fin n) :
      ∃ a : R, i a = A p q := by
    apply (hσ (A p q)).mp
    rw [← hentry, hA]
  obtain ⟨A,hA⟩ := gl_mem_range_of_entries i hi x (hfix x hx) (hfix x⁻¹ hxi)
  exact ⟨A, Subtype.ext hA⟩

end FixedMatrices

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
  let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ m).toRingEquiv
  refine matrixFixedGroupEquivOfScalar (algebraMap S E) (algebraMap S E).injective
    (glFrobenius k E n ^ m) φ (glCoefficients_pow_entry n _ m) (fun x => ?_)
  change ((FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ m) x = x) ↔ _
  rw [← mem_frobFixedField_iff]
  exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.property⟩

/-- The fixed-group equivalence is the native coefficient embedding. -/
theorem matrixFixedGroupEquiv_apply (n m : ℕ)
    (A : GeneralLinearGroup (Fin n) (frobFixedField k E m)) :
    (matrixFixedGroupEquiv k E n m A : GeneralLinearGroup (Fin n) E) =
      GeneralLinearGroup.map (algebraMap (frobFixedField k E m) E) A :=
  rfl

end TruthMines.Core.NumberTheory.Automorphic.Shintani
