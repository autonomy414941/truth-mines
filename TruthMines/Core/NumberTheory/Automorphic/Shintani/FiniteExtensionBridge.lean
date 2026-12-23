module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.MatrixFixed
public import TruthMines.Core.NumberTheory.Arith.Local.Frob

/-!
# Identify the two native residue-field matrix groups

Use the arithmetic foundation's actual characterization of the image
of a finite field by the cardinality power equation.  The fixed
points in the algebraic closure therefore recover precisely the
given finite extension, not an abstract replacement for it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {k K E : Type*} [Field k] [Fintype k] [Field K] [Finite K]
variable [Field E] [Algebra k K] [Algebra k E]
variable [Algebra.IsAlgebraic k E]

theorem mem_fixedField_of_finiteExtension (e : K →ₐ[k] E) (x : E) :
    x ∈ frobFixedField k E (Module.finrank k K) ↔ ∃ c : K, e c = x := by
  let : Fintype K := Fintype.ofFinite _
  rw [mem_frobFixedField_iff_power, ← Module.card_eq_pow_finrank (K := k) (V := K),
    ← Nat.card_eq_fintype_card]
  exact Local.pow_card_eq_iff e.toRingHom x

/-- The embedded finite extension with its actual given field structure
is precisely the fixed subfield for its degree. -/
def finiteExtensionFixedEquiv (e : K →ₐ[k] E) :
    K ≃ₐ[k] frobFixedField k E (Module.finrank k K) := by
  let S := frobFixedField k E (Module.finrank k K)
  let f : K →ₐ[k] S :=
    { toFun := fun x ↦ ⟨e x, (mem_fixedField_of_finiteExtension e _).mpr ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one e)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x y)
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun x y ↦ Subtype.ext (map_add e x y)
      commutes' := fun x ↦ Subtype.ext (e.commutes x) }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    exact e.injective (congrArg Subtype.val he)
  · intro y
    obtain ⟨x, hx⟩ := (mem_fixedField_of_finiteExtension e _).mp y.property
    exact ⟨x, Subtype.ext hx⟩

@[simp] theorem finiteExtensionFixedEquiv_apply (e : K →ₐ[k] E) (x : K) :
    (finiteExtensionFixedEquiv e x : E) = e x := rfl

/-- The extension matrix group, embedded coefficientwise, is the true
extension-Frobenius fixed subgroup of the geometric group. -/
def finiteExtensionGLFixedEquiv (e : K →ₐ[k] E) (n : ℕ) :
    GeneralLinearGroup (Fin n) K ≃* fixedGroup (glFrobenius k E n ^ Module.finrank k K) :=
  (Units.mapEquiv (finiteExtensionFixedEquiv e).toRingEquiv.mapMatrix.toMulEquiv).trans
    (matrixFixedGroupEquiv k E n (Module.finrank k K))

@[simp] theorem finiteExtensionGLFixedEquiv_entry (e : K →ₐ[k] E) (n : ℕ)
    (A : GeneralLinearGroup (Fin n) K) (i j : Fin n) :
    (finiteExtensionGLFixedEquiv e n A : GeneralLinearGroup (Fin n) E) i j = e (A i j) := by
  unfold finiteExtensionGLFixedEquiv
  rw [MulEquiv.trans_apply, matrixFixedGroupEquiv_apply, GeneralLinearGroup.map_apply]
  rfl

theorem finiteExtensionGLFixedEquiv_coe (e : K →ₐ[k] E) (n : ℕ)
    (X : GeneralLinearGroup (Fin n) K) :
    (finiteExtensionGLFixedEquiv e n X : GeneralLinearGroup (Fin n) E) =
      GeneralLinearGroup.map e.toRingHom X := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [finiteExtensionGLFixedEquiv_entry, GeneralLinearGroup.map_apply]
  rfl

theorem finiteExtensionGLFixedEquiv_frob (e : K →ₐ[k] E) (n : ℕ)
    (A : GeneralLinearGroup (Fin n) K) :
    (finiteExtensionGLFixedEquiv e n (glFrobenius k K n A) : GeneralLinearGroup (Fin n) E) =
      glFrobenius k E n (finiteExtensionGLFixedEquiv e n A) := by
  rw [finiteExtensionGLFixedEquiv_coe, finiteExtensionGLFixedEquiv_coe, map_glFrobenius (k := k)]

end TruthMines.Core.NumberTheory.Automorphic.Shintani
