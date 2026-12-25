module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteClasses
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Evaluate the finite Shintani norm

The transfer is a map on classes, not a coefficientwise map into the
base. Any Lang witness gives the same class and conjugates the actual
ordered Frobenius product to a base-field representative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {k K E : Type*} [Field k] [Fintype k] [Field K] [Finite K] [Field E]
variable [Algebra k K] [Algebra k E] [Algebra.IsAlgebraic k E] [IsAlgClosed E]

omit [IsAlgClosed E] in
theorem baseGLFixedEquiv_coe (n : ℕ) (Y : GeneralLinearGroup (Fin n) k) :
    (baseGLFixedEquiv k E n Y : GeneralLinearGroup (Fin n) E) =
      GeneralLinearGroup.map (algebraMap k E) Y := by
  exact finiteExtensionGLFixedEquiv_coe (IsScalarTower.toAlgHom k k E) n Y

/-- Evaluate the quotient map using any solution of the Lang equation. -/
theorem finiteShintaniNorm_mk_eq_lang (e : K →ₐ[k] E) (n : ℕ)
    (X : GeneralLinearGroup (Fin n) K) (a : GeneralLinearGroup (Fin n) E)
    (ha : glFrobenius k E n a = a * finiteExtensionGLFixedEquiv e n X) :
    finiteShintaniNorm e n (Quotient.mk _ X) =
      ConjClasses.mk ((baseGLFixedEquiv k E n).symm
        (normRepresentative (glFrobenius k E n) (Module.finrank k K)
          (finiteExtensionGLFixedEquiv e n X) a ha)) := by
  let f := glFrobenius k E n
  let d := Module.finrank k K
  let x := finiteExtensionGLFixedEquiv e n X
  let h := lang_surjective_glFrobenius (k := k) (E := E) n
  have hc : normClass f d h x = ConjClasses.mk (normRepresentative f d x a ha) :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr
      ((related_iff_isConj_norm f d (x := x) (y := x) (h x).choose_spec ha).mp ⟨1, by simp⟩)
  change conjClassesEquiv (baseGLFixedEquiv k E n).symm (normClass f d h x) = _
  rw [hc]
  rfl

/-- The native finite-field formulation needs no choice of a closure or
embedding from its callers. -/
abbrev residueTwistedSetoid (k K : Type*) [Field k] [Fintype k] [Field K] [Finite K]
    [Algebra k K] (n : ℕ) : Setoid (GeneralLinearGroup (Fin n) K) :=
  finiteTwistedSetoid (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k) n

theorem residueTwistedSetoid_iff (n : ℕ) (X Y : GeneralLinearGroup (Fin n) K) :
    (residueTwistedSetoid k K n).r X Y ↔
      ∃ U : GeneralLinearGroup (Fin n) K, U⁻¹ * X * glFrobenius k K n U = Y :=
  finiteTwistedSetoid_iff _ n X Y

/-- Shintani's bijection on actual finite-field general linear groups. -/
def residueShintaniNorm (k K : Type*) [Field k] [Fintype k] [Field K] [Finite K]
    [Algebra k K] (n : ℕ) :
    Quotient (residueTwistedSetoid k K n) ≃ ConjClasses (GeneralLinearGroup (Fin n) k) :=
  finiteShintaniNorm (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k) n

end TruthMines.Core.NumberTheory.Automorphic.Shintani
