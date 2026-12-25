module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteExtensionBridge
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.LangClosure

/-!
# Shintani norm correspondence on actual finite-field groups

Use the chosen embedding into an algebraic closure only to implement
the canonical norm correspondence. The source relation is the
original Frobenius-twisted relation on the extension matrix group.
The target is the usual conjugacy classes on the base matrix group.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {k K E : Type*} [Field k] [Fintype k] [Field K] [Finite K] [Field E]
variable [Algebra k K] [Algebra k E] [Algebra.IsAlgebraic k E]

/-- The transported setoid on the actual extension group. The
equivalence theorem below identifies its relation without mentioning
the algebraic closure. -/
abbrev finiteTwistedSetoid (e : K →ₐ[k] E) (n : ℕ) : Setoid (GeneralLinearGroup (Fin n) K) :=
  Setoid.comap (finiteExtensionGLFixedEquiv e n)
    (twistedSetoid (glFrobenius k E n) (Module.finrank k K))

/-- The source equivalence relation is the genuine finite-field
Frobenius-twisted conjugacy relation. -/
theorem finiteTwistedSetoid_iff (e : K →ₐ[k] E) (n : ℕ) (X Y : GeneralLinearGroup (Fin n) K) :
    (finiteTwistedSetoid e n).r X Y ↔
      ∃ U : GeneralLinearGroup (Fin n) K, U⁻¹ * X * glFrobenius k K n U = Y := by
  let j := finiteExtensionGLFixedEquiv e n
  let g := glFrobenius k E n
  change TwistedRelated g (Module.finrank k K) (j X) (j Y) ↔ _
  have hc (U : GeneralLinearGroup (Fin n) K) :
      (j (U⁻¹ * X * glFrobenius k K n U) : GeneralLinearGroup (Fin n) E) =
        (j U : GeneralLinearGroup (Fin n) E)⁻¹ * (j X : GeneralLinearGroup (Fin n) E) * g (j U) := by
    rw [map_mul, map_mul, map_inv]
    change (j U : GeneralLinearGroup (Fin n) E)⁻¹ * (j X : GeneralLinearGroup (Fin n) E) *
      (j (glFrobenius k K n U) : GeneralLinearGroup (Fin n) E) = _
    rw [finiteExtensionGLFixedEquiv_frob]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨U, rfl⟩ := j.surjective u
    exact ⟨U, j.injective (Subtype.ext ((hc U).trans hu))⟩
  · rintro ⟨U, hU⟩
    exact ⟨j U, (hc U).symm.trans (congrArg (fun Z ↦ (j Z : GeneralLinearGroup (Fin n) E)) hU)⟩

/-- The base group is the first Frobenius fixed group. -/
def baseGLFixedEquiv (k E : Type*) [Field k] [Fintype k] [Field E] [Algebra k E]
    [Algebra.IsAlgebraic k E] (n : ℕ) :
    GeneralLinearGroup (Fin n) k ≃* fixedGroup (glFrobenius k E n) :=
  (finiteExtensionGLFixedEquiv (IsScalarTower.toAlgHom k k E) n).trans
    (MulEquiv.subgroupCongr (by rw [Module.finrank_self, pow_one]))

variable {G H : Type*} [Group G] [Group H]

/-- A multiplicative equivalence transports the standard conjugacy classes. -/
def conjClassesEquiv (e : G ≃* H) : ConjClasses G ≃ ConjClasses H :=
  { toFun := ConjClasses.map e.toMonoidHom
    invFun := ConjClasses.map e.symm.toMonoidHom
    left_inv := fun x ↦ Quotient.inductionOn x
      (fun a ↦ congrArg ConjClasses.mk (e.symm_apply_apply a))
    right_inv := fun x ↦ Quotient.inductionOn x
      (fun a ↦ congrArg ConjClasses.mk (e.apply_symm_apply a)) }

/-- Shintani's actual norm bijection from twisted conjugacy in GL over
the finite extension to ordinary conjugacy in GL over the base. -/
def finiteShintaniNorm [IsAlgClosed E] (e : K →ₐ[k] E) (n : ℕ) :
    Quotient (finiteTwistedSetoid e n) ≃ ConjClasses (GeneralLinearGroup (Fin n) k) :=
  (Quotient.congr (finiteExtensionGLFixedEquiv e n).toEquiv (fun _ _ ↦ Iff.rfl)).trans
    ((glNormEquiv (k := k) (E := E) n (Module.finrank k K) Module.finrank_pos).trans
      (conjClassesEquiv (baseGLFixedEquiv k E n).symm))

end TruthMines.Core.NumberTheory.Automorphic.Shintani
