module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The physical Hilbert space of a positive semidefinite form

The type copy prevents the physical seminorm from replacing an existing ambient norm.
Completion of a pseudometric space is separated: the canonical vector map first kills
precisely the radical, and has dense image. See Neeb–Ólafsson, *Reflection positive
one-parameter groups and dilations*, Definition 2.1 and Lemma 2.2.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open UniformSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The carrier of observables, equipped only with the physical seminorm from `F`. -/
def FormDomain (_F : PreInnerProductSpace.Core ℂ V) := V

namespace FormDomain

variable (F : PreInnerProductSpace.Core ℂ V)

instance : AddCommGroup (FormDomain F) := (inferInstance : AddCommGroup V)
instance : Module ℂ (FormDomain F) := (inferInstance : Module ℂ V)
instance : SeminormedAddCommGroup (FormDomain F) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ V _ _ _ F
instance : InnerProductSpace ℂ (FormDomain F) := InnerProductSpace.ofCore F

/-- The Hilbert completion of the radical quotient. No non-degeneracy is assumed. -/
abbrev PhysicalHilbert := Completion (FormDomain F)

/-- Canonical map of observable vectors into the physical Hilbert space. -/
def quantize : V →ₗ[ℂ] PhysicalHilbert F :=
  let e : V →ₗ[ℂ] FormDomain F := LinearMap.id
  (Completion.toComplL : FormDomain F →L[ℂ] PhysicalHilbert F).toLinearMap.comp e

@[simp] theorem inner_quantize (v w : V) :
    inner ℂ (quantize F v) (quantize F w) = F.inner v w :=
  Completion.inner_coe (𝕜 := ℂ) (E := FormDomain F) v w

theorem denseRange_quantize : DenseRange (quantize F) :=
  Completion.denseRange_coe (α := FormDomain F)

/-- The precise null-space characterization, also when the reflection form vanishes identically. -/
theorem quantize_eq_zero_iff (v : V) : quantize F v = 0 ↔ F.inner v v = 0 := by
  rw [← inner_quantize F v v]
  exact (inner_self_eq_zero (𝕜 := ℂ) (x := quantize F v)).symm

end FormDomain

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
