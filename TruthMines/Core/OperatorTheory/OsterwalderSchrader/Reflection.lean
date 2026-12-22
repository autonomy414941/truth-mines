module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BoundedOrbit

/-!
# Reflection-positive Hilbert spaces and their physical completions

Our convention is that the ambient complex inner product is conjugate-linear in
the first argument, so the physical form is `inner ℂ (θ v) w`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open UniformSpace
open scoped ComplexConjugate

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A reflection-positive triple. The positive-time subspace need not be complete
in the physical seminorm. Indeed we do not require it to be ambiently closed either. -/
structure ReflectionPositiveSpace where
  reflection : E ≃ₗᵢ[ℂ] E
  involutive : Function.Involutive reflection
  positive : Submodule ℂ E
  nonnegative : ∀ v : positive, 0 ≤ (inner ℂ (reflection v.val) v.val).re

variable {E}
namespace ReflectionPositiveSpace

variable (S : ReflectionPositiveSpace E)

theorem reflection_symmetric (x y : E) :
    inner ℂ (S.reflection x) y = inner ℂ x (S.reflection y) := by
  simpa only [S.involutive y] using S.reflection.inner_map_map x (S.reflection y)

/-- The reflection form on the positive-time submodule. -/
@[instance_reducible] def form : PreInnerProductSpace.Core ℂ S.positive where
  inner x y := inner ℂ (S.reflection (x : E)) (y : E)
  conj_inner_symm x y := by
    rw [inner_conj_symm, S.reflection_symmetric]
  re_inner_nonneg := S.nonnegative
  add_left x y z := by
    simp only [Submodule.coe_add, map_add, inner_add_left]
  smul_left x y z := by
    simp only [Submodule.coe_smul, map_smul, inner_smul_left]

/-- The genuine complete, separated OS Hilbert space. -/
abbrev PhysicalHilbert := FormDomain.PhysicalHilbert S.form

/-- Projection of positive-time vectors into the physical Hilbert space. -/
abbrev q := FormDomain.quantize S.form

/-- A reflection-compatible unitary. Invariance is only forward inclusion,
not equality, the latter being generally false for positive-time observables. -/
structure ForwardUnitary where
  unitary : E ≃ₗᵢ[ℂ] E
  preserves : ∀ x ∈ S.positive, unitary x ∈ S.positive
  reflected : ∀ x : E, S.reflection (unitary x) = unitary.symm (S.reflection x)

namespace ForwardUnitary

variable {S} (U : S.ForwardUnitary)

/-- The positive-time restriction before quotienting or completion. -/
def restrictPos : S.positive →ₗ[ℂ] S.positive where
  toFun x := ⟨U.unitary (x : E), U.preserves x x.property⟩
  map_add' x y := Subtype.ext (map_add U.unitary (x : E) (y : E))
  map_smul' z x := Subtype.ext (map_smul U.unitary z (x : E))

/-- Precise statement of OS quantization on the full completed Hilbert space. -/
def Quantization : Prop :=
  ∃! T : S.PhysicalHilbert →L[ℂ] S.PhysicalHilbert,
    (∀ x : S.positive, T (S.q x) = S.q (U.restrictPos x)) ∧
      IsSelfAdjoint T ∧ ‖T‖ ≤ 1

end ForwardUnitary
end ReflectionPositiveSpace
end TruthMines.Core.OperatorTheory.OsterwalderSchrader
