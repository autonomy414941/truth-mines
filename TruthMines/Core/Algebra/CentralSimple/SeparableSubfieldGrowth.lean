/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SeparableAdjoinSimple
public import Mathlib.FieldTheory.JacobsonNoether
public import Mathlib.FieldTheory.SeparableDegree

/-!
# Growth of separable subfields in an embedded central division algebra

The Jacobson–Noether theorem produces a separable nonscalar element
in a nontrivial central division algebra over a separable extension.
Its simple subfield is separable over the original field by
transitivity, and its actual image in the ambient division algebra
has strictly larger degree.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Algebra.CentralSimple

universe u
variable {K E C D : Type u} [Field K] [Field E] [DivisionRing C] [DivisionRing D]
  [Algebra K E] [Algebra K C] [Algebra E C] [IsScalarTower K E C] [Algebra K D]
  [FiniteDimensional K E] [FiniteDimensional E C] [FiniteDimensional K D]
  [Algebra.IsSeparable K E] [Algebra.IsCentral E C]

omit [FiniteDimensional K D] in
/-- A genuine embedded central division algebra over a separable
extension, if it contains a nonscalar element, supplies a strictly
larger separable commutative subfield of the ambient division algebra. -/
theorem exists_larger_separableSubfield (f : C →ₐ[K] D)
    (hbot : (⊥ : Subalgebra E C) ≠ ⊤) :
    ∃ T : Subalgebra K D, IsMulCommutative T ∧ Algebra.IsSeparable K T ∧
      Module.finrank K E < Module.finrank K T := by
  classical
  obtain ⟨x,hx,hs⟩ := JacobsonNoether.exists_separable_and_not_isCentral' hbot
  let S := Algebra.adjoin E ({x} : Set C)
  let : Field S := finiteCommutativeSubalgebraField S
  let : Algebra K S := ((algebraMap E S).comp (algebraMap K E)).toAlgebra
  let : IsScalarTower K E S := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K S := FiniteDimensional.trans K E S
  let : Algebra.IsSeparable E S := separable_adjoin_singleton hs
  let : Algebra.IsSeparable K S := Algebra.IsSeparable.trans K E S
  let g : S →ₐ[K] D := f.comp (S.val.restrictScalars K)
  let T := g.range
  let e : S ≃ₐ[K] T := AlgEquiv.ofInjective g g.injective
  have hc : IsMulCommutative T := IsMulCommutative.of_comm fun a b => by
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    rw [← map_mul,← map_mul,mul_comm a b]
  have hsep : Algebra.IsSeparable K T := AlgEquiv.Algebra.isSeparable e
  have hS : 2 ≤ Module.finrank E S := two_le_finrank_adjoin_singleton hx
  have hdim : Module.finrank K T = Module.finrank K E * Module.finrank E S :=
    e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_mul_finrank K E S).symm
  refine ⟨T,hc,hsep,?_⟩
  rw [hdim]
  have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < Module.finrank E S by omega)
    (Module.finrank_pos (R := K) (M := E))
  simpa using hlt

end TruthMines.Core.Algebra.CentralSimple
