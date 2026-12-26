/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CentralizerConsequences
public import TruthMines.Core.Algebra.BrauerGroup.BaseChange

/-!
# Central simple structure of an embedded field's centralizer

The native ambient centralizer, equipped with its actual scalar
action by the embedded field, is central simple over that field.
The full matrix description of scalar extension is developed
from this actual algebra.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K E A : Type u} [Field K] [Field E] [Algebra K E] [Ring A] [Algebra K A]
variable (j : E →ₐ[K] A)

/-- The actual centralizer of the embedded field. -/
abbrev fieldCentralizer := Subalgebra.centralizer K (j.range : Set A)

/-- The scalar embedding into the native centralizer. -/
def fieldCentralizerScalar : E →ₐ[K] fieldCentralizer j :=
  j.codRestrict _ (fun e => (Subalgebra.mem_centralizer_iff K).mpr (by
    rintro _ ⟨x,rfl⟩
    exact (Commute.all x e).map j))

theorem fieldCentralizerScalar_commutes (e : E) (c : fieldCentralizer j) :
    fieldCentralizerScalar j e * c = c * fieldCentralizerScalar j e := by
  apply Subtype.ext
  exact (Subalgebra.mem_centralizer_iff K).mp c.prop (j e) ⟨e,rfl⟩

/-- Scalar action is the actual field embedding. -/
instance fieldCentralizerAlgebra : Algebra E (fieldCentralizer j) :=
  (fieldCentralizerScalar j).toRingHom.toAlgebra' (fieldCentralizerScalar_commutes j)

@[simp] theorem fieldCentralizer_algebraMap (e : E) :
    ((algebraMap E (fieldCentralizer j) e : fieldCentralizer j) : A) = j e := rfl

instance fieldCentralizerTower : IsScalarTower K E (fieldCentralizer j) :=
  IsScalarTower.of_algebraMap_eq' (fieldCentralizerScalar j).comp_algebraMap.symm

variable [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

instance fieldRangeSimple : IsSimpleRing j.range :=
  IsSimpleRing.of_ringEquiv (AlgEquiv.ofInjective j j.injective).toRingEquiv inferInstance

instance fieldCentralizerSimple : IsSimpleRing (fieldCentralizer j) :=
  (centralizer_simple_finrank j.range).1

/-- The center of the centralizer is exactly the embedded field. -/
instance fieldCentralizerCentral : Algebra.IsCentral E (fieldCentralizer j) := by
  constructor
  intro c hc
  have hc' : c ∈ Subalgebra.center K (fieldCentralizer j) :=
    Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hc)
  have hm : c.val ∈ (Subalgebra.center K (fieldCentralizer j)).map (fieldCentralizer j).val :=
    ⟨c,hc',rfl⟩
  rw [centers_of_centralizers j.range] at hm
  obtain ⟨b,hb,he⟩ := hm
  obtain ⟨e,he'⟩ := b.prop
  exact ⟨e,Subtype.ext (he'.trans he)⟩

instance fieldCentralizerFinite : FiniteDimensional E (fieldCentralizer j) :=
  Module.Finite.of_restrictScalars_finite K E (fieldCentralizer j)

theorem fieldCentralizer_finrank_over_base :
    Module.finrank K E * Module.finrank K (fieldCentralizer j) = Module.finrank K A := by
  have h := (AlgEquiv.ofInjective j j.injective).toLinearEquiv.finrank_eq
  rw [h]
  exact (centralizer_simple_finrank j.range).2

end TruthMines.Core.Algebra.BrauerGroup
