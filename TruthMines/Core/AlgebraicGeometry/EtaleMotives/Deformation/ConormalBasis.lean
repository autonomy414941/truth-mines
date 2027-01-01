/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularNormalCone
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # The conormal basis of a regular sequence -/

@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] {I : Ideal R} {n : ℕ} (c : NormalCoordinates I n)
local notation "B" => R ⧸ I

def NormalCoordinates.coordinateAlgebraEquiv : MvPolynomial (Fin n) B ≃ₐ[B] normalRing I :=
  { c.equiv with commutes' := c.map_C }

theorem NormalCoordinates.independent :
    LinearIndependent B (fun i ↦ I.toCotangent (c.generators i)) := by
  let f := c.coordinateAlgebraEquiv.symm.toLinearEquiv.toLinearMap.comp (cotangentInitial I)
  apply LinearIndependent.of_comp f
  have e : (f ∘ fun i ↦ I.toCotangent (c.generators i)) = (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B) := by
    funext i
    change c.equiv.symm (cotangentInitial I (I.toCotangent (c.generators i))) = MvPolynomial.X i
    rw [cotangentInitial_mk,← c.map_X,RingEquiv.symm_apply_apply]
  rw [e]
  exact MvPolynomial.linearIndependent_X _ _

def NormalCoordinates.conormalBasis : Module.Basis (Fin n) B I.Cotangent :=
  Module.Basis.mk c.independent (cotangent_span_of_generators I c.generators c.span_eq).ge

@[simp] theorem NormalCoordinates.conormalBasis_apply (i : Fin n) :
    c.conormalBasis i = I.toCotangent (c.generators i) := Module.Basis.mk_apply ..

/-- The actual conormal module is free of the correct rank for a regular immersion, including
nonreduced bases and nonreduced centres. -/
def regularSequenceConormalBasis (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs) :
    Module.Basis (Fin rs.length) (R ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent :=
  (exists_ordered_regularSequence_coordinates rs h).choose.conormalBasis

/-- Apart from the reversal used to number successive polynomial variables, the basis is
the given list of equations itself, taken modulo the square of its ideal. -/
theorem regularSequenceConormalBasis_spec (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs) :
    ∃ v : Fin rs.length → Ideal.ofList rs, List.ofFn (fun i ↦ (v i).val) = rs.reverse ∧
      ∀ i, regularSequenceConormalBasis rs h i = (Ideal.ofList rs).toCotangent (v i) :=
  ⟨(exists_ordered_regularSequence_coordinates rs h).choose.generators,
    (exists_ordered_regularSequence_coordinates rs h).choose_spec,fun _ ↦
      NormalCoordinates.conormalBasis_apply ..⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation