/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowGenericFiber
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace

/-! # Lifting points with finite residue degree along a surjection

A closed point of a nonempty fibre of a locally finite type morphism gives a
point of the source with positive residue degree, whether or not the extension
is separable. Over a field such a point retains its dimension grading.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}}

/-- A choice of closed point in the nonempty scheme-theoretic fibre. -/
theorem exists_closedFiberPoint (f : Y ⟶ X) [LocallyOfFiniteType f]
    [_root_.AlgebraicGeometry.Surjective f] (x : X) : ∃ w : f.fiber x, IsClosed ({w} : Set (f.fiber x)) := by
  obtain ⟨y,hy⟩ := f.surjective x
  let v := (f.fiberHomeo x).symm ⟨y,hy⟩
  obtain ⟨w,_,hw⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set (f.fiber x)))
    ⟨v,Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  exact ⟨w,hw⟩

/-- A closed point of the scheme-theoretic fibre, chosen for transfer on cycles. -/
def closedFiberPoint (f : Y ⟶ X) [LocallyOfFiniteType f] [_root_.AlgebraicGeometry.Surjective f]
    (x : X) : f.fiber x := (exists_closedFiberPoint f x).choose

instance finite_closedPointStruct (f : Y ⟶ X) [LocallyOfFiniteType f]
    [_root_.AlgebraicGeometry.Surjective f] (x : X) :
    IsFinite ((f.fiber x).fromSpecResidueField (closedFiberPoint f x) ≫ f.fiberToSpecResidueField x) := by
  let j := (f.fiber x).fromSpecResidueField (closedFiberPoint f x)
  have : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp (exists_closedFiberPoint f x).choose_spec
  have : LocallyOfFiniteType (f.fiberToSpecResidueField x) := fiber_locallyOfFiniteType f x
  exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr (inferInstanceAs (LocallyOfFiniteType (j ≫ _)))

/-- An actual point of the source lying over the prescribed point of the target. -/
def finiteResidueLift (f : Y ⟶ X) [LocallyOfFiniteType f] [_root_.AlgebraicGeometry.Surjective f]
    (x : X) : Y := f.fiberι x (closedFiberPoint f x)

/-- The extension degree is positive (so finite), not necessarily one or separable. -/
theorem finiteResidueLift_spec (f : Y ⟶ X) [LocallyOfFiniteType f] [_root_.AlgebraicGeometry.Surjective f]
    (x : X) : f (finiteResidueLift f x) = x ∧ 0 < f.residueDegree (finiteResidueLift f x) := by
  let w := closedFiberPoint f x
  let j := (f.fiber x).fromSpecResidueField w
  let g := f.fiberToSpecResidueField x
  let u := (default : Spec ((f.fiber x).residueField w))
  let := ((j ≫ g).residueFieldMap u).hom.toAlgebra
  have : Module.Finite _ _ := finite_residue_of_quasiFinite (j ≫ g) u
  have hp : 0 < (j ≫ g).residueDegree u := Module.finrank_pos
  rw [scheme_residueDegree_comp,residueDegree_of_surjective_stalk j,mul_one] at hp
  have h : 0 < g.residueDegree w := by simpa [j,Scheme.fromSpecResidueField_apply] using hp
  exact ⟨(f.fiberHomeo x w).property,fiber_residueDegree f x w ▸ h⟩

/-- A point with positive residue degree is not contracted in the grading by
transcendence degree over the ground field. -/
theorem fieldDimension_eq_of_residueDegree_pos {K : Type u} [Field K] (f : Y ⟶ X) [LocallyOfFiniteType f]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (y : Y) (hd : 0 < f.residueDegree y) :
    (CycleDimensionFunction.ofField (f ≫ s)).dim y = (CycleDimensionFunction.ofField s).dim (f y) := by
  by_contra hn
  have e := field_mapCoeff_eq_residueDegree f s y
  simp only [AlgebraicCycle.mapCoeff,ite_eq_right hn] at e
  exact hd.ne' e.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
