/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ChowEnvelopePointPair
public import TruthMines.Core.Geometry.EtaleMotives.ChowGenericFiber
public import TruthMines.Core.Geometry.EtaleMotives.FiniteChowDescent

/-! # Finite residue-field transfers for the Čech nerve of a proper surjection

A point over the base need not split: a closed point of its fibre only
gives a finite field extension. Pairing that point with an arbitrary point
upstairs in the actual fibre square gives a finite first residue degree
and the degree identity governing the rational cycle homotopy.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}}

/-- A choice of closed point in the nonempty scheme-theoretic fibre. -/
theorem exists_closedFiberPoint (f : Y ⟶ X) [LocallyOfFiniteType f]
    [AlgebraicGeometry.Surjective f] (x : X) : ∃ w : f.fiber x, IsClosed ({w} : Set (f.fiber x)) := by
  obtain ⟨y,hy⟩ := f.surjective x
  let v := (f.fiberHomeo x).symm ⟨y,hy⟩
  obtain ⟨w,_,hw⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set (f.fiber x)))
    ⟨v,Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  exact ⟨w,hw⟩

/-- A closed point of the scheme-theoretic fibre, chosen for transfer on cycles. -/
def closedFiberPoint (f : Y ⟶ X) [LocallyOfFiniteType f] [AlgebraicGeometry.Surjective f]
    (x : X) : f.fiber x := (exists_closedFiberPoint f x).choose

private instance finite_closedPointStruct (f : Y ⟶ X) [LocallyOfFiniteType f]
    [AlgebraicGeometry.Surjective f] (x : X) :
    IsFinite ((f.fiber x).fromSpecResidueField (closedFiberPoint f x) ≫ f.fiberToSpecResidueField x) := by
  let j := (f.fiber x).fromSpecResidueField (closedFiberPoint f x)
  have : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp (exists_closedFiberPoint f x).choose_spec
  have : LocallyOfFiniteType (f.fiberToSpecResidueField x) := fiber_locallyOfFiniteType f x
  exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr (inferInstanceAs (LocallyOfFiniteType (j ≫ _)))

/-- An actual point of the source lying over the prescribed point of the target. -/
def finiteResidueLift (f : Y ⟶ X) [LocallyOfFiniteType f] [AlgebraicGeometry.Surjective f]
    (x : X) : Y := f.fiberι x (closedFiberPoint f x)

/-- The extension degree is positive (so finite), not necessarily one or separable. -/
theorem finiteResidueLift_spec (f : Y ⟶ X) [LocallyOfFiniteType f] [AlgebraicGeometry.Surjective f]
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

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite residue extension can be paired with every (even
transcendental) point of the source. The projection degrees are from
the actual scheme fibre square, including in inseparable characteristic. -/
theorem exists_finite_cechPoint (f : Y ⟶ X) [LocallyOfFiniteType f] [AlgebraicGeometry.Surjective f]
    (y : Y) : ∃ z : (pullback f f : Scheme.{u}),
      pullback.fst f f z = y ∧ 0 < (pullback.fst f f).residueDegree z ∧
      pullback.snd f f z = finiteResidueLift f (f y) ∧
      (pullback.fst f f).residueDegree z * f.residueDegree y =
        (pullback.snd f f).residueDegree z * f.residueDegree (finiteResidueLift f (f y)) := by
  let x := f y
  let G := f.fiber x
  let w := closedFiberPoint f x
  let j := G.fromSpecResidueField w
  let g := j ≫ f.fiberToSpecResidueField x
  let a := Spec.map (f.residueFieldMap y)
  let v := pullback.fst a g
  let u := pullback.snd a g
  let b := j ≫ f.fiberι x
  have : IsFinite g := inferInstanceAs (IsFinite ((f.fiber x).fromSpecResidueField (closedFiberPoint f x) ≫ _))
  have : AlgebraicGeometry.Surjective g := (surjective_iff _).mpr (fun _ ↦ ⟨default,Subsingleton.elim _ _⟩)
  have hfac : (v ≫ Y.fromSpecResidueField y) ≫ f = (u ≫ b) ≫ f := by
    simp only [Category.assoc,b]
    rw [← f.SpecMap_residueFieldMap_fromSpecResidueField,f.fiber_fac]
    rw [← Category.assoc v,← Category.assoc j,← Category.assoc u]
    change (v ≫ a) ≫ _ = (u ≫ g) ≫ _
    rw [pullback.condition]
  let t := pullback.lift (v ≫ Y.fromSpecResidueField y) (u ≫ b) hfac
  obtain ⟨l,hl⟩ := v.surjective (default : Spec (Y.residueField y))
  let z := t l
  have e₁ : t ≫ pullback.fst f f = v ≫ Y.fromSpecResidueField y := pullback.lift_fst ..
  have e₂ : t ≫ pullback.snd f f = u ≫ b := pullback.lift_snd ..
  have h₁ : pullback.fst f f z = y :=
    (congrArg (fun m : (pullback a g : Scheme) ⟶ Y ↦ m l) e₁).trans (Scheme.fromSpecResidueField_apply ..)
  have h₂ : pullback.snd f f z = finiteResidueLift f x := by
    refine (congrArg (fun m : (pullback a g : Scheme) ⟶ Y ↦ m l) e₂).trans ?_
    exact congrArg (f.fiberι x) (Scheme.fromSpecResidueField_apply ..)
  let := (v.residueFieldMap l).hom.toAlgebra
  have : Module.Finite _ _ := finite_residue_of_quasiFinite v l
  have hv : 0 < v.residueDegree l := Module.finrank_pos
  have d₁ := congrArg (fun m : (pullback a g : Scheme) ⟶ Y ↦ m.residueDegree l) e₁
  simp only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk (Y.fromSpecResidueField y),mul_one] at d₁
  have hp : 0 < (pullback.fst f f).residueDegree z := by
    by_contra! hz
    change (pullback.fst f f).residueDegree (t l) = 0 at hz
    rw [hz,mul_zero] at d₁
    omega
  have hdeg := congrArg (fun m : (pullback f f : Scheme) ⟶ X ↦ m.residueDegree z) (pullback.condition (f := f) (g := f))
  refine ⟨z,h₁,hp,h₂,?_⟩
  simpa only [scheme_residueDegree_comp,h₁,h₂] using hdeg

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
