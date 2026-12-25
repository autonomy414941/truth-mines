/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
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

private theorem finitePointPair {A B S : Scheme.{u}} (f : Y ⟶ X) (a : A ⟶ S) (g : B ⟶ S)
    [IsFinite g] [AlgebraicGeometry.Surjective g] (p : A ⟶ Y) (q : B ⟶ Y) (c : S ⟶ X)
    (h₁ : p ≫ f = a ≫ c) (h₂ : q ≫ f = g ≫ c) (l₀ : A) (y y₀ : Y)
    (hp : ∀ l, p l = y) (hq : ∀ l, q l = y₀) (hd : ∀ l, p.residueDegree l = 1) :
    ∃ z : (pullback f f : Scheme.{u}), pullback.fst f f z = y ∧
      0 < (pullback.fst f f).residueDegree z ∧ pullback.snd f f z = y₀ := by
  let v := pullback.fst a g
  let u := pullback.snd a g
  have hs : AlgebraicGeometry.Surjective v :=
    inferInstanceAs (AlgebraicGeometry.Surjective (pullback.fst a g))
  have hf : IsFinite v :=
    inferInstanceAs (IsFinite (pullback.fst a g))
  have h : (v ≫ p) ≫ f = (u ≫ q) ≫ f := by
    rw [Category.assoc,Category.assoc,h₁,h₂,← Category.assoc,← Category.assoc,pullback.condition]
  let t := pullback.lift (v ≫ p) (u ≫ q) h
  obtain ⟨l, _⟩ := v.surjective l₀
  have e₁ : t ≫ pullback.fst f f = v ≫ p := pullback.lift_fst ..
  have e₂ : t ≫ pullback.snd f f = u ≫ q := pullback.lift_snd ..
  refine ⟨t l,(congrArg (fun b : (pullback a g : Scheme.{u}) ⟶ Y ↦ b l) e₁).trans (hp _),?_,
    (congrArg (fun b : (pullback a g : Scheme.{u}) ⟶ Y ↦ b l) e₂).trans (hq _)⟩
  let := (v.residueFieldMap l).hom.toAlgebra
  have : Module.Finite _ _ := finite_residue_of_quasiFinite v l
  have hv : 0 < v.residueDegree l := Module.finrank_pos
  have e := congrArg (fun b : (pullback a g : Scheme.{u}) ⟶ Y ↦ b.residueDegree l) e₁
  rw [scheme_residueDegree_comp,scheme_residueDegree_comp,hd,one_mul] at e
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,zero_mul] at e
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The finite residue extension can be paired with every (even
transcendental) point of the source. Both multiplicities are degrees
of projections from the actual scheme fibre square. -/
theorem exists_finite_cechPoint (f : Y ⟶ X) [LocallyOfFiniteType f] [AlgebraicGeometry.Surjective f]
    (y : Y) : ∃ z : (pullback f f : Scheme.{u}),
      pullback.fst f f z = y ∧ 0 < (pullback.fst f f).residueDegree z ∧
      pullback.snd f f z = finiteResidueLift f (f y) ∧
      (pullback.fst f f).residueDegree z * f.residueDegree y =
        (pullback.snd f f).residueDegree z * f.residueDegree (finiteResidueLift f (f y)) := by
  let x := f y
  let w := closedFiberPoint f x
  let j := (f.fiber x).fromSpecResidueField w
  let q := j ≫ f.fiberι x
  let g := j ≫ f.fiberToSpecResidueField x
  have hg : IsFinite g := finite_closedPointStruct f x
  have hs : AlgebraicGeometry.Surjective g := ⟨fun _ ↦ ⟨default,Subsingleton.elim ..⟩⟩
  have h₂ : q ≫ f = g ≫ X.fromSpecResidueField x := by
    change (j ≫ _) ≫ f = (j ≫ _) ≫ _
    rw [Category.assoc,Category.assoc,f.fiber_fac]
  obtain ⟨z,h₁,hp,hq⟩ := finitePointPair f (Spec.map (f.residueFieldMap y)) g
    (Y.fromSpecResidueField y) q (X.fromSpecResidueField x)
    (f.SpecMap_residueFieldMap_fromSpecResidueField y).symm h₂ default y (finiteResidueLift f x)
    (fun _ ↦ Scheme.fromSpecResidueField_apply ..)
    (fun _ ↦ congrArg (f.fiberι x) (Scheme.fromSpecResidueField_apply ..))
    (fun _ ↦ residueDegree_of_surjective_stalk _ _)
  have h := congrArg (fun b : (pullback f f : Scheme.{u}) ⟶ X ↦ b.residueDegree z)
    (pullback.condition (f := f) (g := f))
  rw [scheme_residueDegree_comp,scheme_residueDegree_comp,h₁,hq] at h
  exact ⟨z,h₁,hp,hq,by simpa only [Nat.mul_comm] using h⟩

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
