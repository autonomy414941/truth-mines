/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteResidueLift

/-! # Finite residue-field transfers for the Čech nerve of a proper surjection

A point over the base need not split: a closed point of its fibre only
gives a finite field extension. Pairing that point with an arbitrary point
upstairs in the actual fibre square gives a finite first residue degree
and the degree identity governing the rational cycle homotopy.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}}

private theorem finitePointPair {A B S : Scheme.{u}} (f : Y ⟶ X) (a : A ⟶ S) (g : B ⟶ S)
    [IsFinite g] [_root_.AlgebraicGeometry.Surjective g] (p : A ⟶ Y) (q : B ⟶ Y) (c : S ⟶ X)
    (h₁ : p ≫ f = a ≫ c) (h₂ : q ≫ f = g ≫ c) (l₀ : A) (y y₀ : Y)
    (hp : ∀ l, p l = y) (hq : ∀ l, q l = y₀) (hd : ∀ l, p.residueDegree l = 1) :
    ∃ z : (pullback f f : Scheme.{u}), pullback.fst f f z = y ∧
      0 < (pullback.fst f f).residueDegree z ∧ pullback.snd f f z = y₀ := by
  let v := pullback.fst a g
  let u := pullback.snd a g
  have hs : _root_.AlgebraicGeometry.Surjective v :=
    inferInstanceAs (_root_.AlgebraicGeometry.Surjective (pullback.fst a g))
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
theorem exists_finite_cechPoint (f : Y ⟶ X) [LocallyOfFiniteType f] [_root_.AlgebraicGeometry.Surjective f]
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
  have hs : _root_.AlgebraicGeometry.Surjective g := ⟨fun _ ↦ ⟨default,Subsingleton.elim ..⟩⟩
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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
