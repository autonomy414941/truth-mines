/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteNormChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedCyclePush
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Completely decomposed scheme morphisms and Chow envelopes

The residue extensions in the definition are actual isomorphisms, not
merely algebraic or purely inseparable extensions. The equivalent lifting
formulation is stable under every base change.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X Y Z P : Scheme.{u}}

/-- Stacks, Definition 37.78.1: over every point one can choose a point
with the same residue field under the induced morphism. -/
def IsCompletelyDecomposed (f : Y ⟶ X) : Prop :=
  ∀ x : X, ∃ y : Y, f y = x ∧ IsIso (f.residueFieldMap y)

/-- Stacks, Definition 42.22.1. -/
def IsChowEnvelope (f : Y ⟶ X) : Prop := IsProper f ∧ IsCompletelyDecomposed f

theorem residueDegree_eq_one_iff (f : Y ⟶ X) (y : Y) :
    f.residueDegree y = 1 ↔ IsIso (f.residueFieldMap y) := by
  let := (f.residueFieldMap y).hom.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.trans (ConcreteCategory.isIso_iff_bijective _).symm

private theorem fieldPointLift_of_residue (f : Y ⟶ X) {y : Y} (h : IsIso (f.residueFieldMap y)) :
    ∃ a : Spec (X.residueField (f y)) ⟶ Y, a ≫ f = X.fromSpecResidueField (f y) := by
  let a := Spec.map (inv (f.residueFieldMap y)) ≫ Y.fromSpecResidueField y
  refine ⟨a,?_⟩
  dsimp only [a]
  rw [Category.assoc,← f.SpecMap_residueFieldMap_fromSpecResidueField,← Spec.map_comp_assoc]
  simp

/-- A lift of the canonical residue-field point has residue degree exactly one. -/
theorem residue_of_fieldPointLift (f : Y ⟶ X) (x : X) (a : Spec (X.residueField x) ⟶ Y)
    (e : a ≫ f = X.fromSpecResidueField x) :
    let w := (default : Spec (X.residueField x))
    f (a w) = x ∧ f.residueDegree (a w) = 1 := by
  let w := (default : Spec (X.residueField x))
  have he := congrArg (fun d : Spec (X.residueField x) ⟶ X ↦ d w) e
  have hd := congrArg (fun d : Spec (X.residueField x) ⟶ X ↦ d.residueDegree w) e
  rw [scheme_residueDegree_comp,residueDegree_of_surjective_stalk (X.fromSpecResidueField x)] at hd
  exact ⟨he.trans (Scheme.fromSpecResidueField_apply _ _),Nat.eq_one_of_mul_eq_one_right hd⟩

/-- Pointwise split residue fields are equivalent to lifting each canonical
residue-field point, hence are not just topological surjectivity. -/
theorem completelyDecomposed_iff_residue_lifts (f : Y ⟶ X) :
    IsCompletelyDecomposed f ↔
      ∀ x : X, ∃ a : Spec (X.residueField x) ⟶ Y, a ≫ f = X.fromSpecResidueField x := by
  constructor
  · intro h x
    obtain ⟨y,rfl,hi⟩ := h x
    exact fieldPointLift_of_residue f hi
  · intro h x
    obtain ⟨a,ha⟩ := h x
    have hc := residue_of_fieldPointLift f x a ha
    exact ⟨_,hc.1,(residueDegree_eq_one_iff f _).mp hc.2⟩

/-- Split lifting of arbitrary field-valued points. The field extension of
the corresponding canonical residue point is allowed to be transcendental. -/
theorem IsCompletelyDecomposed.liftFieldPoint {f : Y ⟶ X} (h : IsCompletelyDecomposed f)
    {K : Type u} [Field K] (b : Spec (.of K) ⟶ X) : ∃ a : Spec (.of K) ⟶ Y, a ≫ f = b := by
  let x := b (IsLocalRing.closedPoint K)
  let φ := X.descResidueField (Scheme.stalkClosedPointTo b)
  obtain ⟨a,ha⟩ := (completelyDecomposed_iff_residue_lifts f).mp h x
  exact ⟨Spec.map φ ≫ a, by rw [Category.assoc,ha]; exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X b⟩

/-- Stacks, Lemma 42.22.2. -/
theorem IsChowEnvelope.comp {f : Y ⟶ X} {g : Z ⟶ Y} (hf : IsChowEnvelope f) (hg : IsChowEnvelope g) :
    IsChowEnvelope (g ≫ f) := by
  let : IsProper f := hf.1
  let : IsProper g := hg.1
  refine ⟨inferInstance,(completelyDecomposed_iff_residue_lifts _).mpr ?_⟩
  intro x
  obtain ⟨a,ha⟩ := (completelyDecomposed_iff_residue_lifts f).mp hf.2 x
  obtain ⟨b,hb⟩ := hg.2.liftFieldPoint a
  exact ⟨b,(Category.assoc b g f).symm.trans ((congrArg (fun m ↦ m ≫ f) hb).trans ha)⟩

/-- Stacks, Lemma 42.22.3, in any Cartesian presentation. -/
theorem IsChowEnvelope.baseChange {f : Y ⟶ X} {g : Z ⟶ X} {a : P ⟶ Y} {b : P ⟶ Z}
    (h : IsChowEnvelope f) (sq : IsPullback a b f g) : IsChowEnvelope b := by
  refine ⟨MorphismProperty.of_isPullback sq h.1,(completelyDecomposed_iff_residue_lifts _).mpr ?_⟩
  intro z
  obtain ⟨v,hv⟩ := h.2.liftFieldPoint (Z.fromSpecResidueField z ≫ g)
  exact ⟨sq.lift v (Z.fromSpecResidueField z) hv,sq.lift_snd _ _ _⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
