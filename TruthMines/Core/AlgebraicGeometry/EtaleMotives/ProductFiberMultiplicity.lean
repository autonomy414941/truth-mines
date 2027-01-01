/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiberStalkQuotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.StalkComponents
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedCyclePush

/-! # Multiplicity of a pulled-back integral subscheme over its generic point

No geometric integrality is assumed. At such points the actual stalk of
the whole scheme-theoretic inverse image retains the complete length of the
scheme-theoretic fibre, including inseparable multiplicity.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {P X Z Y : Scheme.{u}}

/-- The residue-field spectrum at the generic point of an integral scheme
is flat over the scheme itself. -/
theorem generic_residue_flat (Z : Scheme.{u}) [IsIntegral Z] :
    _root_.AlgebraicGeometry.Flat (Z.fromSpecResidueField (genericPoint Z)) := by
  let e := genericPoint Z
  have hr : IsIso (Z.residue e) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨?_,Z.residue_surjective e⟩
    exact (show Z.functionField →+* Z.residueField e from (Z.residue e).hom).injective
  let := fromSpecStalk_flat e
  change _root_.AlgebraicGeometry.Flat (Spec.map (Z.residue e) ≫ Z.fromSpecStalk e)
  exact Flat.comp _ _

/-- The length of the actual scheme fibre as a module over the ambient local ring. -/
theorem fiber_stalk_length (f : X ⟶ Y) (y : Y) (w : f.fiber y) :
    let x := f.fiberι y w
    length ((f.fiber y).presheaf.stalk w) ((f.fiber y).presheaf.stalk w) =
      length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
        (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) := by
  let B := X.presheaf.stalk (f.fiberι y w)
  let J : Ideal B := (maximalIdeal _).map (f.stalkMap (f.fiberι y w)).hom
  exact (length_of_ringEquiv (fiberStalkQuotientEquiv f y w)).symm.trans
    (Module.length_eq_of_surjective (S := B) (R := B ⧸ J) (M := B ⧸ J) Ideal.Quotient.mk_surjective).symm

abbrev fiberComparison {l : P ⟶ X} {s : P ⟶ Z} {j : X ⟶ Y} {i : Z ⟶ Y}
    (sq : IsPullback l s j i) (z : Z) : s.fiber z ⟶ j.fiber (i z) :=
  pullback.map _ _ _ _ l (Spec.map (i.residueFieldMap z)) i sq.w.symm (by simp)

theorem fiberComparison_isIso {l : P ⟶ X} {s : P ⟶ Z} {j : X ⟶ Y} {i : Z ⟶ Y}
    (sq : IsPullback l s j i) [SurjectiveOnStalks i] (z : Z) : IsIso (fiberComparison sq z) := by
  have : IsIso (i.residueFieldMap z) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (residueFieldMap_bijective i z)
  exact (isPullback_fiberToSpecResidueField_of_isPullback sq z).isIso_fst_of_isIso

set_option backward.isDefEq.respectTransparency.types false in
/-- For the pullback of any stalk-surjective map with integral source, the
full stalk length over the source's generic point agrees with the actual
closed-fibre length on the other factor. -/
theorem inverseImage_stalk_length_over_generic [IsIntegral Z] {l : P ⟶ X} {r : P ⟶ Z}
    {f : X ⟶ Y} {i : Z ⟶ Y} (sq : IsPullback l r f i) [SurjectiveOnStalks i]
    (p : P) (hp : r p = genericPoint Z) :
    length (P.presheaf.stalk p) (P.presheaf.stalk p) =
      length (X.presheaf.stalk (l p)) (X.presheaf.stalk (l p) ⧸
        (maximalIdeal (Y.presheaf.stalk (f (l p)))).map (f.stalkMap (l p)).hom) := by
  let e := genericPoint Z
  let w := (r.fiberHomeo e).symm ⟨p,hp⟩
  have hw : r.fiberι e w = p := r.fiberι_fiberHomeo_symm _ _
  rw [← hw]
  have hri := generic_residue_flat Z
  have hflat : _root_.AlgebraicGeometry.Flat (r.fiberι e) := MorphismProperty.pullback_fst _ _ hri
  let F := fiberComparison sq e
  have hiso : IsIso F := fiberComparison_isIso sq e
  have hh : F ≫ f.fiberι (i e) = r.fiberι e ≫ l := by
    exact pullback.lift_fst ..
  have hw' : f.fiberι (i e) (F w) = l (r.fiberι e w) := congrArg (fun g : r.fiber e ⟶ X ↦ g w) hh
  have hst := isIso_stalkMap_flat_preimmersion (r.fiberι e) w
  exact (length_of_ringEquiv (asIso ((r.fiberι e).stalkMap w)).commRingCatIsoToRingEquiv).trans
    ((length_of_ringEquiv (asIso (F.stalkMap w)).commRingCatIsoToRingEquiv).symm.trans
      ((fiber_stalk_length f (i e) (F w)).trans (congrArg (fun x : X ↦
        length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
          (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)) hw')))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
