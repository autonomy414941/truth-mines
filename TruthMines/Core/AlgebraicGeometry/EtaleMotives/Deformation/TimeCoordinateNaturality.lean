/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalConeBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RelativeCoordinate

/-! # Pullback of the actual global regular deformation parameter -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}}

/-- A global scalar is determined on a cover, by representability of the affine line. -/
private theorem sections_ext {T : Scheme.{u}} (C : T.OpenCover) {a b : Γ(T,⊤)}
    (q : ∀ i, (C.f i).appTop a = (C.f i).appTop b) : a = b := by
  let L := AffineSpace.toSpecMvPolyIntEquiv (PUnit.{u+1}) (X := T)
  let g := L.symm (fun _ ↦ a)
  let h := L.symm (fun _ ↦ b)
  have e : g = h := by
    apply C.hom_ext
    intro i
    apply (AffineSpace.toSpecMvPolyIntEquiv (PUnit.{u+1})).injective
    funext j
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp,AffineSpace.toSpecMvPolyIntEquiv_comp]
    change (C.f i).appTop ((L (L.symm (fun _ ↦ a))) j) = (C.f i).appTop ((L (L.symm (fun _ ↦ b))) j)
    simpa only [Equiv.apply_symm_apply] using q i
  have e' := congrArg (fun v ↦ (L v) PUnit.unit) e
  simpa [g,h] using e'

private theorem timeSection_over {k : Type u} [CommRing k] (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData) :
    (globalTime s I).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X) = timeSection I := by
  apply sections_ext (gluing I).cover
  intro (U : X.affineOpens)
  apply (Scheme.ΓSpecIso (CommRingCat.of (extendedRees (I.ideal U)))).commRingCatIsoToRingEquiv.injective
  refine Eq.trans ?_ (timeSection_chart I U).symm
  let _ := (scalarRestriction s U).toAlgebra
  let v := baseParameter k (I.ideal U)
  have hc : ((gluing I).cover.f U ≫ globalTime s I).appTop =
      (Spec.map (CommRingCat.ofHom v)).appTop := congrArg Scheme.Hom.appTop (chart_globalTime s I U)
  have eq : (Scheme.ΓSpecIso _).inv ≫ ((gluing I).cover.f U ≫ globalTime s I).appTop ≫
      (Scheme.ΓSpecIso _).hom = CommRingCat.ofHom v := by rw [hc]; simp
  exact (congrArg (fun m ↦ m.hom (Polynomial.X : Polynomial k)) eq).trans (baseParameter_X k (I.ideal U))

/-- A change of ambient scheme pulls the global deformation coordinate back to the same parameter. -/
theorem morphism_timeSection (f : Y ⟶ X) (I : X.IdealSheafData) :
    (morphism f I).appTop (timeSection I) = timeSection (I.comap f) := by
  rw [←timeSection_over (f ≫ X.toSpecΓ) (I.comap f)]
  change (morphism f I ≫ globalTime X.toSpecΓ I).appTop _ = _
  rw [morphism_time]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
