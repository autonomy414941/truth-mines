/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleQuotientMinorFrame

/-! # The kernel of an epimorphism of vector bundles
No splitting or local freeness of the kernel is assumed. Over a unit-minor
neighborhood the kernel is the complementary free summand, whose rank is the
difference of the two given ranks. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.NumberTheory.Transcendence
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X : Scheme.{u}} {E F : X.Modules} {m n : ℕ} {U : X.Opens}
  (q : E ⟶ F) (e : OpenVectorFrame E U m) (c : OpenVectorFrame F U n)
  (T : Set.powersetCard (Fin m) n)

theorem minorEnd_reindex :
    let G := fun _ : Fin m ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
    let H := fun _ : Fin n ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
    let J := Subtype.restrict (fun j : Fin m ↦ j ∈ T.val) G
    let i := biproduct.whiskerEquiv (f:=H) (g:=J) (enumSubEquiv T) (fun _ ↦ Iso.refl _)
    c.inv ≫ i.hom ≫ biproduct.fromSubtype G (fun j ↦ j ∈ T.val) ≫ e.hom ≫ q.over U =
      minorEnd q e c T := by
  dsimp only
  apply (cancel_epi c.hom).1
  simp only [minorEnd,Iso.hom_inv_id_assoc]
  apply biproduct.hom_ext'
  intro j
  simp [biproduct.whiskerEquiv_hom,chosenColumns,enumSubEquiv,enumSub]
  apply Category.id_comp

def kernelFrameOfMinor {k : ℕ} (card : n+k=m)
    (hu : ∀ (W : X.Opens) (h : W ≤ U), IsUnit ((frameMatrix q e c h).submatrix id (enumSub T)).det) :
    OpenVectorFrame (kernel q : X.Modules) U k := by
  classical
  let G := fun _ : Fin m ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
  let H := fun _ : Fin n ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
  let P := fun j : Fin m ↦ j ∈ T.val
  let J := Subtype.restrict P G
  let a := biproduct.fromSubtype G P
  let p := biproduct.toSubtype G P
  let b := e.hom ≫ q.over U
  let i := biproduct.whiskerEquiv (f:=H) (g:=J) (enumSubEquiv T) (fun _ ↦ Iso.refl _)
  have := isIso_minorEnd q e c T hu
  have hi : IsIso (c.inv ≫ i.hom ≫ a ≫ b) :=
    (minorEnd_reindex q e c T).symm ▸ (inferInstanceAs (IsIso (minorEnd q e c T)))
  have : IsIso (i.hom ≫ a ≫ b) := IsIso.of_isIso_comp_left c.inv _
  have : IsIso (a ≫ b) := IsIso.of_isIso_comp_left i.hom _
  let z := kernelOfUnitSummand a p (biproduct.fromSubtype_toSubtype G P) b ≪≫ kernelBiproductToSubtypeIso G P
  let v := kernel.mapIso b (q.over U) e (Iso.refl _) (by simp [b])
  have hcard : Fintype.card {j : Fin m // ¬P j} = k := by
    have hh := Fintype.card_subtype_compl P
    have hT : Fintype.card {j : Fin m // P j} = n := (Fintype.card_congr (enumSubEquiv T)).symm.trans (Fintype.card_fin n)
    rw [hT,Fintype.card_fin] at hh
    omega
  let j := (Fintype.equivFinOfCardEq hcard).symm
  exact biproduct.whiskerEquiv (f:=fun _ : Fin k ↦ SheafOfModules.unit (X.ringCatSheaf.over U))
    (g:=Subtype.restrict Pᶜ G) j (fun _ ↦ Iso.refl _) ≪≫ z.symm ≪≫ v ≪≫ (kernelOnOpen q U).symm

theorem sectionBasis_restrictFrame {W V : X.Opens} (h : V ≤ U) (g : W ≤ V) :
    sectionBasis (restrictVectorFrame e h) g = sectionBasis e (g.trans h) := by
  ext i
  exact restrictVectorFrame_column e h g i

theorem minor_on_basicOpen {P : X.Opens}
    (hP : P = X.basicOpen ((frameMatrix q e c (le_refl U)).submatrix id (enumSub T)).det)
    (hp : P ≤ U) (W : X.Opens) (h : W ≤ P) :
    IsUnit ((frameMatrix q (restrictVectorFrame e hp) (restrictVectorFrame c hp) h).submatrix id (enumSub T)).det := by
  let a := ((frameMatrix q e c (le_refl U)).submatrix id (enumSub T)).det
  have atP : IsUnit (X.presheaf.map (homOfLE hp).op a) := by
    subst P
    exact X.toRingedSpace.isUnit_res_basicOpen a
  have atW := atP.map (X.presheaf.map (homOfLE h).op).hom
  have eq : (X.presheaf.map (homOfLE (h.trans hp)).op).hom a =
      ((frameMatrix q e c (h.trans hp)).submatrix id (enumSub T)).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (congrArg (fun A ↦ A.submatrix id (enumSub T))
      (frameMatrix_restrict q e c (le_refl U) (h.trans hp)))
  have eq' : X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE hp).op a) =
      X.presheaf.map (homOfLE (h.trans hp)).op a := by
    rw [← ConcreteCategory.comp_apply,←Functor.map_comp]; rfl
  rw [frameMatrix,sectionBasis_restrictFrame,sectionBasis_restrictFrame]
  apply (congrArg IsUnit eq).mp
  exact (congrArg IsUnit eq').mp atW

/-- The kernel of a surjection of finite locally free sheaves on any scheme is
finite locally free of the rank difference. -/
theorem kernel_hasLocalFrames {k : ℕ} [Epi q]
    (hE : HasLocalFrames E (n+k)) (hF : HasLocalFrames F n) :
    HasLocalFrames (kernel q : X.Modules) k := by
  intro x
  obtain ⟨_,⟨A,rfl⟩,hx,_⟩ := Opens.isBasis_iff_nbhd.mp (index_basis hE hF) (Opens.mem_top x)
  let U := A.tgt.val.val
  let e := restrictVectorFrame A.tgt.property.choose_spec.2.some A.tgt.property.choose_spec.1
  let c := restrictVectorFrame A.src.property.choose_spec.2.some A.src.property.choose_spec.1
  obtain ⟨T,hT⟩ := exists_unit_minor q e c (sections_surjective hE hF q A.tgt.val) x hx
  let a := ((frameMatrix q e c (le_refl U)).submatrix id (enumSub T)).det
  have hp := X.basicOpen_le a
  exact ⟨_,hT,⟨kernelFrameOfMinor q (restrictVectorFrame e hp) (restrictVectorFrame c hp) T rfl
    (minor_on_basicOpen q e c T rfl hp)⟩⟩

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
