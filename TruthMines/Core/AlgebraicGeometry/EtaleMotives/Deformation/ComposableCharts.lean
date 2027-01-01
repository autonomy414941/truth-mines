/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalConeBaseChange

/-! # Composition of the geometric deformation maps
Compatible triples of affine charts prove composition on the extended Rees coefficients.
No separation of the ambient schemes and no reducedness are needed. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y Z : Scheme.{u}}
private structure Triple (g : Z ⟶ Y) (f : Y ⟶ X) where
  outer : Pair f
  opens : Z.affineOpens
  le : opens.val ≤ g ⁻¹ᵁ (src outer).val
private def Triple.first {g : Z ⟶ Y} {f : Y ⟶ X} (A : Triple g f) : Pair g :=
  ⟨(A.opens,⟨src A.outer,trivial⟩),A.le⟩
private def Triple.composite {g : Z ⟶ Y} {f : Y ⟶ X} (A : Triple g f) : Pair (g ≫ f) :=
  ⟨(A.opens,⟨tgt A.outer,trivial⟩),fun _ h ↦ A.outer.property (A.le h)⟩

private def tripleCover (g : Z ⟶ Y) (f : Y ⟶ X) : Z.OpenCover where
  I₀ := Triple g f
  X A := A.opens.val
  f A := A.opens.val.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z ↦ ?_,inferInstance⟩
    obtain ⟨A,hA,_,_⟩ := RelativeAffinePair.exists_pair f (Set.univ : Set X.affineOpens)
      (affineBasis X) (g z) (Opens.mem_top _) (Opens.mem_top _)
    obtain ⟨O,hO,hz,hl⟩ := Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
      (show z ∈ g ⁻¹ᵁ (src A).val from hA)
    exact ⟨⟨A,⟨O,hO⟩,hl⟩,⟨z,hz⟩,rfl⟩

private theorem chart_ext_triple (g : Z ⟶ Y) (f : Y ⟶ X) (K : Z.IdealSheafData)
    {T : Scheme.{u}} {a b : globalDeformation K ⟶ T}
    (h : ∀ A : Triple g f, (gluing K).cover.f A.opens ≫ a = (gluing K).cover.f A.opens ≫ b) : a = b := by
  let C : (globalDeformation K).OpenCover := (tripleCover g f).pullback₁ (globalToOriginal K)
  apply C.hom_ext
  intro (A : Triple g f)
  let e := (chartIsPullback K A.opens).flip.isoPullback
  apply (cancel_epi e.hom).mp
  have he : e.hom ≫ C.f A = (gluing K).cover.f A.opens := IsPullback.isoPullback_hom_fst _
  simpa only [←Category.assoc,he] using h A

/-- Transport only the presentation of the ideal on the source. -/
def morphismWithIdeal (f : Y ⟶ X) (K : Y.IdealSheafData) (I : X.IdealSheafData)
    (h : K = I.comap f) : globalDeformation K ⟶ globalDeformation I :=
  eqToHom (congrArg globalDeformation h) ≫ morphism f I

private def mapOnChartWithIdeal (f : Y ⟶ X) (K : Y.IdealSheafData) (I : X.IdealSheafData)
    (h : K = I.comap f) (A : Pair f) : deformationScheme (K.ideal (src A)) ⟶ deformationScheme (I.ideal (tgt A)) :=
  NormalDeformation.morphism (scalar A).hom _ _ (by subst K; exact (ideal_comap_chart f I _ _ A.property).symm.le)

private theorem morphismWithIdeal_chart (f : Y ⟶ X) (K : Y.IdealSheafData) (I : X.IdealSheafData)
    (h : K = I.comap f) (A : Pair f) :
    (gluing K).cover.f (src A) ≫ morphismWithIdeal f K I h =
    mapOnChartWithIdeal f K I h A ≫ (gluing I).cover.f (tgt A) := by
  subst K
  simpa only [morphismWithIdeal,eqToHom_refl,Category.id_comp,mapOnChartWithIdeal,changeChart] using morphism_on_chart f I A

theorem morphism_comp (g : Z ⟶ Y) (f : Y ⟶ X) (I : X.IdealSheafData) :
    morphism g (I.comap f) ≫ morphism f I =
    morphismWithIdeal (g ≫ f) ((I.comap f).comap g) I (I.comap_comp g f).symm := by
  apply chart_ext_triple g f
  intro A
  let J := I.comap f
  let K := J.comap g
  have h₁ : (gluing K).cover.f A.opens ≫ morphism g J = changeChart J A.first ≫ (gluing J).cover.f (src A.outer) :=
    morphism_on_chart g J A.first
  have h₂ := morphism_on_chart f I A.outer
  have h₃ : (gluing K).cover.f A.opens ≫ morphismWithIdeal (g ≫ f) K I (I.comap_comp g f).symm =
      mapOnChartWithIdeal (g ≫ f) K I (I.comap_comp g f).symm A.composite ≫ (gluing I).cover.f (tgt A.outer) :=
    morphismWithIdeal_chart _ _ _ _ A.composite
  rw [←Category.assoc,h₁,Category.assoc,h₂,h₃,←Category.assoc]
  apply congrArg (fun t ↦ t ≫ (gluing I).cover.f (tgt A.outer))
  unfold changeChart mapOnChartWithIdeal NormalDeformation.morphism
  rw [←Spec.map_comp]
  apply congrArg Spec.map
  refine CommRingCat.hom_ext (RingHom.ext fun a ↦ Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)))
  have hC : (I.ideal (tgt A.composite)).map (scalar A.composite).hom ≤ K.ideal (src A.composite) := by
    dsimp only [K,J]
    rw [←I.comap_comp g f]
    exact (ideal_comap_chart (g ≫ f) I _ _ A.composite.property).symm.le
  change (map _ _ _ (ideal_comap_chart g J _ _ A.first.property).symm.le
    (map _ _ _ (ideal_comap_chart f I _ _ A.outer.property).symm.le a)).val.coeff i =
    (map _ _ _ hC a).val.coeff i
  simp only [map_coeff]
  have eq : scalar A.outer ≫ scalar A.first = scalar A.composite := Scheme.Hom.appLE_comp_appLE ..
  exact congrArg (fun m : Γ(X,(tgt A.outer).val) ⟶ Γ(Z,A.opens.val) ↦ m.hom (a.val.coeff i)) eq

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
