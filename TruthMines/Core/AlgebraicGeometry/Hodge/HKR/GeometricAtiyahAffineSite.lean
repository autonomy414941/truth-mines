module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahJetSections
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiHKRPresheaf

/-! # First jets on the actual small affine Zariski site
Use the canonical spectrum of the sections on each affine open. In
particular the source sections are the original ring, not a ring related
to it by an unspecified choice of isomorphism.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]

omit [IsSeparated f] in
theorem siteChart_comm (U : X.AffineZariskiSite) :
    letI := siteGroundAlgebra f U
    U.2.fromSpec ≫ f = Spec.map (CommRingCat.ofHom
      (algebraMap (baseGlobalSections S) (affineSectionRing U))) ≫ S.isoSpec.inv := by
  letI := siteGroundAlgebra f U
  change _ = Spec.map (f.appLE ⊤ U.toOpens _) ≫ S.isoSpec.inv
  rw [← IsAffineOpen.fromSpec_top, IsAffineOpen.SpecMap_appLE_fromSpec]

theorem siteChartImage (U : X.AffineZariskiSite) :
    U.2.fromSpec ''ᵁ ⊤ = U.toOpens := by
  rw [Scheme.Hom.image_top_eq_opensRange, IsAffineOpen.opensRange_fromSpec]

/-- On the canonical affine chart, the coordinate change on the original ring
of sections is only the transport associated to the equality of the two opens. -/
theorem siteSourceChart (U : X.AffineZariskiSite) :
    (sourceChartAlgebra (affineSectionRing U) U.2.fromSpec).hom =
      X.presheaf.map (eqToHom (siteChartImage U).symm).op := by
  let j := U.2.fromSpec
  let V := U.toOpens
  let E := Scheme.ΓSpecIso (affineSectionRing U)
  change (j.appIso ⊤).hom ≫ E.hom = _
  rw [j.appIso_hom', ← cancel_mono E.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ha : j.appLE V ⊤ U.2.fromSpec_preimage_self.ge = E.inv := by
    rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    change E.inv ≫ (Spec (affineSectionRing U)).presheaf.map (𝟙 _) = E.inv
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← ha, Scheme.Hom.map_appLE]

/-- The jet ring over a member of the ordinary affine basis. -/
def siteJetChart (U : X.AffineZariskiSite) :
    letI := siteGroundAlgebra f U
    jetsOver f U.toOpens ≅ CommRingCat.of (principalParts (baseGlobalSections S) (affineSectionRing U)) := by
  letI := siteGroundAlgebra f U
  let e := jetChart f (baseGlobalSections S) (affineSectionRing U) S.isoSpec.symm
    U.2.fromSpec (siteChart_comm f U)
  let h := congrArg (fun V : X.Opens => firstJetRight f ⁻¹ᵁ V) (siteChartImage U)
  exact (geometricFirstNeighborhood f).presheaf.mapIso (eqToIso h).op ≪≫ e

private theorem leftScalars_transport {V W : X.Opens} (h : V = W) (a : Γ(X, W)) :
    let g := congrArg (fun U : X.Opens => firstJetRight f ⁻¹ᵁ U) h
    (geometricFirstNeighborhood f).presheaf.map (eqToHom g).op (leftScalars f W a) =
      leftScalars f V (X.presheaf.map (eqToHom h).op a) := by
  subst h
  change (geometricFirstNeighborhood f).presheaf.map (𝟙 (op _)) (leftScalars f V a) =
    leftScalars f V (X.presheaf.map (𝟙 (op V)) a)
  simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

private theorem rightScalars_transport {V W : X.Opens} (h : V = W) (a : Γ(X, W)) :
    let g := congrArg (fun U : X.Opens => firstJetRight f ⁻¹ᵁ U) h
    (geometricFirstNeighborhood f).presheaf.map (eqToHom g).op (rightScalars f W a) =
      rightScalars f V (X.presheaf.map (eqToHom h).op a) := by
  subst h
  change (geometricFirstNeighborhood f).presheaf.map (𝟙 (op _)) (rightScalars f V a) =
    rightScalars f V (X.presheaf.map (𝟙 (op V)) a)
  simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

theorem siteJetChart_left (U : X.AffineZariskiSite) (a : affineSectionRing U) :
    letI := siteGroundAlgebra f U
    (siteJetChart f U).hom (leftScalars f U.toOpens a) =
      Ideal.Quotient.mk _ (a ⊗ₜ[baseGlobalSections S] (1 : affineSectionRing U)) := by
  letI := siteGroundAlgebra f U
  let h := siteChartImage U
  let g := congrArg (fun V : X.Opens => firstJetRight f ⁻¹ᵁ V) h
  change (jetChart f _ _ S.isoSpec.symm _ (siteChart_comm f U)).hom
    ((geometricFirstNeighborhood f).presheaf.map (eqToHom g).op (leftScalars f U.toOpens a)) = _
  rw [leftScalars_transport f h, jetChart_left, siteSourceChart]
  have hh : (X.presheaf.map (eqToHom h.symm).op) (X.presheaf.map (eqToHom h).op a) = a := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    simp
  rw [hh]

theorem siteJetChart_right (U : X.AffineZariskiSite) (a : affineSectionRing U) :
    letI := siteGroundAlgebra f U
    (siteJetChart f U).hom (rightScalars f U.toOpens a) =
      Ideal.Quotient.mk _ ((1 : affineSectionRing U) ⊗ₜ[baseGlobalSections S] a) := by
  letI := siteGroundAlgebra f U
  let h := siteChartImage U
  let g := congrArg (fun V : X.Opens => firstJetRight f ⁻¹ᵁ V) h
  change (jetChart f _ _ S.isoSpec.symm _ (siteChart_comm f U)).hom
    ((geometricFirstNeighborhood f).presheaf.map (eqToHom g).op (rightScalars f U.toOpens a)) = _
  rw [rightScalars_transport f h, jetChart_right, siteSourceChart]
  have hh : (X.presheaf.map (eqToHom h.symm).op) (X.presheaf.map (eqToHom h).op a) = a := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    simp
  rw [hh]

private theorem jetReduction_transport {V W : X.Opens} (h : V = W) (b : jetsOver f W) :
    let g := congrArg (fun U : X.Opens => firstJetRight f ⁻¹ᵁ U) h
    jetReduction f V ((geometricFirstNeighborhood f).presheaf.map (eqToHom g).op b) =
      X.presheaf.map (eqToHom h).op (jetReduction f W b) := by
  subst h
  change jetReduction f V ((geometricFirstNeighborhood f).presheaf.map (𝟙 (op _)) b) =
    X.presheaf.map (𝟙 (op V)) (jetReduction f V b)
  simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

/-- In the ordinary affine basis (not up to an arbitrary reparametrization
of its section ring), reduction of jets is actual multiplication. -/
theorem siteJetChart_reduction (U : X.AffineZariskiSite) (b : jetsOver f U.toOpens) :
    letI := siteGroundAlgebra f U
    principalAugmentation (baseGlobalSections S) (affineSectionRing U) ((siteJetChart f U).hom b) =
      jetReduction f U.toOpens b := by
  let := siteGroundAlgebra f U
  let h := siteChartImage U
  let g := congrArg (fun V : X.Opens => firstJetRight f ⁻¹ᵁ V) h
  change principalAugmentation _ _
    ((jetChart f _ _ S.isoSpec.symm _ (siteChart_comm f U)).hom
      ((geometricFirstNeighborhood f).presheaf.map (eqToHom g).op b)) = _
  rw [jetChart_reduction, jetReduction_transport f h, siteSourceChart]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  simp <;> rfl

/-- The injection on the canonical basis takes a geometric difference
precisely to the left-minus-right representative of the universal derivation. -/
theorem siteJetChart_difference (U : X.AffineZariskiSite) (a : affineSectionRing U) :
    letI := siteGroundAlgebra f U
    (siteJetChart f U).hom (geometricDifference f U.toOpens a).1 =
      conormalInclusion (baseGlobalSections S) (affineSectionRing U)
        (KaehlerDifferential.D (baseGlobalSections S) (affineSectionRing U) a) := by
  let := siteGroundAlgebra f U
  change (siteJetChart f U).hom (leftScalars _ _ a - rightScalars _ _ a) = _
  rw [map_sub, siteJetChart_left, siteJetChart_right, conormalInclusion_D, map_sub]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
