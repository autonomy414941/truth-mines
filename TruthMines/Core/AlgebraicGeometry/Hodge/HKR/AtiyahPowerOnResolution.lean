module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahGeometricPower
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahMapRoof
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahRawDerivedAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! # The native geometric normalized jet powers on the common resolution -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
  [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

def chosenPowerComponent (P : siteEnvelopeResolution f) (n : ℕ) :=
  (geometricEnvelopeSheafification f).map ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫
    (jetSign n • ((projectiveResolutionToOrdinaryExterior f P).choose.f n ≫ siteNormalizedBarForm f n))) ≫
    (envelopeExteriorEndpointIso f n).hom

set_option maxHeartbeats 1600000 in
/-- The geometric square's source resolution sees the single component of
the true recursively defined normalized power, including its cochain sign. -/
theorem envelopePower_onResolution (P : siteEnvelopeResolution f) (n : ℕ) :
    ∃ hc, (geometricResolutionUnitIso f P).hom ≫ (envelopeNormalizedPower f n).hom =
      ShiftedHom.map (Cocycle.equivHomShift.symm (Cocycle.toSingleMk
        (K := ((geometricEnvelopeSheafification f).mapHomologicalComplex _).obj P.cochainComplex)
        (chosenPowerComponent f P n) (neg_add_cancel _) (-(n : ℤ)-1) (by omega) hc)) Q := by
  let F := geometricEnvelopeSheafification f
  let L := F.mapHomologicalComplex (.up ℤ)
  let c := (projectiveResolutionToOrdinaryExterior f P).choose
  let z := jetSign n • (c.f n ≫ siteNormalizedBarForm f n)
  obtain ⟨hz, hp⟩ := siteNormalizedPower_onResolution f P c
    (projectiveResolutionToOrdinaryExterior f P).choose_spec.1.some n
  change P.complex.d (n+1) n ≫ z = 0 at hz
  let h := P.cochainComplexXIso (-(n : ℤ)) n rfl
  have hc : P.cochainComplex.d (-(n : ℤ)-1) (-(n : ℤ)) ≫ (h.hom ≫ z) = 0 := by
    rw [P.cochainComplex_d _ _ (n+1) n (by push_cast; omega) rfl]
    simp only [h, Category.assoc, Iso.inv_hom_id_assoc, hz, comp_zero]
  let v := Cocycle.toSingleMk (h.hom ≫ z) (neg_add_cancel _) (-(n : ℤ)-1) (by omega) hc
  have hπ : Q.map P.π' ≫ (siteNormalizedPower f n).hom = ShiftedHom.map (Cocycle.equivHomShift.symm v) Q := by
    rw [hp, extMk_roof, IsIso.hom_inv_id_assoc]
    rfl
  have hr := exactFunctorExtRoof F P.π' (Cocycle.equivHomShift.symm v) (siteNormalizedPower f n) hπ
  obtain ⟨hs, hmap⟩ := mapSingleRepresentative F (neg_add_cancel (n : ℤ)) (by omega : -(n : ℤ)-1+1= -(n : ℤ))
    (h.hom ≫ z) hc
  let g := (envelopeExteriorEndpointIso f n).hom
  let s := Cocycle.toSingleMk (K := L.obj P.cochainComplex) (F.map (h.hom ≫ z))
    (neg_add_cancel _) (-(n : ℤ)-1) (by omega) hs
  have hs' := Cocycle.toSingleMk_postcomp (K := L.obj P.cochainComplex) (F.map (h.hom ≫ z))
    (neg_add_cancel (n : ℤ)) (-(n : ℤ)-1) (by omega) hs g
  have hc' : (L.obj P.cochainComplex).d (-(n : ℤ)-1) (-(n : ℤ)) ≫ chosenPowerComponent f P n = 0 := by
    change _ ≫ F.map (h.hom ≫ z) ≫ g = 0
    rw [← Category.assoc, hs, zero_comp]
  refine ⟨hc', ?_⟩
  let B := (siteNormalizedPower f n).mapExactFunctor F
  let d := sheafifiedDiagonalAugmentationIso f
  have hu : (geometricResolutionUnitIso f P).hom ≫ (DerivedCategory.singleFunctor _ 0).map d.inv =
      Q.map (L.map P.π' ≫ (F.mapCochainComplexSingleFunctor 0).hom.app _) := by
    simp only [geometricResolutionUnitIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
      Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id,
      singleFunctorIsoCompQ, Iso.refl_inv, Iso.symm_hom, Iso.app_inv, NatTrans.id_app]
    change Q.map (L.map P.π') ≫ Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app _) ≫
      𝟙 _ ≫ (DerivedCategory.singleFunctor _ 0).map (d.hom ≫ d.inv) = _
    rw [Iso.hom_inv_id, (DerivedCategory.singleFunctor (ringModules (diagonalEnvelopeSheaf f)) 0).map_id,
      Category.id_comp, Q.map_comp]
    exact congrArg (fun t => Q.map (L.map P.π') ≫ t)
      (Category.comp_id (Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app _)))
  have hv := congrArg (fun u => ShiftedHom.map u Q) hmap
  change ShiftedHom.map (_ ≫ _) Q = ShiftedHom.map (Cocycle.equivHomShift.symm s) Q at hv
  rw [← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀] at hv
  change _ ≫ ((Ext.mk₀ d.inv).comp (B.comp (Ext.mk₀ g) (add_zero n)) (zero_add n)).hom = _
  rw [← Ext.singleFunctor_map_comp_hom, ← Ext.hom_comp_singleFunctor_map_shift,
    ← Category.assoc, hu, ← Category.assoc, hr, hv]
  change ShiftedHom.map (Cocycle.equivHomShift.symm s) Q ≫
    (Q.map ((CochainComplex.singleFunctor _ 0).map g))⟦(n : ℤ)⟧' = _
  rw [← rawPostcompose s ((CochainComplex.singleFunctor _ 0).map g)]
  apply congrArg (fun s => ShiftedHom.map (Cocycle.equivHomShift.symm s) Q)
  exact hs'.symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
