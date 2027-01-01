module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCurveDivisorSupport

/-! # FundamentalDivisorSequence

The fundamental exact sequence of a regular integral Noetherian curve on its genuine small étale site. Stacks Project, Theorem 59.68.1 (Tag 03RI). The local divisor coordinate is explicitly the normalized order of vanishing.
-/

@[expose] public section
noncomputable section

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing TopologicalSpace Order
open scoped nonZeroDivisors ZeroObject
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSupport TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorAssembly
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalDivisorSequence
variable (X : Scheme.{u}) [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
  (hd : krullDim X = 1) (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
abbrev pointDivisorSheaf (p : ClosedPoint (X:=X)) : Sheaf X.smallEtaleTopology Ab.{u} :=
  closedSupportGenerator (i p)

private theorem nativeCoproductExists (T : Scheme.{u}) {ι : Type u}
    (F : ι → Sheaf T.smallEtaleTopology Ab.{u}) : HasCoproduct F := by
  let G := Discrete.functor F
  let D := G ⋙ sheafToPresheaf T.smallEtaleTopology Ab.{u}
  letI : HasColimitsOfShape (Discrete ι) Ab.{u} := AddCommGrpCat.hasColimitsOfShape
  letI : HasColimitsOfShape (Discrete ι) (T.Etaleᵒᵖ ⥤ Ab.{u}) :=
    Limits.functorCategoryHasColimitsOfShape
  letI : HasColimit D := HasColimitsOfShape.has_colimit D
  exact ⟨⟨Sheaf.sheafifyCocone (colimit.cocone D),
    Sheaf.isColimitSheafifyCocone _ (colimit.isColimit D)⟩⟩

instance divisorHasCoproduct : HasCoproduct (pointDivisorSheaf X) :=
  nativeCoproductExists X (pointDivisorSheaf X)

abbrev divisorSheaf : Sheaf X.smallEtaleTopology Ab.{u} := ∐ (pointDivisorSheaf X)

def pointDivisorMap (p : ClosedPoint (X:=X)) :
    pointDivisorSheaf X p ⟶ quotientDivisor X :=
  pointGenerator hd (pointEquation hd hreg p)

def sumDivisorMap : divisorSheaf X ⟶ quotientDivisor X :=
  Sigma.desc (f:=pointDivisorSheaf X) (pointDivisorMap X hd hreg)

variable {X}
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

theorem pointDivisorFiberOutside (p : ClosedPoint (X:=X)) (hp : underlyingPoint s ≠ p.val) :
    IsZero ((fiber s).obj (pointDivisorSheaf X p)) := by
  apply outsideStalkZero (i p) s _ (constantGenerator _)
  rw [Scheme.range_fromSpecResidueField,TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.pointEq s]
  exact hp

theorem pointDivisorMapFiberIso (p : ClosedPoint (X:=X)) (hp : underlyingPoint s = p.val) :
    IsIso ((fiber s).map (pointDivisorMap X hd hreg p)) :=
  pointGenerator_iso_at_point hd hreg s (pointEquation hd hreg p) hp

abbrev divisorFiberCofan :
    Cofan (fun p : ClosedPoint (X:=X) => (fiber s).obj (pointDivisorSheaf X p)) :=
  Cofan.mk ((fiber s).obj (quotientDivisor X)) (fun p => (fiber s).map (pointDivisorMap X hd hreg p))

def divisorFiberCofanIsColimit : IsColimit (divisorFiberCofan hd hreg s) := by
  classical
  by_cases h : underlyingPoint s = genericPoint X
  · have H : IsZero ((fiber s).obj (quotientDivisor X)) := genericFiberZero s hd hreg h
    have Hp (p : ClosedPoint (X:=X)) : IsZero ((fiber s).obj (pointDivisorSheaf X p)) :=
      pointDivisorFiberOutside s p (fun hp => (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.closed_iff hd).1 p.property (hp.symm.trans h))
    refine Cofan.IsColimit.mk _ (fun c => 0) ?_ ?_
    · intro c p
      exact (Hp p).eq_of_src _ _
    · intro c m hm
      exact H.eq_of_src _ _
  · let p₀ : ClosedPoint (X:=X) := ⟨underlyingPoint s,TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.closed_of_ne_generic hd h⟩
    let g := (fiber s).map (pointDivisorMap X hd hreg p₀)
    letI : IsIso g := pointDivisorMapFiberIso hd hreg s p₀ rfl
    refine Cofan.IsColimit.mk _ (fun c => inv g ≫ c.inj p₀) ?_ ?_
    · intro c p
      by_cases hp : p = p₀
      · subst p
        change g ≫ inv g ≫ c.inj p₀ = _
        simp
      · have H := pointDivisorFiberOutside s p (fun hh => hp (Subtype.ext hh.symm))
        exact H.eq_of_src _ _
    · intro c m hm
      apply (cancel_epi g).1
      rw [IsIso.hom_inv_id_assoc]
      exact hm p₀

theorem sumDivisorMapFiberIso :
    IsIso ((fiber s).map (sumDivisorMap X hd hreg)) := by
  let H := isColimitOfHasCoproductOfPreservesColimit (fiber s) (pointDivisorSheaf X)
  let K := divisorFiberCofanIsColimit hd hreg s
  let e := H.coconePointUniqueUpToIso K
  have h : (fiber s).map (sumDivisorMap X hd hreg) = e.hom := by
    apply H.hom_ext
    intro p
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    change (fiber s).map (Sigma.ι (pointDivisorSheaf X) p.as) ≫ (fiber s).map (sumDivisorMap X hd hreg) = _
    rw [← Functor.map_comp]
    change (fiber s).map (Sigma.ι (pointDivisorSheaf X) p.as ≫ Sigma.desc (pointDivisorMap X hd hreg)) = _
    rw [Sigma.ι_comp_desc]
    rfl
  rw [h]
  infer_instance

instance sumDivisorMapIsIso : IsIso (sumDivisorMap X hd hreg) := by
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms Ab.{u}).isIso_iff]
  rintro ⟨Φ',⟨p⟩⟩
  let z := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
    ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
  change IsIso ((fiber z).map (sumDivisorMap X hd hreg))
  exact sumDivisorMapFiberIso hd hreg z

def divisorMap : genericGm X ⟶ divisorSheaf X :=
  quotientπ X ≫ inv (sumDivisorMap X hd hreg)

theorem divisorMap_zero : gmToGeneric X ≫ divisorMap hd hreg = 0 := by
  simp [divisorMap,← Category.assoc]

def fundamentalDivisorSequence : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u}) :=
  ShortComplex.mk (gmToGeneric X) (divisorMap hd hreg) (divisorMap_zero hd hreg)

/-- The fundamental exact sequence of a regular integral noetherian curve,
on its genuine small étale site. -/
theorem fundamentalDivisorSequence_shortExact :
    (fundamentalDivisorSequence hd hreg).ShortExact := by
  letI : Mono (gmToGeneric X) := mono_gmToGeneric hd hreg
  let S := ShortComplex.mk _ _ (cokernel.condition (gmToGeneric X))
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  let e : S ≅ fundamentalDivisorSequence hd hreg :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (sumDivisorMap X hd hreg)).symm
      (by simp [S,fundamentalDivisorSequence]) (by simp [S,fundamentalDivisorSequence,divisorMap])
  exact ShortComplex.shortExact_of_iso e hS

include hd hreg in
theorem closedConstantFiberIso (p : ClosedPoint (X:=X)) (hp : underlyingPoint s = p.val) :
    IsIso ((fiber s).map (closedConstantRestriction (i p))) := by
  let d := divisorFiberOrder s hd hreg (hp.symm ▸ (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.closed_iff hd).1 p.property)
  let g := (fiber s).map (closedConstantRestriction (i p))
  let h := (fiber s).map (pointDivisorMap X hd hreg p)
  haveI : Epi g := inferInstance
  haveI : IsIso (g ≫ h ≫ d.hom) := by
    rw [← Category.assoc,← Functor.map_comp]
    change IsIso ((fiber s).map (closedConstantRestriction (i p) ≫ pointGenerator hd
      (pointEquation hd hreg p)) ≫ d.hom)
    rw [composite_constGenerator_order hd hreg s (pointEquation hd hreg p) hp]
    infer_instance
  haveI : Mono g := mono_of_mono g (h ≫ d.hom)
  exact isIso_of_mono_of_epi g

include hd hreg in
theorem pointSummandFiberIso (p : ClosedPoint (X:=X)) (hp : underlyingPoint s = p.val) :
    IsIso ((fiber s).map (Sigma.ι (pointDivisorSheaf X) p)) := by
  have h : (fiber s).map (Sigma.ι (pointDivisorSheaf X) p) ≫
      (fiber s).map (sumDivisorMap X hd hreg) = (fiber s).map (pointDivisorMap X hd hreg p) := by
    rw [← Functor.map_comp]
    change (fiber s).map (Sigma.ι (pointDivisorSheaf X) p ≫ Sigma.desc (pointDivisorMap X hd hreg)) = _
    rw [Sigma.ι_comp_desc]
  haveI : IsIso ((fiber s).map (pointDivisorMap X hd hreg p)) :=
    pointDivisorMapFiberIso hd hreg s p hp
  haveI : IsIso ((fiber s).map (Sigma.ι (pointDivisorSheaf X) p) ≫
      (fiber s).map (sumDivisorMap X hd hreg)) := h.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ ((fiber s).map (sumDivisorMap X hd hreg))

include hd hreg in
/-- The canonical integer coordinate of the divisor sheaf at the
closed geometric point, induced by the germ of the constant section 1. -/
def divisorStalkCoordinate (p : ClosedPoint (X:=X)) (hp : underlyingPoint s = p.val) :
    (fiber s).obj (divisorSheaf X) ≅ AddCommGrpCat.of (ULift.{u} ℤ) := by
  letI : IsIso ((fiber s).map (Sigma.ι (pointDivisorSheaf X) p)) :=
    pointSummandFiberIso hd hreg s p hp
  letI : IsIso ((fiber s).map (closedConstantRestriction (i p))) :=
    closedConstantFiberIso hd hreg s p hp
  exact (asIso ((fiber s).map (Sigma.ι (pointDivisorSheaf X) p))).symm ≪≫
    (asIso ((fiber s).map (closedConstantRestriction (i p)))).symm ≪≫
    constantSheafFiberIso (Φ s) (AddCommGrpCat.of (ULift.{u} ℤ))

theorem divisorStalkCoordinate_compare (p : ClosedPoint (X:=X)) (hp : underlyingPoint s = p.val) :
    (divisorStalkCoordinate hd hreg s p hp).hom =
      (fiber s).map (sumDivisorMap X hd hreg) ≫
        (divisorFiberOrder s hd hreg (hp.symm ▸ (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.closed_iff hd).1 p.property)).hom := by
  letI : IsIso ((fiber s).map (Sigma.ι (pointDivisorSheaf X) p)) :=
    pointSummandFiberIso hd hreg s p hp
  letI : IsIso ((fiber s).map (closedConstantRestriction (i p))) :=
    closedConstantFiberIso hd hreg s p hp
  apply (cancel_epi ((fiber s).map (Sigma.ι (pointDivisorSheaf X) p))).1
  apply (cancel_epi ((fiber s).map (closedConstantRestriction (i p)))).1
  simp only [divisorStalkCoordinate,Iso.trans_hom,Iso.symm_hom,asIso_inv,
    IsIso.hom_inv_id_assoc]
  rw [← Category.assoc ((fiber s).map (Sigma.ι (pointDivisorSheaf X) p)),
    ← Functor.map_comp,sumDivisorMap,Sigma.ι_comp_desc,← Category.assoc,
    ← Functor.map_comp]
  exact (composite_constGenerator_order hd hreg s (pointEquation hd hreg p) hp).symm

/-- At a geometric point above a closed point the divisor map is the
normalized order on the units of the actual generic stalk. -/
theorem divisorMap_stalk_normalized (p : ClosedPoint (X:=X)) (hp : underlyingPoint s = p.val) :
    (fiber s).map (divisorMap hd hreg) ≫ (divisorStalkCoordinate hd hreg s p hp).hom =
      (pushGmFiberIso (ChowPush.genericMap X) s).hom ≫
        valuationDvrUnits s hd hreg (hp.symm ▸ (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.closed_iff hd).1 p.property) := by
  rw [divisorStalkCoordinate_compare,← Category.assoc,← Functor.map_comp]
  have h : divisorMap hd hreg ≫ sumDivisorMap X hd hreg = quotientπ X := by simp [divisorMap]
  rw [h,divisorFiberOrder_π]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalDivisorSequence
end
