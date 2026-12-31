module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoefficientLiftNaturality

/-! # Change of coefficient resolution is natural after taking chart sections

The homotopy square of coefficient lifts lives before taking chart sections.
The four resulting squares in the localized category compare the two honest
coefficient-resolution functors; no exactness of chart sections is used.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
open ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

set_option maxHeartbeats 1400000 in
/-- Naturality of the common derived coefficient object with respect to
an actual map of the ordinary module sheaves and any lifts to their
chosen injective resolutions. -/
theorem derivedCoefficientSectionIso_natural {X S : Scheme.{u}} (f : X ⟶ S)
    (hk : IsField (Γ(S, ⊤))) {M N : X.Modules} (k : M ⟶ N)
    {I : InjectiveResolution M} {I' : InjectiveResolution N} (i : I.Hom I' k)
    {J : InjectiveResolution ((envelopeRestriction f).obj M)}
    {J' : InjectiveResolution ((envelopeRestriction f).obj N)}
    (j : J.Hom J' ((envelopeRestriction f).map k)) :
    Q.map (((geometricEnvelopeSections f).mapHomologicalComplex (.up ℤ)).map j.hom') ≫
      (derivedCoefficientSectionIso f hk N I' J').hom =
    (derivedCoefficientSectionIso f hk M I J).hom ≫
      Q.map (((diagonalCoefficientSections f).mapHomologicalComplex (.up ℤ)).map i.hom') := by
  let F := envelopeRestriction f
  let G := geometricEnvelopeSections f
  let V := diagonalCoefficientSections f
  let FC := F.mapHomologicalComplex (.up ℕ)
  let GC := G.mapHomologicalComplex (.up ℕ)
  let VC := V.mapHomologicalComplex (.up ℕ)
  let e := ComplexShape.embeddingUpNat
  let E := e.extendFunctor (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f))
  let a := singleMapHomologicalComplex F (.up ℕ) 0
  let b := (a.app M).inv ≫ FC.map I.ι
  let b' := (a.app N).inv ≫ FC.map I'.ι
  have : QuasiIso b := by dsimp [b, a, FC]; infer_instance
  have : QuasiIso b' := by dsimp [b', a, FC]; infer_instance
  let h := existsInjectiveResolutionComparison b J.ι
  let h' := existsInjectiveResolutionComparison b' J'.ι
  let t := h.choose
  let t' := h'.choose
  have : QuasiIso t := h.choose_spec.1
  have : QuasiIso t' := h'.choose_spec.1
  have : QuasiIso (GC.map t) := geometricSectionsQuasiIsoOfResolution f hk _ _ t
  have : QuasiIso (GC.map t') := geometricSectionsQuasiIsoOfResolution f hk _ _ t'
  have : QuasiIso (E.map (GC.map t)) := inferInstanceAs (QuasiIso (extendMap (GC.map t) e))
  have : QuasiIso (E.map (GC.map t')) := inferInstanceAs (QuasiIso (extendMap (GC.map t') e))
  let u := (CochainComplex.single₀ _).map (F.map k)
  have hv : b ≫ FC.map i.hom = u ≫ b' := by
    rw [show b = (a.app M).inv ≫ FC.map I.ι from rfl, Category.assoc,
      ← FC.map_comp, i.ι_comp_hom, FC.map_comp, ← Category.assoc]
    exact congrArg (fun x => x ≫ FC.map I'.ι) (a.inv.naturality k).symm
  let ht := (injectiveLift_natural b b' J.ι J'.ι t t' h.choose_spec.2.some
    h'.choose_spec.2.some u (FC.map i.hom) j.hom hv j.ι_comp_hom).some
  let A := NatIso.mapHomologicalComplex (geometricCoefficientSectionsIso f) (.up ℕ)
  have sq₁ := Q.map_commSq (show CommSq _ _ _ _ from
    ⟨ResolvedCap.mapExtendIso_naturality G e j.hom⟩)
  have sq₂ : CommSq (Q.map (E.map (GC.map (FC.map i.hom))))
      (asIso (Q.map (E.map (GC.map t)))).hom
      (asIso (Q.map (E.map (GC.map t')))).hom (Q.map (E.map (GC.map j.hom))) := by
    constructor
    have t₁ := Q_map_eq_of_homotopy _ ((G.mapHomotopy ht).extend e)
    change Q.map (E.map (GC.map (t ≫ j.hom))) = Q.map (E.map (GC.map (FC.map i.hom ≫ t'))) at t₁
    simpa only [Functor.map_comp, asIso_hom] using t₁.symm
  have sq₃ := Q.map_commSq (E.map_commSq (show CommSq _ _ _ _ from ⟨A.hom.naturality i.hom⟩))
  have sq₄ := Q.map_commSq (show CommSq _ _ _ _ from
    ⟨ResolvedCap.mapExtendIso_naturality V e i.hom⟩)
  have sq₄' := CommSq.vert_inv (g := Q.mapIso (ResolvedCap.mapExtendIso V e I.cocomplex))
    (h := Q.mapIso (ResolvedCap.mapExtendIso V e I'.cocomplex)) sq₄
  exact (sq₁.vert_comp (sq₂.vert_inv.vert_comp (sq₃.vert_comp sq₄'))).w

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
