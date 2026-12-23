module
public import TruthMines.Core.Geometry.Hodge.HKR.SmoothAffineCap

/-!
# Intrinsic Hochschild homology in degree zero

The degree-zero derived extension, followed by the multiplication counit,
identifies the actual diagonal Tor with the coefficient algebra. This is
the degree-zero normalization in the smooth affine HKR duality.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra
namespace TruthMines.Core.Geometry.Hodge.Hochschild
universe u

section DegreeZero
variable {S A B : Type u} [CommRing S] [CommRing A] [CommRing B]

set_option backward.isDefEq.respectTransparency false in
/-- Extension after restriction along a surjective ring map recovers the coefficient. -/
def counitOfSurjectiveIso (f : S →+* A) (hf : Function.Surjective f) (M : ModuleCat.{u} A) :
    ((ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars f).obj M) ≅ M := by
  let P := (ModuleCat.restrictScalars f).obj M
  let c := (ModuleCat.extendRestrictScalarsAdj f).counit.app M
  letI : Algebra S A := f.toAlgebra
  have hp : Function.Surjective (fun x : P => ((1 : A) ⊗ₜ[S,f] x)) :=
    TensorProduct.mk_surjective (R := S) (S := A) (M := P) hf
  have hc (x : P) : c ((1 : A) ⊗ₜ[S,f] x) = (show M from x) :=
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul f M x
  refine (LinearEquiv.ofBijective c.hom ⟨?_, ?_⟩).toModuleIso
  · intro x y hxy
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hp y
    change c ((1 : A) ⊗ₜ[S,f] x) = c ((1 : A) ⊗ₜ[S,f] y) at hxy
    rw [hc, hc] at hxy
    exact congrArg (fun z : P => (1 : A) ⊗ₜ[S,f] z) hxy
  · intro x
    exact ⟨(1 : A) ⊗ₜ[S,f] (show P from x), hc x⟩

set_option backward.isDefEq.respectTransparency false in
/-- The surjective extension/restriction counit evaluates unit pure tensors. -/
theorem counitOfSurjectiveIso_hom_one (f : S →+* A) (hf : Function.Surjective f)
    (M : ModuleCat.{u} A) (x : (ModuleCat.restrictScalars f).obj M) :
    (counitOfSurjectiveIso f hf M).hom ((1 : A) ⊗ₜ[S,f] x) = (show M from x) :=
  ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul f M x

set_option backward.isDefEq.respectTransparency false in
private theorem flatExtensionComposition_hom_zero (f : S →+* A) (g : A →+* B) (hf : f.Flat)
    (X : ModuleCat.{u} S) :
    (flatExtensionComposition f g hf X 0).hom ≫
        (ModuleCat.extendScalars g).fromLeftDerivedZero.app ((ModuleCat.extendScalars f).obj X) =
      (ModuleCat.extendScalars (g.comp f)).fromLeftDerivedZero.app X ≫
        (ModuleCat.extendScalarsComp f g).hom.app X := by
  let P := ProjectiveResolution.of X
  let E := ModuleCat.extendScalars.{u,u,u} f
  let G := ModuleCat.extendScalars.{u,u,u} g
  let H := ModuleCat.extendScalars.{u,u,u} (g.comp f)
  let : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : E.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  let Q := E.mapProjectiveResolution P
  let K := (H.mapHomologicalComplex (.down ℕ)).obj P.complex
  let J := (G.mapHomologicalComplex (.down ℕ)).obj Q.complex
  let q : K ⟶ J := (extendScalarsCompOnComplex f g P.complex).hom
  have hq : K.opcyclesMap q 0 ≫ Q.fromLeftDerivedZero' G =
      P.fromLeftDerivedZero' H ≫ (ModuleCat.extendScalarsComp f g).hom.app X := by
    rw [← cancel_epi (K.pOpcycles 0)]
    rw [HomologicalComplex.p_opcyclesMap_assoc]
    erw [ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
    exact ((ModuleCat.extendScalarsComp f g).hom.naturality (P.π.f 0)).symm
  have ha : HomologicalComplex.homologyMap q 0 ≫ (ChainComplex.isoHomologyι₀ J).hom ≫ Q.fromLeftDerivedZero' G =
      (ChainComplex.isoHomologyι₀ K).hom ≫ P.fromLeftDerivedZero' H ≫ (ModuleCat.extendScalarsComp f g).hom.app X := by
    rw [← cancel_epi (ChainComplex.isoHomologyι₀ K).inv, ChainComplex.isoHomologyι₀_inv_naturality_assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, hq]
  rw [ProjectiveResolution.fromLeftDerivedZero_eq Q G, ProjectiveResolution.fromLeftDerivedZero_eq P H]
  change (P.isoLeftDerivedObj H 0).hom ≫ HomologicalComplex.homologyMap q 0 ≫
      (Q.isoLeftDerivedObj G 0).inv ≫ (Q.isoLeftDerivedObj G 0).hom ≫ (ChainComplex.isoHomologyι₀ J).hom ≫
        Q.fromLeftDerivedZero' G =
    (P.isoLeftDerivedObj H 0).hom ≫ (ChainComplex.isoHomologyι₀ K).hom ≫ P.fromLeftDerivedZero' H ≫
        (ModuleCat.extendScalarsComp f g).hom.app X
  rw [Iso.inv_hom_id_assoc, ha]

/-- The underived extension comparison for a specified composite ring map. -/
def underivedCompOfCompEq (f : S →+* A) (g : A →+* B) {h : S →+* B} (hh : g.comp f = h) :
    ModuleCat.extendScalars.{u,u,u} h ≅ ModuleCat.extendScalars f ⋙ ModuleCat.extendScalars g := by
  subst h
  exact ModuleCat.extendScalarsComp f g

set_option backward.isDefEq.respectTransparency false in
/-- The underived comparison sends a unit pure tensor to iterated unit tensors. -/
theorem underivedCompOfCompEq_one (f : S →+* A) (g : A →+* B) {h : S →+* B}
    (hh : g.comp f = h) (X : ModuleCat.{u} S) (x : X) :
    (underivedCompOfCompEq f g hh).hom.app X ((1 : B) ⊗ₜ[S,h] x) =
      (1 : B) ⊗ₜ[A,g] ((1 : A) ⊗ₜ[S,f] x) := by
  subst h
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul f g X x

set_option backward.isDefEq.respectTransparency false in
/-- The flat first-extension comparison is compatible with the degree-zero augmentation. -/
theorem flatExtensionCompositionOfCompEq_hom_zero (f : S →+* A) (g : A →+* B) (hf : f.Flat)
    (X : ModuleCat.{u} S) {h : S →+* B} (hh : g.comp f = h) :
    (flatExtensionCompositionOfCompEq f g hf X hh 0).hom ≫
        (ModuleCat.extendScalars g).fromLeftDerivedZero.app ((ModuleCat.extendScalars f).obj X) =
      (ModuleCat.extendScalars h).fromLeftDerivedZero.app X ≫ (underivedCompOfCompEq f g hh).hom.app X := by
  subst h
  exact flatExtensionComposition_hom_zero f g hf X

end DegreeZero

section SmoothDegreeZero

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

private abbrev μ := multiplication R A

/-- The intrinsic degree-zero relative Hochschild identification, defined
using the actual left-derived degree-zero comparison and multiplication. -/
def intrinsicH0Iso : relative R A 0 ≅ ModuleCat.of A A :=
  (ModuleCat.extendScalars (multiplication R A)).leftDerivedZeroIsoSelf.app (diagonal R A) ≪≫
    counitOfSurjectiveIso (multiplication R A) (multiplication_surjective R A) (ModuleCat.of A A)

variable [Algebra.Smooth R A]

private abbrev D := Envelope R A
private abbrev U := smoothDiagonalEnvelope R A
private abbrev α := algebraMap (D R A) (U R A)
private abbrev β := smoothDiagonalMultiplication R A
private abbrev G := ModuleCat.extendScalars (β R A)
private abbrev Z := quotientModule (β R A)
private abbrev P := smoothDiagonalResolution R A
private abbrev K := smoothReducedComplex R A

private abbrev locC :=
  counitOfSurjectiveIso (β R A)
    (liftedMultiplication_surjective R A _ (smoothDiagonalDenominator_mem R A)) (ModuleCat.of A A)

private def locH0 : ((G R A).leftDerived 0).obj (Z R A) ≅ ModuleCat.of A A :=
  (G R A).leftDerivedZeroIsoSelf.app (Z R A) ≪≫ locC R A

set_option backward.isDefEq.respectTransparency false in
private theorem relativeH0_local :
    (relativeToSmoothLocalDerived R A 0).hom ≫ (locH0 R A).hom = (intrinsicH0Iso R A).hom := by
  let hf := liftedMultiplication_comp R A (smoothDiagonalDenominator R A) (smoothDiagonalDenominator_mem R A)
  let e := smoothDiagonalExtensionIso R A
  let cmp := (underivedCompOfCompEq (α R A) (β R A) hf).hom.app (diagonal R A)
  let μC := counitOfSurjectiveIso (μ R A) (multiplication_surjective R A) (ModuleCat.of A A)
  have hε : cmp ≫ (G R A).map e.hom ≫ (locC R A).hom = μC.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change ((locC R A).hom)
      ((G R A).map e.hom (cmp ((1 : A) ⊗ₜ[D R A, μ R A] x))) =
        μC.hom ((1 : A) ⊗ₜ[D R A, μ R A] x)
    simp only [cmp, underivedCompOfCompEq_one]
    change (locC R A).hom ((1 : A) ⊗ₜ[U R A, β R A] e.hom ((1 : U R A) ⊗ₜ[D R A, α R A] x)) =
      μC.hom ((1 : A) ⊗ₜ[D R A, μ R A] x)
    rw [smoothDiagonalExtensionIso_unit, counitOfSurjectiveIso_hom_one, counitOfSurjectiveIso_hom_one]
  change (flatExtensionCompositionOfCompEq (α R A) (β R A) (smoothDiagonalLocalization_flat R A)
      (diagonal R A) hf 0).hom ≫ ((G R A).leftDerived 0).map e.hom ≫
      (G R A).fromLeftDerivedZero.app (Z R A) ≫ (locC R A).hom =
    (ModuleCat.extendScalars (μ R A)).fromLeftDerivedZero.app (diagonal R A) ≫ μC.hom
  rw [(G R A).fromLeftDerivedZero.naturality_assoc, ← Category.assoc,
    flatExtensionCompositionOfCompEq_hom_zero, Category.assoc, hε]

set_option backward.isDefEq.respectTransparency false in
private theorem factorLocalZeroAugmentation :
    (G R A).map ((P R A).π.f 0) ≫ (locC R A).hom =
      (smoothReducedExteriorIso R A 0).hom ≫
        ModuleCat.ofHom (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap := by
  let adj := ModuleCat.extendRestrictScalarsAdj (β R A)
  let E := adj.homEquiv ((P R A).complex.X 0) (ModuleCat.of A A)
  change E.symm ((P R A).π.f 0) = _
  rw [augment_eq_form_zero, smoothDiagonalFormCocycle]
  exact E.symm_apply_apply _

set_option backward.isDefEq.respectTransparency false in
private theorem zeroTermIso_comp_pOpcycles (K : ChainComplex (ModuleCat.{u} A) ℕ)
    (hz : ∀ i j, K.d i j = 0) :
    (ResolvedCap.zeroTermIso K hz 0).hom ≫ K.pOpcycles 0 = (ChainComplex.isoHomologyι₀ K).hom := by
  let d := ShortComplex.LeftHomologyData.ofZeros (K.sc 0) (hz _ _) (hz _ _)
  change d.homologyIso.hom ≫ (K.sc 0).pOpcycles = (K.sc 0).homologyι
  rw [← cancel_epi (K.sc 0).homologyπ, ← Category.assoc,
    d.homologyπ_comp_homologyIso_hom, (K.sc 0).homology_π_ι]
  have hd : d.cyclesIso.hom = (K.sc 0).iCycles := by
    have h := d.cyclesIso_hom_comp_i
    change d.cyclesIso.hom ≫ 𝟙 _ = (K.sc 0).iCycles at h
    exact (Category.comp_id _).symm.trans h
  rw [hd]
  change ((_ ≫ 𝟙 _) ≫ _) = _
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The Koszul-based degree-zero HKR comparison is the intrinsic derived counit. -/
theorem smoothH0_intrinsic : smoothH0Iso R A = intrinsicH0Iso R A := by
  apply Iso.ext
  rw [← relativeH0_local R A]
  simp only [smoothH0Iso, smoothAffineHKR, relativeToSmoothDiagonalHomology, locH0, Iso.trans_hom,
    Category.assoc]
  change (relativeToSmoothLocalDerived R A 0).hom ≫
      ((P R A).isoLeftDerivedObj (G R A) 0).hom ≫
      (smoothDiagonalHomologyIso R A 0).hom ≫ (smoothReducedExteriorIso R A 0).hom ≫
      ModuleCat.ofHom (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap =
    (relativeToSmoothLocalDerived R A 0).hom ≫ ((G R A).fromLeftDerivedZero.app (Z R A) ≫ (locC R A).hom)
  rw [ProjectiveResolution.fromLeftDerivedZero_eq (P R A) (G R A)]
  simp only [Category.assoc]
  have hP : (K R A).pOpcycles 0 ≫ (P R A).fromLeftDerivedZero' (G R A) ≫ (locC R A).hom =
      (G R A).map ((P R A).π.f 0) ≫ (locC R A).hom :=
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc (P R A) (G R A) (locC R A).hom
  have hK : (smoothDiagonalHomologyIso R A 0).hom ≫ (K R A).pOpcycles 0 =
      (ChainComplex.isoHomologyι₀ (K R A)).hom :=
    zeroTermIso_comp_pOpcycles A (K R A) (smoothReducedComplex_d_zero R A)
  have h : (smoothDiagonalHomologyIso R A 0).hom ≫ (smoothReducedExteriorIso R A 0).hom ≫
      ModuleCat.ofHom (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap =
    (ChainComplex.isoHomologyι₀ (K R A)).hom ≫ (P R A).fromLeftDerivedZero' (G R A) ≫ (locC R A).hom := by
    rw [← factorLocalZeroAugmentation R A]
    exact (congrArg (fun f => (smoothDiagonalHomologyIso R A 0).hom ≫ f) hP.symm).trans
      (by rw [← Category.assoc, hK])
  exact congrArg (fun f : (K R A).homology 0 ⟶ (ModuleCat.of A A) =>
    (relativeToSmoothLocalDerived R A 0).hom ≫ ((P R A).isoLeftDerivedObj (G R A) 0).hom ≫ f) h

end SmoothDegreeZero

end TruthMines.Core.Geometry.Hodge.Hochschild
