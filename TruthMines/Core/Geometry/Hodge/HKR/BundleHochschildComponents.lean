module

public import TruthMines.Core.Geometry.Hodge.HKR.CoefficientJetPower
public import TruthMines.Core.Geometry.Hodge.HKR.BundleSheafTrace
public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahExteriorEndpoint

/-! # Hochschild and principal-parts components with bundle trace

The Hochschild side starts with the true diagonal adjunction unit and the
signed HKR chain map, with no use of an inverse splitting. The other
starts with the tensor-normalized Yoneda classes of actual first
principal-parts sequences. The comparison keeps the cochain sign visible.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (M : PresheafOfModulesOfCommRing.{u} (siteRings X))

/-- The full Hochschild-unit composite to the zero-differential complex
of forms tensored with the original coefficient. -/
def coefficientHKRChain :
    coefficientBarComplex f M ⟶ ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj (siteExteriorComplex f) :=
  coefficientBarToHochschild f M ≫ ((tensorRight M).mapHomologicalComplex (.down ℕ)).map
    ((siteScalarBarChainIso f).hom ≫ siteSignedComparison f)

theorem coefficientHKRChain_f (n : ℕ) :
    (coefficientHKRChain f M).f n = coefficientHKRComponent f M n := rfl

/-- Independent closedness uses only the chain map and the zero
differential on forms. No identification with powers of jets is used. -/
theorem coefficientHKRComponent_closed (P : ProjectiveResolution M)
    (c : P.complex ⟶ coefficientBarComplex f M) (n : ℕ) :
    P.complex.d (n+1) n ≫ (c.f n ≫ coefficientHKRComponent f M n) = 0 := by
  let t := c ≫ coefficientHKRChain f M
  have h := t.comm (n+1) n
  have hz : (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj
    (siteExteriorComplex f)).d (n+1) n = 0 := (tensorRight M).map_zero _ _
  rw [hz, comp_zero] at h
  exact h.symm

/-- An HKR component of the independent unit on any chosen projective
comparison. The proof below shows it does not depend on that choice. -/
def coefficientHKRClass (P : ProjectiveResolution M) (c : P.complex ⟶ coefficientBarComplex f M) (n : ℕ) :=
  P.extMk (c.f n ≫ coefficientHKRComponent f M n) (n+1) rfl (coefficientHKRComponent_closed f M P c n)

/-- The sign is the genuine `ℕ`-chain to negative cochain connecting
sign, not a second normalization factor or an equality defined by HKR. -/
theorem jetPower_eq_signedHKR (P : ProjectiveResolution M) (c : P.complex ⟶ coefficientBarComplex f M)
    (h : Homotopy (c ≫ coefficientBarToSingle f M) P.π) (n : ℕ) :
    coefficientNormalizedPower f M n = (jetSign n : ℤ) • coefficientHKRClass f M P c n := by
  obtain ⟨hc, h₀⟩ := coefficientNormalizedPower_onResolution f M P c h n
  rw [h₀]
  rcases Int.units_eq_one_or (jetSign n) with hs | hs
  · simp only [hs, Units.val_one, one_smul, coefficientHKRClass]
  · simpa only [hs, Units.val_neg, Units.val_one, Units.smul_def, neg_one_smul,
      neg_zsmul, one_zsmul, coefficientHKRClass] using
      (P.neg_extMk (c.f n ≫ coefficientHKRComponent f M n) _ rfl
        (coefficientHKRComponent_closed f M P c n)).symm

/-- In ordinary sheaves the HKR target is the actual exterior power,
with the coefficient on the left as required for evaluation by its dual. -/
def coefficientExteriorTarget [IsAffine S] [Smooth f] (E : X.Modules) (n : ℕ) :
    (ordinaryModuleSheafification X).obj (siteFormsPresheaf f n ⊗ (ordinaryChartSections X).obj E) ≅
      ordinaryTensor X E (ordinaryForms f n) := by
  let T := (ordinaryChartSections X).obj E
  exact (ordinaryModuleSheafification X).mapIso ((β_ (siteFormsPresheaf f n) T) ≪≫
    (tensorLeft T).mapIso (ordinaryExteriorSectionIso f n)) ≪≫
    ordinaryTensorSectionsIso E (ordinaryForms f n)

/-- Transfer an Ext class in that component to genuine ordinary scheme
modules by exact sheafification and its counit, not pointwise Ext descent. -/
def sheafifyCoefficientComponent [IsAffine S] [Smooth f] (E : X.Modules) (n : ℕ)
    (x : Ext.{u} ((ordinaryChartSections X).obj E)
      (siteFormsPresheaf f n ⊗ (ordinaryChartSections X).obj E) n) :
    Ext.{u} E (ordinaryTensor X E (ordinaryForms f n)) n :=
  ((Ext.mk₀ (ordinarySectionCounit E).inv).comp
    (x.mapExactFunctor (ordinaryModuleSheafification X)) (zero_add n)).comp
      (Ext.mk₀ (coefficientExteriorTarget f E n).hom) (add_zero n)

section Bundles
variable [IsAffine S] [Smooth f]
variable (P : basisModuleSheaf X)
  (hP : ∀ ⦃U V : X.AffineZariskiSiteᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison (basisSections P) e))
  [∀ U, Module.Finite ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
  [∀ U, Module.Projective ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]

abbrev bundleSections := (ordinaryChartSections X).obj ((ordinaryModuleEquiv X).functor.obj P)

/-- Sheafify the bundle component, contract the genuine dual, and
take ordinary sheaf cohomology. This is additive, so the Koszul
sign commutes with the trace rather than becoming a second factorial. -/
def componentTrace (n : ℕ) :
    Ext.{u} (bundleSections P) (siteFormsPresheaf f n ⊗ bundleSections P) n →+
      ((ordinaryGlobalSections X).rightDerived n).obj (ordinaryForms f n) :=
  AddMonoidHom.mk' (fun x => ordinaryBundleTraceToCohomology P hP
    (sheafifyCoefficientComponent f ((ordinaryModuleEquiv X).functor.obj P) n x))
    (fun x y => by
      simp only [sheafifyCoefficientComponent, ordinaryBundleTraceToCohomology, bundleExtTrace,
        Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_comp, map_add])

/-- The trace of the native exterior jet powers agrees, with the explicit
chain-to-cochain sign, with the trace of the independent Hochschild
characteristic component. Both sides are elements of ordinary
`Hⁿ(X,Ωⁿ)`; the bundle need only be finite projective on the affine
basis and need not be globally free. -/
theorem bundleJetTrace_eq_signedHochschildTrace (n : ℕ)
    (A : ProjectiveResolution (bundleSections P)) (c : A.complex ⟶ coefficientBarComplex f (bundleSections P))
    (hc : Homotopy (c ≫ coefficientBarToSingle f (bundleSections P)) A.π) :
    componentTrace f P hP n (coefficientNormalizedPower f (bundleSections P) n) =
      (jetSign n : ℤ) • componentTrace f P hP n (coefficientHKRClass f (bundleSections P) A c n) := by
  rw [jetPower_eq_signedHKR f _ A c hc, map_zsmul]

/-- On every chart bundle there is a single unconditional choice of
comparison for all degrees. No arbitrary decomposition into globally
free summands and no projective resolution in sheaves is involved. -/
theorem exists_bundleHodgeTraceComparison :
    ∃ (A : ProjectiveResolution (bundleSections P)) (c : A.complex ⟶ coefficientBarComplex f (bundleSections P)),
      QuasiIso c ∧ ∀ n, componentTrace f P hP n (coefficientNormalizedPower f (bundleSections P) n) =
        (jetSign n : ℤ) • componentTrace f P hP n (coefficientHKRClass f (bundleSections P) A c n) := by
  have := modulePresheaf_enoughProjectives (siteRings X ⋙ forget₂ CommRingCat RingCat)
  let A := ProjectiveResolution.of (bundleSections P)
  obtain ⟨c, hq, ⟨hc⟩⟩ := exists_coefficientComparison f (bundleSections P) A
  exact ⟨A, c, hq, fun n => bundleJetTrace_eq_signedHochschildTrace f P hP n A c hc⟩

end Bundles
end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
