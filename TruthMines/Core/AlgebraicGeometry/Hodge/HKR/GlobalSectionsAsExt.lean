module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GlobalSchemeHKR
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCoefficientNaturality
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapComparison
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-! # The structure sheaf represents derived global sections

The computation takes place in all sheaves of modules, rather than only in
quasi-coherent modules. Evaluation of a map from the structure sheaf at its
global unit extends to an isomorphism on the entire injective cochain complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex Opposite
open CochainComplex.HomComplex

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def unitGlobalSections {X : Scheme.{u}} (M : X.Modules) :
    (SheafOfModules.unit X.ringCatSheaf ⟶ M) ≃+ (ordinaryGlobalSections X).obj M := by
  let t : ∀ U : (TopologicalSpace.Opens X)ᵒᵖ, op (⊤ : TopologicalSpace.Opens X) ⟶ U :=
    fun _ => (homOfLE le_top).op
  let e : M.sections ≃ (ordinaryGlobalSections X).obj M :=
    { toFun := fun s => s.val (op ⊤)
      invFun := fun x => PresheafOfModules.sectionsMk (fun U => M.val.map (t U) x)
        (fun {U V} h => by rw [← M.val.map_comp_apply]; exact M.val.congr_map_apply (Subsingleton.elim _ _) x)
      left_inv := fun s => PresheafOfModules.sections_ext _ _ (fun U => s.property (t U))
      right_inv := fun x => by
        change M.val.map (t (op ⊤)) x = x
        have h : t (op ⊤) = 𝟙 _ := Subsingleton.elim _ _
        rw [h, M.val.map_id]; rfl }
  exact { M.unitHomEquiv.trans e with map_add' := fun _ _ => rfl }

private abbrev sectionsAb (X : Scheme.{u}) :=
  ordinaryGlobalSections X ⋙ forget₂ (ModuleCat (Γ(X, ⊤))) AddCommGrpCat

/-- Evaluation at the unit is a cochain isomorphism, not just an
identification of the degree-zero maps. -/
private def unitHomComplexIso {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) K ≅
      ((sectionsAb X).mapHomologicalComplex _).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    ((Cochain.fromSingleEquiv (C := X.Modules) (K := K) (X := SheafOfModules.unit X.ringCatSheaf)
      (zero_add n)).trans (unitGlobalSections (K.X n))).toAddCommGrpIso)
    (fun n m _ => by
      apply ConcreteCategory.hom_ext
      intro z
      obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z n (zero_add n)
      change ((sectionsAb X).map (K.d n m)) ((unitGlobalSections _)
        (Cochain.fromSingleEquiv (zero_add n) (Cochain.fromSingleMk f (zero_add n)))) =
        unitGlobalSections _ (Cochain.fromSingleEquiv (zero_add m)
          (δ n m (Cochain.fromSingleMk f (zero_add n))))
      rw [Cochain.δ_fromSingleMk _ _ _ m (zero_add m), Cochain.fromSingleEquiv_fromSingleMk,
        Cochain.fromSingleEquiv_fromSingleMk]
      rfl)

private def unitResolutionIso {X : Scheme.{u}} {M : X.Modules} (I : InjectiveResolution M) (n : ℕ) :
    (CochainComplex.HomComplex ((CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf)) I.cochainComplex).homology (n : ℤ) ≅
      (forget₂ (ModuleCat (Γ(X, ⊤))) AddCommGrpCat).obj
        (((ordinaryGlobalSections X).rightDerived n).obj M) := by
  let e := ComplexShape.embeddingUpNat
  let G := ordinaryGlobalSections X
  let V := forget₂ (ModuleCat (Γ(X, ⊤))) AddCommGrpCat
  let L := (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let a := (homologyFunctor _ _ (n : ℤ)).mapIso (unitHomComplexIso I.cochainComplex)
  let b := (homologyFunctor _ _ (n : ℤ)).mapIso (ResolvedCap.mapExtendIso (sectionsAb X) e I.cocomplex)
  let c := (((sectionsAb X).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso e
    (show e.f n = (n : ℤ) from rfl)
  let d := (L.sc n).mapHomologyIso V
  let z := V.mapIso (I.isoRightDerivedObj G n).symm
  exact a ≪≫ b ≪≫ c ≪≫ d ≪≫ z

/-- For every module sheaf on a scheme and every nonnegative degree,
Ext from its structure sheaf computes ordinary sheaf-module cohomology. -/
@[no_expose] def structureSheafExtGlobalSections {X : Scheme.{u}} (M : X.Modules) (n : ℕ) :
    Abelian.Ext.{u} (SheafOfModules.unit X.ringCatSheaf) M n ≃+
      ((ordinaryGlobalSections X).rightDerived n).obj M := by
  let I := InjectiveResolution.of M
  exact I.extAddEquivCohomologyClass.trans <| (homologyAddEquiv _ _ _).symm.trans
    (unitResolutionIso I n).addCommGroupIsoToAddEquiv

private def unitHomMap {X : Scheme.{u}} {K L : CochainComplex X.Modules ℤ} (a : K ⟶ L) :
    CochainComplex.HomComplex ((CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf)) K ⟶
    CochainComplex.HomComplex ((CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf)) L :=
  (unitHomComplexIso K).hom ≫ ((sectionsAb X).mapHomologicalComplex _).map a ≫
    (unitHomComplexIso L).inv

private theorem unitHomMap_cocycle {X : Scheme.{u}} {K L : CochainComplex X.Modules ℤ}
    (a : K ⟶ L) {n : ℤ} (z : Cocycle ((CochainComplex.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf)) K n) :
    (unitHomMap a).f n z.val = (z.postcomp a).val := by
  apply ((HomologicalComplex.eval _ _ n).mapIso (unitHomComplexIso L)).addCommGroupIsoToAddEquiv.injective
  have h : (unitHomMap a).f n ≫ (unitHomComplexIso L).hom.f n =
      (unitHomComplexIso K).hom.f n ≫ ((sectionsAb X).map (a.f n)) := by
    have hc : unitHomMap a ≫ (unitHomComplexIso L).hom =
        (unitHomComplexIso K).hom ≫ ((sectionsAb X).mapHomologicalComplex _).map a := by
      simp [unitHomMap]
    exact congrArg (fun z => ((HomologicalComplex.eval _ _ n).map z)) hc
  rw [show ((HomologicalComplex.eval _ _ n).mapIso (unitHomComplexIso L)).addCommGroupIsoToAddEquiv
    ((unitHomMap a).f n z.val) = ((unitHomComplexIso L).hom.f n) ((unitHomMap a).f n z.val) from rfl,
    ← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply]
  obtain ⟨t, ht⟩ := Cochain.fromSingleMk_surjective z.val n (zero_add n)
  change ((sectionsAb X).map (a.f n)) (unitGlobalSections _ (Cochain.fromSingleEquiv (zero_add n) z.val)) =
    unitGlobalSections _ (Cochain.fromSingleEquiv (zero_add n) (z.val.comp (Cochain.ofHom a) (add_zero n)))
  rw [← ht, ← Cochain.fromSingleMk_postcomp, Cochain.fromSingleEquiv_fromSingleMk,
    Cochain.fromSingleEquiv_fromSingleMk]
  rfl

private theorem unitResolutionIso_natural {X : Scheme.{u}} {M N : X.Modules} (k : M ⟶ N)
    {I : InjectiveResolution M} {J : InjectiveResolution N} (φ : I.Hom J k) (n : ℕ) :
    homologyMap (unitHomMap φ.hom') (n : ℤ) ≫ (unitResolutionIso J n).hom =
      (unitResolutionIso I n).hom ≫
        (forget₂ (ModuleCat (Γ(X, ⊤))) AddCommGrpCat).map (((ordinaryGlobalSections X).rightDerived n).map k) := by
  let G := ordinaryGlobalSections X
  let V := forget₂ (ModuleCat (Γ(X, ⊤))) AddCommGrpCat
  let e := ComplexShape.embeddingUpNat
  let K := homologyFunctor AddCommGrpCat (.up ℤ) (n : ℤ)
  let A := sectionsAb X
  let t := (A.mapHomologicalComplex (.up ℕ)).map φ.hom
  let v := (G.mapHomologicalComplex (.up ℕ)).map φ.hom
  let H := shortComplexFunctor (ModuleCat (Γ(X, ⊤))) (.up ℕ) n
  have h₁ := K.map_commSq (show CommSq (unitHomMap φ.hom') (unitHomComplexIso I.cochainComplex).hom
    (unitHomComplexIso J.cochainComplex).hom ((A.mapHomologicalComplex _).map φ.hom') from
    ⟨by simp [unitHomMap, A]⟩)
  have h₂ := K.map_commSq (show CommSq _ _ _ _ from ⟨ResolvedCap.mapExtendIso_naturality A e φ.hom⟩)
  have h₃ : CommSq (K.map (extendMap t e)) _ _ (homologyMap t n) :=
    ⟨extendHomologyIso_hom_naturality t e (j := n) rfl⟩
  have h₄ := (show CommSq _ _ _ _ from ⟨ShortComplex.mapHomologyIso_hom_naturality (H.map v) V⟩)
  have hφ : I.ι.f 0 ≫ φ.hom.f 0 = k ≫ J.ι.f 0 := by
    simpa only [CochainComplex.single₀_map_f_zero] using φ.ι_f_zero_comp_hom_f_zero
  have h₅ := V.map_commSq (show CommSq _ _ _ _ from
    ⟨(InjectiveResolution.isoRightDerivedObj_inv_naturality k I J φ.hom hφ G n).symm⟩)
  exact (h₁.vert_comp (h₂.vert_comp (h₃.vert_comp (h₄.vert_comp h₅)))).w

/-- The Ext/derived-sections comparison respects every coefficient map, not
just changes along an isomorphism of modules. -/
theorem structureSheafExtGlobalSections_postcomp {X : Scheme.{u}} {M N : X.Modules}
    (k : M ⟶ N) (n : ℕ) (x : Abelian.Ext.{u} (SheafOfModules.unit X.ringCatSheaf) M n) :
    structureSheafExtGlobalSections N n (x.comp (Abelian.Ext.mk₀ k) (add_zero n)) =
      ((ordinaryGlobalSections X).rightDerived n).map k (structureSheafExtGlobalSections M n x) := by
  let I := InjectiveResolution.of M
  let J := InjectiveResolution.of N
  let φ : I.Hom J k := ⟨InjectiveResolution.desc k J I, InjectiveResolution.desc_commutes_zero k J I⟩
  let P := (CochainComplex.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)
  let eI := homologyAddEquiv P I.cochainComplex (n : ℤ)
  let eJ := homologyAddEquiv P J.cochainComplex (n : ℤ)
  let a := unitHomMap φ.hom'
  have h : homologyMap a (n : ℤ) (eI.symm (I.extAddEquivCohomologyClass x)) =
      eJ.symm (J.extAddEquivCohomologyClass (x.comp (Abelian.Ext.mk₀ k) (add_zero n))) := by
    obtain ⟨t, ht, rfl⟩ := I.extMk_surjective x (n+1) rfl
    apply eJ.injective
    rw [AddEquiv.apply_symm_apply, InjectiveResolution.extMk_comp_mk₀ t _ rfl ht φ]
    change eJ (homologyMap a _ (eI.symm (I.extEquivCohomologyClass (I.extMk t _ rfl ht)))) =
      J.extEquivCohomologyClass (J.extMk (t ≫ φ.hom.f n) _ rfl _)
    rw [I.extEquivCohomologyClass_extMk, J.extEquivCohomologyClass_extMk]
    apply homologyHomComplex_map_mk
    have ht' : (t ≫ φ.hom.f n) ≫ (J.cochainComplexXIso n n rfl).inv =
        (t ≫ (I.cochainComplexXIso n n rfl).inv) ≫ φ.hom'.f n := by
      simp [φ.hom'_f n n rfl]
    rw [unitHomMap_cocycle]
    change (Cochain.fromSingleMk (t ≫ (I.cochainComplexXIso n n rfl).inv) (zero_add (n : ℤ))).comp
        (Cochain.ofHom φ.hom') (add_zero (n : ℤ)) =
      Cochain.fromSingleMk ((t ≫ φ.hom.f n) ≫ (J.cochainComplexXIso n n rfl).inv) (zero_add (n : ℤ))
    rw [← Cochain.fromSingleMk_postcomp, ht']
  change (unitResolutionIso J n).hom (eJ.symm (J.extAddEquivCohomologyClass _)) =
    ((ordinaryGlobalSections X).rightDerived n).map k
      ((unitResolutionIso I n).hom (eI.symm (I.extAddEquivCohomologyClass x)))
  rw [← h]
  exact ConcreteCategory.congr_hom (unitResolutionIso_natural k φ n) _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
