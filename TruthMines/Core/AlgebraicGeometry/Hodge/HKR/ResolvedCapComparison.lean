module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapAction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Naturality and exact change of rings for the derived cap action

The action on actual left-derived additive functors is unchanged on replacing
a projective resolution. Along a morphism intertwining native Ext classes
it commutes with the induced maps on the left-derived functor. When an exact
functor preserving projectives comes first, the construction agrees with the
action after that functor and the standard left-derived composite comparison.
-/

public section

noncomputable section

open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedYoneda

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory HomologicalComplex

universe v u v' u' w

/-- Applying an additive functor commutes naturally with extension by zero of complexes. -/
theorem mapExtendIso_naturality
    {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') {K L : HomologicalComplex C c} (f : K ⟶ L) :
    (F.mapHomologicalComplex c').map (extendMap f e) ≫ (mapExtendIso F e L).hom =
      (mapExtendIso F e K).hom ≫ extendMap ((F.mapHomologicalComplex c).map f) e := by
  ext i' : 1
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    change F.map ((extendMap f e).f i') ≫ (mapExtendIso F e L).hom.f i' =
      (mapExtendIso F e K).hom.f i' ≫ (extendMap ((F.mapHomologicalComplex c).map f) e).f i'
    rw [extendMap_f f e hi, mapExtendIso_at F e L hi, mapExtendIso_at F e K hi,
      extendMap_f _ e hi]
    simp only [Functor.map_comp, Functor.mapIso_hom, Functor.mapHomologicalComplex_map_f,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc (L.extendXIso e hi).inv (L.extendXIso e hi).hom,
      Iso.inv_hom_id, F.map_id, Category.id_comp]
  · have hzero := F.map_isZero (K.isZero_extend_X e i' (fun i h => hi ⟨i, h⟩))
    exact hzero.eq_of_src _ _

section ResolvedNaturality

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {X Y : C} {P : ProjectiveResolution X} {Q : ProjectiveResolution Y}

private def resolvedMap {f : X ⟶ Y} (φ : P.Hom Q f) : resolvedObj P ⟶ resolvedObj Q :=
  (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ.hom'

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem resolvedDiagonalIso_natural {f : X ⟶ Y} (φ : P.Hom Q f) :
    Qh.map (resolvedMap φ) ≫ (resolvedDiagonalIso Q).hom =
      (resolvedDiagonalIso P).hom ≫ (DerivedCategory.singleFunctor C 0).map f := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let η := quotientCompQhIso C
  let J := (DerivedCategory.singleFunctorIsoCompQ C 0).symm
  simp only [resolvedDiagonalIso, Iso.trans_hom, resolutionIso, asIso_hom, Category.assoc]
  change (q ⋙ Qh).map φ.hom' ≫ η.hom.app Q.cochainComplex ≫ DerivedCategory.Q.map Q.π' ≫
      J.hom.app Y = η.hom.app P.cochainComplex ≫
        DerivedCategory.Q.map P.π' ≫ J.hom.app X ≫ (DerivedCategory.singleFunctor C 0).map f
  rw [η.hom.naturality_assoc, ← DerivedCategory.Q.map_comp_assoc, φ.hom'_comp_π',
    DerivedCategory.Q.map_comp_assoc]
  exact congrArg (fun u => η.hom.app P.cochainComplex ≫ DerivedCategory.Q.map P.π' ≫ u)
    (J.hom.naturality f)

variable [HasExt.{w} C]

omit [HasExt C] in
private theorem mapQh_shifted_injective (L : HomotopyCategory C (ComplexShape.up ℤ)) (i : ℤ) :
    Function.Injective (fun f : ShiftedHom (resolvedObj P) L i => f.map Qh) := by
  intro x y h
  apply (CochainComplex.IsKProjective.Qh_map_bijective P.cochainComplex _).injective
  exact (cancel_mono ((Qh.commShiftIso i).app L).hom).mp h

set_option backward.isDefEq.respectTransparency false in
private theorem resolvedExt_naturality {f : X ⟶ Y} (φ : P.Hom Q f) {i : ℕ}
    (x : Ext X X i) (y : Ext Y Y i)
    (hxy : x.comp (Ext.mk₀ f) (add_zero i) = (Ext.mk₀ f).comp y (zero_add i)) :
    (resolvedExt P x).comp (ShiftedHom.mk₀ (0 : ℤ) rfl (resolvedMap φ)) (zero_add (i : ℤ)) =
      (ShiftedHom.mk₀ (0 : ℤ) rfl (resolvedMap φ)).comp (resolvedExt Q y) (add_zero (i : ℤ)) := by
  apply mapQh_shifted_injective (P := P)
  dsimp only
  rw [ShiftedHom.map_comp, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    resolvedExt_map, resolvedExt_map]
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
  let e := resolvedDiagonalIso P
  let d := resolvedDiagonalIso Q
  let S := CategoryTheory.shiftFunctor (DerivedCategory C) (i : ℤ)
  let u := Qh.map (resolvedMap φ)
  let a := (DerivedCategory.singleFunctor C 0).map f
  have hnat : u ≫ d.hom = e.hom ≫ a := resolvedDiagonalIso_natural φ
  have hnat' : e.inv ≫ u ≫ d.hom = a := by rw [hnat, Iso.inv_hom_id_assoc]
  have h := congrArg (fun z : Ext X Y i => z.hom) hxy
  have h' : x.hom ≫ S.map a = a ≫ y.hom := by
    simpa only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] using h
  change (e.hom ≫ x.hom ≫ S.map e.inv) ≫ S.map u =
    u ≫ d.hom ≫ y.hom ≫ S.map d.inv
  apply (cancel_mono (S.map d.hom)).mp
  simp only [Category.assoc]
  rw [← S.map_comp u d.hom, ← S.map_comp e.inv, hnat',
    ← S.map_comp d.inv d.hom, Iso.inv_hom_id, S.map_id, Category.comp_id]
  rw [h', ← Category.assoc e.hom a, ← hnat, Category.assoc]

end ResolvedNaturality

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap


namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex

universe u v u' v' w

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]
  [HasDerivedCategory C] {X Y : C} {P : ProjectiveResolution X} {Q : ProjectiveResolution Y}
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

private abbrev shiftedHomologyMap {f : X ⟶ Y} (φ : P.Hom Q f) (n : ℕ) :=
  (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (-(n : ℤ))).map
    ((F.mapHomotopyCategory (ComplexShape.up ℤ)).map (resolvedMap φ))

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory C] in
private theorem shiftedHomologyIsoLeftDerived_naturality {f : X ⟶ Y}
    (φ : P.Hom Q f) (n : ℕ) :
    shiftedHomologyMap F φ n ≫ (shiftedHomologyIsoLeftDerived F Q n).hom =
      (shiftedHomologyIsoLeftDerived F P n).hom ≫ (F.leftDerived n).map f := by
  let c := ComplexShape.up ℤ
  let e := ComplexShape.embeddingDownNat
  let qC := HomotopyCategory.quotient C c
  let qD := HomotopyCategory.quotient D c
  let FH := F.mapHomotopyCategory c
  let FC := F.mapHomologicalComplex c
  let FN := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let H := HomotopyCategory.homologyFunctor D c (-(n : ℤ))
  let K := HomologicalComplex.homologyFunctor D c (-(n : ℤ))
  let L := HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n
  let η := F.mapHomotopyCategoryFactors c
  let θ := HomotopyCategory.homologyFunctorFactors D c (-(n : ℤ))
  let v := FN.map φ.hom
  have ha : H.map (FH.map (qC.map φ.hom')) ≫ H.map (η.hom.app Q.cochainComplex) =
      H.map (η.hom.app P.cochainComplex) ≫ H.map (qD.map (FC.map φ.hom')) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (η.hom.naturality φ.hom')
  have hb : H.map (qD.map (FC.map φ.hom')) ≫ θ.hom.app (FC.obj Q.cochainComplex) =
      θ.hom.app (FC.obj P.cochainComplex) ≫ K.map (FC.map φ.hom') :=
    θ.hom.naturality (FC.map φ.hom')
  have hc : K.map (FC.map φ.hom') ≫ K.map (mapExtendIso F e Q.complex).hom =
      K.map (mapExtendIso F e P.complex).hom ≫ K.map (extendMap v e) := by
    rw [← K.map_comp, ← K.map_comp]
    exact congrArg K.map (mapExtendIso_naturality F e φ.hom)
  have hd : K.map (extendMap v e) ≫
      ((FN.obj Q.complex).extendHomologyIso e (j := n) (j' := -(n : ℤ)) rfl).hom =
    ((FN.obj P.complex).extendHomologyIso e (j := n) (j' := -(n : ℤ)) rfl).hom ≫ L.map v :=
    extendHomologyIso_hom_naturality v e rfl
  have hf : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have he : L.map v ≫ (Q.isoLeftDerivedObj F n).inv =
      (P.isoLeftDerivedObj F n).inv ≫ (F.leftDerived n).map f :=
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q φ.hom hf F n).symm
  simp only [shiftedHomologyIsoLeftDerived, cochainHomologyIsoLeftDerived, shiftedHomologyMap, resolvedMap, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% ha, reassoc_of% hb, reassoc_of% hc, reassoc_of% hd, he]

variable [HasExt.{w} C]

set_option backward.isDefEq.respectTransparency false in
omit [EnoughProjectives C] in
private theorem shiftedHomologyAction_naturality {f : X ⟶ Y} (φ : P.Hom Q f) {i n k : ℕ}
    (h : i + k = n) (x : Ext X X i) (y : Ext Y Y i)
    (hxy : x.comp (Ext.mk₀ f) (add_zero i) = (Ext.mk₀ f).comp y (zero_add i)) :
    shiftedHomologyAction P F x (-(n : ℤ)) (-(k : ℤ)) (by omega) ≫ shiftedHomologyMap F φ k =
      shiftedHomologyMap F φ n ≫ shiftedHomologyAction Q F y (-(n : ℤ)) (-(k : ℤ)) (by omega) := by
  let HF := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let T := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
  have hx := congrArg
    (fun z : ShiftedHom (resolvedObj P) (resolvedObj Q) (i : ℤ) =>
      T.shiftMap (z.map HF) (-(n : ℤ)) (-(k : ℤ)) (by omega))
    (resolvedExt_naturality φ x y hxy)
  rw [ShiftedHom.map_comp, ShiftedHom.map_comp, ShiftedHom.map_mk₀] at hx
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, Functor.shiftMap_comp, Functor.shiftMap_comp'] at hx
  exact hx

set_option backward.isDefEq.respectTransparency false in
/-- The action on left-derived functors is natural along a morphism of
objects intertwining the two native self-Ext classes. -/
theorem derivedAction_naturality {f : X ⟶ Y} (φ : P.Hom Q f) {i n k : ℕ}
    (h : i + k = n) (x : Ext X X i) (y : Ext Y Y i)
    (hxy : x.comp (Ext.mk₀ f) (add_zero i) = (Ext.mk₀ f).comp y (zero_add i)) :
    derivedAction P F x h ≫ (F.leftDerived k).map f =
      (F.leftDerived n).map f ≫ derivedAction Q F y h := by
  let e (l : ℕ) := shiftedHomologyIsoLeftDerived F P l
  let d (l : ℕ) := shiftedHomologyIsoLeftDerived F Q l
  have hk := shiftedHomologyIsoLeftDerived_naturality F φ k
  have hn := shiftedHomologyIsoLeftDerived_naturality F φ n
  have hn' : (F.leftDerived n).map f ≫ (d n).inv =
      (e n).inv ≫ shiftedHomologyMap F φ n := by
    apply (cancel_mono (d n).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hn, Iso.inv_hom_id_assoc]
  have ha := shiftedHomologyAction_naturality F φ h x y hxy
  simp only [derivedAction, Category.assoc]
  rw [← hk, reassoc_of% hn']
  simpa only [Category.assoc] using congrArg (fun g => (e n).inv ≫ g ≫ (d k).hom) ha

/-- The auxiliary projective resolution does not affect the operation. -/
theorem derivedAction_resolutionIndependent {Q : ProjectiveResolution X} {i n k : ℕ}
    (h : i + k = n) (x : Ext X X i) :
    derivedAction P F x h = derivedAction Q F x h := by
  let e : P.Hom Q (𝟙 X) :=
    ⟨ProjectiveResolution.lift (𝟙 X) P Q, by
      rw [ChainComplex.single₀_map_f_zero]
      exact ProjectiveResolution.lift_commutes_zero _ _ _⟩
  have hn := derivedAction_naturality F e h x x (by rw [Ext.comp_mk₀_id, Ext.mk₀_id_comp])
  rw [(F.leftDerived k).map_id X, (F.leftDerived n).map_id X, Category.comp_id, Category.id_comp] at hn
  exact hn

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap


namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory HomologicalComplex

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]
    (L : C ⥤ D) [L.Additive] [L.PreservesProjectiveObjects]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {X : C} (P : ProjectiveResolution X)

private def mappedResolutionCochainIso :
    (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex ≅
      (L.mapProjectiveResolution P).cochainComplex :=
  mapExtendIso L ComplexShape.embeddingDownNat P.complex

set_option backward.isDefEq.respectTransparency false in
private theorem mappedResolutionCochainIso_augment :
    (mappedResolutionCochainIso L P).hom ≫ (L.mapProjectiveResolution P).π' =
      (L.mapHomologicalComplex (ComplexShape.up ℤ)).map P.π' ≫
        (L.mapCochainComplexSingleFunctor 0).hom.app X := by
  apply HomologicalComplex.to_single_hom_ext
  let Q := L.mapProjectiveResolution P
  let c := ComplexShape.up ℤ
  let e := ComplexShape.embeddingDownNat
  let PX := P.cochainComplexXIso 0 0 rfl
  let QX := Q.cochainComplexXIso 0 0 rfl
  change (mappedResolutionCochainIso L P).hom.f 0 ≫ Q.π'.f 0 =
    L.map (P.π'.f 0) ≫ ((L.mapCochainComplexSingleFunctor 0).hom.app X).f 0
  have hmap : (mappedResolutionCochainIso L P).hom.f 0 = L.map PX.hom ≫ QX.inv :=
    mapExtendIso_at L e P.complex (i := 0) (i' := 0) rfl
  have hπ : Q.π.f 0 = L.map (P.π.f 0) := by
    simp only [Q, Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, singleMapHomologicalComplex_hom_app_self]
    let g : P.complex.X 0 ⟶ X := P.π.f 0
    change L.map g ≫ L.map (𝟙 X) ≫ 𝟙 (L.obj X) = L.map g
    have h : L.map (𝟙 X) ≫ 𝟙 (L.obj X) = 𝟙 (L.obj X) := by rw [L.map_id, Category.id_comp]
    exact (congrArg (fun u : L.obj X ⟶ L.obj X => L.map g ≫ u) h).trans
      (Category.comp_id (L.map g))
  rw [hmap, Q.π'_f_zero, P.π'_f_zero, hπ]
  change (L.map PX.hom ≫ QX.inv) ≫ QX.hom ≫ L.map (P.π.f 0) ≫
        (HomologicalComplex.singleObjXSelf c 0 (L.obj X)).inv =
      L.map (PX.hom ≫ P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf c 0 X).inv) ≫
        ((HomologicalComplex.singleMapHomologicalComplex L c 0).hom.app X).f 0
  rw [singleMapHomologicalComplex_hom_app_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  let t := HomologicalComplex.singleObjXSelf c 0 X
  rw [← L.map_comp_assoc t.inv t.hom, t.inv_hom_id, L.map_id, Category.id_comp]

variable [HasDerivedCategory C] [HasDerivedCategory D]

private def resolvedExactIso :
    (L.mapHomotopyCategory (ComplexShape.up ℤ)).obj (resolvedObj P) ≅
      resolvedObj (L.mapProjectiveResolution P) :=
  (L.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app P.cochainComplex ≪≫
    (HomotopyCategory.quotient D (ComplexShape.up ℤ)).mapIso (mappedResolutionCochainIso L P)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap


namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory HomologicalComplex

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]
    (L : C ⥤ D) [L.Additive] [L.PreservesProjectiveObjects]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {X : C} (P : ProjectiveResolution X)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem resolvedExactIso_augmentation :
    L.mapDerivedCategory.map (resolvedDiagonalIso P).hom ≫
        (L.mapDerivedCategorySingleFunctor 0).hom.app X =
      L.mapDerivedCategoryFactorsh.hom.app (resolvedObj P) ≫
        Qh.map (resolvedExactIso L P).hom ≫
        (resolvedDiagonalIso (L.mapProjectiveResolution P)).hom := by
  let e := mappedResolutionCochainIso L P
  let P' := L.mapProjectiveResolution P
  let c := ComplexShape.up ℤ
  let qD := HomotopyCategory.quotient D c
  let σ := L.mapDerivedCategoryFactors
  let η := quotientCompQhIso C
  let η' := quotientCompQhIso D
  let τ := L.mapHomotopyCategoryFactors c
  let ι := (DerivedCategory.singleFunctorIsoCompQ C 0).symm
  let ι' := (DerivedCategory.singleFunctorIsoCompQ D 0).symm
  let U := L.mapDerivedCategory
  let J := (L.mapDerivedCategorySingleFunctor 0)
  let a := P.cochainComplex
  let a' := P'.cochainComplex
  have hA : U.map (ι.hom.app X) ≫ J.hom.app X =
      σ.hom.app ((CochainComplex.singleFunctor C 0).obj X) ≫
        DerivedCategory.Q.map ((L.mapCochainComplexSingleFunctor 0).hom.app X) ≫
        ι'.hom.app (L.obj X) := by
    simp [ι, ι', J, U, Functor.mapDerivedCategorySingleFunctor, Functor.mapCochainComplexSingleFunctor,
      Functor.associator, ← Functor.map_comp_assoc, σ]
  have hB : η'.inv.app ((L.mapHomologicalComplex c).obj a) ≫
      Qh.map (qD.map e.hom) ≫ η'.hom.app a' = DerivedCategory.Q.map e.hom := by
    rw [show Qh.map (qD.map e.hom) ≫ η'.hom.app a' = η'.hom.app _ ≫
        DerivedCategory.Q.map e.hom from η'.hom.naturality e.hom, Iso.inv_hom_id_app_assoc]
  simp only [resolvedDiagonalIso, resolvedExactIso, resolutionIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, asIso_hom, Functor.map_comp, Category.assoc, resolvedObj,
    L.mapDerivedCategoryFactorsh_hom_app]
  change U.map (η.hom.app a) ≫ U.map (DerivedCategory.Q.map P.π') ≫ U.map (ι.hom.app X) ≫
        J.hom.app X =
    U.map (η.hom.app a) ≫ σ.hom.app a ≫ η'.inv.app ((L.mapHomologicalComplex c).obj a) ≫
      Qh.map (τ.inv.app a) ≫ Qh.map (τ.hom.app a) ≫
        Qh.map (qD.map e.hom) ≫ η'.hom.app a' ≫
          DerivedCategory.Q.map P'.π' ≫ ι'.hom.app (L.obj X)
  let V : HomotopyCategory D c ⥤ DerivedCategory D := Qh
  have ht : V.map (τ.inv.app a) ≫ V.map (τ.hom.app a) =
      𝟙 (V.obj ((L.mapHomologicalComplex c ⋙ qD).obj a)) := by
    rw [← V.map_comp, Iso.inv_hom_id_app, V.map_id]
  rw [hA, L.mapDerivedCategoryFactors_hom_naturality_assoc,
    reassoc_of% ht, Category.id_comp, reassoc_of% hB,
    ← DerivedCategory.Q.map_comp_assoc, ← mappedResolutionCochainIso_augment L P,
    Functor.map_comp, Category.assoc]

private theorem shiftedTransport_map
    {J K : Type*} [Category J] [Category K] [HasShift J ℤ] [HasShift K ℤ]
    (G : J ⥤ K) [G.CommShift ℤ] {A B A' B' : J} (e : A ≅ A') (d : B ≅ B') {i : ℤ}
    (f : ShiftedHom A B i) :
    (ResolvedYoneda.shiftedTransport e d f).map G =
      ResolvedYoneda.shiftedTransport (G.mapIso e) (G.mapIso d) (f.map G) := by
  simp only [ResolvedYoneda.shiftedTransport, ShiftedHom.map, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc, G.commShiftIso_hom_naturality]

private theorem shiftedTransport_trans {J : Type*} [Category J] [HasShift J ℤ]
    {A B C : J} (e : A ≅ B) (d : B ≅ C) {i : ℤ} (f : ShiftedHom A A i) :
    ResolvedYoneda.shiftedTransport d d (ResolvedYoneda.shiftedTransport e e f) =
      ResolvedYoneda.shiftedTransport (e ≪≫ d) (e ≪≫ d) f := by
  simp only [ResolvedYoneda.shiftedTransport, Iso.trans_inv, Iso.trans_hom,
    Functor.map_comp, Category.assoc]

variable [HasExt.{w} C] [HasExt.{w'} D]

set_option backward.isDefEq.respectTransparency false in
private theorem resolvedExt_exact {i : ℕ} (x : Ext X X i) :
    ResolvedYoneda.shiftedTransport (resolvedExactIso L P) (resolvedExactIso L P)
        ((resolvedExt P x).map (L.mapHomotopyCategory (ComplexShape.up ℤ))) =
      resolvedExt (L.mapProjectiveResolution P) (x.mapExactFunctor L) := by
  let P' := L.mapProjectiveResolution P
  apply (shiftedQhEquiv P' i).injective
  simp only [shiftedQhEquiv_apply]
  rw [shiftedTransport_map, ← ShiftedHom.comp_map]
  let H := L.mapHomotopyCategory (ComplexShape.up ℤ)
  let Df := L.mapDerivedCategory
  let e := resolvedDiagonalIso P
  let d := resolvedDiagonalIso P'
  let a := Df.mapIso e
  let b := (L.mapDerivedCategorySingleFunctor 0).app X
  let η := L.mapDerivedCategoryFactorsh.app (resolvedObj P)
  let q := Qh.mapIso (resolvedExactIso L P)
  have hT : a.hom ≫ b.hom = η.hom ≫ q.hom ≫ d.hom :=
    resolvedExactIso_augmentation L P
  have hf : (resolvedExt P x).map (H ⋙ Qh) =
      ResolvedYoneda.shiftedTransport η η ((resolvedExt P x).map (Qh ⋙ Df)) := by
    have h := ShiftedHom.map_naturality_1 (resolvedExt P x) L.mapDerivedCategoryFactorsh
    simpa only [ResolvedYoneda.shiftedTransport, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp,
      η, H, Df, Iso.app_inv, Iso.app_hom, Category.assoc] using h.symm
  have hx : (resolvedExt P x).map (Qh ⋙ Df) =
      ResolvedYoneda.shiftedTransport a.symm a.symm (x.hom.map Df) := by
    rw [ShiftedHom.comp_map, resolvedExt_map]
    change (ResolvedYoneda.shiftedTransport e.symm e.symm x.hom).map Df = _
    exact shiftedTransport_map Df e.symm e.symm x.hom
  have hy : (resolvedExt P' (x.mapExactFunctor L)).map Qh =
      ResolvedYoneda.shiftedTransport d.symm d.symm
        (ResolvedYoneda.shiftedTransport b b (x.hom.map Df)) := by
    rw [resolvedExt_map, Ext.mapExactFunctor_hom]
    rfl
  have hab : a.symm ≪≫ η ≪≫ q = b ≪≫ d.symm := by
    apply Iso.ext
    apply (cancel_mono d.hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hT, Iso.inv_hom_id_assoc]
  change ResolvedYoneda.shiftedTransport q q ((resolvedExt P x).map (H ⋙ Qh)) = _
  rw [hf, hx, hy, shiftedTransport_trans, shiftedTransport_trans, shiftedTransport_trans, hab]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory HomologicalComplex

section ExactComposite

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
    (L : C ⥤ D) (F : D ⥤ E) (G : C ⥤ E) [L.Additive] [F.Additive] [G.Additive]

private abbrev complexCompIso (e : L ⋙ F ≅ G) :=
  Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)

private abbrev homotopyCompIso (e : L ⋙ F ≅ G) :=
  Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyCompIso_commShift (e : L ⋙ F ≅ G) :
    NatTrans.CommShift (homotopyCompIso L F G e).hom ℤ := by
  let c := ComplexShape.up ℤ
  let qC := HomotopyCategory.quotient C c
  let qD := HomotopyCategory.quotient D c
  let qE := HomotopyCategory.quotient E c
  let LC := L.mapHomologicalComplex c
  let FC := F.mapHomologicalComplex c
  let GC := G.mapHomologicalComplex c
  let LH := L.mapHomotopyCategory c
  let FH := F.mapHomotopyCategory c
  let GH := G.mapHomotopyCategory c
  let A := L.mapHomotopyCategoryFactors c
  let B := F.mapHomotopyCategoryFactors c
  let C' := G.mapHomotopyCategoryFactors c
  let R := complexCompIso L F G e
  let S := homotopyCompIso L F G e
  have h : Functor.whiskerLeft qC S.hom =
      (Functor.associator qC LH FH).inv ≫
      Functor.whiskerRight A.hom FH ≫
      (Functor.associator LC qD FH).hom ≫
      Functor.whiskerLeft LC B.hom ≫
      (Functor.associator LC FC qE).inv ≫
      Functor.whiskerRight R.hom qE ≫ C'.inv := by
    ext K
    simp [S, R, A, B, C', qC, c, LC, FC, qE,
      complexCompIso, Functor.mapHomotopyCategoryCompIso, Functor.mapHomotopyCategoryFactors,
      Quotient.natIsoLift, Quotient.natTransLift]
    let Y := qD.obj (LC.obj K)
    let t := qE.map (R.hom.app K)
    change t = 𝟙 (FH.obj Y) ≫ FH.map (𝟙 Y) ≫ 𝟙 (FH.obj Y) ≫ 𝟙 (FH.obj Y) ≫ t
    have ht : 𝟙 (FH.obj Y) ≫ FH.map (𝟙 Y) ≫ 𝟙 (FH.obj Y) ≫ 𝟙 (FH.obj Y) ≫ t = t := by
      simp only [FH.map_id, Category.id_comp]
    exact ht.symm
  have hc : NatTrans.CommShift (Functor.whiskerLeft qC S.hom) ℤ := by
    rw [h]
    infer_instance
  let : NatTrans.CommShift (Functor.whiskerLeft qC S.hom) ℤ := hc
  constructor
  intro a
  ext X
  obtain ⟨K⟩ := X
  let k := (qC.commShiftIso a).hom.app K
  have hh := (Functor.whiskerLeft qC S.hom).shift_app_comm a K
  change ((LH ⋙ FH).commShiftIso a).hom.app (qC.obj K) ≫
      (S.hom.app (qC.obj K))⟦a⟧' =
    S.hom.app ((qC.obj K)⟦a⟧) ≫ (GH.commShiftIso a).hom.app (qC.obj K)
  apply (cancel_epi ((LH ⋙ FH).map k)).mp
  have hkn : (LH ⋙ FH).map k ≫ S.hom.app ((qC.obj K)⟦a⟧) =
      S.hom.app (qC.obj (K⟦a⟧)) ≫ GH.map k := S.hom.naturality k
  rw [← Category.assoc ((LH ⋙ FH).map k) (S.hom.app ((qC.obj K)⟦a⟧)),
    hkn, Category.assoc]
  simpa only [k, Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc] using hh

variable [L.PreservesProjectiveObjects] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {X : C} (P : ProjectiveResolution X)

private def resolvedCompositeIso (e : L ⋙ F ≅ G) :
    (G.mapHomotopyCategory (ComplexShape.up ℤ)).obj (resolvedObj P) ≅
      (F.mapHomotopyCategory (ComplexShape.up ℤ)).obj (resolvedObj (L.mapProjectiveResolution P)) :=
  (homotopyCompIso L F G e).symm.app (resolvedObj P) ≪≫
    (F.mapHomotopyCategory (ComplexShape.up ℤ)).mapIso (resolvedExactIso L P)

variable [HasExt C] [HasExt D]

set_option backward.isDefEq.respectTransparency false in
private theorem resolvedExt_composite {i : ℕ} (e : L ⋙ F ≅ G) (x : Ext X X i) :
    ResolvedYoneda.shiftedTransport (resolvedCompositeIso L F G P e) (resolvedCompositeIso L F G P e)
        ((resolvedExt P x).map (G.mapHomotopyCategory (ComplexShape.up ℤ))) =
      (resolvedExt (L.mapProjectiveResolution P) (x.mapExactFunctor L)).map
        (F.mapHomotopyCategory (ComplexShape.up ℤ)) := by
  let T := homotopyCompIso L F G e
  let : NatTrans.CommShift T.hom ℤ := homotopyCompIso_commShift L F G e
  let FH := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let LH := L.mapHomotopyCategory (ComplexShape.up ℤ)
  let GH := G.mapHomotopyCategory (ComplexShape.up ℤ)
  let q := resolvedExactIso L P
  let h := resolvedExt P x
  have hh : ResolvedYoneda.shiftedTransport
      (T.symm.app (resolvedObj P)) (T.symm.app (resolvedObj P)) (h.map GH) =
        h.map (LH ⋙ FH) := by
    have t := ShiftedHom.map_naturality_2 h T
    simpa only [ResolvedYoneda.shiftedTransport, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp,
      Iso.app_hom, Iso.symm_hom, Iso.symm_inv, Iso.app_inv, Category.assoc, T, GH, LH, FH] using t
  change ResolvedYoneda.shiftedTransport
    (T.symm.app (resolvedObj P) ≪≫ FH.mapIso q) (T.symm.app (resolvedObj P) ≪≫ FH.mapIso q)
      (h.map GH) = _
  rw [← shiftedTransport_trans, hh, ShiftedHom.comp_map, ← shiftedTransport_map, resolvedExt_exact]

end ExactComposite

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap


namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex

section CompositeHomology

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
    (L : C ⥤ D) (F : D ⥤ E) (G : C ⥤ E) [L.Additive] [F.Additive] [G.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- The map comparing extension of complexes with additive functors is
coherent with composing the functors. -/
theorem mapExtendIso_composite (e : L ⋙ F ≅ G)
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (j : c.Embedding c') (K : HomologicalComplex C c) :
    (Functor.mapHomologicalComplexCompIso e c').inv.app (K.extend j) ≫
        (F.mapHomologicalComplex c').map (mapExtendIso L j K).hom ≫
        (mapExtendIso F j ((L.mapHomologicalComplex c).obj K)).hom =
      (mapExtendIso G j K).hom ≫ extendMap ((Functor.mapHomologicalComplexCompIso e c).inv.app K) j := by
  ext l : 1
  by_cases hl : ∃ k, j.f k = l
  · obtain ⟨k, hl⟩ := hl
    let a := K.extendXIso j hl
    let b := ((L.mapHomologicalComplex c).obj K).extendXIso j hl
    let d := ((F.mapHomologicalComplex c).obj ((L.mapHomologicalComplex c).obj K)).extendXIso j hl
    let u := ((G.mapHomologicalComplex c).obj K).extendXIso j hl
    let x := (Functor.mapHomologicalComplexCompIso e c).inv.app K
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    rw [mapExtendIso_at L j K hl, mapExtendIso_at F j _ hl, mapExtendIso_at G j K hl,
      HomologicalComplex.extendMap_f x j hl]
    change e.inv.app ((K.extend j).X l) ≫ F.map (L.map a.hom ≫ b.inv) ≫
      (F.map b.hom ≫ d.inv) =
      (G.map a.hom ≫ u.inv) ≫ u.hom ≫ e.inv.app (K.X k) ≫ d.inv
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc b.inv b.hom, b.inv_hom_id, F.map_id, Category.id_comp]
    exact (CategoryTheory.NatTrans.naturality_assoc e.inv a.hom d.inv).symm
  · have hzero := G.map_isZero (K.isZero_extend_X j l (fun i h => hl ⟨i, h⟩))
    exact hzero.eq_of_src _ _

variable [L.PreservesProjectiveObjects] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [EnoughProjectives C] [EnoughProjectives D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {X : C} (P : ProjectiveResolution X)

/-- The comparison of actual left-derived objects across an exact first
functor preserving projectives, computed on any projective resolution. -/
@[expose] def exactCompositeLeftDerivedIso (e : L ⋙ F ≅ G) (n : ℕ) :
    (G.leftDerived n).obj X ≅ (F.leftDerived n).obj (L.obj X) :=
  P.isoLeftDerivedObj G n ≪≫
    (HomologicalComplex.homologyFunctor E (ComplexShape.down ℕ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℕ)).symm.app P.complex) ≪≫
    ((L.mapProjectiveResolution P).isoLeftDerivedObj F n).symm

set_option backward.isDefEq.respectTransparency false in
omit [EnoughProjectives C] [EnoughProjectives D] [HasDerivedCategory C] [HasDerivedCategory D] in
private theorem resolvedCompositeIso_hom {e : L ⋙ F ≅ G} :
    (resolvedCompositeIso L F G P e).hom =
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).inv.app P.cochainComplex ≫
          (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappedResolutionCochainIso L P).hom) := by
  let c := ComplexShape.up ℤ
  let qC := HomotopyCategory.quotient C c
  let qD := HomotopyCategory.quotient D c
  let qE := HomotopyCategory.quotient E c
  let FH := F.mapHomotopyCategory c
  let a := P.cochainComplex
  let η := L.mapHomotopyCategoryFactors c
  have hi : (homotopyCompIso L F G e).inv.app (qC.obj a) =
      qE.map ((Functor.mapHomologicalComplexCompIso e c).inv.app a) := rfl
  simp only [resolvedCompositeIso, resolvedExactIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, resolvedObj]
  rw [hi, L.mapHomotopyCategoryFactors_hom_app, F.mapHomotopyCategory_map]
  let Y := qD.obj ((L.mapHomologicalComplex c).obj a)
  let u := qE.map ((Functor.mapHomologicalComplexCompIso e c).inv.app a)
  let v := qE.map ((F.mapHomologicalComplex c).map (mappedResolutionCochainIso L P).hom)
  change u ≫ FH.map (𝟙 Y) ≫ v = u ≫ v
  have hz : FH.map (𝟙 Y) ≫ v = v := by rw [FH.map_id, Category.id_comp]
  exact congrArg (fun z => u ≫ z) hz

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory C] [HasDerivedCategory D] in
private theorem exactCompositeHomology_frame (e : L ⋙ F ≅ G) (n : ℕ) :
    (shiftedHomologyIsoLeftDerived G P n).hom ≫ (exactCompositeLeftDerivedIso L F G P e n).hom =
      (HomotopyCategory.homologyFunctor E (ComplexShape.up ℤ) (-(n : ℤ))).map
        (resolvedCompositeIso L F G P e).hom ≫
        (shiftedHomologyIsoLeftDerived F (L.mapProjectiveResolution P) n).hom := by
  let c := ComplexShape.up ℤ
  let j := ComplexShape.embeddingDownNat
  let K := P.complex
  let P' := L.mapProjectiveResolution P
  let Z := (Functor.mapHomologicalComplexCompIso e c).inv.app P.cochainComplex ≫
    (F.mapHomologicalComplex c).map (mappedResolutionCochainIso L P).hom
  let w := (Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℕ)).inv.app K
  let Gn := G.mapHomologicalComplex (ComplexShape.down ℕ)
  let Fn := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let Gh := G.mapHomologicalComplex c
  let Fh := F.mapHomologicalComplex c
  let H := HomotopyCategory.homologyFunctor E c (-(n : ℤ))
  let Hc := HomologicalComplex.homologyFunctor E c (-(n : ℤ))
  let Hn := HomologicalComplex.homologyFunctor E (ComplexShape.down ℕ) n
  let qE := HomotopyCategory.quotient E c
  let η := HomotopyCategory.homologyFunctorFactors E c (-(n : ℤ))
  let p := mapExtendIso G j K
  let q := mapExtendIso F j P'.complex
  let t := (Gn.obj K).extendHomologyIso j (j := n) (j' := -(n : ℤ)) rfl
  let u := (Fn.obj P'.complex).extendHomologyIso j (j := n) (j' := -(n : ℤ)) rfl
  have hext : Z ≫ q.hom = p.hom ≫ extendMap w j := by
    exact (Category.assoc
      ((Functor.mapHomologicalComplexCompIso e c).inv.app (K.extend j))
      (Fh.map (mapExtendIso L j K).hom) q.hom).trans (mapExtendIso_composite L F G e j K)
  have hnat : H.map (qE.map Z) ≫ η.hom.app (Fh.obj P'.cochainComplex) =
      η.hom.app (Gh.obj P.cochainComplex) ≫ Hc.map Z :=
    η.hom.naturality Z
  have hH : Hc.map Z ≫ Hc.map q.hom = Hc.map p.hom ≫ Hc.map (extendMap w j) := by
    rw [← Hc.map_comp, ← Hc.map_comp, hext]
  have hn : Hc.map (extendMap w j) ≫ u.hom = t.hom ≫ Hn.map w :=
    extendHomologyIso_hom_naturality w j rfl
  have hG : H.map ((G.mapHomotopyCategoryFactors c).hom.app P.cochainComplex) ≫
      η.hom.app (Gh.obj P.cochainComplex) = η.hom.app (Gh.obj P.cochainComplex) := by
    let t := η.hom.app (Gh.obj P.cochainComplex)
    have ht := (congrArg H.map (G.mapHomotopyCategoryFactors_hom_app P.cochainComplex)).trans
      (H.map_id _)
    exact (congrArg (fun f => f ≫ t) ht).trans (Category.id_comp t)
  have hF : H.map ((F.mapHomotopyCategoryFactors c).hom.app P'.cochainComplex) ≫
      η.hom.app (Fh.obj P'.cochainComplex) = η.hom.app (Fh.obj P'.cochainComplex) := by
    let t := η.hom.app (Fh.obj P'.cochainComplex)
    have ht := (congrArg H.map (F.mapHomotopyCategoryFactors_hom_app P'.cochainComplex)).trans
      (H.map_id _)
    exact (congrArg (fun f => f ≫ t) ht).trans (Category.id_comp t)

  simp only [shiftedHomologyIsoLeftDerived, cochainHomologyIsoLeftDerived, exactCompositeLeftDerivedIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  change H.map ((G.mapHomotopyCategoryFactors c).hom.app P.cochainComplex) ≫
      η.hom.app (Gh.obj P.cochainComplex) ≫ Hc.map p.hom ≫ t.hom ≫ Hn.map w ≫
        (P'.isoLeftDerivedObj F n).inv =
    H.map (resolvedCompositeIso L F G P e).hom ≫
        H.map ((F.mapHomotopyCategoryFactors c).hom.app P'.cochainComplex) ≫
        η.hom.app (Fh.obj P'.cochainComplex) ≫ Hc.map q.hom ≫ u.hom ≫
          (P'.isoLeftDerivedObj F n).inv
  rw [reassoc_of% hG, reassoc_of% hF, resolvedCompositeIso_hom,
    reassoc_of% hnat, reassoc_of% hH, reassoc_of% hn]

end CompositeHomology

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap


namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex

private theorem shiftMap_transport
    {C D : Type*} [Category C] [Category D] [HasShift C ℤ]
    (T : C ⥤ D) [T.ShiftSequence ℤ] {X Y : C} (e : X ≅ Y)
    {i : ℤ} (x : ShiftedHom X X i) (a b : ℤ) (h : i + a = b) :
    T.shiftMap x a b h ≫ (T.shift b).map e.hom =
      (T.shift a).map e.hom ≫ T.shiftMap (ResolvedYoneda.shiftedTransport e e x) a b h := by
  unfold ResolvedYoneda.shiftedTransport
  rw [Functor.shiftMap_comp', Functor.shiftMap_comp, ← Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, (T.shift a).map_id X, Category.id_comp]

section ExactAction

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
    (L : C ⥤ D) (F : D ⥤ E) (G : C ⥤ E) [L.Additive] [F.Additive] [G.Additive]
    [L.PreservesProjectiveObjects] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [EnoughProjectives C] [EnoughProjectives D] [HasDerivedCategory C] [HasDerivedCategory D]
    [HasExt C] [HasExt D] {X : C} (P : ProjectiveResolution X)

set_option backward.isDefEq.respectTransparency false in
/-- Applying a derived composite across an exact, projective-preserving
first functor preserves the native degree-lowering self-Ext operation. -/
theorem derivedAction_exactComposite (e : L ⋙ F ≅ G) {i n k : ℕ}
    (x : Ext X X i) (h : i + k = n) :
    derivedAction P G x h ≫ (exactCompositeLeftDerivedIso L F G P e k).hom =
      (exactCompositeLeftDerivedIso L F G P e n).hom ≫
        derivedAction (L.mapProjectiveResolution P) F (x.mapExactFunctor L) h := by
  let Q := L.mapProjectiveResolution P
  let I (m : ℕ) := shiftedHomologyIsoLeftDerived G P m
  let J (m : ℕ) := shiftedHomologyIsoLeftDerived F Q m
  let B (m : ℕ) := exactCompositeLeftDerivedIso L F G P e m
  let C' := resolvedCompositeIso L F G P e
  let H (m : ℕ) := HomotopyCategory.homologyFunctor E (ComplexShape.up ℤ) (-(m : ℤ))
  let M (m : ℕ) := (H m).map C'.hom
  have hf (m : ℕ) : (I m).hom ≫ (B m).hom = M m ≫ (J m).hom :=
    exactCompositeHomology_frame L F G P e m
  have hn : (B n).hom ≫ (J n).inv = (I n).inv ≫ M n := by
    apply (cancel_mono (J n).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hf, Iso.inv_hom_id_assoc]
  have ha :
      shiftedHomologyAction P G x (-(n : ℤ)) (-(k : ℤ)) (by omega) ≫ M k =
        M n ≫ shiftedHomologyAction Q F (x.mapExactFunctor L) (-(n : ℤ)) (-(k : ℤ)) (by omega) := by
    let T := HomotopyCategory.homologyFunctor E (ComplexShape.up ℤ) 0
    have ht := shiftMap_transport T C'
      ((resolvedExt P x).map (G.mapHomotopyCategory (ComplexShape.up ℤ)))
      (-(n : ℤ)) (-(k : ℤ)) (by omega)
    rw [resolvedExt_composite L F G P e x] at ht
    exact ht
  simp only [derivedAction, Category.assoc]
  rw [hf k, reassoc_of% hn]
  simpa only [Category.assoc] using congrArg (fun z => (I n).inv ≫ z ≫ (J k).hom) ha

end ExactAction

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap
