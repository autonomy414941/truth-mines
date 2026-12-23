module

public import TruthMines.Core.Geometry.Hodge.HKR.ResolvedYoneda
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import TruthMines.Core.Geometry.Hodge.HKR.ZeroDifferentialHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Self-Ext acts on left-derived additive functors

The cap operation uses the genuine shifted morphism on a projective
resolution: K-projectivity identifies this homotopy morphism with the
native derived extension. Apply the additive functor on the homotopy
category and take shifted homology. The augmentation identifies the
result with the actual left-derived functor of the original object.
Composition is derived Yoneda composition. If the mapped differential
vanishes, the operation is computed by the ordinary shifted component.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian
open DerivedCategory TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedYoneda
open CochainComplex HomComplex

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory C] {X : C} (P : ProjectiveResolution X)

/-- The projective resolution in the genuine homotopy category. -/
abbrev resolvedObj := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj P.cochainComplex

/-- The augmentation of the resolution in the derived category. -/
@[expose] def resolvedDiagonalIso :
    Qh.obj (resolvedObj P) ≅ (DerivedCategory.singleFunctor C 0).obj X :=
  (quotientCompQhIso C).app P.cochainComplex ≪≫ resolutionIso P

/-- The comparison from the genuine shifted endomorphisms of the homotopy
resolution to the corresponding derived-category endomorphisms. -/
def shiftedQhEquiv (i : ℕ) :
    ShiftedHom (resolvedObj P) (resolvedObj P) (i : ℤ) ≃
      ShiftedHom (Qh.obj (resolvedObj P)) (Qh.obj (resolvedObj P)) (i : ℤ) :=
  (Equiv.ofBijective (Qh.map :
    (resolvedObj P ⟶ (resolvedObj P)⟦(i : ℤ)⟧) → _)
      (CochainComplex.IsKProjective.Qh_map_bijective P.cochainComplex _)).trans
    (Iso.homCongr (Iso.refl (Qh.obj (resolvedObj P))) ((Qh.commShiftIso (i : ℤ)).app (resolvedObj P)))

/-- The comparison sends a shifted map to its localization. -/
theorem shiftedQhEquiv_apply (i : ℕ)
    (f : ShiftedHom (resolvedObj P) (resolvedObj P) (i : ℤ)) :
    shiftedQhEquiv P i f = f.map Qh := by
  simp [shiftedQhEquiv, ShiftedHom.map, Iso.homCongr]

variable [HasExt.{w} C]

/-- A class in native Ext, represented as a morphism in the homotopy category,
not by an extra choice of a chain representative. -/
def resolvedExt {i : ℕ} (x : Ext X X i) :
    ShiftedHom (resolvedObj P) (resolvedObj P) (i : ℤ) :=
  (shiftedQhEquiv P i).symm
    ((resolvedDiagonalIso P).hom ≫ x.hom ≫ (resolvedDiagonalIso P).inv⟦(i : ℤ)⟧')

/-- The derived image of the resolved Ext class, via augmentation. -/
theorem resolvedExt_map {i : ℕ} (x : Ext X X i) :
    (resolvedExt P x).map Qh =
      (resolvedDiagonalIso P).hom ≫ x.hom ≫ (resolvedDiagonalIso P).inv⟦(i : ℤ)⟧' := by
  rw [← shiftedQhEquiv_apply, resolvedExt, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A specified closed endomorphism computes the corresponding resolved Ext
action, independent of how the comparison inverse is implemented. -/
private theorem resolvedExt_nativeClass {i : ℕ} (x : Cocycle P.cochainComplex P.cochainComplex i) :
    resolvedExt P (nativeClass P x) =
      ShiftedHom.map (Cocycle.equivHomShift.symm x) (HomotopyCategory.quotient C (ComplexShape.up ℤ)) := by
  apply (shiftedQhEquiv P i).injective
  simp only [shiftedQhEquiv_apply, resolvedExt_map, nativeClass_hom, shiftedTransport,
    resolvedDiagonalIso, Iso.trans_hom, Iso.trans_inv, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc]
  let S := CategoryTheory.shiftFunctor (DerivedCategory C) (i : ℤ)
  have he : S.map (resolutionIso P).hom ≫ S.map (resolutionIso P).inv =
      𝟙 (S.obj (Q.obj P.cochainComplex)) := by
    rw [← S.map_comp, Iso.hom_inv_id, S.map_id]
  rw [← Category.assoc (S.map (resolutionIso P).hom) (S.map (resolutionIso P).inv),
    he, Category.id_comp]
  have hn := ShiftedHom.map_naturality_2
    (Cocycle.equivHomShift.symm x) (quotientCompQhIso C)
  simpa only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.comp_map, Category.assoc,
    Iso.app_hom, Iso.app_inv, Functor.comp_obj, resolvedObj] using hn

set_option backward.isDefEq.respectTransparency false in
private theorem resolvedExt_injective (i : ℕ) : Function.Injective (resolvedExt P (i := i)) := by
  intro x y h
  apply Ext.ext
  have he := congrArg (fun f => ShiftedHom.map f Qh) h
  simp only [resolvedExt_map] at he
  have hh := (cancel_epi (resolvedDiagonalIso P).hom).mp he
  exact (cancel_mono ((resolvedDiagonalIso P).inv⟦(i : ℤ)⟧')).mp hh

set_option backward.isDefEq.respectTransparency false in
/-- Every native self-Ext class has a closed endomorphism representative
on the actual projective resolution, as a consequence of K-projectivity. -/
theorem exists_nativeCocycle {i : ℕ} (x : Ext X X i) :
    ∃ f : Cocycle P.cochainComplex P.cochainComplex i, nativeClass P f = x := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let K := P.cochainComplex
  let u : q.obj K ⟶ q.obj (K⟦(i : ℤ)⟧) :=
    resolvedExt P x ≫ ((q.commShiftIso (i : ℤ)).app K).inv
  obtain ⟨z, hz⟩ := (CohomologyClass.toHom_bijective K K (i : ℤ)).surjective u
  obtain ⟨f, rfl⟩ := z.mk_surjective
  refine ⟨f, resolvedExt_injective P i ?_⟩
  rw [resolvedExt_nativeClass, ShiftedHom.map, ← CohomologyClass.toHom_mk, hz]
  simp [u, q, K]

set_option backward.isDefEq.respectTransparency false in
/-- Composition of the resolved maps is the actual Yoneda product. -/
private theorem resolvedExt_comp {i j k : ℕ} (x : Ext X X i) (y : Ext X X j) (h : i + j = k) :
    resolvedExt P (x.comp y h) =
      (resolvedExt P x).comp (resolvedExt P y)
        (show (j : ℤ) + (i : ℤ) = (k : ℤ) by omega) := by
  apply (shiftedQhEquiv P k).injective
  simp only [shiftedQhEquiv_apply, resolvedExt_map, ShiftedHom.map_comp, Ext.comp_hom]
  let e := (resolvedDiagonalIso P).symm
  exact (shiftedTransport_comp e e e x.hom y.hom
    (show (j : ℤ) + (i : ℤ) = (k : ℤ) by omega)).symm

private theorem resolvedExt_add {i : ℕ} (x y : Ext X X i) :
    resolvedExt P (x + y) = resolvedExt P x + resolvedExt P y := by
  apply (shiftedQhEquiv P i).injective
  simp only [shiftedQhEquiv_apply, ShiftedHom.map_add, resolvedExt_map, Ext.add_hom,
    Preadditive.comp_add, Preadditive.add_comp]

section ShiftMap

variable {G B M : Type*} [Category G] [Category B] [AddMonoid M] [HasShift G M]
    (T : G ⥤ B) [T.ShiftSequence M]

private theorem shiftMap_full_comp {K L H : G} {i j k : M}
    (x : ShiftedHom K L i) (y : ShiftedHom L H j) (h : j + i = k)
    (a b c : M) (hx : i + a = b) (hy : j + b = c) :
    T.shiftMap x a b hx ≫ T.shiftMap y b c hy =
      T.shiftMap (x.comp y h) a c (by rw [← h, ← hy, ← hx, add_assoc]) := by
  change (((T.shift a).map x ≫ (T.shiftIso i a b hx).hom.app L) ≫
      T.shiftMap y b c hy) = _
  rw [Category.assoc, T.shiftIso_hom_app_comp_shiftMap y i k h a b c hx hy]
  simp [Functor.shiftMap, ShiftedHom.comp, Functor.map_comp, Category.assoc]

end ShiftMap

variable {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) [F.Additive]

/-- Applying an additive functor on the homotopy category and taking shifted
homology makes the underlying action before any smooth HKR comparison. -/
@[expose] def shiftedHomologyAction {i : ℕ} (x : Ext X X i) (a b : ℤ) (h : (i : ℤ) + a = b) :
    (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) a).obj
      ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj (resolvedObj P)) ⟶
    (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) b).obj
      ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj (resolvedObj P)) :=
  (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0).shiftMap
    ((resolvedExt P x).map (F.mapHomotopyCategory (ComplexShape.up ℤ))) a b h

private theorem shiftedHomologyAction_add {i : ℕ} (x y : Ext X X i) (a b : ℤ) (h : (i : ℤ) + a = b) :
    shiftedHomologyAction P F (x + y) a b h =
      shiftedHomologyAction P F x a b h + shiftedHomologyAction P F y a b h := by
  simp only [shiftedHomologyAction, resolvedExt_add, ShiftedHom.map_add,
    Functor.shiftMap, Functor.map_add, Preadditive.add_comp]
  rfl

/-- The action on homology composes in the same diagrammatic order. -/
private theorem shiftedHomologyAction_comp {i j k : ℕ} (x : Ext X X i) (y : Ext X X j) (h : i + j = k)
    (a b c : ℤ) (hx : (i : ℤ) + a = b) (hy : (j : ℤ) + b = c) :
    shiftedHomologyAction P F x a b hx ≫ shiftedHomologyAction P F y b c hy =
      shiftedHomologyAction P F (x.comp y h) a c (by omega) := by
  unfold shiftedHomologyAction
  rw [resolvedExt_comp, ShiftedHom.map_comp]
  exact shiftMap_full_comp _ _ _
    (show (j : ℤ) + (i : ℤ) = (k : ℤ) by omega) a b c hx hy

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

universe uC vC uD vD uI uJ

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

section Extend

variable {ι : Type uI} {ι' : Type uJ} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') (K : HomologicalComplex C c)

private abbrev baseImage := (F.mapHomologicalComplex c).obj K
private abbrev extendedImage := (F.mapHomologicalComplex c').obj (K.extend e)

private def mappedExtendX (i' : ι') :
    (extendedImage F e K).X i' ≅ ((baseImage F K).extend e).X i' :=
  match h : e.r i' with
  | none =>
    (F.map_isZero (K.isZero_extend_X' e i' h)).iso
      ((baseImage F K).isZero_extend_X' e i' h)
  | some _i =>
    F.mapIso (K.extendXIso e (e.f_eq_of_r_eq_some h)) ≪≫
      ((baseImage F K).extendXIso e (e.f_eq_of_r_eq_some h)).symm

private theorem mappedExtendX_at {i : ι} {i' : ι'} (h : e.f i = i') :
    mappedExtendX F e K i' =
      F.mapIso (K.extendXIso e h) ≪≫ ((baseImage F K).extendXIso e h).symm := by
  unfold mappedExtendX
  split
  · rename_i hnone
    simp [e.r_eq_some h] at hnone
  · rename_i j hj
    have hji : j = i := Option.some.inj (hj.symm.trans (e.r_eq_some h))
    subst j
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Applying an additive functor commutes with zero extension of a complex. -/
def mapExtendIso : (F.mapHomologicalComplex c').obj (K.extend e) ≅
    ((F.mapHomologicalComplex c).obj K).extend e := by
  refine HomologicalComplex.Hom.isoOfComponents (mappedExtendX F e K) ?_
  intro i' j' _h
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    by_cases hj : ∃ j, e.f j = j'
    · obtain ⟨j, hj⟩ := hj
      change (mappedExtendX F e K i').hom ≫ ((baseImage F K).extend e).d i' j' =
        F.map ((K.extend e).d i' j') ≫ (mappedExtendX F e K j').hom
      rw [mappedExtendX_at F e K hi, mappedExtendX_at F e K hj,
        (baseImage F K).extend_d_eq e hi hj, K.extend_d_eq e hi hj]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [← F.map_comp_assoc (K.extendXIso e hj).inv (K.extendXIso e hj).hom,
        Iso.inv_hom_id, F.map_id, Category.id_comp]
      simp [baseImage]
    · exact ((baseImage F K).isZero_extend_X e j' (fun j hj' => hj ⟨j,hj'⟩)).eq_of_tgt _ _
  · exact (F.map_isZero (K.isZero_extend_X e i' (fun i hi' => hi ⟨i,hi'⟩))).eq_of_src _ _

/-- On an index in the original complex, zero extension uses only the two term identifications. -/
@[reassoc]
theorem mapExtendIso_at {i : ι} {i' : ι'} (h : e.f i = i') :
    (mapExtendIso F e K).hom.f i' =
      (F.mapIso (K.extendXIso e h)).hom ≫ (((F.mapHomologicalComplex c).obj K).extendXIso e h).inv := by
  change (mappedExtendX F e K i').hom = _
  rw [mappedExtendX_at F e K h]
  rfl

end Extend

variable [EnoughProjectives C] {X : C} (P : ProjectiveResolution X)

set_option backward.isDefEq.respectTransparency false in
/-- The homology of the mapped cochain resolution, in degree `-n`, agrees
with the native left-derived object computed on the chain resolution. -/
@[expose] def cochainHomologyIsoLeftDerived (n : ℕ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex).homology (-(n : ℤ)) ≅
      (F.leftDerived n).obj X :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (-(n : ℤ))).mapIso
      (mapExtendIso F ComplexShape.embeddingDownNat P.complex) ≪≫
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).extendHomologyIso
      ComplexShape.embeddingDownNat (j := n) (j' := -(n : ℤ)) rfl ≪≫
    (P.isoLeftDerivedObj F n).symm

set_option backward.isDefEq.respectTransparency false in
/-- Negative-degree homology of the mapped resolution in the homotopy
category is the ordinary native left-derived functor object. -/
@[expose] def shiftedHomologyIsoLeftDerived (n : ℕ) :
    (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (-(n : ℤ))).obj
      ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj P.cochainComplex)) ≅
    (F.leftDerived n).obj X :=
  let c := ComplexShape.up ℤ
  let H := HomotopyCategory.homologyFunctor D c (-(n : ℤ))
  H.mapIso ((F.mapHomotopyCategoryFactors c).app P.cochainComplex) ≪≫
    (HomotopyCategory.homologyFunctorFactors D c (-(n : ℤ))).app
      ((F.mapHomologicalComplex c).obj P.cochainComplex) ≪≫
    cochainHomologyIsoLeftDerived F P n

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Abelian
open TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

universe u v w u' v'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]
    [HasExt.{w} C] [HasDerivedCategory C] {X : C} (P : ProjectiveResolution X)
    {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The intrinsic action of native self-Ext on a genuine left-derived object. -/
@[expose] def derivedAction {i n k : ℕ} (x : Ext X X i) (h : i + k = n) :
    (F.leftDerived n).obj X ⟶ (F.leftDerived k).obj X :=
  (shiftedHomologyIsoLeftDerived F P n).inv ≫
    shiftedHomologyAction P F x (-(n : ℤ)) (-(k : ℤ)) (by omega) ≫
      (shiftedHomologyIsoLeftDerived F P k).hom

/-- The action is additive in the native self-Ext class. -/
theorem derivedAction_add {i n k : ℕ} (x y : Ext X X i) (h : i + k = n) :
    derivedAction P F (x + y) h = derivedAction P F x h + derivedAction P F y h := by
  simp only [derivedAction, shiftedHomologyAction_add, Preadditive.add_comp, Preadditive.comp_add]

/-- Lowering degrees by successive classes agrees with their native Yoneda composition. -/
theorem derivedAction_comp {i j l n m k : ℕ} (x : Ext X X i) (y : Ext X X j)
    (hi : i + m = n) (hj : j + k = m) (hl : i + j = l) :
    derivedAction P F x hi ≫ derivedAction P F y hj =
      derivedAction P F (x.comp y hl) (show l+k=n by omega) := by
  have h := shiftedHomologyAction_comp P F x y hl (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ))
    (by omega) (by omega)
  simpa only [derivedAction, Category.assoc, Iso.hom_inv_id_assoc] using
    congrArg (fun f => (shiftedHomologyIsoLeftDerived F P n).inv ≫ f ≫
      (shiftedHomologyIsoLeftDerived F P k).hom) h

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem zeroTermIso_homologyπ {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (hz : ∀ i j, K.d i j = 0) (a : ι) :
    K.homologyπ a ≫ (zeroTermIso K hz a).hom = K.iCycles a := by
  let h := ShortComplex.LeftHomologyData.ofZeros (K.sc a) (hz _ _) (hz _ _)
  change (K.sc a).homologyπ ≫ h.homologyIso.hom = (K.sc a).iCycles
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  exact h.cyclesIso_hom_comp_i

@[reassoc]
private theorem zeroTerm_naturality {ι : Type*} {c : ComplexShape ι}
    (K L : HomologicalComplex C c) (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0)
    (f : K ⟶ L) (a : ι) :
    HomologicalComplex.homologyMap f a ≫ (zeroTermIso L hL a).hom =
      (zeroTermIso K hK a).hom ≫ f.f a := by
  rw [← cancel_epi (K.homologyπ a), HomologicalComplex.homologyπ_naturality_assoc,
    zeroTermIso_homologyπ, zeroTermIso_homologyπ_assoc, HomologicalComplex.cyclesMap_i]

@[reassoc]
private theorem zeroTerm_extend {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (hK : ∀ i j, K.d i j = 0) (e : c.Embedding c')
    (hKe : ∀ i j, (K.extend e).d i j = 0) {a : ι} {b : ι'} (h : e.f a = b) :
    (K.extendHomologyIso e h).hom ≫ (zeroTermIso K hK a).hom =
      (zeroTermIso (K.extend e) hKe b).hom ≫ (K.extendXIso e h).hom := by
  rw [← cancel_epi ((K.extend e).homologyπ b), homologyπ_extendHomologyIso_hom_assoc,
    zeroTermIso_homologyπ, zeroTermIso_homologyπ_assoc, extendCyclesIso_hom_iCycles]

set_option backward.isDefEq.respectTransparency false in
private theorem liftCycle_zeroTerm (K : CochainComplex C ℤ) (hz : ∀ i j, K.d i j = 0)
    (a b : ℤ) (hab : (ComplexShape.up ℤ).next a = b) {Y : C} (f : Y ⟶ K.X a) :
    K.liftCycles f b hab (by simp [hz]) ≫ K.homologyπ a ≫ (zeroTermIso K hz a).hom = f := by
  rw [zeroTermIso_homologyπ, HomologicalComplex.liftCycles_i]

set_option backward.isDefEq.respectTransparency false in
private theorem zeroTermIso_inv (K : CochainComplex C ℤ) (hz : ∀ i j, K.d i j = 0)
    (a b : ℤ) (hab : (ComplexShape.up ℤ).next a = b) :
    (zeroTermIso K hz a).inv = K.liftCycles (𝟙 (K.X a)) b hab (by simp [hz]) ≫ K.homologyπ a := by
  rw [← cancel_mono (zeroTermIso K hz a).hom, Iso.inv_hom_id, Category.assoc,
    liftCycle_zeroTerm]

set_option backward.isDefEq.respectTransparency false in
/-- On zero-differential complexes shifted homology is the ordinary
shifted component, with its canonical coordinate transport. -/
private theorem zeroTerm_shiftMap (K L : CochainComplex C ℤ)
    (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0)
    {n : ℤ} (f : ShiftedHom K L n) (a b : ℤ) (h : n+a=b) :
    (zeroTermIso K hK a).inv ≫
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a b h ≫
      (zeroTermIso L hL b).hom =
      f.f a ≫ (L.shiftFunctorObjXIso n a b (by omega)).hom := by
  rw [zeroTermIso_inv K hK a (a+1) (by simp), Functor.shiftMap]
  simp only [CochainComplex.homologyFunctor_shift, HomologicalComplex.homologyFunctor_map,
    Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc, Category.id_comp]
  rw [CochainComplex.liftCycles_shift_homologyπ_assoc L (f.f a) (a+1) (by simp) _
    b h (b+1) (by simp), Iso.inv_hom_id_app_assoc, liftCycle_zeroTerm]

variable {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]

private theorem component_shiftedMap {K L : CochainComplex C ℤ} {n : ℤ} (f : ShiftedHom K L n) (a : ℤ) :
    (f.map (F.mapHomologicalComplex (ComplexShape.up ℤ))).f a = F.map (f.f a) := by
  simp [ShiftedHom.map, HomologicalComplex.comp_f]

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Abelian CochainComplex HomComplex
open TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedYoneda
open TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

universe u v w u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] [HasDerivedCategory C] {X : C} (P : ProjectiveResolution X)
    {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

set_option backward.isDefEq.respectTransparency false in
private theorem mappedResolvedCocycle {i : ℕ} (x : Cocycle P.cochainComplex P.cochainComplex i) :
    (resolvedExt P (nativeClass P x)).map (F.mapHomotopyCategory (ComplexShape.up ℤ)) =
      (ShiftedHom.map (Cocycle.equivHomShift.symm x) (F.mapHomologicalComplex (ComplexShape.up ℤ))).map
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)) := by
  rw [resolvedExt_nativeClass, ← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
  have hi : (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app P.cochainComplex = 𝟙 _ := by
    simpa only [Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id] using
      (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv_hom_id_app P.cochainComplex
  have h := ShiftedHom.map_naturality_2 (Cocycle.equivHomShift.symm x)
    (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
  simp only [Functor.mapHomotopyCategoryFactors_hom_app, hi, ShiftedHom.comp_mk₀_id,
    ShiftedHom.mk₀_id_comp] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- On a closed representative of a native class, shifted homology is computed
on the mapped cochain resolution, with the usual quotient comparison. -/
theorem shiftedHomology_ofCocycle {i : ℕ} (x : Cocycle P.cochainComplex P.cochainComplex i)
    (a b : ℤ) (h : (i : ℤ)+a=b) :
    shiftedHomologyAction P F (nativeClass P x) a b h =
      (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) a).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex) ≫
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftMap
            (ShiftedHom.map (Cocycle.equivHomShift.symm x)
              (F.mapHomologicalComplex (ComplexShape.up ℤ))) a b h ≫
      (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) b).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex) := by
  unfold shiftedHomologyAction
  rw [mappedResolvedCocycle, HomotopyCategory.homologyFunctor_shiftMap]

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex
open CochainComplex HomComplex
open TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap
open TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedYoneda

universe u v u' v' w

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]
    [HasExt.{w} C] [HasDerivedCategory C] {X : C} (P : ProjectiveResolution X)
    {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The chain resolution after the additive functor. -/
abbrev mappedChain := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
/-- The same resolution in cochain indices, after the additive functor. -/
abbrev mappedCochain := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex

private theorem extend_d_zero {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex D c) (e : c.Embedding c') (hz : ∀ i j, K.d i j = 0) :
    ∀ i j, (K.extend e).d i j = 0 := by
  intro i j
  by_cases hi : ∃ a, e.f a = i
  · obtain ⟨a, ha⟩ := hi
    by_cases hj : ∃ b, e.f b = j
    · obtain ⟨b, hb⟩ := hj
      simp [K.extend_d_eq e ha hb, hz]
    · exact (K.isZero_extend_X e j (fun b h => hj ⟨b,h⟩)).eq_of_tgt _ _
  · exact (K.isZero_extend_X e i (fun a h => hi ⟨a,h⟩)).eq_of_src _ _

omit [EnoughProjectives C] [HasExt C] [HasDerivedCategory C] in
set_option backward.isDefEq.respectTransparency false in
private theorem mappedCochain_zero (hz : ∀ i j, (mappedChain P F).d i j = 0) :
    ∀ i j, (mappedCochain P F).d i j = 0 := by
  intro i j
  let E := mapExtendIso F ComplexShape.embeddingDownNat P.complex
  change ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (P.complex.extend ComplexShape.embeddingDownNat)).d i j = 0
  apply (cancel_mono (E.hom.f j)).mp
  rw [← E.hom.comm i j, extend_d_zero _ _ hz, comp_zero, zero_comp]

/-- The native left-derived object identifies to the term when the
scalar-extended differentials vanish. -/
@[expose] def leftDerivedZeroCoords (hz : ∀ i j, (mappedChain P F).d i j = 0) (n : ℕ) :
    (F.leftDerived n).obj X ≅ F.obj (P.complex.X n) :=
  P.isoLeftDerivedObj F n ≪≫ zeroTermIso (mappedChain P F) hz n

private def homotopyHCoords (hz : ∀ i j, (mappedChain P F).d i j = 0) (n : ℕ) :
    (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (-(n : ℤ))).obj
      ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj (resolvedObj P)) ≅ F.obj (P.complex.X n) :=
  (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) (-(n : ℤ))).app
      (mappedCochain P F) ≪≫ zeroTermIso (mappedCochain P F) (mappedCochain_zero P F hz) (-(n : ℤ)) ≪≫
    F.mapIso (P.cochainComplexXIso (-(n : ℤ)) n rfl)

set_option backward.isDefEq.respectTransparency false in
omit [HasExt C] [HasDerivedCategory C] in
private theorem shiftedHomology_zeroCoords (hz : ∀ i j, (mappedChain P F).d i j = 0) (n : ℕ) :
    shiftedHomologyIsoLeftDerived F P n ≪≫ leftDerivedZeroCoords P F hz n =
      homotopyHCoords P F hz n := by
  apply Iso.ext
  simp only [shiftedHomologyIsoLeftDerived, cochainHomologyIsoLeftDerived, leftDerivedZeroCoords, homotopyHCoords,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  have hI : ((HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (-(n : ℤ))).mapIso
      ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app P.cochainComplex)).hom = 𝟙 _ := by
    change (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (-(n : ℤ))).map
      ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P.cochainComplex) = _
    rw [Functor.mapHomotopyCategoryFactors_hom_app]
    exact (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (-(n : ℤ))).map_id _
  rw [hI]
  let e := ComplexShape.embeddingDownNat
  let A := extendedImage F e P.complex
  let B := baseImage F P.complex
  let E := mapExtendIso F e P.complex
  let eta := ((HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) (-(n : ℤ))).app A).hom
  change 𝟙 _ ≫ eta ≫ homologyMap E.hom (-(n : ℤ)) ≫
      (B.extendHomologyIso e (j := n) (j' := -(n : ℤ)) rfl).hom ≫ (zeroTermIso B hz n).hom =
      eta ≫ (zeroTermIso A (mappedCochain_zero P F hz) (-(n : ℤ))).hom ≫
        (F.mapIso (P.cochainComplexXIso (-(n : ℤ)) n rfl)).hom
  have hzA : ∀ i j, A.d i j = 0 := mappedCochain_zero P F hz
  rw [CategoryTheory.Category.id_comp,
    zeroTerm_extend B hz e (extend_d_zero B e hz) (a := n) (b := -(n : ℤ)) rfl,
    zeroTerm_naturality_assoc A (B.extend e) hzA (extend_d_zero B e hz) E.hom (-(n : ℤ))]
  change eta ≫ _ ≫ (mapExtendIso F e P.complex).hom.f (-(n : ℤ)) ≫ _ = _
  simp only [mapExtendIso_at F e P.complex (i := n) (i' := -(n : ℤ)) rfl, Category.assoc]
  let d := B.extendXIso e (i := n) (i' := -(n : ℤ)) rfl
  let t := F.mapIso (P.cochainComplexXIso (-(n : ℤ)) n rfl)
  change eta ≫ (zeroTermIso A hzA (-(n : ℤ))).hom ≫ t.hom ≫ d.inv ≫ d.hom =
    eta ≫ (zeroTermIso A hzA (-(n : ℤ))).hom ≫ t.hom
  rw [d.inv_hom_id]
  exact congrArg (fun u : F.obj (P.cochainComplex.X (-(n : ℤ))) ⟶ B.X n =>
    eta ≫ (zeroTermIso A hzA (-(n : ℤ))).hom ≫ u) (CategoryTheory.Category.comp_id t.hom)

set_option backward.isDefEq.respectTransparency false in
/-- When the mapped differential vanishes, this action is the mapped shifted component. -/
theorem derivedAction_zero_component (hz : ∀ i j, (mappedChain P F).d i j = 0)
    {i n k : ℕ} (h : i + k = n) (x : Cocycle P.cochainComplex P.cochainComplex i) :
    (leftDerivedZeroCoords P F hz n).inv ≫
      derivedAction P F (nativeClass P x) h ≫ (leftDerivedZeroCoords P F hz k).hom =
    (F.mapIso (P.cochainComplexXIso (-(n : ℤ)) n rfl)).inv ≫
      (ShiftedHom.map (Cocycle.equivHomShift.symm x)
        (F.mapHomologicalComplex (ComplexShape.up ℤ))).f (-(n : ℤ)) ≫
      (CochainComplex.shiftFunctorObjXIso (mappedCochain P F) (i : ℤ) (-(n : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
      (F.mapIso (P.cochainComplexXIso (-(k : ℤ)) k rfl)).hom := by
  let rhs :=
    (F.mapIso (P.cochainComplexXIso (-(n : ℤ)) n rfl)).inv ≫
      (ShiftedHom.map (Cocycle.equivHomShift.symm x)
        (F.mapHomologicalComplex (ComplexShape.up ℤ))).f (-(n : ℤ)) ≫
      (CochainComplex.shiftFunctorObjXIso (mappedCochain P F) (i : ℤ) (-(n : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
      (F.mapIso (P.cochainComplexXIso (-(k : ℤ)) k rfl)).hom
  have hframe :
      (shiftedHomologyIsoLeftDerived F P n ≪≫ (leftDerivedZeroCoords P F hz n)).inv ≫
        shiftedHomologyAction P F (nativeClass P x) (-(n : ℤ)) (-(k : ℤ)) (by omega) ≫
          (shiftedHomologyIsoLeftDerived F P k ≪≫ (leftDerivedZeroCoords P F hz k)).hom = rhs := by
    rw [shiftedHomology_zeroCoords, shiftedHomology_zeroCoords, shiftedHomology_ofCocycle]
    have hc := zeroTerm_shiftMap (mappedCochain P F) (mappedCochain P F)
      (mappedCochain_zero P F hz) (mappedCochain_zero P F hz)
      (ShiftedHom.map (Cocycle.equivHomShift.symm x) (F.mapHomologicalComplex (ComplexShape.up ℤ)))
      (-(n : ℤ)) (-(k : ℤ)) (by omega)
    have hh := congrArg (fun g => (F.mapIso (P.cochainComplexXIso (-(n : ℤ)) n rfl)).inv ≫
      g ≫ (F.mapIso (P.cochainComplexXIso (-(k : ℤ)) k rfl)).hom) hc
    simpa only [rhs, homotopyHCoords, Iso.trans_inv, Iso.trans_hom, Category.assoc,
      Iso.app_inv, Iso.app_hom, mappedCochain, Iso.inv_hom_id_app_assoc] using hh
  simpa only [rhs, derivedAction, Iso.trans_inv, Iso.trans_hom, Category.assoc] using hframe

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

section Components

variable {C : Type*} [Category C] [Abelian C] {B : Type*} [Category B] [Abelian B]
    (F : C ⥤ B) [F.Additive]

/-- The precise ordinary component of a mapped shifted cocycle, including the index transport. -/
theorem mappedCocycle_component {K L : CochainComplex C ℤ} {i : ℤ}
    (f : Cocycle K L i) (a b : ℤ) (h : a + i = b) :
    (ShiftedHom.map (Cocycle.equivHomShift.symm f) (F.mapHomologicalComplex (ComplexShape.up ℤ))).f a ≫
        (CochainComplex.shiftFunctorObjXIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
          i a b h.symm).hom =
      F.map ((f : Cochain K L i).v a b h) := by
  subst b
  rw [component_shiftedMap, cocycleToShift_f]
  simp [CochainComplex.shiftFunctorObjXIso]

end Components

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

open CategoryTheory CategoryTheory.Abelian DerivedCategory

universe u v w u' v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C] [HasExt.{w} C]
    {X : C} (P : ProjectiveResolution X)

set_option backward.isDefEq.respectTransparency false in
private theorem resolvedExt_unit :
    resolvedExt P (Ext.mk₀ (𝟙 X)) = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (resolvedObj P)) := by
  apply (shiftedQhEquiv P 0).injective
  simp only [shiftedQhEquiv_apply]
  let V : HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C := Qh
  have hm := ShiftedHom.map_mk₀ (0 : ℤ) rfl (𝟙 (resolvedObj P)) V
  rw [resolvedExt_map, Ext.mk₀_hom, hm, V.map_id, (DerivedCategory.singleFunctor C 0).map_id X]
  let e := resolvedDiagonalIso P
  let Z := CategoryTheory.shiftFunctorZero' (DerivedCategory C) (0 : ℤ) rfl
  let S := CategoryTheory.shiftFunctor (DerivedCategory C) (0 : ℤ)
  simp only [ShiftedHom.mk₀, Int.natCast_zero, Category.id_comp]
  have hnat : e.inv ≫ Z.inv.app (Qh.obj (resolvedObj P)) =
      Z.inv.app ((DerivedCategory.singleFunctor C 0).obj X) ≫ S.map e.inv :=
    Z.inv.naturality e.inv
  rw [← hnat, Iso.hom_inv_id_assoc]

variable [EnoughProjectives C] {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero identity extension acts by the identity. -/
theorem derivedAction_unit (n : ℕ) :
    derivedAction P F (Ext.mk₀ (𝟙 X)) (Nat.zero_add n) = 𝟙 ((F.leftDerived n).obj X) := by
  let FH := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let T := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
  let Y := FH.obj (resolvedObj P)
  have ht : T.shiftMap (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 Y))
      (-(n : ℤ)) (-(n : ℤ)) (zero_add _) = 𝟙 _ := by
    rw [Functor.shiftMap, Functor.shiftIso_zero_hom_app]

    simp [ShiftedHom.mk₀, CategoryTheory.shiftFunctorZero', ← Functor.map_comp]
  have hm := ShiftedHom.map_mk₀ (0 : ℤ) rfl (𝟙 (resolvedObj P)) FH
  have ha : shiftedHomologyAction P F (Ext.mk₀ (𝟙 X)) (-(n : ℤ)) (-(n : ℤ)) (by omega) = 𝟙 _ := by
    unfold shiftedHomologyAction
    rw [resolvedExt_unit, hm, FH.map_id]
    exact ht
  unfold derivedAction
  rw [ha, Category.id_comp, Iso.inv_hom_id]

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap
