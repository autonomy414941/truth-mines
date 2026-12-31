module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SmoothAffineDegreeOne

/-! # Signs for Yoneda postcomposition with the conormal extension

The cochain convention is checked against the actual connecting triangle;
in particular no sign is imposed on a native Yoneda class by definition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian
open CochainComplex HomComplex

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

section Cochains
variable {C : Type*} [Category C] [Preadditive C] {K L M : CochainComplex C ℤ}

theorem shiftedCocycle_f {n : ℤ} (x : Cocycle K L n) (p : ℤ) :
    (Cocycle.equivHomShift.symm x).f p = x.1.v p (p+n) rfl := by
  change (x.1.rightShift n 0 (zero_add n)).v p p (add_zero p) = _
  rw [Cochain.rightShift_v _ n 0 _ p p _ (p+n) rfl]
  simp [CochainComplex.shiftFunctorObjXIso]

/-- Composition of shifted maps reads the two cocycles in chronological
order, with no further Koszul factor on their individual components. -/
theorem shiftedCocycle_comp {a b c : ℤ} (h : b+a=c)
    (x : Cocycle K L a) (y : Cocycle L M b) (z : Cocycle K M c)
    (hz : x.1.comp y.1 (by omega : a+b=c) = z.1) :
    ShiftedHom.comp (Cocycle.equivHomShift.symm x) (Cocycle.equivHomShift.symm y) h =
      Cocycle.equivHomShift.symm z := by
  ext p
  simp only [ShiftedHom.comp, HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f',
    CochainComplex.shiftFunctorAdd'_inv_app_f', shiftedCocycle_f, Cochain.v_comp_XIsoOfEq_hom]
  have he := Cochain.congr_v hz p (p+c) rfl
  rw [Cochain.comp_v _ _ _ p (p+a) (p+c) rfl (by omega)] at he
  exact he

end Cochains

section Connecting
open DerivedCategory
variable {C : Type*} [Category C] [CategoryTheory.Abelian C] [HasDerivedCategory C]
  {K : CochainComplex C ℤ} {S : ShortComplex (CochainComplex C ℤ)}
  (hs : S.ShortExact) {n m : ℤ}

set_option backward.isDefEq.respectTransparency false in
/-- A lifted degree-`n` cocycle computes postcomposition with the
derived connecting triangle, including the cone projection's minus sign. -/
theorem postcomp_triangleOfSESδ_of_lift (hm : n+1=m) (x : Cocycle K S.X₃ n)
    (b : Cochain K S.X₂ n) (a : Cocycle K S.X₁ m)
    (hb : b.comp (Cochain.ofHom S.g) (add_zero n) = x.1)
    (ha : δ n m b + a.1.comp (Cochain.ofHom S.f) (add_zero _) = 0) :
    ShiftedHom.comp (ShiftedHom.map (Cocycle.equivHomShift.symm x) Q)
      (triangleOfSESδ hs) (by omega : 1+n=m) =
      ShiftedHom.map (Cocycle.equivHomShift.symm (-a)) Q := by
  let r := mappingCone.liftCocycle S.f a b hm ha
  let q := mappingCone.descShortComplex S
  have hr : r.postcomp q = x := by
    apply Subtype.ext
    change (mappingCone.liftCochain S.f a.1 b hm).comp (Cochain.ofHom q) (add_zero n) = x.1
    dsimp only [q, mappingCone.descShortComplex]
    rw [mappingCone.ofHom_desc, mappingCone.liftCochain_descCochain,
      Cochain.comp_zero, zero_add, hb]
  have hc : ShiftedHom.comp (Cocycle.equivHomShift.symm r)
      (mappingCone.triangle S.f).mor₃ (by omega : 1+n=m) = Cocycle.equivHomShift.symm (-a) := by
    change ShiftedHom.comp (Cocycle.equivHomShift.symm r)
      (Cocycle.equivHomShift.symm (-(mappingCone.fst S.f))) _ = _
    apply shiftedCocycle_comp
    change (mappingCone.liftCochain S.f a.1 b hm).comp (-(mappingCone.fst S.f).1) _ = -a.1
    rw [Cochain.comp_neg, mappingCone.liftCochain_fst]
  have hqδ : ShiftedHom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl (Q.map q)) (triangleOfSESδ hs)
      (add_zero (1 : ℤ)) = ShiftedHom.map (mappingCone.triangle S.f).mor₃ Q := by
    rw [ShiftedHom.mk₀_comp]
    exact descShortComplex_triangleOfSESδ hs
  have hmap : ShiftedHom.map (Cocycle.equivHomShift.symm x) Q =
      ShiftedHom.comp (ShiftedHom.map (Cocycle.equivHomShift.symm r) Q)
        (ShiftedHom.mk₀ (0 : ℤ) rfl (Q.map q)) (zero_add n) := by
    rw [← hr, Cocycle.equivHomShift_symm_postcomp, ← ShiftedHom.comp_mk₀ _ 0 rfl q,
      ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  rw [hmap, ShiftedHom.comp_assoc _ _ _ (zero_add n) (add_zero 1) (by omega), hqδ,
    ← ShiftedHom.map_comp, hc]

end Connecting

section Resolution
open DerivedCategory
variable {C : Type*} [Category C] [CategoryTheory.Abelian C] {X Y : C}
  (P : ProjectiveResolution X) {n : ℕ}

def resolutionCocycle (v : P.complex.X n ⟶ Y)
    (hv : P.complex.d (n+1) n ≫ v = 0) :
    Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ) :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-n) n rfl).hom ≫ v) (by simp)
    (-(n+1 : ℕ)) (by omega) (by rw [P.cochainComplex_d _ _ (n+1) n rfl rfl]
                                simp only [Category.assoc, Iso.inv_hom_id_assoc, hv, Limits.comp_zero])

variable [HasExt C]

theorem extMk_roof [HasDerivedCategory C] (v : P.complex.X n ⟶ Y)
    (hv : P.complex.d (n+1) n ≫ v = 0) :
    (P.extMk v (n+1) rfl hv).hom = inv (Q.map P.π') ≫
      ShiftedHom.map (Cocycle.equivHomShift.symm (resolutionCocycle P v hv)) Q := by
  rw [P.extMk_hom]
  simp only [singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, ShiftedHom.mk₀_comp]
  change inv (Q.map P.π') ≫ ShiftedHom.comp
    (ShiftedHom.map (Cocycle.equivHomShift.symm (resolutionCocycle P v hv)) Q)
    (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (Q.obj ((CochainComplex.singleFunctor C 0).obj Y)))) _ = _
  rw [ShiftedHom.comp_mk₀_id]

set_option backward.isDefEq.respectTransparency false in
/-- Native Yoneda coboundary on an arbitrary projective resolution.
If `b` lifts `v`, its differential represents the connecting class with
the explicit sign `(-1)^(n+1)` in cohomological degree `n+1`. -/
theorem extMk_postcomp_shortExact {S : ShortComplex C} (hs : S.ShortExact)
    (v : P.complex.X n ⟶ S.X₃) (hv : P.complex.d (n+1) n ≫ v = 0)
    (a : P.complex.X (n+1) ⟶ S.X₁) (ha : P.complex.d (n+2) (n+1) ≫ a = 0)
    (b : P.complex.X n ⟶ S.X₂) (hb : b ≫ S.g = v)
    (hd : (((n : ℤ)+1).negOnePow : ℤˣ) • (P.complex.d (n+1) n ≫ b) = a ≫ S.f) :
    (P.extMk v (n+1) rfl hv).comp hs.extClass rfl = P.extMk a (n+2) rfl ha := by
  let := HasDerivedCategory.standard C
  let S' := S.map (CochainComplex.singleFunctor C 0)
  let hs' : S'.ShortExact := hs.map_of_exact (HomologicalComplex.single C (.up ℤ) 0)
  let z := resolutionCocycle P v hv
  let w := resolutionCocycle P a ha
  let b' := (P.cochainComplexXIso (-n) n rfl).hom ≫ b
  let β : Cochain P.cochainComplex S'.X₂ (n : ℤ) := Cochain.toSingleMk b' (by simp)
  have hb' : β.comp (Cochain.ofHom S'.g) (add_zero _) = z.1 := by
    change (Cochain.toSingleMk b' (by simp : -(n : ℤ)+n=0)).comp
      (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.g)) _ = _
    rw [← Cochain.toSingleMk_postcomp]
    simp only [b', Category.assoc, hb]
    rfl
  have hd' : δ (n : ℤ) ((n+1 : ℕ) : ℤ) β +
      (-w).1.comp (Cochain.ofHom S'.f) (add_zero _) = 0 := by
    change δ (n : ℤ) ((n+1 : ℕ) : ℤ) (Cochain.toSingleMk b' (by simp : -(n : ℤ)+n=0)) +
      (-Cochain.toSingleMk ((P.cochainComplexXIso (-((n+1 : ℕ) : ℤ)) (n+1) rfl).hom ≫ a)
        (by simp : -((n+1 : ℕ) : ℤ)+((n+1 : ℕ) : ℤ)=0)).comp
        (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.f)) _ = 0
    rw [Cochain.δ_toSingleMk _ _ _ (-((n+1 : ℕ) : ℤ)) (by omega),
      Cochain.neg_comp, ← Cochain.toSingleMk_postcomp]
    let e := (((n : ℤ)+1).negOnePow : ℤˣ)
    change (e : ℤ) • Cochain.toSingleMk _ _ + -Cochain.toSingleMk _ _ = 0
    rw [← Cochain.toSingleMk_smul, ← sub_eq_add_neg, sub_eq_zero]
    congr 1
    simp only [b', P.cochainComplex_d _ _ (n+1) n rfl rfl, Category.assoc,
      Iso.inv_hom_id_assoc]
    change e • ((P.cochainComplexXIso _ (n+1) rfl).hom ≫ P.complex.d (n+1) n ≫ b) = _
    rw [← Linear.comp_units_smul, hd]
  have hc := postcomp_triangleOfSESδ_of_lift hs' (by omega : (n : ℤ)+1=((n+1 : ℕ) : ℤ)) z β (-w) hb' hd'
  rw [neg_neg] at hc
  apply Ext.ext
  rw [Ext.comp_hom, hs.extClass_hom, extMk_roof, extMk_roof]
  change ShiftedHom.comp (inv (Q.map P.π') ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) Q)
    (triangleOfSESδ hs') _ = inv (Q.map P.π') ≫ ShiftedHom.map (Cocycle.equivHomShift.symm w) Q
  unfold ShiftedHom.comp
  rw [Category.assoc]
  apply congrArg (fun t : Q.obj P.cochainComplex ⟶ (Q.obj S'.X₁)⟦((n+1 : ℕ) : ℤ)⟧ =>
    inv (Q.map P.π') ≫ t)
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- A degree-zero resolution representative followed through the actual
augmentation is the ordinary degree-zero Ext class. -/
theorem extMk_augmentation (v : P.complex.X 0 ⟶ Y) (hv : P.complex.d 1 0 ≫ v = 0)
    (f : X ⟶ Y) (h : P.π.f 0 ≫ f = v) :
    P.extMk v 1 rfl hv = Ext.mk₀ f := by
  let := HasDerivedCategory.standard C
  let z := resolutionCocycle P v hv
  let F := CochainComplex.singleFunctor C 0
  have hz : Cocycle.homOf z = P.π' ≫ F.map f := by
    apply HomologicalComplex.to_single_hom_ext
    change (Cochain.toSingleMk ((P.cochainComplexXIso 0 0 rfl).hom ≫ v)
      (rfl : (0 : ℤ)+0=0)).v 0 0 rfl = _
    erw [Cochain.toSingleMk_v ((P.cochainComplexXIso 0 0 rfl).hom ≫ v) (rfl : (0 : ℤ)+0=0)]
    rw [HomologicalComplex.comp_f, P.π'_f_zero]
    change _ = (_ ≫ _ ≫ _) ≫ ((CochainComplex.singleFunctor C 0).map f).f 0
    rw [HomologicalComplex.single_map_f_self]
    simp [Category.assoc, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
    change v ≫ 𝟙 Y = P.π.f 0 ≫ 𝟙 X ≫ f ≫ 𝟙 Y
    simp [h]
  have hzero : (Cocycle.equivHomShift.symm z) = ShiftedHom.mk₀ (0 : ℤ) rfl (Cocycle.homOf z) := by
    ext p
    simp only [shiftedCocycle_f, ShiftedHom.mk₀, HomologicalComplex.comp_f,
      Cocycle.homOf_f]
    simp [CategoryTheory.shiftFunctorZero', CochainComplex.shiftFunctorZero_inv_app_f,
      Cochain.v_comp_XIsoOfEq_hom]
  apply Ext.ext
  rw [extMk_roof, Ext.mk₀_hom]
  change inv (Q.map P.π') ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) Q = _
  rw [hzero, hz]
  erw [ShiftedHom.map_mk₀ (0 : ℤ) rfl (P.π' ≫ F.map f) Q]
  rw [Q.map_comp P.π' (F.map f)]
  change inv (Q.map P.π') ≫ (Q.map P.π' ≫ Q.map (F.map f)) ≫ _ = Q.map (F.map f) ≫ _
  rw [Category.assoc, IsIso.inv_hom_id_assoc]
  rfl

end Resolution

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
