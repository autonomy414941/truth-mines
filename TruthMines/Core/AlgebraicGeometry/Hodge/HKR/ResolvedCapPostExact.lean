module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RelativeHochschild

/-!
# Exact post-extension of native derived cap

An exact additive functor commutes with the homology of a shifted
self-Ext action. The comparison is the canonical map on genuine
homology, not a chosen algebraic model for the action. We use
naturality of the native short-complex homology comparison, compatibility
with extension of complexes, and the actual augmentation of a
projective resolution in degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

universe u v u' v'

private theorem homologyMap_eq_of_middle {D : Type u'} [Category.{v'} D] [Abelian D]
    {S T : ShortComplex D} (f g : S ⟶ T) (h : f.τ₂ = g.τ₂) :
    ShortComplex.homologyMap f = ShortComplex.homologyMap g := by
  have hc : ShortComplex.cyclesMap f = ShortComplex.cyclesMap g := by
    apply (cancel_mono T.iCycles).mp
    rw [ShortComplex.cyclesMap_i, ShortComplex.cyclesMap_i, h]
  apply (cancel_epi S.homologyπ).mp
  rw [ShortComplex.homologyπ_naturality, ShortComplex.homologyπ_naturality, hc]

section Post

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (G : C ⥤ D) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private abbrev hc (a : ℤ) := HomologicalComplex.homologyFunctor C (.up ℤ) a
private abbrev hd (a : ℤ) := HomologicalComplex.homologyFunctor D (.up ℤ) a
private abbrev gc := G.mapHomologicalComplex (ComplexShape.up ℤ)

private def rawShift {C' : Type*} [Category C'] [Abelian C']
    {K L : CochainComplex C' ℤ} {i : ℤ} (x : ShiftedHom K L i) (a b : ℤ) (h : i + a = b) :
    K.sc a ⟶ L.sc b :=
  (shortComplexFunctor C' (.up ℤ) a).map x ≫
    (CochainComplex.shiftShortComplexFunctorIso C' i a b h).hom.app L

private theorem rawShift_homology {C' : Type*} [Category C'] [Abelian C']
    {K L : CochainComplex C' ℤ} {i : ℤ} (x : ShiftedHom K L i) (a b : ℤ) (h : i + a = b) :
    ShortComplex.homologyMap (rawShift x a b h) =
      (HomologicalComplex.homologyFunctor C' (.up ℤ) 0).shiftMap x a b h := by
  rw [rawShift, ShortComplex.homologyMap_comp]
  change (hc a).map x ≫ ShortComplex.homologyMap
      ((CochainComplex.shiftShortComplexFunctorIso C' i a b h).hom.app L) =
      (hc a).map x ≫ (CochainComplex.ShiftSequence.shiftIso C' i a b h).hom.app L
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app]
  rfl

private def postHomologyAt {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) (a : ι) :
    G.obj (K.homology a) ≅ ((G.mapHomologicalComplex c).obj K).homology a :=
  ((K.sc a).mapHomologyIso G).symm

set_option backward.isDefEq.respectTransparency false in
private theorem postHomology_shift {K L : CochainComplex C ℤ} {i : ℤ}
    (x : ShiftedHom K L i) (a b : ℤ) (h : i + a = b) :
    G.map ((hc 0).shiftMap x a b h) ≫ (postHomologyAt G L b).hom =
      (postHomologyAt G K a).hom ≫ (hd 0).shiftMap (x.map (gc G)) a b h := by
  rw [← rawShift_homology, ← rawShift_homology]
  change G.map (ShortComplex.homologyMap (rawShift x a b h)) ≫
      ((L.sc b).mapHomologyIso G).inv =
    ((K.sc a).mapHomologyIso G).inv ≫ ShortComplex.homologyMap (rawShift (x.map (gc G)) a b h)
  rw [ShortComplex.mapHomologyIso_inv_naturality (rawShift x a b h) G]
  congr 1
  apply homologyMap_eq_of_middle
  subst b
  simp [rawShift, ShiftedHom.map, gc, HomologicalComplex.XIsoOfEq, eqToHom_map]
  congr 1
  exact (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The exact homology comparison intertwines the projection from cycles. -/
theorem mapHomologyIso_hom_π (S : ShortComplex C) :
    (S.map G).homologyπ ≫ (S.mapHomologyIso G).hom =
      (S.mapCyclesIso G).hom ≫ G.map S.homologyπ := by
  let H := S.homologyData.left
  rw [H.mapHomologyIso_eq G,
    H.mapCyclesIso_eq G]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc, ← Functor.map_comp]
  change (H.map G).cyclesIso.hom ≫ (G.map H.π ≫ G.map H.homologyIso.inv) = _
  rw [← G.map_comp, H.π_comp_homologyIso_inv]

private theorem mapHomologyIso_inv_π (S : ShortComplex C) :
    G.map S.homologyπ ≫ (S.mapHomologyIso G).inv =
      (S.mapCyclesIso G).inv ≫ (S.map G).homologyπ := by
  apply (cancel_mono (S.mapHomologyIso G).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    mapHomologyIso_hom_π G, Iso.inv_hom_id_assoc]


set_option backward.isDefEq.respectTransparency false in
private theorem postHomologyAt_natural {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (a : ι) :
    G.map ((homologyFunctor C c a).map φ) ≫ (postHomologyAt G L a).hom =
      (postHomologyAt G K a).hom ≫
        (homologyFunctor D c a).map ((G.mapHomologicalComplex c).map φ) :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor C c a).map φ) G

set_option backward.isDefEq.respectTransparency false in
private theorem postHomologyAt_extend
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (e : c.Embedding c') {a : ι} {a' : ι'} (ha : e.f a = a') :
    G.map (K.extendHomologyIso e ha).hom ≫ (postHomologyAt G K a).hom =
      (postHomologyAt G (K.extend e) a').hom ≫
        (homologyFunctor D c' a').map (mapExtendIso G e K).hom ≫
        (((G.mapHomologicalComplex c).obj K).extendHomologyIso e ha).hom := by
  let Z := (G.mapHomologicalComplex c).obj K
  let Y := (G.mapHomologicalComplex c').obj (K.extend e)
  let H := mapExtendIso G e K
  let p := ((K.sc a).mapCyclesIso G).inv
  let q := (((K.extend e).sc a').mapCyclesIso G).inv
  have hi (V : ShortComplex C) :
      (V.mapCyclesIso G).inv ≫ (V.map G).iCycles = G.map V.iCycles := by
    rw [← V.mapCyclesIso_hom_iCycles G, Iso.inv_hom_id_assoc]
  have hiK : p ≫ Z.iCycles a = G.map (K.iCycles a) := hi (K.sc a)
  have hiE : q ≫ Y.iCycles a' = G.map ((K.extend e).iCycles a') := hi ((K.extend e).sc a')
  have hcyc :
      G.map (K.extendCyclesIso e ha).hom ≫ p =
        q ≫ cyclesMap H.hom a' ≫ (Z.extendCyclesIso e ha).hom := by
    apply (cancel_mono (Z.iCycles a)).mp
    calc
      _ = G.map (K.extendCyclesIso e ha).hom ≫ G.map (K.iCycles a) :=
        Category.assoc _ _ _ |>.trans (congrArg (_ ≫ ·) hiK)
      _ = G.map ((K.extend e).iCycles a') ≫ G.map (K.extendXIso e ha).hom := by
        rw [← G.map_comp, extendCyclesIso_hom_iCycles, G.map_comp]
      _ = _ := by
        have hMid : cyclesMap H.hom a' ≫ (Z.extend e).iCycles a' =
            Y.iCycles a' ≫ H.hom.f a' :=
          cyclesMap_i H.hom a'
        have hx : H.hom.f a' ≫ (Z.extendXIso e ha).hom = G.map (K.extendXIso e ha).hom := by
          change (mapExtendIso G e K).hom.f a' ≫ (Z.extendXIso e ha).hom = _
          rw [mapExtendIso_at G e K ha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rfl
        simp only [extendCyclesIso_hom_iCycles, Category.assoc, reassoc_of% hMid, hx]
        rw [← Category.assoc q, hiE]
  have hπK : G.map (K.homologyπ a) ≫ (postHomologyAt G K a).hom = p ≫ Z.homologyπ a :=
    mapHomologyIso_inv_π G (K.sc a)
  have hπE : G.map ((K.extend e).homologyπ a') ≫
      (postHomologyAt G (K.extend e) a').hom = q ≫ Y.homologyπ a' :=
    mapHomologyIso_inv_π G ((K.extend e).sc a')
  apply (cancel_epi (G.map ((K.extend e).homologyπ a'))).mp
  simp only [← G.map_comp_assoc, homologyπ_extendHomologyIso_hom]
  rw [G.map_comp_assoc, hπK]
  have hNat : Y.homologyπ a' ≫ (homologyFunctor D c' a').map H.hom =
      cyclesMap H.hom a' ≫ (Z.extend e).homologyπ a' := homologyπ_naturality H.hom a'
  calc
    _ = (G.map (K.extendCyclesIso e ha).hom ≫ p) ≫ Z.homologyπ a :=
      (Category.assoc _ _ _).symm
    _ = q ≫ cyclesMap H.hom a' ≫ (Z.extendCyclesIso e ha).hom ≫ Z.homologyπ a := by
      rw [hcyc, Category.assoc, Category.assoc]
    _ = q ≫ cyclesMap H.hom a' ≫ (Z.extend e).homologyπ a' ≫
        (Z.extendHomologyIso e ha).hom :=
      congrArg (fun t => q ≫ cyclesMap H.hom a' ≫ t) (homologyπ_extendHomologyIso_hom Z e ha).symm
    _ = _ := by
      change _ = G.map ((K.extend e).homologyπ a') ≫ (postHomologyAt G (K.extend e) a').hom ≫
        (homologyFunctor D c' a').map H.hom ≫ (Z.extendHomologyIso e ha).hom
      have he := congrArg (fun t => t ≫ (homologyFunctor D c' a').map H.hom ≫
        (Z.extendHomologyIso e ha).hom) hπE
      have hn := congrArg (fun t => q ≫ t ≫ (Z.extendHomologyIso e ha).hom) hNat
      calc
        _ = q ≫ Y.homologyπ a' ≫ (homologyFunctor D c' a').map H.hom ≫
            (Z.extendHomologyIso e ha).hom := by
          simpa only [Category.assoc] using hn.symm
        _ = _ := by simpa only [Category.assoc] using he.symm

end Post

section CompositePost

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) (J : C ⥤ E) [F.Additive] [G.Additive] [J.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private abbrev compIso (α : F ⋙ G ≅ J) {ι : Type*} (c : ComplexShape ι) :=
  Functor.mapHomologicalComplexCompIso α c

set_option backward.isDefEq.respectTransparency false in
omit [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
private theorem post_mapExtendIso_composite (α : F ⋙ G ≅ J)
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (j : c.Embedding c') :
    (G.mapHomologicalComplex c').map (mapExtendIso F j K).hom ≫
        (mapExtendIso G j ((F.mapHomologicalComplex c).obj K)).hom ≫
          extendMap ((compIso F G J α c).hom.app K) j =
      (compIso F G J α c').hom.app (K.extend j) ≫ (mapExtendIso J j K).hom := by
  let d := (compIso F G J α c').app (K.extend j)
  let e := (compIso F G J α c).app K
  apply (cancel_epi d.inv).mp
  change d.inv ≫ _ = d.inv ≫ d.hom ≫ _
  rw [Iso.inv_hom_id_assoc]
  have h := mapExtendIso_composite F G J α j K
  change d.inv ≫ _ ≫ _ = _ ≫ extendMap e.inv j at h
  have h' := congrArg (fun z => z ≫ extendMap e.hom j) h
  change _ ≫ _ ≫ _ ≫ extendMap e.hom j = _
  simpa only [Category.assoc, ← extendMap_comp, Iso.inv_hom_id, extendMap_id, Category.comp_id] using h'

set_option backward.isDefEq.respectTransparency false in
private theorem post_composite_extension (α : F ⋙ G ≅ J)
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (j : c.Embedding c') {a : ι} {a' : ι'} (ha : j.f a = a') :
    let Y := (F.mapHomologicalComplex c').obj (K.extend j)
    let Z := (F.mapHomologicalComplex c).obj K
    let H'D := homologyFunctor D c' a'
    let H'E := homologyFunctor E c' a'
    let HE := homologyFunctor E c a
    G.map (H'D.map (mapExtendIso F j K).hom) ≫
        G.map (Z.extendHomologyIso j ha).hom ≫
        (postHomologyAt G Z a).hom ≫ HE.map ((compIso F G J α c).hom.app K) =
      (postHomologyAt G Y a').hom ≫
        H'E.map ((compIso F G J α c').hom.app (K.extend j)) ≫
        H'E.map (mapExtendIso J j K).hom ≫
        (((J.mapHomologicalComplex c).obj K).extendHomologyIso j ha).hom := by
  let Y := (F.mapHomologicalComplex c').obj (K.extend j)
  let Z := (F.mapHomologicalComplex c).obj K
  let Z' := (G.mapHomologicalComplex c).obj Z
  let W := (J.mapHomologicalComplex c).obj K
  let H'D := homologyFunctor D c' a'
  let H'E := homologyFunctor E c' a'
  let HE := homologyFunctor E c a
  let w := (compIso F G J α c).hom.app K
  let β := (compIso F G J α c').hom.app (K.extend j)
  let u := (mapExtendIso F j K).hom
  let v := (mapExtendIso G j Z).hom
  let t := (mapExtendIso J j K).hom
  have hu := postHomologyAt_natural G u a'
  have hZ := postHomologyAt_extend G Z j ha
  have hW : H'E.map (extendMap w j) ≫ (W.extendHomologyIso j ha).hom =
      (Z'.extendHomologyIso j ha).hom ≫ HE.map w :=
    extendHomologyIso_hom_naturality w j ha
  have hd : (G.mapHomologicalComplex c').map u ≫ v ≫ extendMap w j = β ≫ t :=
    post_mapExtendIso_composite F G J α K j
  have hE : H'E.map ((G.mapHomologicalComplex c').map u) ≫ H'E.map v ≫ H'E.map (extendMap w j) =
      H'E.map β ≫ H'E.map t := by
    simpa only [Functor.map_comp] using congrArg H'E.map hd
  change G.map (H'D.map u) ≫
      G.map (Z.extendHomologyIso j ha).hom ≫ (postHomologyAt G Z a).hom ≫ HE.map w =
    (postHomologyAt G Y a').hom ≫ H'E.map β ≫ H'E.map t ≫ (W.extendHomologyIso j ha).hom
  rw [reassoc_of% hZ, reassoc_of% hu, ← hW, reassoc_of% hE]

end CompositePost


section DerivedPost

open CategoryTheory.Abelian CochainComplex HomComplex

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughProjectives C]
  (F : C ⥤ D) (G : D ⥤ E) (J : C ⥤ E) [F.Additive] [G.Additive] [J.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X : C} (P : ProjectiveResolution X)

/-- Compare exact postcomposition using the same projective resolution. -/
@[no_expose] def exactPostCompositeIso (e : F ⋙ G ≅ J) (n : ℕ) :
    G.obj ((F.leftDerived n).obj X) ≅ (J.leftDerived n).obj X :=
  G.mapIso (P.isoLeftDerivedObj F n) ≪≫
    postHomologyAt G ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) n ≪≫
    (homologyFunctor E (ComplexShape.down ℕ) n).mapIso ((compIso F G J e (ComplexShape.down ℕ)).app P.complex) ≪≫
    (P.isoLeftDerivedObj J n).symm

set_option backward.isDefEq.respectTransparency false in
private theorem exactPostCompositeIso_frame (e : F ⋙ G ≅ J) (n : ℕ) :
    G.map (cochainHomologyIsoLeftDerived F P n).hom ≫ (exactPostCompositeIso F G J P e n).hom =
      (postHomologyAt G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex) (-(n : ℤ))).hom ≫
        (homologyFunctor E (ComplexShape.up ℤ) (-(n : ℤ))).map
          ((compIso F G J e (ComplexShape.up ℤ)).hom.app P.cochainComplex) ≫
        (cochainHomologyIsoLeftDerived J P n).hom := by
  have hz : G.map (P.isoLeftDerivedObj F n).inv ≫ G.map (P.isoLeftDerivedObj F n).hom = 𝟙 _ := by
    rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
  have h := post_composite_extension F G J e P.complex ComplexShape.embeddingDownNat
    (a := n) (a' := -(n : ℤ)) rfl
  simp only [cochainHomologyIsoLeftDerived, exactPostCompositeIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, Functor.map_comp, Category.assoc, reassoc_of% hz]
  rw [reassoc_of% h]
  rfl

variable [HasExt C] [HasDerivedCategory C]

set_option backward.isDefEq.respectTransparency false in
private theorem derivedAction_onCochain {i n k : ℕ} (z : Cocycle P.cochainComplex P.cochainComplex i)
    (h : i + k = n) :
    derivedAction P F (ResolvedYoneda.nativeClass P z) h =
      (cochainHomologyIsoLeftDerived F P n).inv ≫
        (homologyFunctor D (ComplexShape.up ℤ) 0).shiftMap
          (ShiftedHom.map (Cocycle.equivHomShift.symm z) (F.mapHomologicalComplex (ComplexShape.up ℤ)))
          (-(n : ℤ)) (-(k : ℤ)) (by omega) ≫
        (cochainHomologyIsoLeftDerived F P k).hom := by
  let c := ComplexShape.up ℤ
  let K := (F.mapHomologicalComplex c).obj P.cochainComplex
  let d (l : ℕ) := (HomotopyCategory.homologyFunctorFactors D c (-(l : ℤ))).app K
  have hframe (l : ℕ) :
      shiftedHomologyIsoLeftDerived F P l = d l ≪≫ cochainHomologyIsoLeftDerived F P l := by
    apply Iso.ext
    have hw :=
      congrArg ((HomotopyCategory.homologyFunctor D c (-(l : ℤ))).map)
        (Functor.mapHomotopyCategoryFactors_hom_app F P.cochainComplex)
    simp only [shiftedHomologyIsoLeftDerived, Iso.trans_hom,
      Functor.mapIso_hom, Iso.app_hom]
    erw [Functor.mapHomotopyCategoryFactors_hom_app,
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (-(l : ℤ))).map_id]
    exact Category.id_comp _
  rw [derivedAction, hframe, hframe, shiftedHomology_ofCocycle]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc, d, c, K,
    ← Iso.app_inv, ← Iso.app_hom, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
omit [EnoughProjectives C] [HasExt C] [HasDerivedCategory C] in
private theorem postComposite_shift (e : F ⋙ G ≅ J)
    {K : CochainComplex C ℤ} {i : ℤ} (z : ShiftedHom K K i) (a b : ℤ) (h : i + a = b) :
    let c := ComplexShape.up ℤ
    let e' := (compIso F G J e c).hom.app K
    G.map ((homologyFunctor D c 0).shiftMap (z.map (F.mapHomologicalComplex c)) a b h) ≫
        (postHomologyAt G ((F.mapHomologicalComplex c).obj K) b).hom ≫
        (homologyFunctor E c b).map e' =
      (postHomologyAt G ((F.mapHomologicalComplex c).obj K) a).hom ≫
        (homologyFunctor E c a).map e' ≫
        (homologyFunctor E c 0).shiftMap (z.map (J.mapHomologicalComplex c)) a b h := by
  let c := ComplexShape.up ℤ
  let e' := compIso F G J e c
  let FH := F.mapHomologicalComplex c
  let GH := G.mapHomologicalComplex c
  let JH := J.mapHomologicalComplex c
  let T := homologyFunctor E c 0
  have hz := ShiftedHom.map_naturality z e'.hom
  have hcomp : ((z.map FH).map GH).comp (ShiftedHom.mk₀ 0 rfl (e'.hom.app K)) (zero_add i) =
      (ShiftedHom.mk₀ 0 rfl (e'.hom.app K)).comp (z.map JH) (add_zero i) := by
    rw [← ShiftedHom.comp_map]
    exact hz
  have hs := congrArg (fun x => T.shiftMap x a b h) hcomp
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, Functor.shiftMap_comp, Functor.shiftMap_comp'] at hs
  change _ ≫ _ ≫ _ = _ ≫ _ ≫ _
  have hP := postHomology_shift G (z.map FH) a b h
  change G.map ((homologyFunctor D c 0).shiftMap (z.map FH) a b h) ≫
      (postHomologyAt G (FH.obj K) b).hom ≫ (T.shift b).map (e'.hom.app K) =
    (postHomologyAt G (FH.obj K) a).hom ≫ (T.shift a).map (e'.hom.app K) ≫
      T.shiftMap (z.map JH) a b h
  rw [reassoc_of% hP, hs]

set_option backward.isDefEq.respectTransparency false in
/-- Exact postcomposition preserves the action of native self-Ext on
left-derived functors, with the usual comparison on actual homology. -/
theorem derivedAction_exactPostComposite (e : F ⋙ G ≅ J) {i n k : ℕ}
    (x : Ext X X i) (h : i + k = n) :
    G.map (derivedAction P F x h) ≫ (exactPostCompositeIso F G J P e k).hom =
      (exactPostCompositeIso F G J P e n).hom ≫ derivedAction P J x h := by
  obtain ⟨z, rfl⟩ := exists_nativeCocycle P x
  let c := ComplexShape.up ℤ
  let H (l : ℕ) := cochainHomologyIsoLeftDerived F P l
  let I (l : ℕ) := cochainHomologyIsoLeftDerived J P l
  let U (l : ℕ) := exactPostCompositeIso F G J P e l
  let M (l : ℕ) :=
    (postHomologyAt G ((F.mapHomologicalComplex c).obj P.cochainComplex) (-(l : ℤ))).hom ≫
    (homologyFunctor E c (-(l : ℤ))).map ((compIso F G J e c).hom.app P.cochainComplex)
  have hf (l : ℕ) : G.map (H l).hom ≫ (U l).hom = M l ≫ (I l).hom := by
    simpa only [M, Category.assoc] using exactPostCompositeIso_frame F G J P e l
  have hn : (U n).hom ≫ (I n).inv = G.map (H n).inv ≫ M n := by
    apply (cancel_mono (I n).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hf, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]
  have ha :
      G.map ((homologyFunctor D c 0).shiftMap
        (ShiftedHom.map (Cocycle.equivHomShift.symm z) (F.mapHomologicalComplex c))
        (-(n : ℤ)) (-(k : ℤ)) (by omega)) ≫ M k =
        M n ≫ (homologyFunctor E c 0).shiftMap
          (ShiftedHom.map (Cocycle.equivHomShift.symm z) (J.mapHomologicalComplex c))
          (-(n : ℤ)) (-(k : ℤ)) (by omega) :=
    by simpa only [M, Category.assoc] using
      postComposite_shift F G J e (Cocycle.equivHomShift.symm z) (-(n : ℤ)) (-(k : ℤ)) (by omega)
  rw [derivedAction_onCochain, derivedAction_onCochain]
  change G.map ((H n).inv ≫ _ ≫ (H k).hom) ≫ (U k).hom =
    (U n).hom ≫ (I n).inv ≫ _ ≫ (I k).hom
  simp only [Functor.map_comp, Category.assoc, hf k, reassoc_of% hn]
  simpa only [Category.assoc, c] using congrArg (fun t => G.map (H n).inv ≫ t ≫ (I k).hom) ha

end DerivedPost


section PostDegreeZero

open CategoryTheory.Abelian

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
  [EnoughProjectives C] (F : C ⥤ D) (G : D ⥤ E) (J : C ⥤ E)
  [F.Additive] [G.Additive] [J.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X : C} (P : ProjectiveResolution X)

private def degreeZeroQuotient {L : Type*} [Category L] [Abelian L] (K : ChainComplex L ℕ) :
    K.X 0 ⟶ K.homology 0 :=
  (ChainComplex.cycles₀Iso K).inv ≫ K.homologyπ 0

private instance degreeZeroQuotient_epi {L : Type*} [Category L] [Abelian L] (K : ChainComplex L ℕ) :
    Epi (degreeZeroQuotient K) := by unfold degreeZeroQuotient; infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem degreeZeroQuotient_natural {L : Type*} [Category L] [Abelian L] {K K' : ChainComplex L ℕ}
    (w : K ⟶ K') :
    degreeZeroQuotient K ≫ (homologyFunctor L (.down ℕ) 0).map w =
      w.f 0 ≫ degreeZeroQuotient K' := by
  let i := ChainComplex.cycles₀Iso K
  let j := ChainComplex.cycles₀Iso K'
  have hn : cyclesMap w 0 ≫ j.hom = i.hom ≫ w.f 0 := cyclesMap_i w 0
  have h : i.inv ≫ cyclesMap w 0 = w.f 0 ≫ j.inv := by
    apply (cancel_mono j.hom).mp
    simp only [Category.assoc, hn, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hπ : K.homologyπ 0 ≫ (homologyFunctor L (.down ℕ) 0).map w =
      cyclesMap w 0 ≫ K'.homologyπ 0 := homologyπ_naturality w 0
  change (i.inv ≫ K.homologyπ 0) ≫ _ = w.f 0 ≫ (j.inv ≫ K'.homologyπ 0)
  rw [Category.assoc, hπ, ← Category.assoc, h, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
omit [EnoughProjectives C] in
private theorem degreeZeroQuotient_augmentation :
    degreeZeroQuotient ((F.mapHomologicalComplex (.down ℕ)).obj P.complex) ≫
      (ChainComplex.isoHomologyι₀ ((F.mapHomologicalComplex (.down ℕ)).obj P.complex)).hom ≫
        P.fromLeftDerivedZero' F =
      F.map (P.π.f 0) := by
  let K := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
  let i := ChainComplex.cycles₀Iso K
  let j := ChainComplex.isoHomologyι₀ K
  have hπ : K.homologyπ 0 ≫ j.hom = i.hom ≫ K.pOpcycles 0 := homology_π_ι (K := K) 0
  change (i.inv ≫ K.homologyπ 0) ≫ j.hom ≫ P.fromLeftDerivedZero' F = _
  rw [Category.assoc, reassoc_of% hπ, Iso.inv_hom_id_assoc]
  exact ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero' P F

set_option backward.isDefEq.respectTransparency false in
private theorem degreeZeroQuotient_post (K : ChainComplex D ℕ) :
    G.map (degreeZeroQuotient K) ≫ (postHomologyAt G K 0).hom =
      degreeZeroQuotient ((G.mapHomologicalComplex (.down ℕ)).obj K) := by
  let L := (G.mapHomologicalComplex (.down ℕ)).obj K
  let e := ((K.sc 0).mapCyclesIso G).inv
  have h : G.map (ChainComplex.cycles₀Iso K).inv ≫ e = (ChainComplex.cycles₀Iso L).inv := by
    apply (cancel_mono (L.iCycles 0)).mp
    have hi : e ≫ L.iCycles 0 = G.map (K.iCycles 0) := by
      change ((K.sc 0).mapCyclesIso G).inv ≫ ((K.sc 0).map G).iCycles = _
      rw [← (K.sc 0).mapCyclesIso_hom_iCycles G, Iso.inv_hom_id_assoc]
      rfl
    rw [Category.assoc, hi, ← G.map_comp]
    change G.map ((ChainComplex.cycles₀Iso K).inv ≫ (ChainComplex.cycles₀Iso K).hom) =
      (ChainComplex.cycles₀Iso L).inv ≫ (ChainComplex.cycles₀Iso L).hom
    rw [Iso.inv_hom_id, Iso.inv_hom_id, G.map_id]
    rfl
  have hp : G.map (K.homologyπ 0) ≫ (postHomologyAt G K 0).hom = e ≫ L.homologyπ 0 :=
    mapHomologyIso_inv_π G (K.sc 0)
  unfold degreeZeroQuotient
  rw [G.map_comp, Category.assoc, hp, ← Category.assoc, h]

set_option backward.isDefEq.respectTransparency false in
/-- The exact postcomposition comparison respects the degree-zero
augmentation to the underived composite. -/
theorem exactPostCompositeIso_hom_zero (e : F ⋙ G ≅ J) :
    (exactPostCompositeIso F G J P e 0).hom ≫ J.fromLeftDerivedZero.app X =
      G.map (F.fromLeftDerivedZero.app X) ≫ e.hom.app X := by
  let c := ComplexShape.down ℕ
  let K := (F.mapHomologicalComplex c).obj P.complex
  let L := (J.mapHomologicalComplex c).obj P.complex
  let w := (compIso F G J e c).hom.app P.complex
  have h : (postHomologyAt G K 0).hom ≫ (homologyFunctor E c 0).map w ≫
        (ChainComplex.isoHomologyι₀ L).hom ≫ P.fromLeftDerivedZero' J =
      G.map ((ChainComplex.isoHomologyι₀ K).hom ≫ P.fromLeftDerivedZero' F) ≫ e.hom.app X := by
    apply (cancel_epi (G.map (degreeZeroQuotient K))).mp
    let q := degreeZeroQuotient K
    have hu : degreeZeroQuotient ((G.mapHomologicalComplex c).obj K) ≫ (homologyFunctor E c 0).map w =
        w.f 0 ≫ degreeZeroQuotient L := degreeZeroQuotient_natural w
    have hL := degreeZeroQuotient_augmentation J P
    have hK := degreeZeroQuotient_augmentation F P
    rw [← Category.assoc, degreeZeroQuotient_post, reassoc_of% hu, hL, ← G.map_comp_assoc, hK]
    exact (e.hom.naturality (P.π.f 0)).symm
  rw [ProjectiveResolution.fromLeftDerivedZero_eq P F, ProjectiveResolution.fromLeftDerivedZero_eq P J]
  simp only [exactPostCompositeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  simpa only [Functor.map_comp, Category.assoc] using congrArg (G.map (P.isoLeftDerivedObj F 0).hom ≫ ·) h

end PostDegreeZero


section RingPost

open CategoryTheory.Abelian

universe vR

variable {S A B : Type vR} [CommRing S] [CommRing A] [CommRing B]

set_option backward.isDefEq.respectTransparency false in
private theorem exactPostCompositeIso_extendScalars (f : S →+* A) (g : A →+* B) (hg : g.Flat)
    (X : ModuleCat.{vR} S) (n : ℕ) :
    let L := ModuleCat.extendScalars.{vR,vR,vR} f
    let G := ModuleCat.extendScalars.{vR,vR,vR} g
    let F := ModuleCat.extendScalars.{vR,vR,vR} (g.comp f)
    letI : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
    exactPostCompositeIso L G F (ProjectiveResolution.of X) (ModuleCat.extendScalarsComp f g).symm n =
      exactExtensionAfterDerived f g hg X n := by
  let L := ModuleCat.extendScalars.{vR,vR,vR} f
  let G := ModuleCat.extendScalars.{vR,vR,vR} g
  let F := ModuleCat.extendScalars.{vR,vR,vR} (g.comp f)
  let : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  let P := ProjectiveResolution.of X
  let c := ComplexShape.down ℕ
  let e := (ModuleCat.extendScalarsComp f g).symm
  have h : (compIso L G F e c).app P.complex = (extendScalarsCompOnComplex f g P.complex).symm := by
    apply Iso.ext
    ext j : 1
    rfl
  change exactPostCompositeIso L G F P e n = _
  rw [exactPostCompositeIso, exactExtensionAfterDerived, h]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The standard flat extension of the output commutes with the native
degree-lowering Ext operation on derived scalar extension. -/
theorem derivedAction_exactExtensionAfterDerived (f : S →+* A) (g : A →+* B) (hg : g.Flat)
    (X : ModuleCat.{vR} S) [HasDerivedCategory (ModuleCat.{vR} S)] {i n k : ℕ}
    (x : Ext X X i) (h : i + k = n) :
    (ModuleCat.extendScalars g).map (derivedAction (ProjectiveResolution.of X)
      (ModuleCat.extendScalars f) x h) ≫ (exactExtensionAfterDerived f g hg X k).hom =
      (exactExtensionAfterDerived f g hg X n).hom ≫
        derivedAction (ProjectiveResolution.of X) (ModuleCat.extendScalars (g.comp f)) x h := by
  let L := ModuleCat.extendScalars.{vR,vR,vR} f
  let G := ModuleCat.extendScalars.{vR,vR,vR} g
  let F := ModuleCat.extendScalars.{vR,vR,vR} (g.comp f)
  let : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have H := derivedAction_exactPostComposite L G F (ProjectiveResolution.of X)
    (ModuleCat.extendScalarsComp f g).symm x h
  rw [exactPostCompositeIso_extendScalars f g hg, exactPostCompositeIso_extendScalars f g hg] at H
  exact H

set_option backward.isDefEq.respectTransparency false in
/-- The flat post-extension comparison also preserves the actual
degree-zero scalar-extension augmentation. -/
theorem exactExtensionAfterDerived_hom_zero (f : S →+* A) (g : A →+* B) (hg : g.Flat)
    (X : ModuleCat.{vR} S) :
    (exactExtensionAfterDerived f g hg X 0).hom ≫
        (ModuleCat.extendScalars (g.comp f)).fromLeftDerivedZero.app X =
      (ModuleCat.extendScalars g).map ((ModuleCat.extendScalars f).fromLeftDerivedZero.app X) ≫
        (ModuleCat.extendScalarsComp f g).inv.app X := by
  let L := ModuleCat.extendScalars.{vR,vR,vR} f
  let G := ModuleCat.extendScalars.{vR,vR,vR} g
  let F := ModuleCat.extendScalars.{vR,vR,vR} (g.comp f)
  let : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have H := exactPostCompositeIso_hom_zero L G F (ProjectiveResolution.of X) (ModuleCat.extendScalarsComp f g).symm
  rw [exactPostCompositeIso_extendScalars f g hg] at H
  exact H


end RingPost


end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap
