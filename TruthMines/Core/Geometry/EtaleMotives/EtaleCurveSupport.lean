/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.EtaleCompactCechAcyclicity
public import TruthMines.Core.Geometry.EtaleMotives.EtaleCurveDivisorSupport
public import TruthMines.Core.Geometry.EtaleMotives.EtaleClosedImmersionCohomology
public import TruthMines.Core.Geometry.EtaleMotives.FieldCohomology
public import TruthMines.Core.Geometry.EtaleMotives.EtaleGenericDirectStalk

/-!
# Sheaves supported away from the generic points of a curve

For a Noetherian scheme of dimension at most one, an abelian étale
sheaf with zero geometric stalks at every generic point is the genuine
coproduct of its closed-point supported subsheaves. The key finite
support statement is for sections over compact affine étale objects;
no finite support condition is imposed on arbitrary sections.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Limits Opposite
open GrothendieckTopology TopologicalSpace Order IsLocalRing
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.Geometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.Geometry.EtaleMotives.StrictHenselization
open TruthMines.Core.Geometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.Geometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleOpenImmersion
open TruthMines.Core.Geometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.Geometry.EtaleMotives.CurveDivisorSupport
open TruthMines.Core.Geometry.EtaleMotives.EtaleCompactCoproduct
open TruthMines.Core.Geometry.EtaleMotives.EtaleDirectSumModel
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

namespace TruthMines.Core.Geometry.EtaleMotives.EtaleCurveSupport

universe u

variable {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]

/-- Every non-generic point of a scheme of dimension at most one is
closed, without any irreducibility or reducedness assumption. -/
theorem closed_of_not_generic (hd : krullDim X ≤ 1) {x : X}
    (hx : x ∉ genericPoints X) : IsClosed ({x} : Set X) := by
  let C : irreducibleComponents X := ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x⟩
  let η := genericPoints.ofComponent C
  have hη : η.val ⤳ x :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  have hle : x ≤ η.val := Scheme.le_iff_specializes.mpr hη
  have hne : x ≠ η.val := by
    intro h
    apply hx
    rw [h]
    exact η.prop
  have hlt : x < η.val := lt_of_le_not_ge hle
    (fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hη).eq)
  have h₁ : (1 : ℕ∞) ≤ coheight x :=
    (by simp : (1 : ℕ∞) ≤ coheight η.val + 1).trans (Order.coheight_add_one_le hlt)
  apply isClosed_of_closure_subset
  intro y hy
  have hxy : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
  by_contra hne
  have hlt' : y < x := lt_of_le_not_ge hxy (fun h => hne (Set.mem_singleton_iff.mpr
    ((Scheme.le_iff_specializes.mp h).antisymm (Scheme.le_iff_specializes.mp hxy)).eq))
  have h₂ : (2 : ℕ∞) ≤ coheight y :=
    calc
      2 = (1 : ℕ∞) + 1 := by norm_num
      _ ≤ coheight x + 1 := by
        simpa only [add_comm 1 (coheight x)] using add_le_add_right h₁ 1
      _ ≤ coheight y := Order.coheight_add_one_le hlt'
  have h₃ : coheight y ≤ 1 := WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim y).trans hd)
  exact (by norm_num : ¬(2 : ℕ∞) ≤ 1) (h₂.trans h₃)

/-- The coefficient has zero stalk at every geometric generic point. -/
def GenericStalkZero (F : Sheaf X.smallEtaleTopology Ab.{u}) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
    underlyingPoint s ∈ genericPoints X →
    IsZero (((Scheme.pointSmallEtale s).sheafFiber (A:=Ab.{u})).obj F)

variable (F : Sheaf X.smallEtaleTopology Ab.{u}) {V : X.Etale}
  (a : F.obj.obj (op V))

/-- Pointwise vanishing locus formed from images of actual étale
neighborhoods on which the given section is zero. -/
private abbrev ZeroArrow := Σ W : X.Etale, {g : W ⟶ V // F.obj.map g.op a = 0}
private def vanishLocus : Set V.left :=
  ⋃ q : ZeroArrow F a, Set.range q.2.1.left

private theorem vanishLocus_open : IsOpen (vanishLocus F a) :=
  isOpen_iUnion (fun q => q.2.1.left.isOpenMap.isOpen_range)

private theorem genericFiber_vanishes (hF : GenericStalkZero F) (y : V.left)
    (hy : V.hom y ∈ genericPoints X) : y ∈ vanishLocus F a := by
  let Ω := ΩR (V.left.presheaf.stalk y)
  let t := canonicalPoint V.left y
  let s := t ≫ V.hom
  let v : (Φ s).fiber.obj V := Over.homMk t rfl
  have ht : t (closedPoint Ω) = y :=
    calc
      t (closedPoint Ω) = t (default : Spec (.of Ω)) := congrArg t (Subsingleton.elim _ _)
      _ = y := canonicalPoint_x V.left y
  have hs : underlyingPoint s ∈ genericPoints X := by
    change V.hom (t (closedPoint Ω)) ∈ genericPoints X
    rwa [ht]
  have hz := (AddCommGrpCat.isZero_iff_subsingleton.1 (hF Ω s hs)).elim
    ((Φ s).toPresheafFiber V v F.obj a) ((Φ s).toPresheafFiber V v F.obj 0)
  obtain ⟨W,g,w,hgw,h'⟩ := ((Φ s).toPresheafFiber_eq_iff'
    (P:=F.obj) V v a 0).mp hz
  have hzero : F.obj.map g.op a = 0 := h'.trans (map_zero _)
  have hpt : w.left ≫ g.left = t := congrArg Over.Hom.left hgw
  apply Set.mem_iUnion.2
  refine ⟨⟨W,g,hzero⟩,w.left (closedPoint Ω),?_⟩
  exact (congrArg (fun f : Spec (.of Ω) ⟶ V.left => f (closedPoint Ω)) hpt).trans ht

private theorem local_zero_over_vanishLocus {U : X.Etale} (d : U ⟶ V)
    (hd : Set.range d.left ⊆ vanishLocus F a) :
    F.obj.map d.op a = 0 := by
  classical
  have hl (y : U.left) : ∃ (T : X.Etale) (r : T ⟶ U),
      y ∈ Set.range r.left ∧ F.obj.map r.op (F.obj.map d.op a) = 0 := by
    obtain ⟨⟨W,g,hg⟩,y',hy'⟩ := Set.mem_iUnion.1 (hd ⟨y,rfl⟩)
    let P := pullback d.left g.left
    let l := pullback.fst d.left g.left
    let k := pullback.snd d.left g.left
    let T := Scheme.Etale.mk (l ≫ U.hom)
    let r : T ⟶ U := MorphismProperty.Over.homMk l rfl
    let q : T ⟶ W := MorphismProperty.Over.homMk k (by
      change k ≫ W.hom = l ≫ U.hom
      rw [← MorphismProperty.Over.w g,← MorphismProperty.Over.w d,← Category.assoc,
        ← Category.assoc,pullback.condition])
    have eq : r ≫ d = q ≫ g := by
      apply MorphismProperty.Over.Hom.ext
      exact pullback.condition
    obtain ⟨p,hp,-⟩ := Scheme.Pullback.exists_preimage_pullback y y' hy'.symm
    refine ⟨T,r,⟨p,hp⟩,?_⟩
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,eq,op_comp,Functor.map_comp,
      ConcreteCategory.comp_apply,hg,map_zero]
  choose T r hr hzero using hl
  have hcover : Sieve.ofArrows T r ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff,Set.eq_univ_iff_forall]
    intro y
    exact Set.mem_iUnion.2 ⟨y,hr y⟩
  let P := F.obj ⋙ forget Ab.{u}
  have H : Presieve.IsSheaf X.smallEtaleTopology P :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf X.smallEtaleTopology F.obj (forget Ab.{u}) F.property)
  have hs := H _ hcover
  rw [Sieve.ofArrows,← Presieve.isSheafFor_iff_generate] at hs
  apply hs.isSeparatedFor.ext
  rintro W g ⟨i⟩
  change F.obj.map (r i).op (F.obj.map d.op a) = F.obj.map (r i).op 0
  rw [hzero,map_zero]

/-- For a section of a generically zero sheaf over a compact affine
étale neighborhood, the image of its nonvanishing locus lies in a
finite set of closed points of the original scheme. -/
private theorem finiteClosedSupport [IsAffine V.left] (hd : krullDim X ≤ 1)
    (hF : GenericStalkZero F) :
    ∃ T : Set X, T.Finite ∧ (∀ x ∈ T, IsClosed ({x} : Set X)) ∧
      ∀ y : V.left, y ∉ vanishLocus F a → V.hom y ∈ T := by
  letI : Etale V.hom := V.prop
  letI : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian
    (show V.left ⟶ X from V.hom)
  letI : AlgebraicGeometry.IsNoetherian V.left := ⟨⟩
  let S := (vanishLocus F a)ᶜ
  obtain ⟨C,hC,hclosed,hirr,hunion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (vanishLocus_open F a).isClosed_compl
  let q (c : C) := (hirr c.val c.prop).genericPoint
  have hq : ∀ c : C, IsGenericPoint (q c) c.val :=
    fun c => (hirr c.val c.prop).isGenericPoint_genericPoint (hclosed c.val c.prop)
  have hqS (c : C) : q c ∈ S := by
    change q c ∈ (vanishLocus F a)ᶜ
    rw [hunion]
    exact Set.mem_sUnion.2 ⟨c.val,c.prop,(hq c).mem⟩
  let x (c : C) := V.hom (q c)
  have hc (c : C) : IsClosed ({x c} : Set X) :=
    closed_of_not_generic hd (fun hg => hqS c (genericFiber_vanishes F a hF _ hg))
  letI : Finite C := hC
  refine ⟨Set.range x,Set.finite_range x,?_,?_⟩
  · rintro _ ⟨c,rfl⟩
    exact hc c
  · intro y hy
    have hmem : y ∈ ⋃₀ C := hunion ▸ hy
    obtain ⟨c,hc',hy'⟩ := Set.mem_sUnion.1 hmem
    let c' : C := ⟨c,hc'⟩
    have hsp := ((hq c').specializes hy').map V.hom.continuous
    have hm := hsp.mem_closure
    rw [(hc c').closure_eq,Set.mem_singleton_iff] at hm
    exact ⟨c',hm.symm⟩


section Supported
variable (p : ClosedPoint (X:=X))

abbrev pointSupport (F : Sheaf X.smallEtaleTopology Ab.{u}) :=
  (supportKernel (i p)).obj F

abbrev pointSupportMap (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    pointSupport p F ⟶ F := (supportInclusion (i p)).app F

instance : Mono (pointSupportMap p F) := inferInstanceAs (Mono (kernel.ι (supportUnit (i p) F)))

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

theorem supportOutsideZero (h : underlyingPoint s ≠ p.val) :
    IsZero (((Φ s).sheafFiber (A:=Ab.{u})).obj (pointSupport p F)) := by
  let e := (Φ s).sheafFiber.mapIso ((supportImageIso (i p)).app F)
  have hs : s default ∉ Set.range (i p) := by
    rw [Scheme.range_fromSpecResidueField,Set.mem_singleton_iff]
    simpa [underlyingPoint,Subsingleton.elim (default : Spec (.of Ω)) (closedPoint Ω)] using h
  exact (outsideStalkZero (i p) s hs ((supportSheaf (i p)).obj F)).of_iso e

private theorem affineSupportGerm_surj [IsAffine V.left]
    (hd : krullDim X ≤ 1) (hF : GenericStalkZero F)
    (hs : underlyingPoint s = p.val) (v : (Φ s).fiber.obj V) :
    ∃ b : ((Φ s).sheafFiber (A:=Ab.{u})).obj (pointSupport p F),
      (Φ s).sheafFiber.map (pointSupportMap p F) b = (Φ s).toPresheafFiber V v F.obj a := by
  classical
  obtain ⟨T,hT,hcl,hcover⟩ := finiteClosedSupport F a hd hF
  have hclosed : IsClosed (T \ {p.val}) := by
    have he : T \ {p.val} = ⋃ x ∈ T \ {p.val}, ({x} : Set X) := by ext x; simp
    rw [he]
    exact hT.sdiff.isClosed_biUnion (fun x hx => hcl x hx.1)
  let O : X.Opens := ⟨(T \ {p.val})ᶜ,hclosed.isOpen_compl⟩
  let U : V.left.Opens := V.hom ⁻¹ᵁ O
  let W : X.Etale := Scheme.Etale.mk (U.ι ≫ V.hom)
  let r : W ⟶ V := MorphismProperty.Over.homMk U.ι rfl
  let v' : Spec (.of Ω) ⟶ V.left := v.left
  have hv : Set.range v' ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (closedPoint Ω)]
    change V.hom (v' (closedPoint Ω)) ∉ T \ {p.val}
    have h := congrArg (fun f : Spec (.of Ω) ⟶ X => f (closedPoint Ω))
      (show v' ≫ V.hom = s from Over.w v)
    rw [Scheme.Hom.comp_apply,show s (closedPoint Ω) = p.val from hs] at h
    intro hm
    exact hm.2 (Set.mem_singleton_iff.mpr h)
  let t : Spec (.of Ω) ⟶ U.toScheme := IsOpenImmersion.lift U.ι v' hv
  have ht : t ≫ U.ι = v' := IsOpenImmersion.lift_fac _ _ _
  let w : (Φ s).fiber.obj W := Over.homMk t (by
    change t ≫ U.ι ≫ V.hom = s
    rw [← Category.assoc,ht]
    exact (show v' ≫ V.hom = s from Over.w v))
  have hw : (Φ s).fiber.map r w = v := by
    apply Over.OverMorphism.ext
    exact ht
  let o := (openComplement (i p)).ι
  let A := (postcomposeEtale o).obj ((etaleBase o).obj W)
  let q := (postBaseAdjunction o).counit.app W
  have ha : Set.range (q ≫ r).left ⊆ vanishLocus F a := by
    rintro _ ⟨y,rfl⟩
    by_contra hz
    have hxT := hcover _ hz
    have hxO : V.hom ((q ≫ r).left y) ∉ T \ {p.val} := by
      change V.hom (U.ι (q.left y)) ∉ T \ {p.val}
      exact (q.left y).property
    have hxo : V.hom ((q ≫ r).left y) ∈ openComplement (i p) := by
      have h := congrArg (fun f : A.left ⟶ X => f y) (MorphismProperty.Over.w (q ≫ r))
      change V.hom ((q ≫ r).left y) = o (pullback.snd W.hom o y) at h
      rw [h]
      exact (pullback.snd W.hom o y).property
    have hxne : V.hom ((q ≫ r).left y) ≠ p.val := by
      change V.hom ((q ≫ r).left y) ∉ Set.range (i p) at hxo
      rwa [Scheme.range_fromSpecResidueField,Set.mem_singleton_iff] at hxo
    exact hxO ⟨hxT,hxne⟩
  let a' := F.obj.map r.op a
  have hzero : F.obj.map q.op a' = 0 := by
    have h := local_zero_over_vanishLocus F a (q ≫ r) ha
    rwa [op_comp,Functor.map_comp,ConcreteCategory.comp_apply] at h
  let b := (supportSectionsEquiv (i p) F W).symm ⟨a',hzero⟩
  have hb : (pointSupportMap p F).hom.app (op W) b = a' := by
    change ((supportInclusion (i p)).app F).hom.app (op W) b = a'
    rw [← supportSectionsEquiv_apply (i p) F W b]
    change ((supportSectionsEquiv (i p) F W) ((supportSectionsEquiv (i p) F W).symm ⟨a',hzero⟩)).val = a'
    rw [AddEquiv.apply_symm_apply]
  refine ⟨(Φ s).toPresheafFiber W w (pointSupport p F).obj b,?_⟩
  change (Φ s).presheafFiber.map ((pointSupportMap p F).hom)
    ((Φ s).toPresheafFiber W w (pointSupport p F).obj b) = _
  rw [Point.toPresheafFiber_naturality_apply,hb,← hw,← Point.toPresheafFiber_w,
    ConcreteCategory.comp_apply]

theorem supportStalk_surjective (hd : krullDim X ≤ 1)
    (hF : GenericStalkZero F) (hs : underlyingPoint s = p.val) :
    Function.Surjective ((Φ s).sheafFiber.map (pointSupportMap p F)) := by
  intro x
  obtain ⟨U,v,a,rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective (P:=F.obj) x
  obtain ⟨Q,⟨g⟩⟩ := affineInclusion_exists s ((Φ s).fiber.elementsMk U v)
  let V := (affineInclusion s).obj Q |>.obj
  letI : IsAffine V.left := stageAffine s (op Q)
  have hg : (Φ s).fiber.map g.hom Q.val = v := g.map_val
  obtain ⟨b,hb⟩ := affineSupportGerm_surj F (F.obj.map g.hom.op a) p s hd hF hs Q.val
  refine ⟨b,?_⟩
  rwa [← hg,← Point.toPresheafFiber_w,ConcreteCategory.comp_apply]
end Supported

variable (X) in
abbrev closedPointFamily (F : Sheaf X.smallEtaleTopology Ab.{u}) : ClosedPoint (X:=X) →
    Sheaf X.smallEtaleTopology Ab.{u} := fun p => pointSupport p F

def supportedSumToSheaf : sumSheaf (closedPointFamily X F) ⟶ F :=
  sheafDesc _ (fun p => pointSupportMap p F)

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

private theorem supportSumGerm_decompose
    (x : ((Φ s).sheafFiber (A:=Ab.{u})).obj (sumSheaf (closedPointFamily X F))) :
    ∃ (T : Finset (ClosedPoint (X:=X))) (y : ∀ p, ((Φ s).sheafFiber (A:=Ab.{u})).obj (pointSupport p F)),
      x = ∑ p ∈ T, (Φ s).sheafFiber.map (sheafInj (closedPointFamily X F) p) (y p) := by
  let G := sumSheaf (closedPointFamily X F)
  obtain ⟨U,v,a,rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective (P:=G.obj) x
  obtain ⟨Q,⟨g⟩⟩ := affineInclusion_exists s ((Φ s).fiber.elementsMk U v)
  let V := (affineInclusion s).obj Q |>.obj
  letI : IsAffine V.left := stageAffine s (op Q)
  let a' := G.obj.map g.hom.op a
  have hg : (Φ s).fiber.map g.hom Q.val = v := g.map_val
  obtain ⟨T,hT⟩ := section_decompose (closedPointFamily X F) V a'
  let y (p : ClosedPoint (X:=X)) :=
    (Φ s).toPresheafFiber V Q.val (pointSupport p F).obj
      ((sheafProj (closedPointFamily X F) p).hom.app (op V) a')
  refine ⟨T,y,?_⟩
  rw [← hg,← Point.toPresheafFiber_w,ConcreteCategory.comp_apply]
  change (Φ s).toPresheafFiber V Q.val G.obj a' = _
  calc
    _ = (Φ s).toPresheafFiber V Q.val G.obj
        (∑ p ∈ T, (sheafInj (closedPointFamily X F) p).hom.app (op V)
          ((sheafProj (closedPointFamily X F) p).hom.app (op V) a')) :=
      congrArg _ hT
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p hp
      exact ((Φ s).toPresheafFiber_naturality_apply
        (sheafInj (closedPointFamily X F) p).hom V Q.val
        ((sheafProj (closedPointFamily X F) p).hom.app (op V) a')).symm

/-- The canonical closed-point coproduct comparison is bijective on every geometric stalk. -/
theorem supportedSumStalk_bijective (hd : krullDim X ≤ 1) (hF : GenericStalkZero F) :
    Function.Bijective ((Φ s).sheafFiber.map (supportedSumToSheaf F)) := by
  classical
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨T,y,hy⟩ := supportSumGerm_decompose F s x
    by_cases hc : IsClosed ({underlyingPoint s} : Set X)
    · let p : ClosedPoint (X:=X) := ⟨underlyingPoint s,hc⟩
      have hothers (q : ClosedPoint (X:=X)) (hq : q ≠ p) :
          y q = 0 := by
        have hne : underlyingPoint s ≠ q.val := fun h => hq (Subtype.ext h.symm)
        exact (AddCommGrpCat.isZero_iff_subsingleton.1 (supportOutsideZero F q s hne)).elim _ _
      by_cases hp : p ∈ T
      · have hx' : x = (Φ s).sheafFiber.map (sheafInj (closedPointFamily X F) p) (y p) := by
          rw [hy,Finset.sum_eq_single p]
          · intro q hq hne
            rw [hothers q hne,map_zero]
          · exact fun h => False.elim (h hp)
        have hzero : (Φ s).sheafFiber.map (pointSupportMap p F) (y p) = 0 := by
          rw [hx',← ConcreteCategory.comp_apply,← Functor.map_comp,
            supportedSumToSheaf,sheafInj_desc] at hx
          exact hx
        let G := (Φ s).sheafFiber (A:=Ab.{u})
        letI : PreservesLimitsOfShape WalkingCospan G :=
          (show PreservesFiniteLimits G from inferInstance).preservesFiniteLimits WalkingCospan
        letI : G.PreservesMonomorphisms := preservesMonomorphisms_of_preservesLimitsOfShape G
        letI : IsClosedImmersion (i p) := pointClosedImmersion p
        letI : Mono (pointSupportMap p F) := by
          change Mono (kernel.ι (supportUnit (i p) F))
          infer_instance
        have hmono : Mono ((Φ s).sheafFiber.map (pointSupportMap p F)) := by
          change Mono (G.map (pointSupportMap p F))
          exact Functor.map_mono G (pointSupportMap p F)
        have hyy := (AddCommGrpCat.mono_iff_injective _).1 hmono
          (hzero.trans (map_zero _).symm)
        rw [hx',hyy,map_zero]
      · rw [hy]
        apply Finset.sum_eq_zero
        intro q hq
        have hne : q ≠ p := fun h => hp (h ▸ hq)
        rw [hothers q hne,map_zero]
    · rw [hy]
      apply Finset.sum_eq_zero
      intro p hp
      have hne : underlyingPoint s ≠ p.val := fun h => hc (h.symm ▸ p.prop)
      rw [(AddCommGrpCat.isZero_iff_subsingleton.1 (supportOutsideZero F p s hne)).elim (y p) 0,map_zero]
  · intro x
    by_cases hc : IsClosed ({underlyingPoint s} : Set X)
    · let p : ClosedPoint (X:=X) := ⟨underlyingPoint s,hc⟩
      obtain ⟨y,hy⟩ := supportStalk_surjective F p s hd hF rfl x
      refine ⟨(Φ s).sheafFiber.map (sheafInj (closedPointFamily X F) p) y,?_⟩
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,supportedSumToSheaf,sheafInj_desc,hy]
    · have hg : underlyingPoint s ∈ genericPoints X := by
        by_contra h
        exact hc (closed_of_not_generic hd h)
      refine ⟨0,?_⟩
      rw [map_zero]
      exact (AddCommGrpCat.isZero_iff_subsingleton.1 (hF Ω s hg)).elim _ _

/-- A generically zero abelian étale sheaf on a Noetherian curve
is the actual coproduct of its closed-point supported subsheaves. -/
def genericZeroSupportedSumIso (hd : krullDim X ≤ 1) (hF : GenericStalkZero F) :
    sumSheaf (closedPointFamily X F) ≅ F := by
  let f := supportedSumToSheaf F
  have hf : IsIso f := by
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
      Ab.{u}).isIso_iff f |>.2
    rintro ⟨Φ,⟨p⟩⟩
    let s := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
      ⟨p,CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
    change IsIso ((Scheme.pointSmallEtale s).sheafFiber.map f)
    exact (ConcreteCategory.isIso_iff_bijective _).2 (supportedSumStalk_bijective F s hd hF)
  letI := hf
  exact asIso f


open TruthMines.Core.Geometry.EtaleMotives.EtaleCoproductCohomology

/-- When the closed residue fields are separably closed, an arbitrary
generically zero sheaf is globally acyclic in positive degrees. -/
theorem genericZeroCohomology (hd : krullDim X ≤ 1)
    (hres : ∀ p : ClosedPoint (X:=X), IsSepClosed (X.residueField p.val))
    (hF : GenericStalkZero F) (n : ℕ) :
    Subsingleton (etaleH X F (n+1)) := by
  have hpoint (p : ClosedPoint (X:=X)) (q : ℕ) :
      Subsingleton (etaleH X (pointSupport p F) (q+1)) := by
    letI := hres p
    let G := (supportSheaf (i p)).obj F
    let e := (Sheaf.functorH X.smallEtaleTopology (q+1)).mapIso
      ((supportImageIso (i p)).app F)
    letI := subsingleton_etaleH_succ_of_isSepClosed (X.residueField p.val) q G
    letI : Subsingleton ((Sheaf.functorH X.smallEtaleTopology (q+1)).obj
      ((supportSheaf (i p) ⋙ etaleDirectImage (i p)).obj F)) :=
      (closedCohomologyEquiv (i p) G (q+1)).injective.subsingleton
    exact e.addCommGroupIsoToAddEquiv.injective.subsingleton
  letI : Subsingleton ((Sheaf.functorH X.smallEtaleTopology (n+1)).obj
      (sumSheaf (closedPointFamily X F))) := sumGlobalAcyclic n (closedPointFamily X F) hpoint
  exact ((Sheaf.functorH X.smallEtaleTopology (n+1)).mapIso
    (genericZeroSupportedSumIso F hd hF).symm).addCommGroupIsoToAddEquiv.injective.subsingleton

variable {F G : Sheaf X.smallEtaleTopology Ab.{u}} (a : F ⟶ G)
    (ha : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      underlyingPoint s ∈ genericPoints X → IsIso ((Φ s).sheafFiber.map a))

include ha in
theorem genericZeroKernel : GenericStalkZero (kernel a) := by
  intro Ω _ _ s hs
  letI := ha Ω s hs
  exact (isZero_kernel_of_mono ((Φ s).sheafFiber.map a)).of_iso
    (PreservesKernel.iso ((Φ s).sheafFiber (A:=Ab.{u})) a)

include ha in
theorem genericZeroCokernel : GenericStalkZero (cokernel a) := by
  intro Ω _ _ s hs
  letI := ha Ω s hs
  exact (isZero_cokernel_of_epi ((Φ s).sheafFiber.map a)).of_iso
    (PreservesCokernel.iso ((Φ s).sheafFiber (A:=Ab.{u})) a)

include ha in
/-- A comparison that is an isomorphism at every generic geometric
point transfers high-degree cohomology vanishing from its target. -/
theorem highCohomology_of_genericComparison (hd : krullDim X ≤ 1)
    (hres : ∀ p : ClosedPoint (X:=X), IsSepClosed (X.residueField p.val))
    (n : ℕ) (hG : Subsingleton (etaleH X G (n+3))) :
    Subsingleton (etaleH X F (n+3)) := by
  let S₁ := ShortComplex.mk (kernel.ι a) (factorThruImage a)
    (comp_factorThruImage_eq_zero (kernel.condition a))
  let S₂ := ShortComplex.mk (image.ι a) (cokernel.π a)
    (image_ι_comp_eq_zero (cokernel.condition a))
  have h₁ : S₁.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (ShortComplex.exact_kernel a).isColimitImage)
    inferInstance inferInstance
  have h₂ : S₂.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (ShortComplex.exact_cokernel a).isLimitImage')
    inferInstance inferInstance
  have hK := genericZeroCohomology (kernel a) hd hres (genericZeroKernel a ha) (n+2)
  have hQ := genericZeroCohomology (cokernel a) hd hres (genericZeroCokernel a ha) (n+1)
  have hI : Subsingleton (etaleH X (image a) (n+3)) := by
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    have hz : Sheaf.H.map S₂.f (n+3) x = 0 := hG.elim _ _
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ h₂ x hz rfl
    rw [← hy,hQ.elim y 0,map_zero]
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  have hz : Sheaf.H.map S₁.g (n+3) x = 0 := hI.elim _ _
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₂ h₁ x hz
  rw [← hy,hK.elim y 0,map_zero]

end TruthMines.Core.Geometry.EtaleMotives.EtaleCurveSupport
