module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleZariskiTorsors
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleRoots
public import Mathlib.CategoryTheory.ShrinkYoneda

/-! # Restriction of actual pro-étale torsors to Zariski opens
The coefficient is genuine global units and the Zariski carrier is shrunk
using pointwise smallness of a simply transitive units torsor. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

variable (X : Scheme.{u})
def opensProEtale : X.Opens ⥤ X.ProEt :=
  MorphismProperty.Comma.lift X.restrictFunctor (fun U => inferInstanceAs (WeaklyEtale U.ι))
    (fun _ => trivial) (fun _ => trivial)

variable {X}
theorem image_mem {Q : X.ProEt} {U : X.Opens} (f : Q ⟶ (opensProEtale X).obj U)
    (x : Q.left) : Q.hom x ∈ U := by
  have e : f.left ≫ U.ι = Q.hom := MorphismProperty.Over.w f
  rw [← e, Scheme.Hom.comp_apply]
  exact (f.left x).prop

def openFactorPro (Q : X.ProEt) (U : X.Opens) (h : ∀ x : Q.left, Q.hom x ∈ U) :
    Q ⟶ (opensProEtale X).obj U :=
  MorphismProperty.Over.homMk (IsOpenImmersion.lift U.ι Q.hom (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨Q.hom x,h x⟩,rfl⟩)) (IsOpenImmersion.lift_fac _ _ _)

theorem openArrowUniquePro {Q : X.ProEt} {U : X.Opens}
    (f g : Q ⟶ (opensProEtale X).obj U) : f = g := by
  apply (Scheme.ProEt.forget X ⋙ Over.forget X).map_injective
  apply (cancel_mono U.ι).1
  exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm

variable (X)
theorem opensProEtale_compatible : CompatiblePreserving (Scheme.ProEt.topology X) (opensProEtale X) := by
  constructor
  intro F U S x hx V W Q f g a b ha hb eq
  let k := openFactorPro Q (V ⊓ W) (fun y => ⟨image_mem f y,image_mem g y⟩)
  let r : V ⊓ W ⟶ V := homOfLE inf_le_left
  let s : V ⊓ W ⟶ W := homOfLE inf_le_right
  have H := hx r s ha hb (Subsingleton.elim _ _)
  have H' := congrArg (fun z => F.obj.map k.op z) H
  change F.obj.map k.op (F.obj.map ((opensProEtale X).map r).op (x a ha)) =
    F.obj.map k.op (F.obj.map ((opensProEtale X).map s).op (x b hb)) at H'
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at H'
  rw [openArrowUniquePro (k ≫ (opensProEtale X).map r) f,
    openArrowUniquePro (k ≫ (opensProEtale X).map s) g] at H'
  exact H'

theorem opensProEtale_coverPreserving : CoverPreserving (Opens.grothendieckTopology X)
    (Scheme.ProEt.topology X) (opensProEtale X) := by
  constructor
  intro U S hS
  let I := Σ V : X.Opens, { f : V ⟶ U // S f }
  let Y (i : I) := (opensProEtale X).obj i.1
  let q (i : I) : Y i ⟶ (opensProEtale X).obj U := (opensProEtale X).map i.2.val
  have hc : Sieve.ofArrows Y q ∈ Scheme.ProEt.topology X ((opensProEtale X).obj U) := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ProEt.precoverage,Precoverage.mem_comap_iff,Presieve.map_ofArrows]
    apply Scheme.zariskiPrecoverage_le_propQCPrecoverage (P := @WeaklyEtale)
    apply (Scheme.ofArrows_mem_precoverage_iff _).2
    constructor
    · intro x
      obtain ⟨V,f,hf,hx⟩ := (Opens.mem_grothendieckTopology X).1 hS x.val x.prop
      refine ⟨⟨V,⟨f,hf⟩⟩,⟨x.val,hx⟩,?_⟩
      apply Subtype.ext
      exact congrArg Subtype.val (X.homOfLE_apply' f.le x.val hx)
    · intro i
      exact inferInstanceAs (IsOpenImmersion (X.homOfLE i.2.val.le))
  refine GrothendieckTopology.superset_covering _ ?_ hc
  rintro Q k ⟨Y',g,f,⟨idx⟩,rfl⟩
  exact ⟨idx.1,idx.2.val,g,idx.2.prop,rfl⟩

instance opensProEtale_isContinuous : (opensProEtale X).IsContinuous
    (Opens.grothendieckTopology X) (Scheme.ProEt.topology X) :=
  Functor.isContinuous_of_coverPreserving (opensProEtale_compatible X) (opensProEtale_coverPreserving X)

variable {X}
def coeff (U : X.Opensᵒᵖ) : (gmProEtaleSheaf X).obj.obj ((opensProEtale X).op.obj U) ≃+
    (unitSheaf X.sheaf).obj.obj U :=
  (AddEquiv.ulift : ULift.{u+1} ((gmSheaf X).obj.obj ((opensEtale X).op.obj U)) ≃+ _).trans
    ((openGmIso X).app U).addCommGroupIsoToAddEquiv

theorem coeff_natural {U V : X.Opensᵒᵖ} (f : U ⟶ V)
    (a : (gmProEtaleSheaf X).obj.obj ((opensProEtale X).op.obj U)) :
    coeff V ((gmProEtaleSheaf X).obj.map ((opensProEtale X).op.map f) a) =
      (unitSheaf X.sheaf).obj.map f (coeff U a) := by
  change (openGmIso X).hom.app V (((opensEtale X).op ⋙ (gmSheaf X).obj).map f a.down) =
    (unitSheaf X.sheaf).obj.map f ((openGmIso X).hom.app U a.down)
  exact NatTrans.naturality_apply (openGmIso X).hom f a.down

theorem coeff_symm_natural {U V : X.Opensᵒᵖ} (f : U ⟶ V)
    (a : (unitSheaf X.sheaf).obj.obj U) :
    (gmProEtaleSheaf X).obj.map ((opensProEtale X).op.map f) ((coeff U).symm a) =
      (coeff V).symm ((unitSheaf X.sheaf).obj.map f a) := by
  apply (coeff V).injective
  rw [coeff_natural,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

variable (T : AdditiveSheafTorsor (Scheme.ProEt.topology X) (gmProEtaleSheaf X))
abbrev rawRestriction := (opensProEtale X).op ⋙ T.carrier.obj
instance restriction_small : FunctorToTypes.Small.{u} (rawRestriction T) := by
  intro U
  by_cases h : Nonempty ((rawRestriction T).obj U)
  · obtain ⟨p⟩ := h
    apply small_of_surjective (f := fun a : (unitSheaf X.sheaf).obj.obj U =>
      T.act ((opensProEtale X).op.obj U) ((coeff U).symm a) p)
    intro q
    obtain ⟨a,ha,_⟩ := T.simplyTransitive _ p q
    refine ⟨coeff U a,?_⟩
    change T.act ((opensProEtale X).op.obj U) ((coeff U).symm (coeff U a)) p = q
    rw [AddEquiv.symm_apply_apply]
    exact ha
  · letI : IsEmpty ((rawRestriction T).obj U) := not_nonempty_iff.mp h
    infer_instance

abbrev smallRestriction := FunctorToTypes.shrink.{u} (rawRestriction T)
def fiberEquiv (U : X.Opensᵒᵖ) : (smallRestriction T).obj U ≃ (rawRestriction T).obj U :=
  (equivShrink.{u} _).symm

theorem fiberEquiv_natural {U V : X.Opensᵒᵖ} (f : U ⟶ V) (p : (smallRestriction T).obj U) :
    fiberEquiv T V ((smallRestriction T).map f p) =
      (rawRestriction T).map f (fiberEquiv T U p) :=
  Equiv.symm_apply_apply _ _

def smallRestrictionSheaf : Sheaf (Opens.grothendieckTopology X) (Type u) :=
  ⟨smallRestriction T,by
    rw [isSheaf_iff_isSheaf_of_type]
    apply (Presieve.isSheaf_iff_of_nat_equiv (fun {U} => fiberEquiv T (op U))
      (fun {_ _} f p => fiberEquiv_natural T f.op p)).2
    exact (opensProEtale X).op_comp_isSheaf_of_isSheaf_type _
      ((isSheaf_iff_isSheaf_of_type _ _).1 T.carrier.property)⟩

variable (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (T.carrier.obj.obj (op (Scheme.ProEt.mk U.ι))))

def smallRestrictedTorsor : AdditiveSheafTorsor (Opens.grothendieckTopology X) (unitSheaf X.sheaf) where
  carrier := smallRestrictionSheaf T
  act U a p := (fiberEquiv T U).symm (T.act ((opensProEtale X).op.obj U) ((coeff U).symm a)
    (fiberEquiv T U p))
  act_zero U p := by rw [map_zero,T.act_zero,Equiv.symm_apply_apply]
  act_add U a b p := by rw [map_add,T.act_add,Equiv.apply_symm_apply]
  map_act {U V} f a p := by
    apply (fiberEquiv T V).injective
    change fiberEquiv T V ((smallRestriction T).map f ((fiberEquiv T U).symm _)) =
      fiberEquiv T V ((fiberEquiv T V).symm _)
    rw [fiberEquiv_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change T.carrier.obj.map ((opensProEtale X).op.map f) (T.act _ _ _) = _
    rw [T.map_act,coeff_symm_natural]
    exact congrArg (T.act _ _) (fiberEquiv_natural T f p).symm
  simplyTransitive U p q := by
    obtain ⟨a,ha,hu⟩ := T.simplyTransitive ((opensProEtale X).op.obj U)
      (fiberEquiv T U p) (fiberEquiv T U q)
    refine ⟨coeff U a,?_,?_⟩
    · change (fiberEquiv T U).symm (T.act _ ((coeff U).symm (coeff U a)) (fiberEquiv T U p)) = q
      rw [AddEquiv.symm_apply_apply,ha,Equiv.symm_apply_apply]
    · intro b hb
      apply (coeff U).symm.injective
      rw [AddEquiv.symm_apply_apply]
      apply hu
      have e := congrArg (fiberEquiv T U) hb
      exact (Equiv.apply_symm_apply _ _).symm.trans e
  locallyInhabited := by
    intro U
    apply (Opens.mem_grothendieckTopology X).2
    intro x hx
    obtain ⟨V,hV,⟨p⟩⟩ := h x
    refine ⟨V ⊓ U,homOfLE inf_le_right,?_ ,hV,hx⟩
    exact ⟨(fiberEquiv T (op (V ⊓ U))).symm
      (T.carrier.obj.map ((opensProEtale X).map (homOfLE inf_le_left : V ⊓ U ⟶ V)).op p)⟩

theorem restricted_delta (U : X.Opensᵒᵖ) (p q : (smallRestrictedTorsor T h).carrier.obj.obj U) :
    (coeff U).symm ((smallRestrictedTorsor T h).delta U p q) =
      T.delta ((opensProEtale X).op.obj U) (fiberEquiv T U p) (fiberEquiv T U q) := by
  apply T.delta_unique
  have e := congrArg (fiberEquiv T U) ((smallRestrictedTorsor T h).delta_spec U p q)
  change fiberEquiv T U ((fiberEquiv T U).symm _) = _ at e
  rwa [Equiv.apply_symm_apply] at e


end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
