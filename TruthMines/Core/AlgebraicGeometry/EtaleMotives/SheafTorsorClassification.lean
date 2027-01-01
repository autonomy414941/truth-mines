module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Abelian sheaf torsors and degree-one cohomology

The canonical class of a torsor is defined using the free abelian
augmentation on its sheaf of local sections. The native Ext class
of the augmentation, pushed along its difference cocycle, gives
the element of native sheaf cohomology.

For every degree-one class, embed the coefficient sheaf in an
injective sheaf, choose a section of the cokernel lifting the
class, and take its actual sheaf of lifts. Conversely, equality of
the classes of two torsors trivializes the difference cocycle on
the product of their local choice presheaves. The resulting local
equivariant translations are independent of choices and glue to
a genuine isomorphism of sheaves of sets. This proves the canonical
bijection of Stacks Project, Cohomology on Sites, Lemma 21.4.3
(tag 03AJ), with the zero class and coefficient-morphism comparison.
There is no assumed global section or objectwise nonemptiness.
-/

@[expose] public section
open CategoryTheory Limits Opposite Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
universe u v w a
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (B : Sheaf J Ab.{w})

/-- A sheaf of sets with locally inhabited simply transitive action of an abelian sheaf. -/
structure AdditiveSheafTorsor where
  carrier : Sheaf J (Type w)
  act : ∀ U : Cᵒᵖ, B.obj.obj U → carrier.obj.obj U → carrier.obj.obj U
  act_zero : ∀ U p, act U 0 p = p
  act_add : ∀ U r s p, act U (r+s) p = act U r (act U s p)
  map_act : ∀ {U V : Cᵒᵖ} (g : U ⟶ V) (b : B.obj.obj U) (p : carrier.obj.obj U),
    carrier.obj.map g (act U b p) = act V (B.obj.map g b) (carrier.obj.map g p)
  simplyTransitive : ∀ U (p q : carrier.obj.obj U), ∃! b, act U b p = q
  locallyInhabited : LocallyInhabited carrier.obj J

namespace AdditiveSheafTorsor
variable {J B} (T S : AdditiveSheafTorsor J B)

def delta (U : Cᵒᵖ) (p q : T.carrier.obj.obj U) : B.obj.obj U :=
  Classical.choose (T.simplyTransitive U p q)

theorem delta_spec (U : Cᵒᵖ) (p q : T.carrier.obj.obj U) :
    T.act U (T.delta U p q) p = q :=
  (Classical.choose_spec (T.simplyTransitive U p q)).1

theorem delta_unique (U : Cᵒᵖ) (p q : T.carrier.obj.obj U) (r : B.obj.obj U)
    (h : T.act U r p = q) : r = T.delta U p q :=
  (Classical.choose_spec (T.simplyTransitive U p q)).2 r h

@[simp] theorem delta_self (U : Cᵒᵖ) (p : T.carrier.obj.obj U) : T.delta U p p = 0 :=
  (T.delta_unique U p p 0 (T.act_zero U p)).symm

theorem delta_add (U : Cᵒᵖ) (p q r : T.carrier.obj.obj U) :
    T.delta U p q + T.delta U q r = T.delta U p r := by
  apply T.delta_unique
  rw [add_comm, T.act_add, T.delta_spec, T.delta_spec]

theorem delta_map {U V : Cᵒᵖ} (g : U ⟶ V) (p q : T.carrier.obj.obj U) :
    B.obj.map g (T.delta U p q) = T.delta V (T.carrier.obj.map g p) (T.carrier.obj.map g q) := by
  apply T.delta_unique
  rw [← T.map_act, T.delta_spec]

def cocycle : Cocycle T.carrier.obj B.obj where
  val := T.delta
  cocycle := T.delta_add
  naturality := T.delta_map

structure EquivariantIso where
  iso : T.carrier ≅ S.carrier
  equivariant : ∀ U (b : B.obj.obj U) (p : T.carrier.obj.obj U),
    iso.hom.hom.app U (T.act U b p) = S.act U b (iso.hom.hom.app U p)

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
  [HasExt.{a} (Sheaf J Ab.{w})]

def classH : B.H 1 := cocycleClass T.carrier.obj J B T.locallyInhabited T.cocycle

theorem equivariantIso_class (e : EquivariantIso T S) : T.classH = S.classH := by
  have h := cocycleClass_refine S.carrier.obj J B S.locallyInhabited
    T.locallyInhabited S.cocycle e.iso.hom.hom
  have he : S.cocycle.refine e.iso.hom.hom = T.cocycle := by
    apply Cocycle.ext
    funext U p q
    change S.delta U (e.iso.hom.hom.app U p) (e.iso.hom.hom.app U q) = T.delta U p q
    symm
    apply S.delta_unique
    rw [← e.equivariant, T.delta_spec]
  rw [he] at h
  exact h

end AdditiveSheafTorsor

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
open CategoryTheory Limits Opposite Abelian
variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type w)

private def pairAsKernelElement (U : Cᵒᵖ) (p q : P.obj U) :
    (augmentationKernel P).obj U := by
  let e := (PreservesKernel.iso ((evaluation Cᵒᵖ Ab.{w}).obj U) (augmentationPresheaf P)) ≪≫
    AddCommGrpCat.kernelIsoKer ((augmentationPresheaf P).app U)
  let y : ((augmentationPresheaf P).app U).hom.ker :=
    ⟨FreeAbelianGroup.of q - FreeAbelianGroup.of p, by
      change augmentationUp _ (FreeAbelianGroup.of q - FreeAbelianGroup.of p) = 0
      rw [map_sub, augmentationUp_eq, augmentationUp_eq, augmentation_of, augmentation_of, sub_self]⟩
  exact e.inv y

private theorem pairAsKernelElement_value (U : Cᵒᵖ) (p q : P.obj U) :
    kernelValue P U (pairAsKernelElement P U p q) = FreeAbelianGroup.of q - FreeAbelianGroup.of p := by
  let y : ((augmentationPresheaf P).app U).hom.ker :=
    ⟨FreeAbelianGroup.of q - FreeAbelianGroup.of p, by
      change augmentationUp _ (FreeAbelianGroup.of q - FreeAbelianGroup.of p) = 0
      rw [map_sub, augmentationUp_eq, augmentationUp_eq, augmentation_of, augmentation_of, sub_self]⟩
  have h := PreservesKernel.iso_inv_ι ((evaluation Cᵒᵖ Ab.{w}).obj U) (augmentationPresheaf P)
  change (PreservesKernel.iso ((evaluation Cᵒᵖ Ab.{w}).obj U) (augmentationPresheaf P)).inv ≫
    (kernel.ι (augmentationPresheaf P)).app U = _ at h
  have h' := congr($(h) ((AddCommGrpCat.kernelIsoKer ((augmentationPresheaf P).app U)).inv y))
  have h'' := congr($(AddCommGrpCat.kernelIsoKer_inv_comp_ι ((augmentationPresheaf P).app U)) y)
  change ((kernel.ι (augmentationPresheaf P)).app U)
    ((PreservesKernel.iso ((evaluation Cᵒᵖ Ab.{w}).obj U) (augmentationPresheaf P)).inv
      ((AddCommGrpCat.kernelIsoKer ((augmentationPresheaf P).app U)).inv y)) = _
  exact h'.trans h''

variable {P} {A : Cᵒᵖ ⥤ Ab.{w}}
private theorem pairKernel_eval (c : Cocycle P A) (U : Cᵒᵖ) (p q : P.obj U) :
    cocycleEvaluation c U (pairAsKernelElement P U p q) = c.val U p q := by
  have hzero : c.val U p p = 0 := by
    have h := c.cocycle U p p p
    exact add_left_cancel (show c.val U p p + c.val U p p = c.val U p p + 0 by simpa using h)
  rw [cocycleEvaluation_base c U p, pairAsKernelElement_value, map_sub,
    FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hzero, sub_zero]

theorem cocycleKernelMap_injective :
    Function.Injective (cocycleKernelMap (P := P) (A := A)) := by
  intro c d h
  apply Cocycle.ext
  funext U p q
  have h' := congrArg (fun f : augmentationKernel P ⟶ A => f.app U (pairAsKernelElement P U p q)) h
  change cocycleEvaluation c U (pairAsKernelElement P U p q) =
    cocycleEvaluation d U (pairAsKernelElement P U p q) at h'
  rw [pairKernel_eval, pairKernel_eval] at h'
  exact h'

variable (P) (J : GrothendieckTopology C) [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
  (B : Sheaf J Ab.{w}) [HasExt.{a} (Sheaf J Ab.{w})]

theorem cocycleClass_zero_iff_coboundary (hP : LocallyInhabited P J) (c : Cocycle P B.obj) :
    cocycleClass P J B hP c = 0 ↔ ∃ b : P ⟶ B.obj ⋙ forget Ab.{w}, cocycleCoboundary b = c := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ (augmentation_shortExact P J hP) B
      (Ext.mk₀ (cocycleSheafMap P J B c)) (add_zero 1) h
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    have hg := (Ext.mk₀_bijective _ _).1 (by simpa only [Ext.mk₀_comp_mk₀] using hx)
    let g₁ : (presheafToSheaf J Ab.{w}).obj (freePresheaf P) ⟶ B := g
    let g' : freePresheaf P ⟶ B.obj := (sheafificationAdjunction J Ab.{w}).homEquiv _ _ g₁
    let b : P ⟶ B.obj ⋙ forget Ab.{w} := {
      app U := ↾fun p => g'.app U (FreeAbelianGroup.of p)
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro p
        have h' := congr($(g'.naturality f) (FreeAbelianGroup.of p))
        change g'.app V (FreeAbelianGroup.map (P.map f) (FreeAbelianGroup.of p)) =
          B.obj.map f (g'.app U (FreeAbelianGroup.of p)) at h'
        rw [FreeAbelianGroup.map_of_apply] at h'
        exact h' }
    have hb : freeEvaluation b = g' := by
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply FreeAbelianGroup.lift_ext
      intro p
      exact FreeAbelianGroup.lift_apply_of _ _
    refine ⟨b, cocycleKernelMap_injective ?_⟩
    apply ((sheafificationAdjunction J Ab.{w}).homEquiv _ _).symm.injective
    change cocycleSheafMap P J B (cocycleCoboundary b) = cocycleSheafMap P J B c
    rw [cocycleSheafMap_coboundary, hb]
    change (presheafToSheaf J Ab.{w}).map (kernel.ι (augmentationPresheaf P)) ≫
      ((sheafificationAdjunction J Ab.{w}).homEquiv _ _).symm
        (((sheafificationAdjunction J Ab.{w}).homEquiv _ _) g₁) = _
    rw [Equiv.symm_apply_apply]
    exact hg
  · rintro ⟨b, rfl⟩
    exact cocycleClass_coboundary P J B hP b

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable (S : ShortComplex (Sheaf J Ab.{w})) (hS : S.ShortExact)

variable (q : ((presheafToSheaf J Ab.{w}).obj ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) ⟶ S.X₃)

def localLiftValue (U : Cᵒᵖ) : S.X₃.obj.obj U :=
  q.hom.app U ((toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).app U (ULift.up 1))

theorem localLiftValue_map {U V : Cᵒᵖ} (f : U ⟶ V) :
    S.X₃.obj.map f (localLiftValue S q U) = localLiftValue S q V := by
  have h : (toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).app U ≫ q.hom.app U ≫ S.X₃.obj.map f =
      (toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).app V ≫ q.hom.app V := by
    rw [← q.hom.naturality, ← Category.assoc]
    have ht := (toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).naturality f
    change 𝟙 _ ≫ _ = (toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).app U ≫ _ at ht
    rw [← ht, Category.id_comp]
  exact congr($(h) (ULift.up 1))

def liftFiberPresheaf : Cᵒᵖ ⥤ Type w where
  obj U := { x : S.X₂.obj.obj U // S.g.hom.app U x = localLiftValue S q U }
  map f := ↾fun x => ⟨S.X₂.obj.map f x.1, by
    have h := congr($(S.g.hom.naturality f) x.1)
    change S.g.hom.app _ (S.X₂.obj.map f x.1) = S.X₃.obj.map f (S.g.hom.app _ x.1) at h
    rw [h, x.2, localLiftValue_map]⟩
  map_id U := by
    ext x
    change S.X₂.obj.map (𝟙 U) x.1 = x.1
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    ext x
    change S.X₂.obj.map (f ≫ g) x.1 = S.X₂.obj.map g (S.X₂.obj.map f x.1)
    rw [CategoryTheory.Functor.map_comp]
    rfl

omit [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}] in
private theorem underlyingType_isSheaf (A : Sheaf J Ab.{w}) :
    Presieve.IsSheaf J (A.obj ⋙ forget Ab.{w}) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose J (forget Ab.{w})).obj A).property

def liftFiberSheaf : Sheaf J (Type w) := ⟨liftFiberPresheaf S q, by
  apply (isSheaf_iff_isSheaf_of_type _ _).2
  intro U R hR a ha
  let I := S.X₂.obj ⋙ forget Ab.{w}
  let Q := S.X₃.obj ⋙ forget Ab.{w}
  let b : Presieve.FamilyOfElements I R.arrows := fun V f hf => (a f hf).1
  have hb : b.Compatible := by
    intro V₁ V₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h
    exact congrArg Subtype.val (ha f₁ f₂ hg₁ hg₂ h)
  let hi := underlyingType_isSheaf S.X₂ R hR
  let hq := underlyingType_isSheaf S.X₃ R hR
  let t := hi.amalgamate b hb
  have ht : S.g.hom.app (op U) t = localLiftValue S q (op U) := by
    apply hq.isSeparatedFor.ext
    intro V f hf
    have h := congr($(S.g.hom.naturality f.op) t)
    change S.X₃.obj.map f.op (S.g.hom.app (op U) t) =
      S.X₃.obj.map f.op (localLiftValue S q (op U))
    change S.g.hom.app (op V) (S.X₂.obj.map f.op t) =
      S.X₃.obj.map f.op (S.g.hom.app (op U) t) at h
    rw [← h, localLiftValue_map]
    have hw := hi.valid_glue hb f hf
    change S.X₂.obj.map f.op t = (a f hf).1 at hw
    rw [hw]
    exact (a f hf).2
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · intro V f hf
    apply Subtype.ext
    exact hi.valid_glue hb f hf
  · intro t' h'
    apply Subtype.ext
    apply hi.isSeparatedFor.ext
    intro V f hf
    exact (congrArg Subtype.val (h' f hf)).trans (hi.valid_glue hb f hf).symm⟩

include hS in
private theorem pointwiseExactLift (U : Cᵒᵖ) :
    ∀ z : S.X₂.obj.obj U, S.g.hom.app U z = 0 →
      ∃ r : S.X₁.obj.obj U, S.f.hom.app U r = z := by
  let E := sheafToPresheaf J Ab.{w} ⋙ (evaluation Cᵒᵖ Ab.{w}).obj U
  have h : (S.map E).Exact := hS.exact.map_of_mono_of_preservesKernel E hS.mono_f inferInstance
  exact (ShortComplex.ab_exact_iff (S.map E)).1 h

include hS in
private theorem pointwiseMonoLift (U : Cᵒᵖ) :
    Function.Injective (S.f.hom.app U) := by
  let E := sheafToPresheaf J Ab.{w} ⋙ (evaluation Cᵒᵖ Ab.{w}).obj U
  letI := hS.mono_f
  have h : Mono (E.map S.f) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 h

private theorem pointwiseCompositionZero (U : Cᵒᵖ) (b : S.X₁.obj.obj U) :
    S.g.hom.app U (S.f.hom.app U b) = 0 := by
  exact congr($((sheafToPresheaf J Ab.{w}).congr_map S.zero).app U b)

def liftFiberTorsor : AdditiveSheafTorsor J S.X₁ where
  carrier := liftFiberSheaf S q
  act U b p := ⟨S.f.hom.app U b + p.1, by
    change S.g.hom.app U (S.f.hom.app U b + p.1) = localLiftValue S q U
    rw [map_add, pointwiseCompositionZero, zero_add, p.2]⟩
  act_zero U p := by
    apply Subtype.ext
    change S.f.hom.app U 0 + p.1 = p.1
    rw [map_zero, zero_add]
  act_add U r s p := by
    apply Subtype.ext
    change S.f.hom.app U (r+s) + p.1 = S.f.hom.app U r + (S.f.hom.app U s + p.1)
    rw [map_add, add_assoc]
  map_act := by
    intro U V f b p
    apply Subtype.ext
    change S.X₂.obj.map f (S.f.hom.app U b + p.1) =
      S.f.hom.app V (S.X₁.obj.map f b) + S.X₂.obj.map f p.1
    rw [map_add]
    have h := congr($(S.f.hom.naturality f) b)
    exact congrArg (· + S.X₂.obj.map f p.1) h.symm
  simplyTransitive := by
    intro U p p'
    have hz : S.g.hom.app U (p'.1-p.1) = 0 := by
      rw [map_sub, p'.2, p.2, sub_self]
    obtain ⟨r, hr⟩ := pointwiseExactLift S hS U _ hz
    refine ⟨r, ?_, ?_⟩
    · apply Subtype.ext
      change S.f.hom.app U r + p.1 = p'.1
      rw [hr]
      abel
    · intro a ha
      apply pointwiseMonoLift S hS U
      have hh := congrArg Subtype.val ha
      change S.f.hom.app U a + p.1 = p'.1 at hh
      rw [hr]
      exact eq_sub_of_add_eq hh
  locallyInhabited := by
    letI := hS.epi_g
    letI : Sheaf.IsLocallySurjective S.g := (Sheaf.isLocallySurjective_iff_epi' Ab.{w} S.g).2 inferInstance
    intro U
    refine GrothendieckTopology.superset_covering _ ?_ (Presheaf.imageSieve_mem J S.g.hom (localLiftValue S q (op U)))
    rintro V f ⟨p, hp⟩
    exact ⟨⟨p, hp.trans (localLiftValue_map S q f.op)⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
variable {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w}
variable {A B : Cᵒᵖ ⥤ Ab.{w}}

def Cocycle.postcomp (c : Cocycle P A) (g : A ⟶ B) : Cocycle P B where
  val U p q := g.app U (c.val U p q)
  cocycle U p q r := by rw [← map_add, c.cocycle]
  naturality f p q := by
    rw [← c.naturality]
    exact congr($(g.naturality f) (c.val _ p q)) |>.symm

theorem cocycleKernelMap_postcomp (c : Cocycle P A) (g : A ⟶ B) :
    cocycleKernelMap (c.postcomp g) = cocycleKernelMap c ≫ g := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change cocycleEvaluation (c.postcomp g) U x = g.app U (cocycleEvaluation c U x)
  classical
  by_cases h : Nonempty (P.obj U)
  · let p := Classical.choice h
    rw [cocycleEvaluation_base (c.postcomp g) U p, cocycleEvaluation_base c U p]
    exact FreeAbelianGroup.lift_comp_apply _ _ (g.app U).hom
  · rw [cocycleEvaluation_empty _ U h, cocycleEvaluation_empty _ U h, map_zero]

variable (J : GrothendieckTopology C) [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]
theorem cocycleSheafMap_postcomp {A B : Sheaf J Ab.{w}} (c : Cocycle P A.obj) (g : A ⟶ B) :
    cocycleSheafMap P J B (c.postcomp g.hom) = cocycleSheafMap P J A c ≫ g := by
  rw [cocycleSheafMap, cocycleKernelMap_postcomp, cocycleSheafMap]
  exact (sheafificationAdjunction J Ab.{w}).homEquiv_naturality_right_symm _ _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable (S : ShortComplex (Sheaf J Ab.{w})) (hS : S.ShortExact)
variable (q : ((presheafToSheaf J Ab.{w}).obj ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) ⟶ S.X₃)
variable [HasExt.{a} (Sheaf J Ab.{w})]

abbrev liftFiberProj : (liftFiberTorsor S hS q).carrier.obj ⟶ S.X₂.obj ⋙ forget Ab.{w} where
  app U := ↾fun p => p.1
  naturality := by intros; rfl

def liftFiberEval : (presheafToSheaf J Ab.{w}).obj
    (freePresheaf (liftFiberTorsor S hS q).carrier.obj) ⟶ S.X₂ :=
  (sheafificationAdjunction J Ab.{w}).homEquiv _ _ |>.symm
    (freeEvaluation (liftFiberProj S hS q))

theorem liftFiberCocycle_image :
    (liftFiberTorsor S hS q).cocycle.postcomp S.f.hom =
      cocycleCoboundary (liftFiberProj S hS q) := by
  apply Cocycle.ext
  funext U p p'
  have h := congrArg Subtype.val ((liftFiberTorsor S hS q).delta_spec U p p')
  change S.f.hom.app U ((liftFiberTorsor S hS q).delta U p p') + p.1 = p'.1 at h
  exact eq_sub_of_add_eq h

theorem liftFiberEval_left :
    (presheafToSheaf J Ab.{w}).map (kernel.ι (augmentationPresheaf (liftFiberTorsor S hS q).carrier.obj)) ≫
      liftFiberEval S hS q =
    cocycleSheafMap (liftFiberTorsor S hS q).carrier.obj J S.X₁ (liftFiberTorsor S hS q).cocycle ≫ S.f := by
  rw [← cocycleSheafMap_postcomp, liftFiberCocycle_image, cocycleSheafMap_coboundary]
  rfl

private theorem liftFiberEval_right_presheaf :
    freeEvaluation (liftFiberProj S hS q) ≫ S.g.hom =
      augmentationPresheaf (liftFiberTorsor S hS q).carrier.obj ≫ toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ≫ q.hom := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply FreeAbelianGroup.lift_ext
  intro p
  change S.g.hom.app U (FreeAbelianGroup.lift (liftFiberProj S hS q |>.app U) (FreeAbelianGroup.of p)) =
    q.hom.app U ((toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).app U
      (augmentationUp _ (FreeAbelianGroup.of p)))
  rw [FreeAbelianGroup.lift_apply_of, augmentationUp_eq, augmentation_of]
  exact p.2

theorem liftFiberEval_right :
    liftFiberEval S hS q ≫ S.g =
      (presheafToSheaf J Ab.{w}).map (augmentationPresheaf (liftFiberTorsor S hS q).carrier.obj) ≫ q := by
  apply ((sheafificationAdjunction J Ab.{w}).homEquiv _ S.X₃).injective
  rw [Adjunction.homEquiv_naturality_right, liftFiberEval, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_left]
  rw [Adjunction.homEquiv_unit]
  exact liftFiberEval_right_presheaf S hS q

def liftFiberAugmentationMap :
    sheafifiedAugmentationComplex (liftFiberTorsor S hS q).carrier.obj J ⟶ S where
  τ₁ := cocycleSheafMap _ J S.X₁ (liftFiberTorsor S hS q).cocycle
  τ₂ := liftFiberEval S hS q
  τ₃ := q
  comm₁₂ := (liftFiberEval_left S hS q).symm
  comm₂₃ := liftFiberEval_right S hS q

theorem liftFiberTorsor_class :
    (liftFiberTorsor S hS q).classH = (Ext.mk₀ q).comp hS.extClass (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality
    (augmentation_shortExact _ J (liftFiberTorsor S hS q).locallyInhabited) hS
      (liftFiberAugmentationMap S hS q)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})] [EnoughInjectives (Sheaf J Ab.{w})]
variable (B : Sheaf J Ab.{w})

theorem classH_surjective :
    Function.Surjective (fun T : AdditiveSheafTorsor J B => (T.classH : Ext.{a} (((presheafToSheaf J Ab.{w}).obj ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))))) B 1)) := by
  intro ξ
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι B))
  have hS : S.ShortExact := {
    exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have hzero : ξ.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ (((presheafToSheaf J Ab.{w}).obj ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))))) hS ξ
    hzero (show 0+1=1 by rfl)
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  exact ⟨liftFiberTorsor S hS q, (liftFiberTorsor_class S hS q).trans hz⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {B : Sheaf J Ab.{w}} (T S : AdditiveSheafTorsor J B)

abbrev choicePair : Cᵒᵖ ⥤ Type w where
  obj U := T.carrier.obj.obj U × S.carrier.obj.obj U
  map f := ↾fun p => (T.carrier.obj.map f p.1, S.carrier.obj.map f p.2)
  map_id U := by ext p <;> simp
  map_comp f g := by ext p <;> simp

def choiceFst : choicePair T S ⟶ T.carrier.obj where
  app U := ↾Prod.fst
  naturality := by intros; rfl

def choiceSnd : choicePair T S ⟶ S.carrier.obj where
  app U := ↾Prod.snd
  naturality := by intros; rfl

theorem choicePair_locallyInhabited : LocallyInhabited (choicePair T S) J := by
  intro U
  refine GrothendieckTopology.superset_covering _ ?_ (J.intersection_covering
    (T.locallyInhabited U) (S.locallyInhabited U))
  rintro V f ⟨⟨p⟩,⟨q⟩⟩
  exact ⟨(p,q)⟩

def differenceCocycle : Cocycle (choicePair T S) B.obj :=
  (S.cocycle.refine (choiceSnd T S)).add
    ((T.cocycle.refine (choiceFst T S)).postcomp (-𝟙 _))

theorem differenceCocycle_val (U : Cᵒᵖ) (p q : (choicePair T S).obj U) :
    (differenceCocycle T S).val U p q = S.delta U p.2 q.2 - T.delta U p.1 q.1 := by
  change S.delta U p.2 q.2 + -(T.delta U p.1 q.1) = _
  exact (sub_eq_add_neg _ _).symm

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]

theorem differenceCocycle_class :
    cocycleClass (choicePair T S) J B (choicePair_locallyInhabited T S) (differenceCocycle T S) =
      (S.classH : B.H 1) - T.classH := by
  rw [differenceCocycle, cocycleClass_add]
  rw [cocycleClass_refine _ _ _ S.locallyInhabited (choicePair_locallyInhabited T S)]
  have h : cocycleClass (choicePair T S) J B (choicePair_locallyInhabited T S)
      ((T.cocycle.refine (choiceFst T S)).postcomp (-𝟙 B.obj)) =
        -cocycleClass (choicePair T S) J B (choicePair_locallyInhabited T S)
          (T.cocycle.refine (choiceFst T S)) := by
    rw [cocycleClass, cocycleClass]
    have hg : (-𝟙 B : B ⟶ B).hom = -𝟙 B.obj := rfl
    rw [← hg, cocycleSheafMap_postcomp]
    let f : (sheafifiedAugmentationComplex (choicePair T S) J).X₁ ⟶ B :=
      cocycleSheafMap _ J B (T.cocycle.refine (choiceFst T S))
    change (augmentation_shortExact _ J (choicePair_locallyInhabited T S)).extClass.comp
      (Ext.mk₀ (f ≫ (-𝟙 B))) (add_zero 1) = -((augmentation_shortExact _ J
        (choicePair_locallyInhabited T S)).extClass.comp (Ext.mk₀ f) (add_zero 1))
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_neg, Ext.comp_neg, Ext.comp_mk₀_id]
  rw [h, cocycleClass_refine _ _ _ T.locallyInhabited (choicePair_locallyInhabited T S)]
  rw [sub_eq_add_neg]
  rfl

theorem differenceCocycle_coboundary_of_same_class
    (h : (T.classH : B.H 1) = S.classH) :
    ∃ b : choicePair T S ⟶ B.obj ⋙ forget Ab.{w},
      cocycleCoboundary b = differenceCocycle T S := by
  apply (cocycleClass_zero_iff_coboundary _ J B
    (choicePair_locallyInhabited T S) (differenceCocycle T S)).1
  rw [differenceCocycle_class, h, sub_self]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {B : Sheaf J Ab.{w}} (T S : AdditiveSheafTorsor J B)

theorem delta_act (U : Cᵒᵖ) (p x : T.carrier.obj.obj U) (r : B.obj.obj U) :
    T.delta U p (T.act U r x) = r + T.delta U p x := by
  symm
  apply T.delta_unique
  rw [T.act_add, T.delta_spec]

theorem act_injective (U : Cᵒᵖ) (p : T.carrier.obj.obj U) :
    Function.Injective (fun r : B.obj.obj U => T.act U r p) := by
  intro r s h
  exact (T.delta_unique U p _ r h).trans (T.delta_unique U p _ s rfl).symm

variable (b : choicePair T S ⟶ B.obj ⋙ forget Ab.{w})

def pairCochainVal (U : Cᵒᵖ) (p : (choicePair T S).obj U) : B.obj.obj U :=
  b.app U p

def translateAt (U : Cᵒᵖ) (p : (choicePair T S).obj U)
    (x : T.carrier.obj.obj U) : S.carrier.obj.obj U :=
  S.act U (T.delta U p.1 x - pairCochainVal T S b U p) p.2

theorem translateAt_independent (hb : cocycleCoboundary b = differenceCocycle T S)
    (U : Cᵒᵖ) (p q : (choicePair T S).obj U) (x : T.carrier.obj.obj U) :
    translateAt T S b U p x = translateAt T S b U q x := by
  have h := congrArg (fun c : Cocycle (choicePair T S) B.obj => c.val U p q) hb
  change pairCochainVal T S b U q - pairCochainVal T S b U p = (differenceCocycle T S).val U p q at h
  rw [differenceCocycle_val] at h
  have he := T.delta_add U p.1 q.1 x
  have hv : S.delta U p.2 q.2 = T.delta U p.1 q.1 +
      (pairCochainVal T S b U q - pairCochainVal T S b U p) := by
    rw [h]
    abel
  unfold translateAt
  calc
    _ = S.act U ((T.delta U q.1 x - pairCochainVal T S b U q) + S.delta U p.2 q.2) p.2 := by
      apply congrArg (fun r => S.act U r p.2)
      rw [← he, hv]
      abel
    _ = _ := by rw [S.act_add, S.delta_spec]

theorem translateAt_map {U V : Cᵒᵖ} (g : U ⟶ V) (p : (choicePair T S).obj U)
    (x : T.carrier.obj.obj U) :
    S.carrier.obj.map g (translateAt T S b U p x) =
      translateAt T S b V ((choicePair T S).map g p) (T.carrier.obj.map g x) := by
  unfold translateAt
  rw [S.map_act, map_sub, T.delta_map]
  have h := (NatTrans.naturality_apply b g p).symm
  change B.obj.map g (pairCochainVal T S b U p) =
    pairCochainVal T S b V ((choicePair T S).map g p) at h
  rw [h]
  rfl

theorem translateAt_equivariant (U : Cᵒᵖ) (p : (choicePair T S).obj U)
    (r : B.obj.obj U) (x : T.carrier.obj.obj U) :
    translateAt T S b U p (T.act U r x) = S.act U r (translateAt T S b U p x) := by
  unfold translateAt
  rw [T.delta_act, ← S.act_add]
  congr 1
  abel

theorem translateAt_bijective (U : Cᵒᵖ) (p : (choicePair T S).obj U) :
    Function.Bijective (translateAt T S b U p) := by
  constructor
  · intro x y h
    have h' := S.act_injective U p.2 h
    have h'' := sub_left_inj.mp h'
    exact (T.delta_spec U p.1 x).symm.trans
      ((congrArg (fun r => T.act U r p.1) h'').trans (T.delta_spec U p.1 y))
  · intro y
    refine ⟨T.act U (S.delta U p.2 y + pairCochainVal T S b U p) p.1, ?_⟩
    rw [translateAt, T.delta_act, T.delta_self, add_zero, add_sub_cancel_right, S.delta_spec]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {B : Sheaf J Ab.{w}} (T S : AdditiveSheafTorsor J B)
variable (b : choicePair T S ⟶ B.obj ⋙ forget Ab.{w})
variable (hb : cocycleCoboundary b = differenceCocycle T S)

def chosenPair {U V : C} {f : V ⟶ U} (hf : localChoiceSieve (choicePair T S) U f) :
    (choicePair T S).obj (op V) :=
  Classical.choice hf

def translatedFamily (U : C) (x : T.carrier.obj.obj (op U)) :
    Presieve.FamilyOfElements S.carrier.obj (localChoiceSieve (choicePair T S) U).arrows :=
  fun V f hf => translateAt T S b (op V) (chosenPair T S hf) (T.carrier.obj.map f.op x)

include hb in
theorem translatedFamily_compatible (U : C) (x : T.carrier.obj.obj (op U)) :
    (translatedFamily T S b U x).Compatible := by
  intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ h
  change S.carrier.obj.map g₁.op (translateAt T S b _ (chosenPair T S hf₁)
    (T.carrier.obj.map f₁.op x)) =
    S.carrier.obj.map g₂.op (translateAt T S b _ (chosenPair T S hf₂)
    (T.carrier.obj.map f₂.op x))
  rw [translateAt_map, translateAt_map]
  have hx : T.carrier.obj.map g₁.op (T.carrier.obj.map f₁.op x) =
      T.carrier.obj.map g₂.op (T.carrier.obj.map f₂.op x) := by
    have hh := congrArg (fun k : W ⟶ U => T.carrier.obj.map k.op x) h
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hh
  rw [hx]
  exact translateAt_independent T S b hb _ _ _ _

theorem translateCoverSheaf (U : C) :
    (localChoiceSieve (choicePair T S) U).arrows.IsSheafFor S.carrier.obj :=
  (isSheaf_iff_isSheaf_of_type _ _).1 S.carrier.property _
    (choicePair_locallyInhabited T S U)

def translateGlobal (U : C) (x : T.carrier.obj.obj (op U)) : S.carrier.obj.obj (op U) :=
  (translateCoverSheaf T S U).amalgamate (translatedFamily T S b U x)
    (translatedFamily_compatible T S b hb U x)

theorem map_translateGlobal {U V : C} (f : V ⟶ U) (p : (choicePair T S).obj (op V))
    (x : T.carrier.obj.obj (op U)) :
    S.carrier.obj.map f.op (translateGlobal T S b hb U x) =
      translateAt T S b (op V) p (T.carrier.obj.map f.op x) := by
  let hf : localChoiceSieve (choicePair T S) U f := ⟨p⟩
  have h := (translateCoverSheaf T S U).valid_glue (translatedFamily_compatible T S b hb U x) f hf
  change S.carrier.obj.map f.op (translateGlobal T S b hb U x) =
    translateAt T S b (op V) (chosenPair T S hf) (T.carrier.obj.map f.op x) at h
  exact h.trans (translateAt_independent T S b hb _ _ _ _)

theorem translateGlobal_natural {U V : C} (f : V ⟶ U) (x : T.carrier.obj.obj (op U)) :
    S.carrier.obj.map f.op (translateGlobal T S b hb U x) =
      translateGlobal T S b hb V (T.carrier.obj.map f.op x) := by
  apply (translateCoverSheaf T S V).isSeparatedFor.ext
  intro W g hg
  let p := chosenPair T S hg
  have h₁ := map_translateGlobal T S b hb (g ≫ f) p x
  have h₂ := map_translateGlobal T S b hb g p (T.carrier.obj.map f.op x)
  rw [op_comp, Functor.map_comp, Functor.map_comp] at h₁
  exact h₁.trans h₂.symm

theorem translateGlobal_equivariant (U : C) (r : B.obj.obj (op U))
    (x : T.carrier.obj.obj (op U)) :
    translateGlobal T S b hb U (T.act (op U) r x) =
      S.act (op U) r (translateGlobal T S b hb U x) := by
  apply (translateCoverSheaf T S U).isSeparatedFor.ext
  intro V f hf
  let p := chosenPair T S hf
  rw [map_translateGlobal T S b hb f p, T.map_act, translateAt_equivariant,
    S.map_act, map_translateGlobal T S b hb f p]

theorem translateGlobal_injective (U : C) : Function.Injective (translateGlobal T S b hb U) := by
  intro x y h
  let R := localChoiceSieve (choicePair T S) U
  have hi := (isSheaf_iff_isSheaf_of_type _ _).1 T.carrier.property R
    (choicePair_locallyInhabited T S U)
  apply hi.isSeparatedFor.ext
  intro V f hf
  let p := chosenPair T S hf
  have h' := congrArg (fun z => S.carrier.obj.map f.op z) h
  rw [map_translateGlobal T S b hb f p, map_translateGlobal T S b hb f p] at h'
  exact (translateAt_bijective T S b _ p).1 h'

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {B : Sheaf J Ab.{w}} (T S : AdditiveSheafTorsor J B)
variable (b : choicePair T S ⟶ B.obj ⋙ forget Ab.{w})
variable (hb : cocycleCoboundary b = differenceCocycle T S)

def oppositeCochain : choicePair S T ⟶ B.obj ⋙ forget Ab.{w} where
  app U := ↾fun (p : (choicePair S T).obj U) => -pairCochainVal T S b U (p.2,p.1)
  naturality U V f := by
    ext p
    change -pairCochainVal T S b V (T.carrier.obj.map f p.2,S.carrier.obj.map f p.1) =
      B.obj.map f (-pairCochainVal T S b U (p.2,p.1))
    rw [map_neg]
    have hh := NatTrans.naturality_apply b f
      (show (choicePair T S).obj U from (p.2,p.1))
    change pairCochainVal T S b V (T.carrier.obj.map f p.2,S.carrier.obj.map f p.1) =
      B.obj.map f (pairCochainVal T S b U (p.2,p.1)) at hh
    exact congrArg (fun x : B.obj.obj V => -x) hh

include hb in
theorem oppositeCochain_coboundary :
    cocycleCoboundary (oppositeCochain T S b) = differenceCocycle S T := by
  apply Cocycle.ext
  funext U p q
  have h := congrArg (fun c : Cocycle (choicePair T S) B.obj => c.val U (p.2,p.1) (q.2,q.1)) hb
  change pairCochainVal T S b U (q.2,q.1) - pairCochainVal T S b U (p.2,p.1) =
    (differenceCocycle T S).val U (p.2,p.1) (q.2,q.1) at h
  rw [differenceCocycle_val] at h
  change _ = S.delta U p.1 q.1 - T.delta U p.2 q.2 at h
  rw [differenceCocycle_val]
  change -pairCochainVal T S b U (q.2,q.1) - -pairCochainVal T S b U (p.2,p.1) = _
  calc
    _ = -(pairCochainVal T S b U (q.2,q.1) - pairCochainVal T S b U (p.2,p.1)) := by abel
    _ = _ := by rw [h]; abel

theorem translateAt_opposite (U : Cᵒᵖ) (p : (choicePair T S).obj U) (y : S.carrier.obj.obj U) :
    translateAt T S b U p (translateAt S T (oppositeCochain T S b) U (p.2,p.1) y) = y := by
  unfold translateAt
  have h : pairCochainVal S T (oppositeCochain T S b) U (p.2,p.1) =
      -pairCochainVal T S b U p := rfl
  rw [h, T.delta_act, T.delta_self, add_zero, sub_neg_eq_add, add_sub_cancel_right, S.delta_spec]

include hb in
theorem translateGlobal_opposite (U : C) (y : S.carrier.obj.obj (op U)) :
    translateGlobal T S b hb U
      (translateGlobal S T (oppositeCochain T S b) (oppositeCochain_coboundary T S b hb) U y) = y := by
  apply (translateCoverSheaf T S U).isSeparatedFor.ext
  intro V f hf
  let p := chosenPair T S hf
  rw [map_translateGlobal T S b hb f p,
      map_translateGlobal S T (oppositeCochain T S b) (oppositeCochain_coboundary T S b hb) f (p.2,p.1),
      translateAt_opposite]

include hb in
theorem translateGlobal_bijective (U : C) : Function.Bijective (translateGlobal T S b hb U) :=
  ⟨translateGlobal_injective T S b hb U, fun y =>
    ⟨_, translateGlobal_opposite T S b hb U y⟩⟩

def translationHom : T.carrier ⟶ S.carrier where
  hom :=
    { app U := ↾translateGlobal T S b hb (unop U)
      naturality U V f := by
        ext x
        exact (translateGlobal_natural T S b hb f.unop x).symm }

def translationIso : EquivariantIso T S where
  iso := by
    let f := translationHom T S b hb
    haveI : ∀ U, IsIso (f.hom.app U) := fun U =>
      (CategoryTheory.isIso_iff_bijective _).2 (translateGlobal_bijective T S b hb (unop U))
    haveI : IsIso f.hom := NatIso.isIso_of_isIso_app _
    haveI : IsIso ((sheafToPresheaf J (Type w)).map f) := show IsIso f.hom from inferInstance
    letI : IsIso f := isIso_of_reflects_iso f (sheafToPresheaf J (Type w))
    exact asIso f
  equivariant U r x := translateGlobal_equivariant T S b hb (unop U) r x

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]

theorem equivariantIso_iff_class :
    Nonempty (EquivariantIso T S) ↔ (T.classH : B.H 1) = S.classH := by
  constructor
  · rintro ⟨e⟩
    exact equivariantIso_class T S e
  · intro h
    obtain ⟨b,hb⟩ := differenceCocycle_coboundary_of_same_class T S h
    exact ⟨translationIso T S b hb⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (B : Sheaf J Ab.{w})

abbrev trivial : AdditiveSheafTorsor J B where
  carrier := (sheafCompose J (forget Ab.{w})).obj B
  act U r p := by
    change (B.obj.obj U : Type w) at p ⊢
    exact r + p
  act_zero U p := by
    change (B.obj.obj U : Type w) at p
    change 0 + p = p
    exact zero_add p
  act_add U r s p := by
    change (B.obj.obj U : Type w) at p
    change (r+s)+p = r+(s+p)
    exact add_assoc r s p
  map_act {U V} g r p := by
    change (B.obj.obj U : Type w) at p
    change B.obj.map g (r+p) = B.obj.map g r + B.obj.map g p
    exact (B.obj.map g).hom.map_add r p
  simplyTransitive U p q := by
    change (B.obj.obj U : Type w) at p q
    change ∃! r : B.obj.obj U, r+p=q
    exact ⟨q-p, sub_add_cancel _ _, fun r hr => eq_sub_of_add_eq hr⟩
  locallyInhabited U := by
    apply GrothendieckTopology.superset_covering _ _ (J.top_mem U)
    intro V f hf
    exact ⟨(0 : B.obj.obj (op V))⟩

def equivariantIsoRefl (T : AdditiveSheafTorsor J B) : EquivariantIso T T where
  iso := Iso.refl _
  equivariant := by intros; rfl

def equivariantIsoSymm {T S : AdditiveSheafTorsor J B} (e : EquivariantIso T S) :
    EquivariantIso S T where
  iso := e.iso.symm
  equivariant U r x := by
    let i := ((sheafToPresheaf J (Type w)).mapIso e.iso).app U
    have hr (y : S.carrier.obj.obj U) : i.hom (i.inv y) = y :=
      congrArg (fun f : S.carrier.obj.obj U ⟶ S.carrier.obj.obj U => f y) i.inv_hom_id
    apply ((CategoryTheory.isIso_iff_bijective i.hom).1 inferInstance).1
    change i.hom (i.inv (S.act U r x)) = i.hom (T.act U r (i.inv x))
    have hh := e.equivariant U r (i.inv x)
    change i.hom (T.act U r (i.inv x)) = S.act U r (i.hom (i.inv x)) at hh
    rw [hr, hh, hr]

def equivariantIsoTrans {T S R : AdditiveSheafTorsor J B}
    (e : EquivariantIso T S) (f : EquivariantIso S R) : EquivariantIso T R where
  iso := e.iso ≪≫ f.iso
  equivariant U r x := by
    change f.iso.hom.hom.app U (e.iso.hom.hom.app U (T.act U r x)) =
      R.act U r (f.iso.hom.hom.app U (e.iso.hom.hom.app U x))
    rw [e.equivariant, f.equivariant]

def isoSetoid : Setoid (AdditiveSheafTorsor J B) where
  r T S := Nonempty (EquivariantIso T S)
  iseqv :=
    { refl := fun T => ⟨equivariantIsoRefl B T⟩
      symm := fun ⟨e⟩ => ⟨equivariantIsoSymm B e⟩
      trans := fun ⟨e⟩ ⟨f⟩ => ⟨equivariantIsoTrans B e f⟩ }

abbrev IsoClass := Quotient (isoSetoid B)

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]

theorem trivial_class :
    ((trivial B).classH : B.H 1) = 0 := by
  unfold classH
  exact cocycleClass_zero_of_section _ J B (trivial B).locallyInhabited (trivial B).cocycle
    (fun U => (show (trivial B).carrier.obj.obj U from (0 : B.obj.obj U))) (by
      intro U V f
      change B.obj.map f 0 = (0 : B.obj.obj V)
      exact (B.obj.map f).hom.map_zero)

def classOnIsoClass : IsoClass B → B.H 1 :=
  Quotient.lift (fun T => T.classH) (fun T S ⟨e⟩ => equivariantIso_class T S e)

theorem classOnIsoClass_injective : Function.Injective (classOnIsoClass B) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun T S h => ?_)
  exact Quotient.sound ((equivariantIso_iff_class T S).2 h)

variable [EnoughInjectives (Sheaf J Ab.{w})]

theorem classOnIsoClass_surjective :
    Function.Surjective (classOnIsoClass B : IsoClass B → B.H 1) := by
  intro h
  obtain ⟨T, hT⟩ := classH_surjective B h
  exact ⟨Quotient.mk _ T,hT⟩

/-- The canonical classification of actual locally trivial torsors by native degree-one
abelian sheaf cohomology. The quotient relation is equivariant sheaf isomorphism. -/
def isoClassEquivH1 : IsoClass B ≃ B.H 1 :=
  Equiv.ofBijective (classOnIsoClass B)
    ⟨classOnIsoClass_injective B, classOnIsoClass_surjective B⟩

@[simp] theorem isoClassEquivH1_apply (T : AdditiveSheafTorsor J B) :
    isoClassEquivH1 B (Quotient.mk _ T) = (T.classH : B.H 1) := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {B : Sheaf J Ab.{w}} (T : AdditiveSheafTorsor J B)

def Section := (Functor.const Cᵒᵖ).obj PUnit.{w+1} ⟶ T.carrier.obj

def sectionOfTrivialization (e : EquivariantIso (trivial B) T) : Section T where
  app U := ↾fun _ => e.iso.hom.hom.app U (show (trivial B).carrier.obj.obj U from
    (0 : B.obj.obj U))
  naturality U V f := by
    ext p
    let z : (trivial B).carrier.obj.obj U := (0 : B.obj.obj U)
    have h := NatTrans.naturality_apply e.iso.hom.hom f z
    have hz : (trivial B).carrier.obj.map f z =
        (show (trivial B).carrier.obj.obj V from (0 : B.obj.obj V)) := by
      change B.obj.map f 0 = (0 : B.obj.obj V)
      exact (B.obj.map f).hom.map_zero
    rw [hz] at h
    exact h

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]

theorem classH_eq_zero_iff_section :
    (T.classH : B.H 1) = 0 ↔ Nonempty (Section T) := by
  constructor
  · intro h
    obtain ⟨e⟩ := (equivariantIso_iff_class (trivial B) T).2 ((trivial_class B).trans h.symm)
    exact ⟨sectionOfTrivialization T e⟩
  · rintro ⟨s⟩
    unfold classH
    refine cocycleClass_zero_of_section _ J B T.locallyInhabited T.cocycle
      (fun U => s.app U PUnit.unit) ?_
    intro U V f
    exact (NatTrans.naturality_apply s f PUnit.unit).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
variable {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w}
variable (J : GrothendieckTopology C) [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]
theorem cocycleClass_postcomp {A B : Sheaf J Ab.{w}} (c : Cocycle P A.obj)
    (hP : LocallyInhabited P J) (g : A ⟶ B) :
    (cocycleClass P J B hP (c.postcomp g.hom) : B.H 1) =
      (cocycleClass P J A hP c : A.H 1).comp (Ext.mk₀ g) (add_zero 1) := by
  rw [cocycleClass, cocycleClass, cocycleSheafMap_postcomp]
  let f : (sheafifiedAugmentationComplex P J).X₁ ⟶ A := cocycleSheafMap P J A c
  change (augmentation_shortExact P J hP).extClass.comp (Ext.mk₀ (f ≫ g)) (add_zero 1) =
    ((augmentation_shortExact P J hP).extClass.comp (Ext.mk₀ f) (add_zero 1)).comp
      (Ext.mk₀ g) (add_zero 1)
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B : Sheaf J Ab.{w}}
variable (T : AdditiveSheafTorsor J A) (S : AdditiveSheafTorsor J B)
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]

theorem classH_natural (g : A ⟶ B) (f : T.carrier ⟶ S.carrier)
    (hf : ∀ U r p, f.hom.app U (T.act U r p) = S.act U (g.hom.app U r) (f.hom.app U p)) :
    (S.classH : B.H 1) = (T.classH : A.H 1).comp (Ext.mk₀ g) (add_zero 1) := by
  have h := cocycleClass_refine S.carrier.obj J B S.locallyInhabited
    T.locallyInhabited S.cocycle f.hom
  have he : S.cocycle.refine f.hom = T.cocycle.postcomp g.hom := by
    apply Cocycle.ext
    funext U p q
    change S.delta U (f.hom.app U p) (f.hom.app U q) = g.hom.app U (T.delta U p q)
    symm
    apply S.delta_unique
    rw [← hf, T.delta_spec]
  rw [he, cocycleClass_postcomp] at h
  exact h.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdditiveSheafTorsor
