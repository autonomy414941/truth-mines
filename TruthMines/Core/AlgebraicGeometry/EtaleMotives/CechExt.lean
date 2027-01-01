module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Čech one-cocycles and native sheaf cohomology

For a presheaf of local choices, its free abelian augmentation is
epimorphic after sheafification when the choices are locally inhabited.
A natural one-cocycle on pairs of local choices gives a morphism from
the augmentation kernel: evaluation relative to a choice is independent
of it because the augmentation is zero. The Ext class of the resulting
short exact sequence, followed by the coefficient map, is the genuine
degree-one cohomology class. These classes are additive, vanish on
coboundaries, and agree under refinement. Unlike the cover-indexed
nonabelian one-cocycle in Mathlib, the additive cocycle here is
indexed by a presheaf of choices, and the comparison is with native Ext.
-/

@[expose] public section
open CategoryTheory Limits Opposite
noncomputable section

universe w v u w'
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def augmentation (P : Type w) : FreeAbelianGroup P →+ ℤ :=
  FreeAbelianGroup.lift (fun _ => 1)

@[simp] theorem augmentation_of {P : Type w} (p : P) :
    augmentation P (FreeAbelianGroup.of p) = 1 :=
  FreeAbelianGroup.lift_apply_of _ _

theorem augmentation_map {P : Type w} {Q : Type w'} (f : P → Q) (x : FreeAbelianGroup P) :
    augmentation Q (FreeAbelianGroup.map f x) = augmentation P x := by
  exact (FreeAbelianGroup.lift_comp f (fun _ => (1 : ℤ)) x).symm

theorem lift_const {P : Type w} {A : Type w'} [AddCommGroup A] (a : A) (x : FreeAbelianGroup P) :
    FreeAbelianGroup.lift (fun _ => a) x = augmentation P x • a := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp [augmentation]
  | of p => simp
  | neg p _ => simp
  | add p q hp hq => rw [map_add, map_add, add_zsmul, hp, hq]

theorem lift_cocycle_base {P : Type w} {A : Type w'} [AddCommGroup A]
    (c : P → P → A) (hc : ∀ p q r, c p q + c q r = c p r)
    (p q : P) (x : FreeAbelianGroup P) (hx : augmentation P x = 0) :
    FreeAbelianGroup.lift (c p) x = FreeAbelianGroup.lift (c q) x := by
  have h : c p = (fun _ => c p q) + c q := funext (fun r => (hc p q r).symm)
  calc
    _ = FreeAbelianGroup.lift ((fun _ => c p q) + c q) x := congrArg (fun f => FreeAbelianGroup.lift f x) h
    _ = _ := by rw [FreeAbelianGroup.lift_add_apply, lift_const, hx, zero_zsmul, zero_add]

theorem lift_coboundary {P : Type w} {A : Type w'} [AddCommGroup A]
    (b : P → A) (p : P) (x : FreeAbelianGroup P) (hx : augmentation P x = 0) :
    FreeAbelianGroup.lift (fun q => b q - b p) x = FreeAbelianGroup.lift b x := by
  have h : (fun q => b q - b p) = b + (fun _ => -(b p)) := funext (fun q => sub_eq_add_neg _ _)
  rw [h, FreeAbelianGroup.lift_add_apply, lift_const, hx, zero_zsmul, add_zero]


private theorem free_eq_zero_of_empty {P : Type w} (h : ¬ Nonempty P)
    (x : FreeAbelianGroup P) : x = 0 := by
  let _ : IsEmpty P := ⟨fun p => h ⟨p⟩⟩
  exact Subsingleton.elim x 0

section Presheaf

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type w)

abbrev freePresheaf : Cᵒᵖ ⥤ Ab.{w} := P ⋙ AddCommGrpCat.free

abbrev intPresheaf (_P : Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Ab.{w} :=
  (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))

def augmentationUp (Q : Type w) : FreeAbelianGroup Q →+ ULift.{w} ℤ :=
  FreeAbelianGroup.lift (fun _ : Q => ULift.up (1 : ℤ))

theorem augmentationUp_eq (Q : Type w) (x : FreeAbelianGroup Q) :
    augmentationUp Q x = ULift.up (augmentation Q x) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => rfl
  | of p => simp [augmentationUp]
  | neg p hp => rw [map_neg, hp, map_neg]; rfl
  | add p q hp hq => rw [map_add,hp,hq,map_add]; rfl

def augmentationPresheaf : freePresheaf P ⟶ intPresheaf P where
  app U := AddCommGrpCat.ofHom (augmentationUp (P.obj U))
  naturality U V f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change augmentationUp (P.obj V) (FreeAbelianGroup.map (P.map f) x) =
      augmentationUp (P.obj U) x
    exact (FreeAbelianGroup.lift_comp (P.map f) (fun _ : P.obj V => (ULift.up (1 : ℤ) : ULift.{w} ℤ)) x).symm

variable (A : Cᵒᵖ ⥤ Ab.{w})

structure Cocycle where
  val : ∀ U (_p _q : P.obj U), A.obj U
  cocycle : ∀ U p q r, val U p q + val U q r = val U p r
  naturality : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) p q,
    A.map f (val U p q) = val V (P.map f p) (P.map f q)

@[ext]
theorem Cocycle.ext {c d : Cocycle P A} (h : c.val = d.val) : c = d := by
  cases c
  cases d
  cases h
  rfl

abbrev augmentationKernel := kernel (augmentationPresheaf P)

def kernelValue (U : Cᵒᵖ) (x : (augmentationKernel P).obj U) :
    FreeAbelianGroup (P.obj U) := (kernel.ι (augmentationPresheaf P)).app U x

@[simp] theorem kernelValue_add (U : Cᵒᵖ) (x y : (augmentationKernel P).obj U) :
    kernelValue P U (x+y) = kernelValue P U x + kernelValue P U y := map_add _ _ _
@[simp] theorem kernelValue_zero (U : Cᵒᵖ) : kernelValue P U 0 = 0 := map_zero _

theorem kernelValue_aug_zero (U : Cᵒᵖ) (x : (augmentationKernel P).obj U) :
    augmentation (P.obj U) (kernelValue P U x) = 0 := by
  have h : (kernel.ι (augmentationPresheaf P)).app U ≫
      (augmentationPresheaf P).app U = 0 := by
    change ((kernel.ι (augmentationPresheaf P) ≫ augmentationPresheaf P).app U) =
      (0 : augmentationKernel P ⟶ intPresheaf P).app U
    rw [kernel.condition]
  have hh : (augmentationPresheaf P).app U ((kernel.ι (augmentationPresheaf P)).app U x) = 0 := by
    change (((kernel.ι (augmentationPresheaf P)).app U) ≫ (augmentationPresheaf P).app U) x = 0
    rw [h]
    rfl
  change augmentationUp (P.obj U) (kernelValue P U x) = 0 at hh
  rw [augmentationUp_eq] at hh
  exact congrArg ULift.down hh

theorem kernelValue_map {U V : Cᵒᵖ} (f : U ⟶ V) (x : (augmentationKernel P).obj U) :
    kernelValue P V ((augmentationKernel P).map f x) =
      FreeAbelianGroup.map (P.map f) (kernelValue P U x) := by
  exact congrArg (fun h => h x) ((kernel.ι (augmentationPresheaf P)).naturality f)

variable {P A}

def cocycleEvaluation (c : Cocycle P A) (U : Cᵒᵖ) : (augmentationKernel P).obj U →+ A.obj U := by
  classical
  exact if h : Nonempty (P.obj U) then
    (FreeAbelianGroup.lift (c.val U (Classical.choice h))).comp
      ((kernel.ι (augmentationPresheaf P)).app U).hom
  else 0

theorem cocycleEvaluation_base (c : Cocycle P A) (U : Cᵒᵖ) (p : P.obj U)
    (x : (augmentationKernel P).obj U) :
    cocycleEvaluation c U x = FreeAbelianGroup.lift (c.val U p) (kernelValue P U x) := by
  classical
  rw [cocycleEvaluation, dite_eq_left ⟨p⟩]
  exact lift_cocycle_base (c.val U) (c.cocycle U) _ _ _ (kernelValue_aug_zero P U x)

theorem cocycleEvaluation_empty (c : Cocycle P A) (U : Cᵒᵖ) (h : ¬ Nonempty (P.obj U))
    (x : (augmentationKernel P).obj U) : cocycleEvaluation c U x = 0 := by
  classical
  rw [cocycleEvaluation, dite_eq_right h]
  rfl

def cocycleKernelMap (c : Cocycle P A) : augmentationKernel P ⟶ A where
  app U := AddCommGrpCat.ofHom (cocycleEvaluation c U)
  naturality U V f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change cocycleEvaluation c V ((augmentationKernel P).map f x) =
      A.map f (cocycleEvaluation c U x)
    classical
    by_cases h : Nonempty (P.obj U)
    · let p := Classical.choice h
      rw [cocycleEvaluation_base c V (P.map f p), cocycleEvaluation_base c U p, kernelValue_map]
      rw [← FreeAbelianGroup.lift_comp]
      have e : c.val V (P.map f p) ∘ P.map f = A.map f ∘ c.val U p :=
        funext (fun q => (c.naturality f p q).symm)
      rw [e]
      exact FreeAbelianGroup.lift_comp_apply (kernelValue P U x) (c.val U p) (A.map f).hom
    · rw [cocycleEvaluation_empty c U h, map_zero]
      by_cases hV : Nonempty (P.obj V)
      · rw [cocycleEvaluation_base c V (Classical.choice hV), kernelValue_map,
          free_eq_zero_of_empty h (kernelValue P U x), map_zero, map_zero]
      · exact cocycleEvaluation_empty c V hV _

section Additivity

variable {P : Cᵒᵖ ⥤ Type w} {A : Cᵒᵖ ⥤ Ab.{w}}

def Cocycle.add (c d : Cocycle P A) : Cocycle P A where
  val U p q := c.val U p q + d.val U p q
  cocycle U p q r := by rw [add_add_add_comm, c.cocycle, d.cocycle]
  naturality f p q := by rw [map_add, c.naturality, d.naturality]

theorem cocycleKernelMap_add (c d : Cocycle P A) :
    cocycleKernelMap (c.add d) = cocycleKernelMap c + cocycleKernelMap d := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change cocycleEvaluation (c.add d) U x = cocycleEvaluation c U x + cocycleEvaluation d U x
  classical
  by_cases h : Nonempty (P.obj U)
  · let p := Classical.choice h
    rw [cocycleEvaluation_base (c.add d) U p, cocycleEvaluation_base c U p,
      cocycleEvaluation_base d U p]
    exact FreeAbelianGroup.lift_add_apply (c.val U p) (d.val U p) _
  · rw [cocycleEvaluation_empty (c.add d) U h, cocycleEvaluation_empty c U h,
      cocycleEvaluation_empty d U h, zero_add]

def cocycleCoboundary (b : P ⟶ A ⋙ forget Ab.{w}) : Cocycle P A where
  val U p q := b.app U q - b.app U p
  cocycle U p q r := by abel
  naturality := by
    intro U V f p q
    rw [map_sub]
    have h (a : P.obj U) : A.map f (b.app U a) = b.app V (P.map f a) :=
      (NatTrans.naturality_apply b f a).symm
    exact congrArg₂ (fun x y : A.obj V => x-y) (h q) (h p)

def freeEvaluation (b : P ⟶ A ⋙ forget Ab.{w}) : freePresheaf P ⟶ A :=
  { app U := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (b.app U))
    naturality U V f := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      change FreeAbelianGroup.lift (b.app V) (FreeAbelianGroup.map (P.map f) x) =
        A.map f (FreeAbelianGroup.lift (b.app U) x)
      rw [← FreeAbelianGroup.lift_comp]
      have h : b.app V ∘ P.map f = A.map f ∘ b.app U :=
        funext (fun p => NatTrans.naturality_apply b f p)
      rw [h]
      exact FreeAbelianGroup.lift_comp_apply x (b.app U) (A.map f).hom }

theorem cocycleKernelMap_coboundary (b : P ⟶ A ⋙ forget Ab.{w}) :
    cocycleKernelMap (cocycleCoboundary b) =
      kernel.ι (augmentationPresheaf P) ≫ freeEvaluation b := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change cocycleEvaluation (cocycleCoboundary b) U x =
    FreeAbelianGroup.lift (b.app U) (kernelValue P U x)
  classical
  by_cases h : Nonempty (P.obj U)
  · let p := Classical.choice h
    rw [cocycleEvaluation_base (cocycleCoboundary b) U p]
    exact lift_coboundary (fun q : P.obj U => (b.app U q : A.obj U)) p
      (kernelValue P U x) (kernelValue_aug_zero P U x)
  · rw [cocycleEvaluation_empty _ U h, free_eq_zero_of_empty h (kernelValue P U x), map_zero]

end Additivity

section Refinement

variable {P Q : Cᵒᵖ ⥤ Type w} {A : Cᵒᵖ ⥤ Ab.{w}}

def Cocycle.refine (c : Cocycle P A) (r : Q ⟶ P) : Cocycle Q A where
  val U p q := c.val U (r.app U p) (r.app U q)
  cocycle U p q t := c.cocycle U _ _ _
  naturality f p q := by
    rw [c.naturality]
    exact congrArg₂ (c.val _) (NatTrans.naturality_apply r f p).symm
      (NatTrans.naturality_apply r f q).symm

def freeRefinement (r : Q ⟶ P) : freePresheaf Q ⟶ freePresheaf P :=
  Functor.whiskerRight r AddCommGrpCat.free

theorem freeRefinement_augmentation (r : Q ⟶ P) :
    freeRefinement r ≫ augmentationPresheaf P = augmentationPresheaf Q := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  rw [NatTrans.comp_app]
  change augmentationUp (P.obj U) (FreeAbelianGroup.map (r.app U) x) =
    augmentationUp (Q.obj U) x
  rw [augmentationUp_eq, augmentationUp_eq, augmentation_map]

def kernelRefinement (r : Q ⟶ P) : augmentationKernel Q ⟶ augmentationKernel P :=
  kernel.map (augmentationPresheaf Q) (augmentationPresheaf P) (freeRefinement r) (𝟙 _)
    (by rw [Category.comp_id, freeRefinement_augmentation])

theorem kernelRefinement_ι (r : Q ⟶ P) :
    kernelRefinement r ≫ kernel.ι (augmentationPresheaf P) =
      kernel.ι (augmentationPresheaf Q) ≫ freeRefinement r :=
  kernel.lift_ι _ _ _

theorem kernelValue_refine (r : Q ⟶ P) (U : Cᵒᵖ) (x : (augmentationKernel Q).obj U) :
    kernelValue P U ((kernelRefinement r).app U x) =
      FreeAbelianGroup.map (r.app U) (kernelValue Q U x) := by
  have h := congrArg (fun f => f.app U) (kernelRefinement_ι r)
  simp only [NatTrans.comp_app] at h
  have h' := congrArg (fun f => f x) h
  simp only [ConcreteCategory.comp_apply] at h'
  exact h'

theorem cocycleKernelMap_refine (c : Cocycle P A) (r : Q ⟶ P) :
    cocycleKernelMap (c.refine r) = kernelRefinement r ≫ cocycleKernelMap c := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change cocycleEvaluation (c.refine r) U x =
    cocycleEvaluation c U ((kernelRefinement r).app U x)
  classical
  by_cases h : Nonempty (Q.obj U)
  · let p := Classical.choice h
    rw [cocycleEvaluation_base (c.refine r) U p, cocycleEvaluation_base c U (r.app U p),
      kernelValue_refine]
    exact FreeAbelianGroup.lift_comp (r.app U) (c.val U (r.app U p)) (kernelValue Q U x)
  · rw [cocycleEvaluation_empty _ U h]
    by_cases hP : Nonempty (P.obj U)
    · rw [cocycleEvaluation_base c U (Classical.choice hP), kernelValue_refine,
        free_eq_zero_of_empty h (kernelValue Q U x), map_zero, map_zero]
    · rw [cocycleEvaluation_empty c U hP]

end Refinement

section LocalInhabitation

variable (P : Cᵒᵖ ⥤ Type w) (J : GrothendieckTopology C)

def localChoiceSieve (U : C) : Sieve U where
  arrows V f := Nonempty (P.obj (op V))
  downward_closed := by
    rintro V W f ⟨p⟩ g
    exact ⟨P.map g.op p⟩

def LocallyInhabited : Prop := ∀ U, localChoiceSieve P U ∈ J U

theorem augmentation_locallySurjective (hP : LocallyInhabited P J) :
    Presheaf.IsLocallySurjective J (augmentationPresheaf P) := by
  constructor
  intro U s
  refine GrothendieckTopology.superset_covering _ ?_ (hP U)
  intro V f h
  obtain ⟨p⟩ := h
  refine ⟨s.down • FreeAbelianGroup.of p, ?_⟩
  change augmentationUp (P.obj (op V)) (s.down • FreeAbelianGroup.of p) = s
  rw [augmentationUp_eq, map_zsmul, augmentation_of, zsmul_eq_mul, mul_one]
  cases s
  rfl

variable [HasSheafify J Ab.{w}]

def augmentationComplex : ShortComplex (Cᵒᵖ ⥤ Ab.{w}) :=
  ShortComplex.mk (kernel.ι (augmentationPresheaf P)) (augmentationPresheaf P) (kernel.condition _)

abbrev sheafifiedAugmentationComplex :=
    (augmentationComplex P).map (presheafToSheaf J Ab.{w})

variable [J.WEqualsLocallyBijective Ab.{w}]

theorem augmentation_shortExact (hP : LocallyInhabited P J) :
    (sheafifiedAugmentationComplex P J).ShortExact where
  exact := by
    have h : (augmentationComplex P).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
    exact h.map_of_mono_of_preservesKernel (presheafToSheaf J Ab.{w})
      (inferInstanceAs (Mono (kernel.ι (augmentationPresheaf P)))) inferInstance
  mono_f := inferInstanceAs (Mono ((presheafToSheaf J Ab.{w}).map (kernel.ι (augmentationPresheaf P))))
  epi_g := by
    change Epi ((presheafToSheaf J Ab.{w}).map (augmentationPresheaf P))
    let _ : Sheaf.IsLocallySurjective ((presheafToSheaf J Ab.{w}).map (augmentationPresheaf P)) :=
      (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J (augmentationPresheaf P)).2
        (augmentation_locallySurjective P J hP)
    exact Sheaf.epi_of_isLocallySurjective _

section RefinementComplex

variable {P Q : Cᵒᵖ ⥤ Type w}

def augmentationComplexRefinement (r : Q ⟶ P) : augmentationComplex Q ⟶ augmentationComplex P where
  τ₁ := kernelRefinement r
  τ₂ := freeRefinement r
  τ₃ := 𝟙 _
  comm₁₂ := kernelRefinement_ι r
  comm₂₃ := by
    change freeRefinement r ≫ augmentationPresheaf P = augmentationPresheaf Q ≫ 𝟙 _
    rw [Category.comp_id, freeRefinement_augmentation]

def sheafifiedAugmentationRefinement (r : Q ⟶ P) :
    sheafifiedAugmentationComplex Q J ⟶ sheafifiedAugmentationComplex P J :=
  (presheafToSheaf J Ab.{w}).mapShortComplex.map (augmentationComplexRefinement r)

end RefinementComplex

section ExtClass

open Abelian

variable [HasExt.{w'} (Sheaf J Ab.{w})]
variable (B : Sheaf J Ab.{w})

def cocycleSheafMap (c : Cocycle P B.obj) :
    (presheafToSheaf J Ab.{w}).obj (augmentationKernel P) ⟶ B :=
  ((sheafificationAdjunction J Ab.{w}).homAddEquiv _ _).symm (cocycleKernelMap c)

def cocycleClass (hP : LocallyInhabited P J) (c : Cocycle P B.obj) : B.H 1 :=
  (augmentation_shortExact P J hP).extClass.comp (Ext.mk₀ (cocycleSheafMap P J B c)) (add_zero 1)

omit [J.WEqualsLocallyBijective Ab.{w}] [HasExt.{w'} (Sheaf J Ab.{w})] in
theorem cocycleSheafMap_add (c d : Cocycle P B.obj) :
    cocycleSheafMap P J B (c.add d) = cocycleSheafMap P J B c + cocycleSheafMap P J B d := by
  rw [cocycleSheafMap, cocycleKernelMap_add, map_add]
  rfl

theorem cocycleClass_add (hP : LocallyInhabited P J) (c d : Cocycle P B.obj) :
    cocycleClass P J B hP (c.add d) =
      cocycleClass P J B hP c + cocycleClass P J B hP d := by
  simp only [cocycleClass, cocycleSheafMap_add, Ext.mk₀_add, Ext.comp_add]

omit [J.WEqualsLocallyBijective Ab.{w}] [HasExt.{w'} (Sheaf J Ab.{w})] in
theorem cocycleSheafMap_coboundary (b : P ⟶ B.obj ⋙ forget Ab.{w}) :
    cocycleSheafMap P J B (cocycleCoboundary b) =
      (presheafToSheaf J Ab.{w}).map (kernel.ι (augmentationPresheaf P)) ≫
        ((sheafificationAdjunction J Ab.{w}).homAddEquiv _ _).symm (freeEvaluation b) := by
  rw [cocycleSheafMap, cocycleKernelMap_coboundary, Adjunction.homAddEquiv_symm_apply,
    Adjunction.homEquiv_naturality_left_symm]
  rfl

theorem cocycleClass_coboundary (hP : LocallyInhabited P J) (b : P ⟶ B.obj ⋙ forget Ab.{w}) :
    cocycleClass P J B hP (cocycleCoboundary b) = 0 := by
  rw [cocycleClass, cocycleSheafMap_coboundary, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero]
  change ((augmentation_shortExact P J hP).extClass.comp
    (Ext.mk₀ (sheafifiedAugmentationComplex P J).f) (add_zero 1)).comp _ _ = _
  rw [ShortComplex.ShortExact.extClass_comp, Ext.zero_comp]


variable {Q : Cᵒᵖ ⥤ Type w}

omit [J.WEqualsLocallyBijective Ab.{w}] [HasExt.{w'} (Sheaf J Ab.{w})] in
theorem cocycleSheafMap_refine (c : Cocycle P B.obj) (r : Q ⟶ P) :
    cocycleSheafMap Q J B (c.refine r) =
      (presheafToSheaf J Ab.{w}).map (kernelRefinement r) ≫ cocycleSheafMap P J B c := by
  rw [cocycleSheafMap, cocycleKernelMap_refine, Adjunction.homAddEquiv_symm_apply,
    Adjunction.homEquiv_naturality_left_symm]
  rfl

theorem cocycleClass_refine (hP : LocallyInhabited P J) (hQ : LocallyInhabited Q J)
    (c : Cocycle P B.obj) (r : Q ⟶ P) :
    cocycleClass Q J B hQ (c.refine r) = cocycleClass P J B hP c := by
  let f := sheafifiedAugmentationRefinement J r
  have h := ShortComplex.ShortExact.extClass_naturality
    (augmentation_shortExact Q J hQ) (augmentation_shortExact P J hP) f
  have h3 : f.τ₃ = 𝟙 _ := (presheafToSheaf J Ab.{w}).map_id _
  change (augmentation_shortExact Q J hQ).extClass.comp
    (Ext.mk₀ ((presheafToSheaf J Ab.{w}).map (kernelRefinement r))) (add_zero 1) =
    (Ext.mk₀ f.τ₃).comp (augmentation_shortExact P J hP).extClass (zero_add 1) at h
  rw [h3, Ext.mk₀_id_comp] at h
  rw [cocycleClass, cocycleClass, cocycleSheafMap_refine, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, h]


/-- A compatible global choice trivializes every one-cocycle class. -/
theorem cocycleClass_zero_of_section (hP : LocallyInhabited P J) (c : Cocycle P B.obj)
    (s : ∀ U, P.obj U) (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), P.map f (s U) = s V) :
    cocycleClass P J B hP c = 0 := by
  let b : P ⟶ B.obj ⋙ forget Ab.{w} :=
    { app U := ↾fun p => c.val U (s U) p
      naturality U V f := by
        apply ConcreteCategory.hom_ext
        intro p
        change c.val V (s V) (P.map f p) = B.obj.map f (c.val U (s U) p)
        rw [c.naturality, hs] }
  have e : c = cocycleCoboundary b := by
    apply Cocycle.ext
    funext U p q
    change c.val U p q = c.val U (s U) q - c.val U (s U) p
    rw [← c.cocycle U (s U) p q]
    abel
  rw [e, cocycleClass_coboundary]

end ExtClass

end LocalInhabitation

end Presheaf
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
