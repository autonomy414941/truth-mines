module

public import TruthMines.Core.CategoryTheory.AdjointLift
public import TruthMines.Core.CategoryTheory.DescentComparison
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Faithfully flat descent of modules

The Stacks Project, Proposition 35.3.9 (tag 023N), for the genuine module
categories over commutative rings. We prove the missing Beck–Chevalley
condition for extension/restriction of scalars by identifying the
actual base-change mate on tensors and proving its inverse via a ring
pushout. The Bénabou–Roubaud comparison then gives ordinary effective
module descent from Mathlib's existing comonadicity theorem. The inverse
is the native equalizer functor, whose objects are the submodules defined
by the equality of the ordinary Čech transitions on the double overlap.

No parallel module, tensor product, descent datum, or comonad is introduced.
-/

@[expose] public section

open CategoryTheory Bicategory Opposite Limits ModuleCat
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.AdjointLift
open scoped TensorProduct ChangeOfRings

universe u

noncomputable section

namespace TruthMines.Core.Algebra.ModuleDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section ModulePseudofunctor

/-- The existing extension-of-scalars pseudofunctor, reindexed along the
ordinary double opposite of affine rings. -/
def modulePullback : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ ⥤ᵖ Cat :=
  (unopUnop CommRingCat.{u}).toPseudofunctor.comp
    CommRingCat.moduleCatExtendScalarsPseudofunctor

def modulePushforward {X Y : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ} (f : X ⟶ Y) :
    modulePullback.obj Y ⟶ modulePullback.obj X :=
  (restrictScalars f.as.unop.unop.hom).toCatHom

def modulePullbackAdjunction {X Y : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ} (f : X ⟶ Y) :
    Bicategory.Adjunction (modulePullback.map f) (modulePushforward f) :=
  (extendRestrictScalarsAdj f.as.unop.unop.hom).toCat

def moduleAdjunctions : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ ⥤ᵖ Adj Cat :=
  liftAdjoints modulePullback (@modulePushforward) (@modulePullbackAdjunction)

theorem moduleAdjunctions_forget : moduleAdjunctions.comp Adj.forget₁ = modulePullback :=
  liftAdjoints_forget modulePullback (@modulePushforward) (@modulePullbackAdjunction)

end ModulePseudofunctor

section Coherence

variable {R A B P : CommRingCat.{u}} (a : R ⟶ A) (b : R ⟶ B) (p : A ⟶ P) (q : B ⟶ P)
variable (w : a ≫ p = b ≫ q)

/-- The coherence map sends the pure generator to the iterated generator. -/
theorem modulePullback_mapComp_one (M : ModuleCat.{u} R) (m : M) :
    (show (extendScalars (a ≫ p).hom).obj M ⟶
        (extendScalars p.hom).obj ((extendScalars a.hom).obj M) from
      ((leftF moduleAdjunctions).mapComp a.op.op.toLoc p.op.op.toLoc).hom.toNatTrans.app M)
      ((1 : P) ⊗ₜ[R,(a ≫ p).hom] m) =
    (1 : P) ⊗ₜ[A,p.hom] ((1 : A) ⊗ₜ[R,a.hom] m) := by
  simp [modulePullback, moduleAdjunctions, liftAdjoints, adjIsoOfLeft,
    Adj.forget₁, Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
  exact extendScalarsComp_hom_app_one_tmul a.hom p.hom M m

end Coherence

section BaseChangeMap

variable {R A B P : CommRingCat.{u}} (a : R ⟶ A) (b : R ⟶ B) (p : A ⟶ P) (q : B ⟶ P)
variable (w : a ≫ p = b ≫ q)

def moduleCompIso (r : R ⟶ P) (hr : a ≫ p = r) (M : ModuleCat.{u} R) :
    (extendScalars r.hom).obj M ≅ (extendScalars p.hom).obj ((extendScalars a.hom).obj M) :=
  (Cat.Hom.toNatIso ((leftF moduleAdjunctions).mapComp' a.op.op.toLoc p.op.op.toLoc r.op.op.toLoc
    (congrArg (fun z => z.op.op.toLoc) hr))).app M

theorem moduleCompIso_hom_one (r : R ⟶ P) (hr : a ≫ p = r) (M : ModuleCat.{u} R) (m : M) :
    (moduleCompIso a p r hr M).hom ((1 : P) ⊗ₜ[R,r.hom] m) =
      (1 : P) ⊗ₜ[A,p.hom] ((1 : A) ⊗ₜ[R,a.hom] m) := by
  subst r
  unfold moduleCompIso
  change (show (extendScalars (a ≫ p).hom).obj M ⟶
      (extendScalars p.hom).obj ((extendScalars a.hom).obj M) from
      ((Cat.Hom.toNatIso ((leftF moduleAdjunctions).mapComp' a.op.op.toLoc p.op.op.toLoc
        (a.op.op.toLoc ≫ p.op.op.toLoc) rfl)).app M).hom) _ = _
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  exact modulePullback_mapComp_one a p M m

theorem moduleCompIso_inv_one (r : R ⟶ P) (hr : a ≫ p = r) (M : ModuleCat.{u} R) (m : M) :
    (moduleCompIso a p r hr M).inv ((1 : P) ⊗ₜ[A,p.hom] ((1 : A) ⊗ₜ[R,a.hom] m)) =
      (1 : P) ⊗ₜ[R,r.hom] m := by
  rw [← moduleCompIso_hom_one a p r hr M m]
  change ((moduleCompIso a p r hr M).hom ≫ (moduleCompIso a p r hr M).inv) _ = _
  rw [Iso.hom_inv_id]
  rfl

def moduleBaseChangeMap (w : a ≫ p = b ≫ q) (M : ModuleCat.{u} B) :
    (extendScalars a.hom).obj ((restrictScalars b.hom).obj M) ⟶
      (restrictScalars p.hom).obj ((extendScalars q.hom).obj M) :=
  baseChangeMate (F := moduleAdjunctions) a.op b.op p.op q.op (congrArg Quiver.Hom.op w) M

theorem moduleBaseChangeMap_one (w : a ≫ p = b ≫ q) (M : ModuleCat.{u} B) (m : M) :
    moduleBaseChangeMap a b p q w M ((1 : A) ⊗ₜ[R,a.hom] (m : (restrictScalars b.hom).obj M)) =
      (1 : P) ⊗ₜ[B,q.hom] m := by
  unfold moduleBaseChangeMap baseChangeMate
  change (extendRestrictScalarsAdj p.hom).homEquiv _ _
    (spanArrow (F := moduleAdjunctions) _ _ _ _ _ (𝟙 _)) _ = _
  change (show (extendScalars p.hom).obj ((extendScalars a.hom).obj
      ((restrictScalars b.hom).obj M)) ⟶ (extendScalars q.hom).obj M from
    spanArrow (F := moduleAdjunctions) a.op b.op p.op q.op
      (congrArg Quiver.Hom.op w) (𝟙 _))
      ((1 : P) ⊗ₜ[A,p.hom] ((1 : A) ⊗ₜ[R,a.hom]
        (m : (restrictScalars b.hom).obj M))) = _
  unfold spanArrow spanArrowAt
  simp only [_root_.CategoryTheory.Functor.map_id, Category.id_comp]
  change (extendScalars q.hom).map ((extendRestrictScalarsAdj b.hom).counit.app M)
    ((moduleCompIso b q (a ≫ p) w.symm ((restrictScalars b.hom).obj M)).hom
      ((moduleCompIso a p (a ≫ p) rfl ((restrictScalars b.hom).obj M)).inv
        ((1 : P) ⊗ₜ[A,p.hom] ((1 : A) ⊗ₜ[R,a.hom]
          (m : (restrictScalars b.hom).obj M))))) = _
  rw [moduleCompIso_inv_one, moduleCompIso_hom_one, ExtendScalars.map_tmul]
  congr 1
  exact extendRestrictScalarsAdj_counit_app_apply_one_tmul (f := b.hom) M m

end BaseChangeMap

section TensorPushout

variable (R A B P M : Type u)
variable [CommRing R] [CommRing A] [CommRing B] [CommRing P]
variable [Algebra R A] [Algebra R B] [Algebra A P] [Algebra B P] [Algebra R P]
variable [IsScalarTower R A P] [IsScalarTower R B P] [Algebra.IsPushout R B A P]
variable [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]

/-- The underlying additive inverse to extension-of-scalars base change,
obtained from the actual pushout equivalence and tensor cancellation. -/
def pushoutTensorEquiv : (P ⊗[B] M) ≃+ (A ⊗[R] M) :=
  (TensorProduct.congr (Algebra.IsPushout.equiv R B A P).symm.toLinearEquiv
      (LinearEquiv.refl B M)).toAddEquiv.trans
    ((TensorProduct.comm B (B ⊗[R] A) M).toAddEquiv.trans
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R B B M A).toAddEquiv.trans
        (TensorProduct.comm R M A).toAddEquiv))

theorem pushoutTensorEquiv_tmul (a : A) (m : M) :
    pushoutTensorEquiv R A B P M ((algebraMap A P a) ⊗ₜ[B] m) = a ⊗ₜ[R] m := by
  have h : (Algebra.IsPushout.equiv R B A P).symm (algebraMap A P a) =
      (1 : B) ⊗ₜ[R] a := by
    apply (Algebra.IsPushout.equiv R B A P).injective
    rw [AlgEquiv.apply_symm_apply, Algebra.IsPushout.equiv_tmul]
    simp
  simp [pushoutTensorEquiv, h]

end TensorPushout

section BaseChangeInvertible

variable {R A B P : CommRingCat.{u}} (a : R ⟶ A) (b : R ⟶ B) (p : A ⟶ P) (q : B ⟶ P)

theorem moduleBaseChangeMap_tmul (w : a ≫ p = b ≫ q) (M : ModuleCat.{u} B)
    (s : A) (m : M) :
    moduleBaseChangeMap a b p q w M (s ⊗ₜ[R,a.hom] (m : (restrictScalars b.hom).obj M)) =
      p.hom s ⊗ₜ[B,q.hom] m := by
  letI : Module R M := Module.compHom M b.hom
  have h : s ⊗ₜ[R,a.hom] (m : (restrictScalars b.hom).obj M) =
      s • ((1 : A) ⊗ₜ[R,a.hom] (m : (restrictScalars b.hom).obj M)) := by
    change _ = (s * 1) ⊗ₜ[R,a.hom] (m : (restrictScalars b.hom).obj M)
    rw [mul_one]
  erw [h, map_smul, moduleBaseChangeMap_one]
  change p.hom s • ((1 : P) ⊗ₜ[B,q.hom] m) = _
  change (p.hom s * 1) ⊗ₜ[B,q.hom] m = _
  rw [mul_one]

/-- For a genuine pushout of commutative rings, the actual Beck–Chevalley
mate for extension/restriction of scalars is invertible. -/
theorem moduleBaseChangeMap_isIso (h : IsPushout a b p q) (M : ModuleCat.{u} B) :
    IsIso (moduleBaseChangeMap a b p q h.w M) := by
  letI : Algebra R A := a.hom.toAlgebra
  letI : Algebra R B := b.hom.toAlgebra
  letI : Algebra A P := p.hom.toAlgebra
  letI : Algebra B P := q.hom.toAlgebra
  letI : Algebra R P := (a ≫ p).hom.toAlgebra
  letI : IsScalarTower R A P := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R B P := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom h.w)
  letI : Algebra.IsPushout R B A P :=
    CommRingCat.isPushout_iff_isPushout.mp h.flip
  letI : Module R M := Module.compHom M b.hom
  letI : IsScalarTower R B M := IsScalarTower.of_compHom R B M
  let e := pushoutTensorEquiv R A B P M
  have H (x : A ⊗[R] M) : e (moduleBaseChangeMap a b p q h.w M x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      erw [moduleBaseChangeMap_tmul]
      exact pushoutTensorEquiv_tmul R A B P M s m
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y he
    rw [← H x, ← H y, he]
  · intro y
    exact ⟨e y, e.injective (H (e y))⟩

end BaseChangeInvertible

section EffectiveDescent

/-- Beck–Chevalley for the actual module pullback pseudofunctor on affine schemes. -/
theorem moduleAdjunctions_baseChange :
    HasInvertibleBaseChange (moduleAdjunctions.{u}) := by
  intro S A B P a b p q h M
  exact moduleBaseChangeMap_isIso a.unop b.unop p.unop q.unop h.unop.flip M

variable {R A : CommRingCat.{u}} (f : R ⟶ A)

/-- The existing faithfully flat comonadicity theorem on the specified
extension/restriction adjunction. -/
theorem faithfullyFlat_comonadComparison (hf : f.hom.FaithfullyFlat) :
    (Comonad.comparison (extendRestrictScalarsAdj.{u,u,u} f.hom)).IsEquivalence :=
  (comonadicExtendScalars hf).eqv

/-- Ordinary effective descent of modules for every faithfully flat ring map. -/
theorem faithfullyFlat_moduleDescent (hf : f.hom.FaithfullyFlat) :
    (modulePullback.toDescentData (fun (_ : PUnit) ↦ f.op)).IsEquivalence := by
  have h := (effectiveCechDescent_iff_comonadic (F := moduleAdjunctions) f.op
    moduleAdjunctions_baseChange).2 (faithfullyFlat_comonadComparison f hf)
  rwa [show leftF moduleAdjunctions = modulePullback from moduleAdjunctions_forget] at h

end EffectiveDescent

section EqualizerInverse

variable {R A : CommRingCat.{u}} (f : R ⟶ A)

/-- The ordinary descent datum category for the single affine morphism. -/
abbrev moduleDescentData := (leftF moduleAdjunctions).DescentData (fun (_ : PUnit) ↦ f.op)

/-- The singleton Bénabou–Roubaud comparison for modules. -/
def moduleCechCoalgebraEquiv : moduleDescentData f ≌
    (extendRestrictScalarsAdj.{u,u,u} f.hom).toComonad.Coalgebra :=
  cechDescentComonadEquivalence (F := moduleAdjunctions) f.op moduleAdjunctions_baseChange

/-- The actual comparison functor identifies with the ordinary module
pullback functor under the native Čech-to-coalgebra equivalence. -/
def moduleCechComparisonIso :
    (leftF moduleAdjunctions).toDescentData (fun (_ : PUnit) ↦ f.op) ⋙
      (moduleCechCoalgebraEquiv f).functor ≅
        Comonad.comparison (extendRestrictScalarsAdj.{u,u,u} f.hom) :=
  cechDescentComonadComparisonIso (F := moduleAdjunctions) f.op moduleAdjunctions_baseChange

/-- Effective module descent, with the actual comparison functor and the
native Beck equalizer as inverse. -/
def faithfullyFlat_moduleDescentEquivalence (hf : f.hom.FaithfullyFlat) :
    ModuleCat.{u} R ≌ moduleDescentData f := by
  letI := faithfullyFlat_comonadComparison f hf
  let C := (leftF moduleAdjunctions).toDescentData (fun (_ : PUnit) ↦ f.op)
  let K := Comonad.comparison (extendRestrictScalarsAdj.{u,u,u} f.hom)
  let E := (Comonad.ComonadicityInternal.comparisonAdjunction (extendRestrictScalarsAdj.{u,u,u} f.hom)).toEquivalence
  let D := moduleCechCoalgebraEquiv f
  exact (E.trans D.symm).changeFunctor
    (Functor.isoWhiskerRight (moduleCechComparisonIso f).symm D.inverse ≪≫
      Functor.associator C D.functor D.inverse ≪≫
      Functor.isoWhiskerLeft C D.unitIso.symm ≪≫ Functor.rightUnitor C)

theorem faithfullyFlat_moduleDescentEquivalence_functor (hf : f.hom.FaithfullyFlat) :
    (faithfullyFlat_moduleDescentEquivalence f hf).functor =
      (leftF moduleAdjunctions).toDescentData (fun (_ : PUnit) ↦ f.op) := rfl

/-- The inverse really is the native equalizer functor, including its action
on morphisms. -/
theorem faithfullyFlat_moduleDescentEquivalence_inverse (hf : f.hom.FaithfullyFlat) :
    (faithfullyFlat_moduleDescentEquivalence f hf).inverse =
      (moduleCechCoalgebraEquiv f).functor ⋙
        Comonad.ComonadicityInternal.rightAdjointComparison
          (extendRestrictScalarsAdj.{u,u,u} f.hom) := rfl

/-- The ordinary descended module, given by the degree-zero equalizer. -/
def moduleDescentSubmodule (D : moduleDescentData f) :
    Submodule R ((restrictScalars f.hom).obj ((moduleCechCoalgebraEquiv f).functor.obj D).A) :=
  let Z := (moduleCechCoalgebraEquiv f).functor.obj D
  let g : (restrictScalars f.hom).obj Z.A ⟶
      (restrictScalars f.hom).obj ((extendScalars f.hom).obj ((restrictScalars f.hom).obj Z.A)) :=
    (restrictScalars f.hom).map Z.a
  let h : (restrictScalars f.hom).obj Z.A ⟶
      (restrictScalars f.hom).obj ((extendScalars f.hom).obj ((restrictScalars f.hom).obj Z.A)) :=
    (extendRestrictScalarsAdj.{u,u,u} f.hom).unit.app ((restrictScalars f.hom).obj Z.A)
  (g - h).hom.ker

/-- The inverse of the actual comparison is the classical degree-zero
submodule, not an unspecified choice of an inverse object. -/
def faithfullyFlat_inverse_eq_H0 (hf : f.hom.FaithfullyFlat) (D : moduleDescentData f) :
    (faithfullyFlat_moduleDescentEquivalence f hf).inverse.obj D ≅
      ModuleCat.of R (moduleDescentSubmodule f D) := by
  let Z := (moduleCechCoalgebraEquiv f).functor.obj D
  let g : (restrictScalars f.hom).obj Z.A ⟶
      (restrictScalars f.hom).obj ((extendScalars f.hom).obj ((restrictScalars f.hom).obj Z.A)) :=
    (restrictScalars f.hom).map Z.a
  let h : (restrictScalars f.hom).obj Z.A ⟶
      (restrictScalars f.hom).obj ((extendScalars f.hom).obj ((restrictScalars f.hom).obj Z.A)) :=
    (extendRestrictScalarsAdj.{u,u,u} f.hom).unit.app ((restrictScalars f.hom).obj Z.A)
  change equalizer g h ≅ ModuleCat.of R (g - h).hom.ker
  let I := Preadditive.isLimitKernelForkOfFork (equalizerIsEqualizer g h)
  let J := kernelIsKernel (g - h)
  let e := I.conePointUniqueUpToIso J
  exact e ≪≫ ModuleCat.kernelIsoKer (g - h)

theorem mem_moduleDescentSubmodule_iff (D : moduleDescentData f)
    (m : ((restrictScalars f.hom).obj ((moduleCechCoalgebraEquiv f).functor.obj D).A)) :
    m ∈ moduleDescentSubmodule f D ↔
      ((moduleCechCoalgebraEquiv f).functor.obj D).a m = (1 : A) ⊗ₜ[R,f.hom] m := by
  let Z := (moduleCechCoalgebraEquiv f).functor.obj D
  let z : (extendScalars f.hom).obj ((restrictScalars f.hom).obj Z.A) := Z.a m
  let y : (extendScalars f.hom).obj ((restrictScalars f.hom).obj Z.A) :=
    (1 : A) ⊗ₜ[R,f.hom] m
  change (z - y = 0) ↔ z = y
  exact sub_eq_zero

end EqualizerInverse

section OrdinaryCechCondition

variable {R A P : CommRingCat.{u}} (f : R ⟶ A) (p q : A ⟶ P)
variable (w : f ≫ p = f ≫ q)

/-- The ordinary descent arrow on a commuting double-overlap square. -/
def moduleCechTransition (D : moduleDescentData f) :
    (extendScalars p.hom).obj ((moduleCechCoalgebraEquiv f).functor.obj D).A ⟶
      (extendScalars q.hom).obj ((moduleCechCoalgebraEquiv f).functor.obj D).A :=
  D.hom (f ≫ p).op (i₁ := PUnit.unit) (i₂ := PUnit.unit) p.op q.op rfl
    (congrArg Quiver.Hom.op w.symm)

/-- The ordinary transition on the pure generator is the actual base-change
mate applied to the reconstructed coalgebra arrow. -/
theorem moduleCechTransition_one (D : moduleDescentData f)
    (m : ((moduleCechCoalgebraEquiv f).functor.obj D).A) :
    moduleCechTransition f p q w D ((1 : P) ⊗ₜ[A,p.hom] m) =
      moduleBaseChangeMap f f p q w ((moduleCechCoalgebraEquiv f).functor.obj D).A
        (((moduleCechCoalgebraEquiv f).functor.obj D).a m) := by
  let Z := (moduleCechCoalgebraEquiv f).functor.obj D
  have H : spanArrow (F := moduleAdjunctions) f.op f.op p.op q.op
      (congrArg Quiver.Hom.op w) Z.a = moduleCechTransition f p q w D := by
    exact reconstructedHom_span moduleAdjunctions_baseChange
      (fun (_ _ : PUnit) ↦ canonicalPullback f.op f.op) D (f ≫ p).op p.op q.op rfl
      (congrArg Quiver.Hom.op w.symm)
  have H' : moduleCechTransition f p q w D =
      ((extendRestrictScalarsAdj.{u,u,u} p.hom).homEquiv _ _).symm
        (Z.a ≫ moduleBaseChangeMap f f p q w Z.A) :=
    H.symm.trans (spanArrow_asMate f.op f.op p.op q.op (congrArg Quiver.Hom.op w) Z.a)
  have hh := congrArg ((extendRestrictScalarsAdj.{u,u,u} p.hom).homEquiv _ _) H'
  rw [Equiv.apply_symm_apply] at hh
  exact congrArg (fun k => k m) hh

/-- The inverse module consists exactly of the matching elements for the
ordinary Čech transition on a genuine double-overlap pushout. -/
theorem mem_moduleDescentSubmodule_iff_cech (h : IsPushout f f p q)
    (D : moduleDescentData f) (m : ((moduleCechCoalgebraEquiv f).functor.obj D).A) :
    (m : ((restrictScalars f.hom).obj ((moduleCechCoalgebraEquiv f).functor.obj D).A)) ∈
      moduleDescentSubmodule f D ↔
      moduleCechTransition f p q h.w D ((1 : P) ⊗ₜ[A,p.hom] m) =
        (1 : P) ⊗ₜ[A,q.hom] m := by
  rw [mem_moduleDescentSubmodule_iff, moduleCechTransition_one]
  rw [← moduleBaseChangeMap_one f f p q h.w _ m]
  letI := moduleBaseChangeMap_isIso f f p q h ((moduleCechCoalgebraEquiv f).functor.obj D).A
  refine ⟨congrArg _, ?_⟩
  intro hh
  exact ((ConcreteCategory.isIso_iff_bijective
    (moduleBaseChangeMap f f p q h.w ((moduleCechCoalgebraEquiv f).functor.obj D).A)).mp
      inferInstance).injective hh

end OrdinaryCechCondition

end TruthMines.Core.Algebra.ModuleDescent
