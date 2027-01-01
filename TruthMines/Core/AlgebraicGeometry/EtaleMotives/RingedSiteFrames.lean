module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SheafTorsorClassification
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSiteInduction
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The module associated to a units torsor

The pointwise free module modulo the actual unit-action relations, followed by
native module sheafification, constructs a locally free rank-one module.
The sheaf of local frames has its canonical units action. Local frames are
true generators on the slice, and the canonical torsor-to-frame map is
equivariant.
-/

@[expose] public section
open CategoryTheory Limits Opposite Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
universe u v w a
noncomputable section
open Finsupp
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AssociatedFiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type u} [CommRing R] {P : Type v} (act : Rˣ → P → P)

/-- The relations for the module associated to a set with a units action. -/
def relations : Submodule R (P →₀ R) :=
  Submodule.span R (Set.range fun z : Rˣ × P =>
    single (act z.1 z.2) (1 : R) - single z.2 (z.1 : R))

abbrev Fiber := (P →₀ R) ⧸ relations act

def generator (p : P) : Fiber act :=
  (relations act).mkQ (single p 1)

theorem mkQ_single (p : P) (r : R) :
    (relations act).mkQ (single p r) = r • generator act p := by
  rw [generator, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem generator_act (g : Rˣ) (p : P) :
    generator act (act g p) = (g : R) • generator act p := by
  have h : (relations act).mkQ (single (act g p) 1 - single p (g : R)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨(g,p),rfl⟩
  rw [map_sub, mkQ_single act p (g : R)] at h
  exact sub_eq_zero.mp h

variable (d : P → Rˣ)
variable (hd : ∀ g p, d (act g p) = g * d p)

include hd in
def evaluate : Fiber act →ₗ[R] R :=
  (relations act).liftQ (Finsupp.linearCombination R (fun p => (d p : R))) (by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨g,p⟩,rfl⟩
    change Finsupp.linearCombination R (fun q => (d q : R))
      (single (act g p) 1 - single p (g : R)) = 0
    rw [map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, hd]
    simp [smul_eq_mul])

@[simp] theorem evaluate_generator (p : P) :
    evaluate act d hd (generator act p) = (d p : R) := by
  change Finsupp.linearCombination R (fun q => (d q : R)) (single p 1) = (d p : R)
  rw [Finsupp.linearCombination_single, one_smul]

variable (p : P) (hp : d p = 1)
variable (htrans : ∀ q, act (d q) p = q)

include htrans in
theorem generator_eq_coord (q : P) :
    generator act q = (d q : R) • generator act p := by
  rw [← generator_act, htrans]

include htrans in
theorem evaluate_inverse (x : Fiber act) :
    evaluate act d hd x • generator act p = x := by
  let f : Fiber act →ₗ[R] Fiber act :=
    (LinearMap.id.smulRight (generator act p)).comp (evaluate act d hd)
  have h : f.comp (relations act).mkQ = (relations act).mkQ := by
    apply Finsupp.lhom_ext
    intro q r
    change evaluate act d hd ((relations act).mkQ (single q r)) • generator act p =
      (relations act).mkQ (single q r)
    rw [mkQ_single, map_smul, evaluate_generator, smul_assoc, ← generator_eq_coord act d p htrans]
  obtain ⟨y,rfl⟩ := (relations act).mkQ_surjective x
  exact LinearMap.congr_fun h y

include hp htrans in
/-- A chosen local torsor element is a basis of the associated rank-one module. -/
def basisEquiv : Fiber act ≃ₗ[R] R where
  __ := evaluate act d hd
  invFun r := r • generator act p
  left_inv := evaluate_inverse act d hd p htrans
  right_inv r := by
    change evaluate act d hd (r • generator act p) = r
    rw [map_smul, evaluate_generator, hp, Units.val_one, smul_eq_mul, mul_one]

theorem hom_ext {S : Type*} [Ring S] {N : Type*} [AddCommGroup N] [Module S N]
    {φ : R →+* S} (f g : Fiber act →ₛₗ[φ] N)
    (h : ∀ p, f (generator act p) = g (generator act p)) : f = g := by
  have he : f.comp (relations act).mkQ = g.comp (relations act).mkQ := by
    apply Finsupp.lhom_ext
    intro p r
    change f ((relations act).mkQ (single p r)) = g ((relations act).mkQ (single p r))
    rw [mkQ_single, f.map_smulₛₗ, g.map_smulₛₗ, h]
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (relations act).mkQ_surjective x
  exact LinearMap.congr_fun he y

section Restriction

variable {S : Type*} [CommRing S] {Q : Type*} (act' : Sˣ → Q → Q)
variable (φ : R →+* S) (f : P → Q)
variable (hf : ∀ g p, f (act g p) = act' (Units.map φ.toMonoidHom g) (f p))

def freeRestrict : (P →₀ R) →ₛₗ[φ] Q →₀ S :=
  (Finsupp.lmapDomain S S f).comp (Finsupp.mapRange.linearMap φ.toSemilinearMap)

theorem freeRestrict_single (p : P) (r : R) :
    freeRestrict φ f (single p r) = single (f p) (φ r) := by
  change Finsupp.mapDomain f (Finsupp.mapRange φ (map_zero φ) (single p r)) =
    single (f p) (φ r)
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]

include hf in
def restrict : Fiber act →ₛₗ[φ] Fiber act' :=
  (relations act).liftQ ((relations act').mkQ.comp (freeRestrict φ f)) (by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨g,p⟩,rfl⟩
    change ((relations act').mkQ.comp (freeRestrict φ f))
      (single (act g p) 1 - single p (g : R)) = 0
    rw [LinearMap.comp_apply, map_sub, freeRestrict_single,
      freeRestrict_single, map_one, hf, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨(Units.map φ.toMonoidHom g,f p),rfl⟩)

@[simp] theorem restrict_generator (p : P) :
    restrict act act' φ f hf (generator act p) = generator act' (f p) := by
  change (relations act').mkQ (freeRestrict φ f (single p 1)) = (relations act').mkQ (single (f p) 1)
  rw [freeRestrict_single, map_one]

theorem restrict_identity :
    restrict act act (RingHom.id R) id (fun g p => by simp) = LinearMap.id := by
  apply hom_ext
  intro p
  rw [restrict_generator]
  rfl

variable {T : Type*} [CommRing T] {W : Type*} (act'' : Tˣ → W → W)
variable (ψ : S →+* T) (k : Q → W)
variable (hk : ∀ g q, k (act' g q) = act'' (Units.map ψ.toMonoidHom g) (k q))

local instance : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩

theorem restrict_comp :
    LinearMap.comp (σ₁₃ := ψ.comp φ) (restrict act' act'' ψ k hk) (restrict act act' φ f hf) =
      restrict act act'' (ψ.comp φ) (k ∘ f) (fun g p => by
        rw [Function.comp_apply, hf, hk]
        rfl) := by
  apply hom_ext
  intro p
  rw [LinearMap.comp_apply, restrict_generator, restrict_generator, restrict_generator]
  rfl

variable (d' : Q → Sˣ) (hd' : ∀ g q, d' (act' g q) = g * d' q)

theorem evaluate_restrict (hcoord : ∀ p, d' (f p) = Units.map φ.toMonoidHom (d p)) (x : Fiber act) :
    evaluate act' d' hd' (restrict act act' φ f hf x) = φ (evaluate act d hd x) := by
  have he : (evaluate act' d' hd').comp (restrict act act' φ f hf) =
      φ.toSemilinearMap.comp (evaluate act d hd) := by
    apply hom_ext
    intro p
    rw [LinearMap.comp_apply, restrict_generator, evaluate_generator, LinearMap.comp_apply, evaluate_generator, hcoord]
    rfl
  exact LinearMap.congr_fun he x

end Restriction

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AssociatedFiber


namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
universe z
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w})

abbrev unitsAbFunctor : CommRingCat.{w} ⥤ Ab.{w} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

instance unitAbFunctor_hasSheafCompose (J : GrothendieckTopology C) : J.HasSheafCompose (unitsAbFunctor.{w}) := by
  letI : PreservesLimitsOfSize.{v,max u v} (forget₂ CommRingCat.{w} CommMonCat.{w}) :=
    inferInstance
  letI : PreservesLimitsOfSize.{v,max u v} CommMonCat.units.{w} :=
    inferInstance
  letI : PreservesLimitsOfSize.{v,max u v} CommGrpCat.toAddCommGrp.{w} :=
    inferInstanceAs (PreservesLimitsOfSize.{v,max u v} commGroupAddCommGroupEquivalence.{w}.functor)
  letI : PreservesLimitsOfSize.{v,max u v} (unitsAbFunctor.{w}) := inferInstance
  exact hasSheafCompose_of_preservesLimitsOfSize J

abbrev unitSheaf : Sheaf J Ab.{w} :=
  (sheafCompose J unitsAbFunctor).obj S

variable (T : AdditiveSheafTorsor J (unitSheaf S))

def unitAct (U : Cᵒᵖ) (g : (S.obj.obj U)ˣ) (p : T.carrier.obj.obj U) :
    T.carrier.obj.obj U :=
  T.act U (Additive.ofMul g) p

def unitDelta (U : Cᵒᵖ) (p q : T.carrier.obj.obj U) : (S.obj.obj U)ˣ :=
  Additive.toMul (T.delta U p q)

theorem unitAct_map {U V : Cᵒᵖ} (f : U ⟶ V) (g : (S.obj.obj U)ˣ)
    (p : T.carrier.obj.obj U) :
    T.carrier.obj.map f (unitAct S T U g p) =
      unitAct S T V (Units.map (S.obj.map f).hom.toMonoidHom g) (T.carrier.obj.map f p) := by
  exact T.map_act f (Additive.ofMul g) p

theorem unitDelta_spec (U : Cᵒᵖ) (p q : T.carrier.obj.obj U) :
    unitAct S T U (unitDelta S T U p q) p = q := T.delta_spec U p q

theorem unitDelta_self (U : Cᵒᵖ) (p : T.carrier.obj.obj U) :
    unitDelta S T U p p = 1 := T.delta_self U p

theorem unitDelta_act (U : Cᵒᵖ) (p q : T.carrier.obj.obj U) (g : (S.obj.obj U)ˣ) :
    unitDelta S T U p (unitAct S T U g q) = g * unitDelta S T U p q := by
  exact T.delta_act U p q (Additive.ofMul g)

theorem unitDelta_map {U V : Cᵒᵖ} (f : U ⟶ V) (p q : T.carrier.obj.obj U) :
    unitDelta S T V (T.carrier.obj.map f p) (T.carrier.obj.map f q) =
      Units.map (S.obj.map f).hom.toMonoidHom (unitDelta S T U p q) := by
  exact (T.delta_map f p q).symm

abbrev associatedObj (U : Cᵒᵖ) : ModuleCat.{w} (S.obj.obj U) :=
  ModuleCat.of _ (AssociatedFiber.Fiber (unitAct S T U))

def associatedMap {U V : Cᵒᵖ} (f : U ⟶ V) :
    associatedObj S T U ⟶ (ModuleCat.restrictScalars (S.obj.map f).hom).obj (associatedObj S T V) :=
  (ModuleCat.semilinearMapAddEquiv _ _ _)
    (AssociatedFiber.restrict (unitAct S T U) (unitAct S T V) (S.obj.map f).hom
      (T.carrier.obj.map f) (unitAct_map S T f))

theorem associatedMap_generator {U V : Cᵒᵖ} (f : U ⟶ V) (p : T.carrier.obj.obj U) :
    associatedMap S T f (AssociatedFiber.generator (unitAct S T U) p) =
      AssociatedFiber.generator (unitAct S T V) (T.carrier.obj.map f p) :=
  AssociatedFiber.restrict_generator _ _ _ _ (unitAct_map S T f) _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (T : AdditiveSheafTorsor J (unitSheaf S))

def associatedPresheaf : PresheafOfModulesOfCommRing.{w} S.obj := by
  refine PresheafOfModulesOfCommRing.mk (associatedObj S T) (fun {_ _} f => associatedMap S T f) ?_ ?_
  · intro U
    apply ModuleCat.hom_ext
    apply AssociatedFiber.hom_ext (act := unitAct S T U)
    intro p
    change associatedMap S T (𝟙 U) (AssociatedFiber.generator (unitAct S T U) p) =
      AssociatedFiber.generator (unitAct S T U) p
    rw [associatedMap_generator, T.carrier.obj.map_id]
    rfl
  · intro U V W f g
    apply ModuleCat.hom_ext
    apply AssociatedFiber.hom_ext (act := unitAct S T U)
    intro p
    change associatedMap S T (f ≫ g) (AssociatedFiber.generator (unitAct S T U) p) =
      associatedMap S T g (associatedMap S T f (AssociatedFiber.generator (unitAct S T U) p))
    rw [associatedMap_generator, associatedMap_generator, associatedMap_generator,
      T.carrier.obj.map_comp]
    rfl

theorem associatedPresheaf_map_generator {U V : Cᵒᵖ} (f : U ⟶ V) (p : T.carrier.obj.obj U) :
    (associatedPresheaf S T).map f (AssociatedFiber.generator (unitAct S T U) p) =
      AssociatedFiber.generator (unitAct S T V) (T.carrier.obj.map f p) :=
  associatedMap_generator S T f p

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

def associatedModule : SheafOfModules.{w} (asRingSheaf S) :=
  (PresheafOfModules.sheafification (R := asRingSheaf S) (𝟙 (asRingSheaf S).obj)).obj
    (associatedPresheaf S T)

def associatedGenerator (U : Cᵒᵖ) (p : T.carrier.obj.obj U) :
    (associatedModule S T).val.obj U :=
  (toSheafify J (associatedPresheaf S T).presheaf).app U
    (AssociatedFiber.generator (unitAct S T U) p)

theorem associatedGenerator_map {U V : Cᵒᵖ} (f : U ⟶ V) (p : T.carrier.obj.obj U) :
    (associatedModule S T).val.map f (associatedGenerator S T U p) =
      associatedGenerator S T V (T.carrier.obj.map f p) := by
  have h := NatTrans.naturality_apply (toSheafify J (associatedPresheaf S T).presheaf) f
    (AssociatedFiber.generator (unitAct S T U) p)
  change (toSheafify J (associatedPresheaf S T).presheaf).app V
      ((associatedPresheaf S T).map f (AssociatedFiber.generator (unitAct S T U) p)) =
    (associatedModule S T).val.map f (associatedGenerator S T U p) at h
  rw [associatedPresheaf_map_generator] at h
  exact h.symm

theorem associatedGenerator_act (U : Cᵒᵖ) (g : (S.obj.obj U)ˣ) (p : T.carrier.obj.obj U) :
    associatedGenerator S T U (unitAct S T U g p) = (g : S.obj.obj U) • associatedGenerator S T U p := by
  let eta := (PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
    (𝟙 (asRingSheaf S).obj)).unit.app (associatedPresheaf S T)
  change eta.app U (AssociatedFiber.generator (unitAct S T U) (unitAct S T U g p)) =
    (g : S.obj.obj U) • eta.app U (AssociatedFiber.generator (unitAct S T U) p)
  rw [AssociatedFiber.generator_act]
  exact (eta.app U).hom.map_smul _ _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (T : AdditiveSheafTorsor J (unitSheaf S))

def associatedCoordinate (U : Cᵒᵖ) (p : T.carrier.obj.obj U) :
    AssociatedFiber.Fiber (unitAct S T U) ≃ₗ[S.obj.obj U] S.obj.obj U :=
  AssociatedFiber.basisEquiv (unitAct S T U) (unitDelta S T U p)
    (fun g q => unitDelta_act S T U p q g) p
    (unitDelta_self S T U p) (unitDelta_spec S T U p)

theorem associatedCoordinate_map {U V : Cᵒᵖ} (f : U ⟶ V) (p : T.carrier.obj.obj U)
    (x : AssociatedFiber.Fiber (unitAct S T U)) :
    associatedCoordinate S T V (T.carrier.obj.map f p) ((associatedPresheaf S T).map f x) =
      S.obj.map f (associatedCoordinate S T U p x) := by
  exact AssociatedFiber.evaluate_restrict (unitAct S T U)
    (unitDelta S T U p) (fun g q => unitDelta_act S T U p q g)
    (unitAct S T V) (S.obj.map f).hom (T.carrier.obj.map f) (unitAct_map S T f)
    (unitDelta S T V (T.carrier.obj.map f p))
    (fun g q => unitDelta_act S T V (T.carrier.obj.map f p) q g)
    (unitDelta_map S T f p) x

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w})
variable (M : SheafOfModules.{w} (asRingSheaf S))

/-- A generator on every object of the actual slice site. -/
def IsModuleFrame (U : Cᵒᵖ) (m : M.val.obj U) : Prop :=
  ∀ (V : Cᵒᵖ) (f : U ⟶ V), Function.Bijective
    (fun r : S.obj.obj V => r • M.val.restrictₛₗ f m)

theorem IsModuleFrame.map {U V : Cᵒᵖ} {m : M.val.obj U}
    (hm : IsModuleFrame S M U m) (f : U ⟶ V) :
    IsModuleFrame S M V (M.val.restrictₛₗ f m) := by
  intro W g
  simpa only [PresheafOfModules.restrictₛₗ_apply, M.val.map_comp_apply] using hm W (f ≫ g)

abbrev FrameSection (U : Cᵒᵖ) := {m : M.val.obj U // IsModuleFrame S M U m}

def frameSectionPresheaf : Cᵒᵖ ⥤ Type w where
  obj U := FrameSection S M U
  map f := ↾fun m => ⟨M.val.restrictₛₗ f m.1, IsModuleFrame.map S M m.2 f⟩
  map_id U := by
    ext m
    change M.val.map (𝟙 U) m.1 = m.1
    rw [M.val.map_id]; rfl
  map_comp f g := by
    ext m
    change M.val.map (f ≫ g) m.1 = M.val.map g (M.val.map f m.1)
    exact M.val.map_comp_apply f g m.1

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (P : PresheafOfModules.{w} (asRingSheaf S).obj)
variable {U : Cᵒᵖ} (m : P.obj U)
variable (h : ∀ V (f : U ⟶ V),
  Function.Bijective (fun r : S.obj.obj V => r • P.restrictₛₗ f m))

private def presheafGeneratorBasis {V : Cᵒᵖ} (f : U ⟶ V) :
    S.obj.obj V ≃ₗ[S.obj.obj V] P.obj V :=
  LinearEquiv.ofBijective
    ((LinearMap.id : S.obj.obj V →ₗ[S.obj.obj V] S.obj.obj V).smulRight
      (P.restrictₛₗ f m)) (h V f)

private theorem presheafGeneratorBasis_map {V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W)
    (r : S.obj.obj V) :
    P.restrictₛₗ g (presheafGeneratorBasis S P m h f r) =
      presheafGeneratorBasis S P m h (f ≫ g) (S.obj.map g r) := by
  change P.restrictₛₗ g (r • P.restrictₛₗ f m) =
    S.obj.map g r • P.restrictₛₗ (f ≫ g) m
  rw [LinearMap.map_smulₛₗ]
  congr 1
  exact (P.map_comp_apply f g m).symm

private theorem presheafGeneratorCoordinate_map {V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W)
    (x : P.obj V) :
    (presheafGeneratorBasis S P m h (f ≫ g)).symm (P.restrictₛₗ g x) =
      S.obj.map g ((presheafGeneratorBasis S P m h f).symm x) := by
  apply (presheafGeneratorBasis S P m h (f ≫ g)).injective
  rw [LinearEquiv.apply_symm_apply, ← presheafGeneratorBasis_map,
    LinearEquiv.apply_symm_apply]

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

include h in
private theorem localGenerator_sheafify_injective {V : Cᵒᵖ} (f : U ⟶ V) :
    Function.Injective ((toSheafify J P.presheaf).app V) := by
  intro x y hxy
  apply (presheafGeneratorBasis S P m h f).symm.injective
  let I := Presheaf.equalizerSieve x y
  have hI := Presheaf.equalizerSieve_mem J (toSheafify J P.presheaf) x y hxy
  have hi := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (forget CommRingCat.{w})).obj S).property I hI
  apply hi.isSeparatedFor.ext
  intro W g hg
  change S.obj.map g.op ((presheafGeneratorBasis S P m h f).symm x) =
    S.obj.map g.op ((presheafGeneratorBasis S P m h f).symm y)
  rw [← presheafGeneratorCoordinate_map, ← presheafGeneratorCoordinate_map]
  exact congrArg (presheafGeneratorBasis S P m h (f ≫ g.op)).symm hg

include h in
private theorem localGenerator_sheafify_surjective {V : Cᵒᵖ} (f : U ⟶ V) :
    Function.Surjective ((toSheafify J P.presheaf).app V) := by
  intro y
  let eta := toSheafify J P.presheaf
  let I := Presheaf.imageSieve eta y
  have hI := Presheaf.imageSieve_mem J eta y
  let fam : Presieve.FamilyOfElements (S.obj ⋙ forget CommRingCat.{w}) I.arrows :=
    fun W g hg => (presheafGeneratorBasis S P m h (f ≫ g.op)).symm
      (Presheaf.localPreimage eta y g hg)
  have hfam : fam.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ he
    change S.obj.map g₁.op ((presheafGeneratorBasis S P m h (f ≫ f₁.op)).symm
      (Presheaf.localPreimage eta y f₁ hf₁)) =
      S.obj.map g₂.op ((presheafGeneratorBasis S P m h (f ≫ f₂.op)).symm
      (Presheaf.localPreimage eta y f₂ hf₂))
    rw [← presheafGeneratorCoordinate_map, ← presheafGeneratorCoordinate_map]
    have hfg : (f ≫ f₁.op) ≫ g₁.op = (f ≫ f₂.op) ≫ g₂.op := by
      simp only [Category.assoc, ← op_comp, he]
    rw [hfg]
    apply congrArg (presheafGeneratorBasis S P m h ((f ≫ f₂.op) ≫ g₂.op)).symm
    apply localGenerator_sheafify_injective S P m h ((f ≫ f₂.op) ≫ g₂.op)
    have h₁ := NatTrans.naturality_apply eta g₁.op (Presheaf.localPreimage eta y f₁ hf₁)
    have h₂ := NatTrans.naturality_apply eta g₂.op (Presheaf.localPreimage eta y f₂ hf₂)
    rw [Presheaf.app_localPreimage] at h₁ h₂
    have hh := congrArg (fun k : W ⟶ V.unop =>
      ((presheafToSheaf J Ab.{w}).obj P.presheaf).obj.map k.op y) he
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at hh
    exact h₁.trans (hh.trans h₂.symm)
  let hi := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (forget CommRingCat.{w})).obj S).property I hI
  let r := hi.amalgamate fam hfam
  let x := presheafGeneratorBasis S P m h f r
  refine ⟨x,?_⟩
  let hs := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (forget Ab.{w})).obj ((presheafToSheaf J Ab.{w}).obj P.presheaf)).property I hI
  apply hs.isSeparatedFor.ext
  intro W g hg
  have hx : P.map g.op x = Presheaf.localPreimage eta y g hg := by
    apply (presheafGeneratorBasis S P m h (f ≫ g.op)).symm.injective
    change (presheafGeneratorBasis S P m h (f ≫ g.op)).symm (P.restrictₛₗ g.op x) = _
    rw [presheafGeneratorCoordinate_map]
    change S.obj.map g.op ((presheafGeneratorBasis S P m h f).symm
      (presheafGeneratorBasis S P m h f r)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hi.valid_glue hfam g hg
  have hh := NatTrans.naturality_apply eta g.op x
  change eta.app (op W) (P.map g.op x) = _ at hh
  rw [hx, Presheaf.app_localPreimage] at hh
  exact hh.symm

include h in
theorem sheafification_preserves_local_generator :
    IsModuleFrame S ((PresheafOfModules.sheafification (R := asRingSheaf S)
      (𝟙 (asRingSheaf S).obj)).obj P) U ((toSheafify J P.presheaf).app U m) := by
  intro V f
  let eta := (PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
    (𝟙 (asRingSheaf S).obj)).unit.app P
  change Function.Bijective (fun r : S.obj.obj V =>
    r • (((PresheafOfModules.sheafification (R := asRingSheaf S)
      (𝟙 (asRingSheaf S).obj)).obj P).val.restrictₛₗ f (eta.app U m)))
  have hn := (PresheafOfModules.naturality_apply eta f m).symm
  change (((PresheafOfModules.sheafification (R := asRingSheaf S)
      (𝟙 (asRingSheaf S).obj)).obj P).val.restrictₛₗ f (eta.app U m)) =
      eta.app V (P.restrictₛₗ f m) at hn
  rw [hn]
  have he : (fun r : S.obj.obj V => r • eta.app V (P.restrictₛₗ f m)) =
      (eta.app V : P.obj V → _) ∘ presheafGeneratorBasis S P m h f := by
    funext r
    exact ((eta.app V).hom.map_smul r (P.restrictₛₗ f m)).symm
  rw [he]
  exact (show Function.Bijective ((toSheafify J P.presheaf).app V) from
    ⟨localGenerator_sheafify_injective S P m h f,
      localGenerator_sheafify_surjective S P m h f⟩).comp
    (presheafGeneratorBasis S P m h f).bijective

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (T : AdditiveSheafTorsor J (unitSheaf S))
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

theorem associatedGenerator_frame (U : Cᵒᵖ) (p : T.carrier.obj.obj U) :
    IsModuleFrame S (associatedModule S T) U (associatedGenerator S T U p) := by
  apply sheafification_preserves_local_generator S (associatedPresheaf S T)
    (AssociatedFiber.generator (unitAct S T U) p)
  intro V f
  have hf := associatedPresheaf_map_generator S T f p
  let q := T.carrier.obj.map f p
  have he : (fun r : S.obj.obj V =>
      r • (associatedPresheaf S T).restrictₛₗ f
        (AssociatedFiber.generator (unitAct S T U) p)) =
      (fun r : S.obj.obj V => r • AssociatedFiber.generator (unitAct S T V) q) :=
    funext (fun r => congrArg (fun x : AssociatedFiber.Fiber (unitAct S T V) => r • x) hf)
  exact he.symm ▸ (associatedCoordinate S T V q).symm.bijective

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (asRingSheaf S))

theorem IsModuleFrame.of_cover {U : C} (m : M.val.obj (op U))
    (R : Sieve U) (hR : R ∈ J U)
    (hm : ∀ V (f : V ⟶ U), R f → IsModuleFrame S M (op V) (M.val.restrictₛₗ f.op m)) :
    IsModuleFrame S M (op U) m := by
  intro V f
  let I := R.pullback f.unop
  have hI := J.pullback_stable f.unop hR
  let m' := M.val.restrictₛₗ f m
  have hgen {W : C} (g : W ⟶ V.unop) (hg : I g) :
      Function.Bijective (fun r : S.obj.obj (op W) => r • M.val.restrictₛₗ g.op m') := by
    have hh := hm W (g ≫ f.unop) hg (op W) (𝟙 (op W))
    change Function.Bijective (fun r : S.obj.obj (op W) =>
      r • M.val.restrictₛₗ (𝟙 (op W)) (M.val.restrictₛₗ (g ≫ f.unop).op m)) at hh
    rw [PresheafOfModules.restrictₛₗ_apply, M.val.map_id] at hh
    change Function.Bijective (fun r : S.obj.obj (op W) => r • M.val.restrictₛₗ (g ≫ f.unop).op m) at hh
    simp only [PresheafOfModules.restrictₛₗ_apply, op_comp, M.val.map_comp_apply] at hh
    exact hh
  let hi := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (forget CommRingCat.{w})).obj S).property I hI
  constructor
  · intro r s h
    apply hi.isSeparatedFor.ext
    intro W g hg
    apply (hgen g hg).1
    have hh := congrArg (fun x => M.val.restrictₛₗ g.op x) h
    change M.val.restrictₛₗ g.op (r • m') = M.val.restrictₛₗ g.op (s • m') at hh
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ] at hh
    exact hh
  · intro y
    let coeff : ∀ {W : C} (g : W ⟶ V.unop), I g → S.obj.obj (op W) :=
      fun {W} g hg => Classical.choose ((hgen g hg).2 (M.val.restrictₛₗ g.op y))
    have coeff_spec {W : C} (g : W ⟶ V.unop) (hg : I g) :
        coeff g hg • M.val.restrictₛₗ g.op m' = M.val.restrictₛₗ g.op y :=
      Classical.choose_spec ((hgen g hg).2 (M.val.restrictₛₗ g.op y))
    let fam : Presieve.FamilyOfElements (S.obj ⋙ forget CommRingCat.{w}) I.arrows :=
      fun W g hg => coeff g hg
    have hfam : fam.Compatible := by
      intro W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ h
      change S.obj.map g₁.op (coeff f₁ hf₁) = S.obj.map g₂.op (coeff f₂ hf₂)
      have hinj : Function.Injective (fun r : S.obj.obj (op Z) =>
          r • M.val.restrictₛₗ g₁.op (M.val.restrictₛₗ f₁.op m')) := by
        simpa only [PresheafOfModules.restrictₛₗ_apply, op_comp, M.val.map_comp_apply] using
          (hgen (g₁ ≫ f₁) (I.downward_closed hf₁ g₁)).1
      apply hinj
      have h₁ := congrArg (fun x => M.val.restrictₛₗ g₁.op x) (coeff_spec f₁ hf₁)
      have h₂ := congrArg (fun x => M.val.restrictₛₗ g₂.op x) (coeff_spec f₂ hf₂)
      rw [LinearMap.map_smulₛₗ] at h₁ h₂
      have hm_eq : M.val.restrictₛₗ g₁.op (M.val.restrictₛₗ f₁.op m') =
          M.val.restrictₛₗ g₂.op (M.val.restrictₛₗ f₂.op m') := by
        have hh := congrArg (fun k : Z ⟶ V.unop => M.val.restrictₛₗ k.op m') h
        simpa only [PresheafOfModules.restrictₛₗ_apply, op_comp, M.val.map_comp_apply] using hh
      have hy : M.val.restrictₛₗ g₁.op (M.val.restrictₛₗ f₁.op y) =
          M.val.restrictₛₗ g₂.op (M.val.restrictₛₗ f₂.op y) := by
        have hh := congrArg (fun k : Z ⟶ V.unop => M.val.restrictₛₗ k.op y) h
        simpa only [PresheafOfModules.restrictₛₗ_apply, op_comp, M.val.map_comp_apply] using hh
      rw [← hm_eq, ← hy] at h₂
      exact h₁.trans h₂.symm
    let r : S.obj.obj V := hi.amalgamate fam hfam
    refine ⟨r,?_⟩
    let hM := (isSheaf_iff_isSheaf_of_type _ _).1
      ((sheafCompose J (forget Ab.{w})).obj ((SheafOfModules.toSheaf _).obj M)).property I hI
    apply hM.isSeparatedFor.ext
    intro W g hg
    change M.val.restrictₛₗ g.op (r • m') = M.val.restrictₛₗ g.op y
    rw [LinearMap.map_smulₛₗ]
    have h := hi.valid_glue hfam g hg
    change S.obj.map g.op r = coeff g hg at h
    change S.obj.map g.op r • M.val.restrictₛₗ g.op m' = M.val.restrictₛₗ g.op y
    rw [h]
    exact coeff_spec g hg

def frameSheaf : Sheaf J (Type w) := ⟨frameSectionPresheaf S M, by
  apply (isSheaf_iff_isSheaf_of_type _ _).2
  intro U R hR a ha
  let F := M.val.presheaf ⋙ forget Ab.{w}
  let b : Presieve.FamilyOfElements F R.arrows := fun V f hf => (a f hf).1
  have hb : b.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ h
    exact congrArg Subtype.val (ha g₁ g₂ hf₁ hf₂ h)
  let hi := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (forget Ab.{w})).obj ((SheafOfModules.toSheaf _).obj M)).property R hR
  let m := hi.amalgamate b hb
  have hm : IsModuleFrame S M (op U) m := by
    apply IsModuleFrame.of_cover S M m R hR
    intro V f hf
    have hh := hi.valid_glue hb f hf
    change M.val.restrictₛₗ f.op m = (a f hf).1 at hh
    rw [hh]
    exact (a f hf).2
  refine ⟨⟨m,hm⟩,?_,?_⟩
  · intro V f hf
    apply Subtype.ext
    exact hi.valid_glue hb f hf
  · intro t' h'
    apply Subtype.ext
    apply hi.isSeparatedFor.ext
    intro V f hf
    exact (congrArg Subtype.val (h' f hf)).trans (hi.valid_glue hb f hf).symm⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (asRingSheaf S))

theorem IsModuleFrame.unit_smul {U : Cᵒᵖ} {m : M.val.obj U}
    (hm : IsModuleFrame S M U m) (g : (S.obj.obj U)ˣ) :
    IsModuleFrame S M U ((g : S.obj.obj U) • m) := by
  intro V f
  let gv := Units.map (S.obj.map f).hom.toMonoidHom g
  let e : (S.obj.obj V : Type w) ≃ (S.obj.obj V : Type w) :=
    { toFun := fun r => r * (gv : S.obj.obj V)
      invFun := fun r => r * (↑gv⁻¹ : S.obj.obj V)
      left_inv := by intro r; simp [mul_assoc]
      right_inv := by intro r; simp [mul_assoc] }
  have h := (hm V f).comp e.bijective
  have hf : (fun r : S.obj.obj V => r • M.val.restrictₛₗ f ((g : S.obj.obj U) • m)) =
      (fun r : S.obj.obj V => r • M.val.restrictₛₗ f m) ∘ e := by
    funext r
    change r • M.val.restrictₛₗ f ((g : S.obj.obj U) • m) =
      (r * (gv : S.obj.obj V)) • M.val.restrictₛₗ f m
    rw [LinearMap.map_smulₛₗ, mul_smul]
    rfl
  rw [hf]
  exact h

theorem IsModuleFrame.bijective_smul {U : Cᵒᵖ} {m : M.val.obj U}
    (hm : IsModuleFrame S M U m) :
    Function.Bijective (fun r : S.obj.obj U => r • m) := by
  have hh := hm U (𝟙 U)
  simp only [PresheafOfModules.restrictₛₗ_apply, M.val.map_id] at hh
  exact hh

abbrev unitAsUnit (U : Cᵒᵖ) (g : (unitSheaf S).obj.obj U) : (S.obj.obj U)ˣ :=
  Additive.toMul g

def frameAct (U : Cᵒᵖ) (g : (unitSheaf S).obj.obj U) (p : FrameSection S M U) :
    FrameSection S M U :=
  ⟨(unitAsUnit S U g : S.obj.obj U) • p.1, IsModuleFrame.unit_smul S M p.2 (unitAsUnit S U g)⟩

def frameTorsor (hloc : LocallyInhabited (frameSectionPresheaf S M) J) :
    AdditiveSheafTorsor J (unitSheaf S) where
  carrier := frameSheaf S M
  act := frameAct S M
  act_zero U p := by
    apply Subtype.ext
    change (1 : S.obj.obj U) • p.1 = p.1
    exact one_smul _ _
  act_add U r s p := by
    apply Subtype.ext
    change ((unitAsUnit S U r : S.obj.obj U) * (unitAsUnit S U s : S.obj.obj U)) • p.1 =
      (unitAsUnit S U r : S.obj.obj U) • ((unitAsUnit S U s : S.obj.obj U) • p.1)
    exact mul_smul _ _ _
  map_act {U V} f r p := by
    apply Subtype.ext
    change M.val.restrictₛₗ f ((unitAsUnit S U r : S.obj.obj U) • p.1) =
      S.obj.map f (unitAsUnit S U r : S.obj.obj U) • M.val.restrictₛₗ f p.1
    exact (M.val.restrictₛₗ f).map_smulₛₗ _ _
  simplyTransitive U p q := by
    have hp := IsModuleFrame.bijective_smul S M p.2
    have hq := IsModuleFrame.bijective_smul S M q.2
    obtain ⟨r,hr⟩ := hp.2 q.1
    obtain ⟨s,hs⟩ := hq.2 p.1
    have hr' : r • p.1 = q.1 := hr
    have hs' : s • q.1 = p.1 := hs
    have hsr : s*r = 1 := by
      apply hp.1
      change (s*r) • p.1 = (1 : S.obj.obj U) • p.1
      rw [mul_smul, hr', hs', one_smul]
    let g : (S.obj.obj U)ˣ := ⟨r,s,by rw [mul_comm]; exact hsr,hsr⟩
    refine ⟨Additive.ofMul g, ?_,?_⟩
    · apply Subtype.ext
      exact hr'
    · intro k hk
      change unitAsUnit S U k = g
      apply Units.ext
      apply hp.1
      change (unitAsUnit S U k : S.obj.obj U) • p.1 = r • p.1
      exact (congrArg Subtype.val hk).trans hr'.symm
  locallyInhabited := hloc

variable (T : AdditiveSheafTorsor J (unitSheaf S))
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

theorem associatedFrame_locallyInhabited :
    LocallyInhabited (frameSectionPresheaf S (associatedModule S T)) J := by
  intro U
  refine J.superset_covering ?_ (T.locallyInhabited U)
  intro V f hf
  obtain ⟨p⟩ := hf
  exact ⟨⟨associatedGenerator S T (op V) p, associatedGenerator_frame S T (op V) p⟩⟩

def associatedFrameTorsor : AdditiveSheafTorsor J (unitSheaf S) :=
  frameTorsor S (associatedModule S T) (associatedFrame_locallyInhabited S T)

def associatedFrameMap : T.carrier ⟶ (associatedFrameTorsor S T).carrier where
  hom :=
    { app U := ↾fun p => ⟨associatedGenerator S T U p, associatedGenerator_frame S T U p⟩
      naturality U V f := by
        ext p
        apply Subtype.ext
        exact (associatedGenerator_map S T f p).symm }

theorem associatedFrameMap_equivariant (U : Cᵒᵖ) (g : (unitSheaf S).obj.obj U)
    (p : T.carrier.obj.obj U) :
    (associatedFrameMap S T).hom.app U (T.act U g p) =
      (associatedFrameTorsor S T).act U g ((associatedFrameMap S T).hom.app U p) := by
  apply Subtype.ext
  exact associatedGenerator_act S T U (unitAsUnit S U g) p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives


namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite CechExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (T : AdditiveSheafTorsor J (unitSheaf S))
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

/-- The canonical frame map from the original units torsor is an actual equivariant
isomorphism. This does not require a globally chosen torsor element. -/
def associatedFrameIso : AdditiveSheafTorsor.EquivariantIso T (associatedFrameTorsor S T) := by
  let f := associatedFrameMap S T
  let T' := associatedFrameTorsor S T
  have hi : Sheaf.IsLocallyInjective f := by
    apply (Sheaf.isLocallyInjective_iff_injective f).2
    intro U p q hpq
    let r := T.delta U p q
    have hq := T.delta_spec U p q
    have hr := associatedFrameMap_equivariant S T U r p
    change f.hom.app U (T.act U r p) = T'.act U r (f.hom.app U p) at hr
    rw [hq, ← hpq] at hr
    have hzero := T'.delta_unique U (f.hom.app U p) (f.hom.app U p) r hr.symm
    rw [T'.delta_self] at hzero
    change T.act U r p = q at hq
    rw [hzero, T.act_zero] at hq
    exact hq
  have hs : Sheaf.IsLocallySurjective f := by
    constructor
    intro U y
    refine J.superset_covering ?_ (T.locallyInhabited U)
    intro V g hg
    obtain ⟨p⟩ := hg
    let q := T'.carrier.obj.map g.op y
    let r := T'.delta (op V) (f.hom.app (op V) p) q
    refine ⟨T.act (op V) r p, ?_⟩
    exact (associatedFrameMap_equivariant S T (op V) r p).trans (T'.delta_spec _ _ _)
  letI : IsIso f := (Sheaf.isLocallyBijective_iff_isIso f).1 ⟨hi,hs⟩
  exact ⟨asIso f, associatedFrameMap_equivariant S T⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
