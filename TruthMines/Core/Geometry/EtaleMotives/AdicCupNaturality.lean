module

public import TruthMines.Core.Geometry.EtaleMotives.AdicRingPushforward

/-!
# Equivariance of the Yoneda cup product

The ringed-site Ext comparison is normalized by the actual map from
the constant integer sheaf to the unit. Base change preserves this map.
The exact pushforward along an isomorphism transports Yoneda products,
and adjunction identifies it with the inverse of the already defined
contravariant cohomological pullback. This is a comparison on the same
cohomology groups, not merely functoriality of a newly defined model.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

private abbrev modForget (X : Scheme.{u}) :=
  SheafOfModules.toSheaf.{u+1} (asRingSheaf (adicCommRingSheaf R X))

local instance (X : Scheme.{u}) : PreservesFiniteColimits
    (SheafOfModules.toSheaf.{u+1} (asRingSheaf (adicCommRingSheaf R X))) :=
  ringedSite_toAb_finiteColimits _

variable (X : Scheme.{u})

/-- The integral generator as a morphism to the existing coefficient sheaf. -/
def adicIntegerUnit : constantGenerator X ⟶ adicCoeff R X :=
  moduleGeneratorToAb (adicCommRingSheaf R X) (isTerminalProEt X) ≫ (adicUnitAbIso R X).hom

private theorem constAdj_unit_eq :
    (constAdj X).unit.app (AddCommGrpCat.of (ULift.{u+1} ℤ)) =
      (constUnit X).app (op (terminalProEt X)) := by
  rw [constAdj, constantSheafAdj, Adjunction.comp_unit_app]
  rfl

private theorem adicIntegerUnit_terminal_one :
    (((constAdj X).homEquiv _ _ (adicIntegerUnit R X)) (ULift.up 1) :
      ULift.{u+1} C(X,R)) = ULift.up (1 : C(X,R)) := by
  rw [adicIntegerUnit, Adjunction.homEquiv_naturality_right]
  exact moduleGeneratorToAb_one (adicCommRingSheaf R X) (isTerminalProEt X)

/-- On each actual pro-étale object the integral generator sends one to
the constant function one. This equality is checked before sheafification
on the constant presheaf unit. -/
theorem adicIntegerUnit_one (U : X.ProEtᵒᵖ) :
    ((adicIntegerUnit R X).hom.app U ((constUnit X).app U (ULift.up 1)) :
      ULift.{u+1} C(U.unop.left,R)) = ULift.up (1 : C(U.unop.left,R)) := by
  let t := ((isTerminalProEt X).from U.unop).op
  have h : (constUnit X).app (op (terminalProEt X)) ≫
      (adicIntegerUnit R X).hom.app (op (terminalProEt X)) ≫
      (adicCoeff R X).obj.map t =
    (constUnit X).app U ≫ (adicIntegerUnit R X).hom.app U := by
    rw [← (adicIntegerUnit R X).hom.naturality]
    rw [← Category.assoc]
    have h := (constUnit X).naturality t
    change 𝟙 _ ≫ (constUnit X).app U =
      (constUnit X).app (op (terminalProEt X)) ≫ (constantGenerator X).obj.map t at h
    rw [← h, Category.id_comp]
  have ht := adicIntegerUnit_terminal_one R X
  rw [Adjunction.homEquiv_unit, constAdj_unit_eq] at ht
  have hc := congr($(h) (ULift.up 1))
  change (adicCoeff R X).obj.map t
    ((adicIntegerUnit R X).hom.app (op (terminalProEt X))
      ((constUnit X).app (op (terminalProEt X)) (ULift.up 1))) = _ at hc
  change (adicIntegerUnit R X).hom.app (op (terminalProEt X))
    ((constUnit X).app (op (terminalProEt X)) (ULift.up 1)) = ULift.up (1 : C(X,R)) at ht
  rw [ht] at hc
  exact hc.symm

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem adicIntegerUnit_natural :
    adicIntegerUnit R Y ≫ coefficientToPush R f =
      constToPush f ≫ (pushImage f).map (adicIntegerUnit R X) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ ((pushImage f).obj (adicCoeff R X)).property
  apply NatTrans.ext
  funext U
  change (constUnit Y).app U ≫ (adicIntegerUnit R Y).hom.app U ≫
      (coefficientToPush R f).hom.app U =
    (constUnit Y).app U ≫ (constToPush f).hom.app U ≫
      (adicIntegerUnit R X).hom.app ((proBase f).op.obj U)
  rw [constToPush_unit_assoc]
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  change (coefficientToPush R f).hom.app U
    ((adicIntegerUnit R Y).hom.app U ((constUnit Y).app U (ULift.up 1))) =
    (adicIntegerUnit R X).hom.app ((proBase f).op.obj U)
      ((constUnit X).app ((proBase f).op.obj U) (ULift.up 1))
  rw [adicIntegerUnit_one, adicIntegerUnit_one]
  rfl

variable [IsIso f]

local instance : (pushImage f).IsEquivalence :=
  (proEtalePushEquivalence f).isEquivalence_functor

local instance : (pushImage f).Additive where
  map_add := rfl

/-- Direct image of the native abelian cohomology, using the actual
constant and coefficient comparisons. -/
def adicCohomPush (n : ℕ) : CoeffCohomology R X n →+ CoeffCohomology R Y n :=
  extMapEndpoints (pushImage f) (constToPush f) (inv (coefficientToPush R f)) n

theorem adicCohomPush_pullback (n : ℕ) (x : CoeffCohomology R Y n) :
    adicCohomPush R f n (cohomPullback R f n x) = x := by
  let a := invAdj f
  let y := cohomPullback R f n x
  have h :
      (Ext.mk₀ (constantForward f)).comp y (zero_add n) =
        (x.mapExactFunctor (invImage f)).comp (Ext.mk₀ (coefficientForward R f)) (add_zero n) := by
    simp only [y, cohomPullback_apply, extMapEndpoints_apply]
    rw [← Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc]
    simp [constantBack]
  have h₁ :
      a.extEquiv ((Ext.mk₀ (constantForward f)).comp y (zero_add n)) =
        (Ext.mk₀ (constToPush f)).comp (y.mapExactFunctor (pushImage f)) (zero_add n) := by
    rw [Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    have he : a.unit.app (constantGenerator Y) ≫ (pushImage f).map (constantForward f) =
        constToPush f := by
      have hm := ((invAdj f).homEquiv _ _).apply_symm_apply (constToPush f)
      change ((invAdj f).homEquiv _ _ (constantForward f)) = _ at hm
      rw [Adjunction.homEquiv_unit] at hm
      exact hm
    rw [he]
  have h₂ :
      a.extEquiv ((x.mapExactFunctor (invImage f)).comp (Ext.mk₀ (coefficientForward R f)) (add_zero n)) =
        x.comp (Ext.mk₀ (coefficientToPush R f)) (add_zero n) := by
    rw [Adjunction.extEquiv_naturality_left, Adjunction.extEquiv_mk₀]
    simp [a, coefficientForward, transpose]
  rw [h, h₂] at h₁
  change ((Ext.mk₀ (constToPush f)).comp (y.mapExactFunctor (pushImage f)) (zero_add n)).comp
    (Ext.mk₀ (inv (coefficientToPush R f))) (add_zero n) = _
  rw [← h₁, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
    Ext.comp_mk₀_id]

theorem cohomPullback_isIso_bijective (n : ℕ) :
    Function.Bijective (cohomPullback R f n) := by
  constructor
  · intro x y h
    exact congrArg (adicCohomPush R f n) h |> fun h' => by simpa only [adicCohomPush_pullback] using h'
  · intro y
    refine ⟨cohomPullback R (inv f) n y, ?_⟩
    rw [← cohomPullback_comp, IsIso.hom_inv_id, cohomPullback_id]

theorem adicCohomPush_injective (n : ℕ) : Function.Injective (adicCohomPush R f n) := by
  intro x y h
  obtain ⟨a, rfl⟩ := (cohomPullback_isIso_bijective R f n).2 x
  obtain ⟨b, rfl⟩ := (cohomPullback_isIso_bijective R f n).2 y
  simp only [adicCohomPush_pullback] at h
  rw [h]

variable [Module.IsTorsionFree ℤ R]

private abbrev gen (Z : Scheme.{u}) :=
  moduleGeneratorToAb (adicCommRingSheaf R Z) (isTerminalProEt Z)

private theorem comparison_apply (Z : Scheme.{u}) (n : ℕ)
    (x : Ext.{u+2} (adicRingUnit R Z) (adicRingUnit R Z) n) :
    adicRingCohomologyEquiv R Z n x =
      ((Ext.mk₀ (gen R Z)).comp (x.mapExactFunctor (modForget R Z)) (zero_add n)).comp
        (Ext.mk₀ (adicUnitAbIso R Z).hom) (add_zero n) := by
  change (Sheaf.H.map (adicUnitAbIso R Z).hom n)
    (moduleCohomologyEquiv (adicCommRingSheaf R Z) (isTerminalProEt Z) (adicRingUnit R Z) n x) = _
  rw [moduleCohomologyEquiv_apply]
  rfl

private theorem comparison_unit :
    (modForget R Y).map (adicUnitPushIso R f).hom ≫ (pushImage f).map (adicUnitAbIso R X).hom =
      (adicUnitAbIso R Y).hom ≫ coefficientToPush R f :=
  adicUnitToPush_forget R f

private theorem comparison_gen :
    gen R Y ≫ (modForget R Y).map (adicUnitPushIso R f).hom =
      constToPush f ≫ (pushImage f).map (gen R X) := by
  apply (cancel_mono ((pushImage f).map (adicUnitAbIso R X).hom)).mp
  rw [Category.assoc, comparison_unit, ← Category.assoc]
  change adicIntegerUnit R Y ≫ coefficientToPush R f =
    (constToPush f ≫ (pushImage f).map (gen R X)) ≫ (pushImage f).map (adicUnitAbIso R X).hom
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
  exact adicIntegerUnit_natural R f

private theorem comparison_coeff :
    (modForget R Y).map (adicUnitPushIso R f).inv ≫ (adicUnitAbIso R Y).hom =
      (pushImage f).map (adicUnitAbIso R X).hom ≫ inv (coefficientToPush R f) := by
  apply (cancel_epi ((modForget R Y).map (adicUnitPushIso R f).hom)).mp
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc, comparison_unit, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The actual direct image of cohomology is exactly the transport of
Yoneda classes through the ringed-site equivalence. -/
theorem adicRingCohomologyEquiv_push (n : ℕ)
    (x : Ext.{u+2} (adicRingUnit R X) (adicRingUnit R X) n) :
    adicRingCohomologyEquiv R Y n (adicRingCohomPush R f n x) =
      adicCohomPush R f n (adicRingCohomologyEquiv R X n x) := by
  simp only [comparison_apply, adicRingCohomPush, adicCohomPush, extMapEndpoints_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have hmap : (x.mapExactFunctor (adicModulePush R f)).mapExactFunctor (modForget R Y) =
      (x.mapExactFunctor (modForget R X)).mapExactFunctor (pushImage f) := by
    rw [← Ext.comp_mapExactFunctor, ← Ext.comp_mapExactFunctor]
    rfl
  rw [hmap]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc, comparison_gen, comparison_coeff]

theorem cohomPullback_adicCup {m n k : ℕ} (h : m+n=k)
    (x : CoeffCohomology R Y m) (y : CoeffCohomology R Y n) :
    cohomPullback R f k (adicCupAt R Y h x y) =
      adicCupAt R X h (cohomPullback R f m x) (cohomPullback R f n y) := by
  apply (adicCohomPush_injective R f k)
  rw [adicCohomPush_pullback]
  let a := (adicRingCohomologyEquiv R X m).symm (cohomPullback R f m x)
  let b := (adicRingCohomologyEquiv R X n).symm (cohomPullback R f n y)
  have ha : (adicRingCohomologyEquiv R Y m).symm x = adicRingCohomPush R f m a := by
    apply (adicRingCohomologyEquiv R Y m).injective
    rw [AddEquiv.apply_symm_apply, adicRingCohomologyEquiv_push]
    simp [a, adicCohomPush_pullback]
  have hb : (adicRingCohomologyEquiv R Y n).symm y = adicRingCohomPush R f n b := by
    apply (adicRingCohomologyEquiv R Y n).injective
    rw [AddEquiv.apply_symm_apply, adicRingCohomologyEquiv_push]
    simp [b, adicCohomPush_pullback]
  change adicRingCohomologyEquiv R Y k
    (((adicRingCohomologyEquiv R Y m).symm x).comp ((adicRingCohomologyEquiv R Y n).symm y) h) =
    adicCohomPush R f k (adicRingCohomologyEquiv R X k (a.comp b h))
  rw [ha, hb, ← adicRingCohomPush_comp, adicRingCohomologyEquiv_push]

end TruthMines.Core.Geometry.EtaleMotives
