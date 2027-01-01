module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicCohomologyFunctor

/-!
# Degree zero is the module of actual coefficient functions

The terminal pro-étale object is the identity scheme. The native
degree-zero Ext isomorphism identifies cohomology with its continuous
coefficient functions, and it intertwines the coefficient scalar action.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian MorphismProperty
open _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The ordinary global-sections interpretation of degree-zero adic cohomology,
including its actual scalar structure. -/
def cohomZeroEquiv (X : Scheme.{u}) : CoeffCohomology R X 0 ≃ₗ[R] C(X, R) where
  toAddEquiv :=
    (show CoeffCohomology R X 0 ≃+ ULift.{u+1} C(X, R) from
      Sheaf.H.equiv₀ (adicCoeff R X) (isTerminalProEt X)).trans AddEquiv.ulift
  map_smul' r x := by
    have h := Sheaf.H.equiv₀_naturality
      (hT := isTerminalProEt X) (f := coefficientScalar R X r) x
    let e : CoeffCohomology R X 0 ≃+ ULift.{u+1} C(X, R) :=
      Sheaf.H.equiv₀ (adicCoeff R X) (isTerminalProEt X)
    change ULift.up (r • (e x).down) = e (r • x) at h
    change (e (r • x)).down = r • (e x).down
    exact congrArg ULift.down h.symm

/-- The theory has a nontrivial degree-zero group on every nonempty scheme
with nontrivial coefficients. -/
theorem nontrivial_cohomZero (X : Scheme.{u}) [Nonempty X] [Nontrivial R] :
    Nontrivial (CoeffCohomology R X 0) :=
  (cohomZeroEquiv R X).symm.injective.nontrivial

/-- The degree-zero equivalence evaluates a constant-sheaf morphism on
the integral generator via the native constant-sheaf adjunction. -/
lemma cohomZeroEquiv_mk₀ (X : Scheme.{u}) (h : constantGenerator X ⟶ adicCoeff R X) :
    cohomZeroEquiv R X (Ext.mk₀ h) =
      ((((constAdj X).homEquiv _ _ h) (ULift.up 1)) : ULift.{u+1} C(X, R)).down := by
  have h0 : Ext.addEquiv₀ (Ext.mk₀ h) = h :=
    (Ext.mk₀_bijective _ _).1 (by simp)
  change ((AddCommGrpCat.uliftZMultiplesAddEquiv _)
    ((constAdj X).homAddEquiv _ _ (Ext.addEquiv₀ (Ext.mk₀ h)))).down = _
  rw [h0]
  rfl

private lemma terminalProjection {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (termBaseIso f).inv.left ≫ pullback.fst (𝟙 Y) f = f := by
  have hw := MorphismProperty.Over.w (termBaseIso f).inv
  change (termBaseIso f).inv.left ≫ pullback.snd (𝟙 Y) f = 𝟙 X at hw
  have hp := pullback.condition (f := 𝟙 Y) (g := f)
  rw [Category.comp_id] at hp
  rw [hp, ← Category.assoc, hw]
  exact Category.id_comp f

private lemma degreeZeroAdj_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : constantGenerator Y ⟶ adicCoeff R Y) :
    ((constAdj X).homEquiv _ _ (constantBack f ≫ (invImage f).map h ≫ coefficientForward R f)) =
      ((constAdj Y).homEquiv _ _ h) ≫ (coefficientToPush R f).hom.app (op (terminalProEt Y)) ≫
        (sectionsBaseIso f).hom.app (adicCoeff R X) := by
  let k : constantGenerator X ⟶ adicCoeff R X :=
    constantBack f ≫ (invImage f).map h ≫ coefficientForward R f
  have hc : ((constPullAdj f).homEquiv _ _ (constantForward f ≫ k)) =
      ((constAdj X).homEquiv _ _ k) := by
    rw [constantForward_eq_iso, Adjunction.homEquiv_naturality_right]
    change ((constPullAdj f).homEquiv _ _
      (((constPullAdj f).leftAdjointUniq (constAdj X)).hom.app _)) ≫ _ = _
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_apply]
  change ((constAdj X).homEquiv _ _ k) = _
  rw [← hc]
  have hk : constantForward f ≫ k = (invImage f).map h ≫ coefficientForward R f := by
    change constantForward f ≫ (constantBack f ≫ _) = _
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  rw [hk, constPullAdj, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  change ((constAdj Y).homEquiv _ _
    (((invAdj f).homEquiv _ _) ((invImage f).map h ≫ coefficientForward R f))) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left, coefficientForward, transpose, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right]
  rfl

/-- Actual pullback in degree zero is precomposition with the underlying
continuous map of the scheme morphism. In particular, the normalization
of the Ext construction agrees with ordinary global sections. -/
theorem cohomZeroEquiv_natural {X Y : Scheme.{u}} (f : X ⟶ Y) (x : CoeffCohomology R Y 0) :
    cohomZeroEquiv R X (cohomPullback R f 0 x) =
      (cohomZeroEquiv R Y x).comp f.base.hom := by
  obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective (constantGenerator Y) (adicCoeff R Y)).2 x
  rw [cohomPullback_mk₀, cohomZeroEquiv_mk₀, cohomZeroEquiv_mk₀, degreeZeroAdj_pullback]
  let c : C(Y, R) :=
    ((((constAdj Y).homEquiv _ _ h) (ULift.up 1)) : ULift.{u+1} C(Y, R)).down
  apply ContinuousMap.ext
  intro a
  change c (((termBaseIso f).inv.left ≫ pullback.fst (𝟙 Y) f) a) = c (f a)
  rw [terminalProjection f]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
