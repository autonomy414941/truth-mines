module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCochainLimit
public import TruthMines.Core.NumberTheory.PadicHodge.MilnorCochainExact

/-!
# The all-degree Milnor sequence for native continuous cohomology

Let a locally compact topological group act continuously on a sequence
of discrete coefficient modules with surjective equivariant transitions.
The actual inverse-limit representation has continuous cohomology
fitting into the classical Milnor short exact sequence in every positive
degree. The right map is induced by the actual native coefficient
projections, and the left map is the native connecting homomorphism
factored through the countable first derived inverse limit. In degree
zero, and in degrees whose preceding cohomology tower is
Mittag-Leffler, the right map is an isomorphism.

References: Neukirch--Schmidt--Wingberg, *Cohomology of Number Fields*,
Theorem 2.7.5 and Corollary 2.7.6; Jannsen, *Continuous étale
cohomology*, the countable inverse-limit comparison.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory HomologicalComplex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (A : ℕ → Rep k G) (q : ∀ m, A (m+1) ⟶ A m)

abbrev nativeCohomologyStage (n m : ℕ) : Type :=
  (continuousCohomology n (discreteStage A m) : Type)

abbrev nativeCohomologyStageTransition (n m : ℕ) :
    nativeCohomologyStage A n (m+1) →ₗ[k] nativeCohomologyStage A n m :=
  (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id G) (stageHom A q m) n).hom.toLinearMap

/-- The actual compatible sequence of native stage cohomology classes. -/
abbrev nativeCohomologyStageLimit (n : ℕ) :=
  compatibleSequences (nativeCohomologyStage A n) (nativeCohomologyStageTransition A q n)

/-- The countable first derived limit of native stage cohomology. -/
abbrev nativeCohomologyStageLimOne (n : ℕ) :=
  sequenceLimOne (nativeCohomologyStage A n) (nativeCohomologyStageTransition A q n)

abbrev nativeStageCohomologyComparison (n m : ℕ) :=
  nativeAlgebraicContinuousHomologyEquiv (discreteStage A m) n

/-- The native and underlying-module stage comparisons commute
with every coordinate transition. -/
def nativeStageCompatibleEquiv (n : ℕ) :
    nativeCohomologyStageLimit A q n ≃ₗ[k]
      compatibleHomologyTerms (nativeStageCochains A) (nativeStageCochainTransition A q) n :=
  compatibleSequenceEquiv (nativeStageCohomologyComparison A n)
    (fun m x => nativeAlgebraicContinuousHomologyEquiv_natural (stageHom A q m) n x)

/-- The same comparison descends to the first derived limit. -/
def nativeStageLimOneEquiv (n : ℕ) :
    nativeCohomologyStageLimOne A q n ≃ₗ[k]
      sequenceLimOne _ (homologyStageTransition (nativeStageCochains A)
        (nativeStageCochainTransition A q) n) :=
  sequenceLimOneEquiv _ (nativeCohomologyStageTransition A q n)
    (homologyStageTransition (nativeStageCochains A) (nativeStageCochainTransition A q) n)
    (nativeStageCohomologyComparison A n)
    (fun m x => nativeAlgebraicContinuousHomologyEquiv_natural (stageHom A q m) n x)

/-- Native limit cohomology compared with the homology of the actual
compatible-sequence cochain complex. -/
def nativeLimitHomologyEquiv (n : ℕ) :
    (continuousCohomology n (limitTopRep A q) : Type) ≃ₗ[k]
      (compatibleCochainComplex (nativeStageCochains A)
        (nativeStageCochainTransition A q)).homology n :=
  (nativeAlgebraicContinuousHomologyEquiv (limitTopRep A q) n).trans
    (((homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
      (nativeCochainLimitIso A q)).toLinearEquiv)

/-- The canonical projection onto the inverse limit of native classes. -/
def nativeMilnorProjection (n : ℕ) :
    (continuousCohomology n (limitTopRep A q) : Type) →ₗ[k] nativeCohomologyStageLimit A q n :=
  (nativeStageCompatibleEquiv A q n).symm.toLinearMap.comp
    ((milnorProjection (nativeStageCochains A) (nativeStageCochainTransition A q) n).comp
      (nativeLimitHomologyEquiv A q n).toLinearMap)

/-- Every coordinate of the comparison is the genuine native
continuous cohomology map of the coefficient projection. -/
theorem nativeMilnorProjection_coordinate (n m : ℕ)
    (x : continuousCohomology n (limitTopRep A q)) :
    (nativeMilnorProjection A q n x).val m =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.id G) (limitTopProjection A q m) n x := by
  apply (nativeStageCohomologyComparison A n m).injective
  change (nativeStageCompatibleEquiv A q n (nativeMilnorProjection A q n x)).val m = _
  rw [show nativeStageCompatibleEquiv A q n (nativeMilnorProjection A q n x) =
      milnorProjection (nativeStageCochains A) (nativeStageCochainTransition A q) n
        (nativeLimitHomologyEquiv A q n x) from
    (nativeStageCompatibleEquiv A q n).apply_symm_apply _]
  rw [milnorProjection_coordinate]
  change homologyMap (compatibleCochainProjection (nativeStageCochains A)
      (nativeStageCochainTransition A q) m) n
      (homologyMap (nativeCochainLimitIso A q).hom n
        (nativeAlgebraicContinuousHomologyEquiv (limitTopRep A q) n x)) =
    nativeAlgebraicContinuousHomologyEquiv (discreteStage A m) n
      (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id G) (limitTopProjection A q m) n x)
  rw [nativeAlgebraicContinuousHomologyEquiv_natural]
  have h := congrArg (fun f : nativeLimitCochains A q ⟶ nativeStageCochains A m => homologyMap f n)
    (nativeCochainLimitIso_projection A q m)
  rw [homologyMap_comp] at h
  exact congr($h (nativeAlgebraicContinuousHomologyEquiv (limitTopRep A q) n x))

variable (horbit : ∀ m (a : A m), IsLocallyConstant (fun g : G => (A m).ρ g a))
variable (hq : ∀ m, Function.Surjective (q m).hom)

local notation "hstage" => nativeStageCochainTransition_surjective A q horbit hq

/-- The Milnor injection is induced by the actual native connecting
homomorphism of the short exact sequence of cochain complexes. -/
def nativeMilnorInclusion (n : ℕ) :
    nativeCohomologyStageLimOne A q n →ₗ[k]
      (continuousCohomology (n+1) (limitTopRep A q) : Type) :=
  (nativeLimitHomologyEquiv A q (n+1)).symm.toLinearMap.comp
    ((milnorInclusion (nativeStageCochains A) (nativeStageCochainTransition A q) hstage n).comp
      (nativeStageLimOneEquiv A q n).toLinearMap)

/-- The classical short sequence, on native continuous cohomology
objects in degree n+1. -/
def nativeContinuousMilnorShortComplex (n : ℕ) : ShortComplex (ModuleCat k) :=
  ShortComplex.moduleCatMk (nativeMilnorInclusion A q horbit hq n)
    (nativeMilnorProjection A q (n+1)) (by
      apply LinearMap.ext
      intro x
      change (nativeStageCompatibleEquiv A q (n+1)).symm
        (milnorProjection (nativeStageCochains A) (nativeStageCochainTransition A q) (n+1)
          (nativeLimitHomologyEquiv A q (n+1) ((nativeLimitHomologyEquiv A q (n+1)).symm
            (milnorInclusion (nativeStageCochains A) (nativeStageCochainTransition A q) hstage n
              (nativeStageLimOneEquiv A q n x))))) = 0
      rw [LinearEquiv.apply_symm_apply, milnorProjection_inclusion, map_zero])

/-- The all-degree Milnor theorem for native continuous cohomology.
It requires only surjectivity of the coefficient transitions, not
of the transitions on cohomology. -/
theorem nativeContinuousMilnorShortExact (n : ℕ) :
    (nativeContinuousMilnorShortComplex A q horbit hq n).ShortExact := by
  let e : nativeContinuousMilnorShortComplex A q horbit hq n ≅
      milnorShortComplex (nativeStageCochains A) (nativeStageCochainTransition A q) hstage n :=
    ShortComplex.isoMk (nativeStageLimOneEquiv A q n).toModuleIso
      (nativeLimitHomologyEquiv A q (n+1)).toModuleIso
      (nativeStageCompatibleEquiv A q (n+1)).toModuleIso
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change milnorInclusion (nativeStageCochains A) (nativeStageCochainTransition A q) hstage n
          (nativeStageLimOneEquiv A q n x) =
          nativeLimitHomologyEquiv A q (n+1) ((nativeLimitHomologyEquiv A q (n+1)).symm
            (milnorInclusion (nativeStageCochains A) (nativeStageCochainTransition A q) hstage n
              (nativeStageLimOneEquiv A q n x)))
        rw [LinearEquiv.apply_symm_apply])
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        let y := milnorProjection (nativeStageCochains A) (nativeStageCochainTransition A q) (n+1)
          (nativeLimitHomologyEquiv A q (n+1) x)
        change y = (nativeStageCompatibleEquiv A q (n+1))
          ((nativeStageCompatibleEquiv A q (n+1)).symm y)
        rw [LinearEquiv.apply_symm_apply])
  exact (ShortComplex.shortExact_iff_of_iso e).2
    (milnorShortExact (nativeStageCochains A) (nativeStageCochainTransition A q) hstage n)

/-- In degree zero there is no first-derived-limit obstruction. -/
def nativeContinuousMilnorZeroEquiv :
    (continuousCohomology 0 (limitTopRep A q) : Type) ≃ₗ[k] nativeCohomologyStageLimit A q 0 :=
  (nativeLimitHomologyEquiv A q 0).trans
    ((milnorZeroEquiv (nativeStageCochains A) (nativeStageCochainTransition A q) hstage).trans
      (nativeStageCompatibleEquiv A q 0).symm)

/-- The exact Milnor projection is an isomorphism whenever the
preceding native cohomology tower is Mittag-Leffler. -/
def nativeContinuousMilnorMittagLefflerEquiv (n : ℕ)
    (hML : (sequenceTypeFunctor _ (nativeCohomologyStageTransition A q n)).IsMittagLeffler) :
    (continuousCohomology (n+1) (limitTopRep A q) : Type) ≃ₗ[k]
      nativeCohomologyStageLimit A q (n+1) :=
  LinearEquiv.ofBijective (nativeMilnorProjection A q (n+1)) ⟨by
    intro x y hxy
    have hzero : nativeMilnorProjection A q (n+1) (x-y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hxy
    obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (nativeContinuousMilnorShortExact A q horbit hq n).exact (x-y) hzero
    let : Subsingleton (nativeCohomologyStageLimOne A q n) :=
      sequenceLimOne_subsingleton_of_mittagLeffler _ _ hML
    let z' : nativeCohomologyStageLimOne A q n := z
    have hz0 : z' = 0 := Subsingleton.elim _ _
    change nativeMilnorInclusion A q horbit hq n z' = x-y at hz
    rw [hz0,map_zero] at hz
    exact sub_eq_zero.mp hz.symm,
    (nativeContinuousMilnorShortExact A q horbit hq n).moduleCat_surjective_g⟩

/-- In particular, finiteness of all preceding stage cohomology
modules suffices; no finiteness of arbitrary absolute Galois
cohomology is asserted. -/
def nativeContinuousMilnorFiniteEquiv (n : ℕ) [∀ m, Finite (nativeCohomologyStage A n m)] :
    (continuousCohomology (n+1) (limitTopRep A q) : Type) ≃ₗ[k]
      nativeCohomologyStageLimit A q (n+1) :=
  nativeContinuousMilnorMittagLefflerEquiv A q horbit hq n
    (sequenceTypeFunctor_mittagLeffler_of_finite _ _)

/-- The all-degree map in degree one agrees with the previously
established degree-one comparison for finite coefficient stages,
since both use the same native coordinate maps. -/
theorem nativeMilnorProjection_one_agrees [∀ m, Finite (A m)] :
    nativeMilnorProjection A q 1 = (nativeH1LimitEquiv A q horbit hq).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext m
  exact (nativeMilnorProjection_coordinate A q 1 m x).trans
    (nativeH1LimitEquiv_apply A q horbit hq x m).symm

@[simp] theorem nativeContinuousMilnorZeroEquiv_apply
    (x : continuousCohomology 0 (limitTopRep A q)) :
    nativeContinuousMilnorZeroEquiv A q horbit hq x = nativeMilnorProjection A q 0 x := rfl

@[simp] theorem nativeContinuousMilnorMittagLefflerEquiv_apply (n : ℕ)
    (hML : (sequenceTypeFunctor _ (nativeCohomologyStageTransition A q n)).IsMittagLeffler)
    (x : continuousCohomology (n+1) (limitTopRep A q)) :
    nativeContinuousMilnorMittagLefflerEquiv A q horbit hq n hML x =
      nativeMilnorProjection A q (n+1) x := rfl

end TruthMines.Core.NumberTheory.PadicHodge
