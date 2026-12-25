/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteCochainStages
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteGroupCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FilteredHomology

/-!
# Continuous cohomology as the direct limit over finite quotients

Milne, Class Field Theory, II, Proposition 4.2. The canonical
inflations realize native continuous cohomology as the direct limit
of ordinary cohomologies of open-normal quotient groups with the
actual fixed coefficients. Every degree and every discrete
coefficient representation are included.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Refinement is reverse inclusion of the genuine open normal subgroups. -/
abbrev FiniteQuotientIndex (G : Type u) [Group G] [TopologicalSpace G] :=
  (OpenNormalSubgroup G)ᵒᵈ

instance : Nonempty (FiniteQuotientIndex G) :=
  ⟨OrderDual.toDual {
    toOpenSubgroup := ⊤
    isNormal' := by
      change (⊤ : Subgroup G).Normal
      infer_instance }⟩

variable (A : Rep.{u} k G)

/-- The actual ordinary group cohomology of a finite quotient with
its invariant coefficient module. -/
abbrev finiteQuotientCohomologyStage (n : ℕ) (i : FiniteQuotientIndex G) :=
  groupCohomology (finiteQuotientRep A (OrderDual.ofDual i)) n

/-- Transition on the actual ordinary finite group cohomology is
ordinary inflation with the inclusion of the fixed coefficients. -/
abbrev finiteQuotientCohomologyStageMap (n : ℕ) (i j : FiniteQuotientIndex G) (h : i ≤ j) :
    finiteQuotientCohomologyStage A n i ⟶ finiteQuotientCohomologyStage A n j :=
  groupCohomology.map
    (openNormalTransition (OrderDual.ofDual i) (OrderDual.ofDual j)
      (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h) : _ →* _)
    (finiteQuotientCoeffTransition A (OrderDual.ofDual i) (OrderDual.ofDual j)
      (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h)) n

omit [TopologicalSpace k] [DiscreteTopology k] in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary inflation maps are the identity on a repeated stage. -/
theorem finiteQuotientCohomologyStageMap_id (n : ℕ) (i : FiniteQuotientIndex G) :
    finiteQuotientCohomologyStageMap A n i i le_rfl = 𝟙 _ := by
  let R := finiteQuotientRep A (OrderDual.ofDual i)
  calc
    _ = groupCohomology.map (MonoidHom.id (G ⧸ (OrderDual.ofDual i).toSubgroup)) (𝟙 R) n := by
      apply groupCohomology.map_congr
      · apply MonoidHom.ext
        intro q
        refine QuotientGroup.induction_on q ?_
        intro g
        rfl
      · ext x
        rfl
    _ = 𝟙 (groupCohomology R n) := by rw [groupCohomology.map_id]

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- The ordinary inflation maps compose under refinement. -/
theorem finiteQuotientCohomologyStageMap_comp (n : ℕ) (i j l : FiniteQuotientIndex G)
    (h : i ≤ j) (h' : j ≤ l) :
    finiteQuotientCohomologyStageMap A n i j h ≫ finiteQuotientCohomologyStageMap A n j l h' =
      finiteQuotientCohomologyStageMap A n i l (h.trans h') := by
  simp only [finiteQuotientCohomologyStageMap, ← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · apply MonoidHom.ext
    intro q
    refine QuotientGroup.induction_on q ?_
    intro g
    rfl
  · ext x
    rfl

/-- The stages, with their ordinary inflation maps, form a directed system. -/
instance finiteQuotientCohomologyDirectedSystem (n : ℕ) :
    DirectedSystem (fun i : FiniteQuotientIndex G =>
      (finiteQuotientCohomologyStage A n i : Type u))
      (fun i j h => finiteQuotientCohomologyStageMap A n i j h) where
  map_self := by
    intro i x
    exact congrArg (fun f => f x) (finiteQuotientCohomologyStageMap_id A n i)
  map_map := by
    intro l j i h h' x
    exact congrArg (fun f => f x) (finiteQuotientCohomologyStageMap_comp A n i j l h h')

/-- The underlying algebraic native continuous cochain complex at an
actual open-normal quotient. -/
abbrev finiteQuotientStageComplex (i : FiniteQuotientIndex G) : CochainComplex (ModuleCat.{u} k) ℕ :=
  ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (homogeneousCochains (finiteQuotientTop A (OrderDual.ofDual i)))

abbrev finiteQuotientTargetComplex : CochainComplex (ModuleCat.{u} k) ℕ :=
  ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (homogeneousCochains (discreteTopRep A))

abbrev finiteQuotientStageTransition (i j : FiniteQuotientIndex G) (h : i ≤ j) : finiteQuotientStageComplex A i ⟶ finiteQuotientStageComplex A j :=
  ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℕ)).map (finiteQuotientCochainTransition A (OrderDual.ofDual i) (OrderDual.ofDual j) (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h))

abbrev finiteQuotientStageInflation (i : FiniteQuotientIndex G) : finiteQuotientStageComplex A i ⟶ finiteQuotientTargetComplex A :=
  ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℕ)).map (finiteQuotientCochainIncl A (OrderDual.ofDual i))

theorem finiteQuotientStageInflation_compatible (i j : FiniteQuotientIndex G) (h : i ≤ j) :
    finiteQuotientStageTransition A i j h ≫ finiteQuotientStageInflation A j = finiteQuotientStageInflation A i := by
  exact (Functor.map_comp _ _ _).symm.trans (congrArg
    (fun q => ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℕ)).map q)
    (finiteQuotientCochain_compatible A (OrderDual.ofDual i) (OrderDual.ofDual j)
      (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h)))

theorem finiteQuotientStageInflation_injective (i : FiniteQuotientIndex G) (n : ℕ) : Function.Injective ((finiteQuotientStageInflation A i).f n) :=
  finiteQuotientCochainIncl_injective A (OrderDual.ofDual i) n

/-- Comparison of the actual ordinary finite-stage cohomology with
the homology of the underlying continuous stage complex. -/
def finiteQuotientStageEquiv (n : ℕ) (i : FiniteQuotientIndex G) :
    finiteQuotientCohomologyStage A n i ≃ₗ[k] (finiteQuotientStageComplex A i).homology n :=
  (homologyMapIso (discreteContinuousCochainsIso (finiteQuotientTop A (OrderDual.ofDual i))) n).symm.toLinearEquiv

theorem finiteQuotientStageEquiv_compatible (n : ℕ) (i j : FiniteQuotientIndex G) (h : i ≤ j) :
    (finiteQuotientStageEquiv A n j).toLinearMap ∘ₗ
      (finiteQuotientCohomologyStageMap A n i j h).hom =
    (homologyMap (finiteQuotientStageTransition A i j h) n).hom ∘ₗ (finiteQuotientStageEquiv A n i).toLinearMap := by
  have e := discreteContinuousCochainsIso_natural
    (openNormalTransition (OrderDual.ofDual i) (OrderDual.ofDual j) (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h))
    (discreteTopHom (finiteQuotientCoeffTransition A (OrderDual.ofDual i) (OrderDual.ofDual j) (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h)))
  have h' := congrArg (fun f => homologyMap f n) e
  simp only [homologyMap_comp] at h'
  ext x
  apply (finiteQuotientStageEquiv A n j).symm.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have heq : (finiteQuotientCohomologyStageMap A n i j h)
      ((finiteQuotientStageEquiv A n i).symm (finiteQuotientStageEquiv A n i x)) =
      (finiteQuotientStageEquiv A n j).symm
        (homologyMap (finiteQuotientStageTransition A i j h) n
          (finiteQuotientStageEquiv A n i x)) :=
    congrArg (fun f => f ((finiteQuotientStageEquiv A n i) x)) h'.symm
  rwa [LinearEquiv.symm_apply_apply] at heq

section Compact

variable [CompactSpace G] [ZeroDimensionalSpace G] [LocallyCompactSpace G]

theorem finiteQuotientStageInflation_surjective (n : ℕ)
    (x : (finiteQuotientTargetComplex A).X n) :
    ∃ i y, (finiteQuotientStageInflation A i).f n y = x := by
  obtain ⟨i,y,hy⟩ := finiteQuotientCochainIncl_joint_surjective A n x
  exact ⟨OrderDual.toDual i,y,hy⟩

/-- The genuine direct limit of finite quotient cohomology. -/
abbrev finiteQuotientCohomologyLimit [DecidableEq (FiniteQuotientIndex G)] (n : ℕ) :=
  Module.DirectLimit (fun i : FiniteQuotientIndex G => (finiteQuotientCohomologyStage A n i : Type u))
    (fun i j h => (finiteQuotientCohomologyStageMap A n i j h).hom)

/-- Milne II Proposition 4.2: finite quotient inflation computes the
actual continuous cohomology, in every degree. The native comparison
also holds if no locally constant orbit hypothesis is put on the action. -/
def finiteQuotientCohomologyEquiv [DecidableEq (FiniteQuotientIndex G)] (n : ℕ) :
    finiteQuotientCohomologyLimit A n ≃ₗ[k] continuousCohomology n (discreteTopRep A) :=
  (Module.DirectLimit.congr (finiteQuotientStageEquiv A n) (finiteQuotientStageEquiv_compatible A n)).trans
    ((directedHomologyEquiv (finiteQuotientStageComplex A) (finiteQuotientTargetComplex A)
      (finiteQuotientStageTransition A) (finiteQuotientStageInflation A)
      (finiteQuotientStageInflation_compatible A) (finiteQuotientStageInflation_injective A)
      (finiteQuotientStageInflation_surjective A) n).trans
      (((homogeneousCochains (discreteTopRep A)).sc n).mapHomologyIso (forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k))).toLinearEquiv)

set_option backward.isDefEq.respectTransparency false in
/-- The stage map is the actual native inflation after the ordinary
discrete group cohomology comparison. -/
theorem finiteQuotientCohomologyEquiv_of [DecidableEq (FiniteQuotientIndex G)] (n : ℕ) (i : FiniteQuotientIndex G)
    (x : finiteQuotientCohomologyStage A n i) :
    finiteQuotientCohomologyEquiv A n
      (Module.DirectLimit.of k (FiniteQuotientIndex G) (fun i => (finiteQuotientCohomologyStage A n i : Type u))
        (fun i j h => (finiteQuotientCohomologyStageMap A n i j h).hom) i x) =
      ContinuousCohomology.map (openNormalProjection (OrderDual.ofDual i))
        (discreteTopHom (finiteQuotientIncl A (OrderDual.ofDual i))) n
        ((discreteContinuousCohomologyEquiv (finiteQuotientTop A (OrderDual.ofDual i)) n).symm x) := by
  unfold finiteQuotientCohomologyEquiv
  rw [LinearEquiv.trans_apply, Module.DirectLimit.congr_apply_of, LinearEquiv.trans_apply, directedHomologyEquiv_of]
  let g := finiteQuotientCochainIncl A (OrderDual.ofDual i)
  have e := ShortComplex.mapHomologyIso_hom_naturality (F := (forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)))
      ((shortComplexFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) n).map g)
  change (((homogeneousCochains (discreteTopRep A)).sc n).mapHomologyIso (forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k))).hom
    (homologyMap (finiteQuotientStageInflation A i) n (finiteQuotientStageEquiv A n i x)) = _
  exact congrArg (fun q => q (finiteQuotientStageEquiv A n i x)) e

end Compact

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
