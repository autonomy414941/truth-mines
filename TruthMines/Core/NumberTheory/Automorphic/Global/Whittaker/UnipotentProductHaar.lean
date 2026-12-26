/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedHaar
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaStabilizerMass

/-! # The true adelic unipotent root-coordinate Haar product -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Filter Set _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical RestrictedProduct Topology

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Pattern unipotent groups are closed in the actual ambient matrix-unit
topology over every Hausdorff topological coefficient ring. -/
theorem isClosed_patternGrp {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (p : Pattern n) :
    IsClosed (p.grp R : Set (Gn n R)) := by
  have he : (p.grp R : Set (Gn n R)) =
      ⋂ (i : Fin n) (j : Fin n) (_ : ¬p.lt i j),
        {g | g.val i j=(1 : Matrix (Fin n) (Fin n) R) i j} := by
    ext g
    simp only [SetLike.mem_coe,Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  have hval : Continuous (fun g : Gn n R => (g.val : Matrix (Fin n) (Fin n) R)) :=
    Units.continuous_val
  rw [he]
  exact isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_iInter fun _=>
    isClosed_eq ((continuous_apply j).comp ((continuous_apply i).comp hval))
      continuous_const

local notation "P" => Pattern.full n
local notation "U" => Pattern.grp (Pattern.full n) (Adele K)
local notation "Uloc" v => Pattern.grp (Pattern.full n) (Place.Completion v)

/-- Entrywise evaluation of an actual adelic maximal-unipotent element. -/
def adelicUnipotentEval (v : Place K) (u : U) : Uloc v :=
  PatternUnipotent.grpOfCoords P
    (fun j => PatternUnipotent.coordsOfGrp P u j v)

@[simp] theorem adelicUnipotentEval_val (v : Place K) (u : U) :
    (adelicUnipotentEval v u).val = adelicGLEval n v u.val := by
  apply Units.ext
  ext i j
  by_cases h : (Pattern.full n).lt i j
  · rw [show (adelicUnipotentEval v u).val i j =
        (PatternUnipotent.grpOfCoords P
          (fun b => PatternUnipotent.coordsOfGrp P u b v)).val i j from rfl,
      PatternUnipotent.grpOfCoords_apply_of_lt P _ h]
    rfl
  · rw [show (adelicUnipotentEval v u).val i j = (1 : Matrix (Fin n) (Fin n) v.Completion) i j
      from (adelicUnipotentEval v u).property h]
    change _ = u.val i j v
    rw [u.property h]
    by_cases e : i=j <;> simp [Matrix.one_apply,e]

/-- The exact arithmetic root-entry Haar, including ramified additive
normalizations and the archimedean places. -/
def placeUnipotentHaar (n : ℕ) (v : Place K) : Measure ((Pattern.full n).grp v.Completion) :=
  PatternUnipotent.coordinateMeasure (Pattern.full n) v.dx

instance placeUnipotentHaar_isHaar (n : ℕ) (v : Place K) :
    (placeUnipotentHaar n v).IsHaarMeasure :=
  PatternUnipotent.coordinateMeasure_isHaar _ _

instance placeUnipotentHaar_rightInvariant (n : ℕ) (v : Place K) :
    (placeUnipotentHaar n v).IsMulRightInvariant :=
  PatternUnipotent.coordinateMeasure_isMulRightInvariant _ _

theorem placeUnipotentHaar_eq_finite (v : FinPlace K)
    (hv : (Place.fin v).dx (Place.fin v).subring = 1) :
    placeUnipotentHaar n (.fin v) = finitePlaceUnipotentHaar n v := by
  rw [placeUnipotentHaar,finitePlaceUnipotentHaar_eq_coordinateMeasure]
  congr 1
  rw [unitAdditiveHaar,hv,inv_one,one_smul]

local notation "Root" => PatternUnipotent.Index (Pattern.full n)

/-- Integrating the product of normalized nonnegative local functions
over the actual adelic maximal unipotent group gives one. The local
measures are the true arithmetic root-entry measures. -/
theorem adelicUnipotent_integral_normalizedProduct
    (f : (v : Place K) → (Uloc v) → ℝ)
    (hfI : ∀ v, Integrable (f v) (placeUnipotentHaar n v))
    (hfn : ∀ v u, 0≤f v u)
    (hf1 : ∀ v, (∫ u, f v u ∂placeUnipotentHaar n v)=1)
    (hunit : ∀ᶠ v : Place K in cofinite, ∀ (z : Root → v.Completion), z ∈ (integerVec Root K v : Set _) →
      f v (PatternUnipotent.grpOfCoords P z)=1) :
    Integrable (fun u : U => ∏ᶠ v : Place K, f v (adelicUnipotentEval v u))
      (PatternUnipotent.adelicHaar P K) ∧
    (∫ u : U, ∏ᶠ v : Place K, f v (adelicUnipotentEval v u)
      ∂PatternUnipotent.adelicHaar P K)=1 := by
  let F (v : Place K) (z : Root → v.Completion) :=
    f v (PatternUnipotent.grpOfCoords P z)
  have hpres (v : Place K) :
      MeasurePreserving (PatternUnipotent.homeomorphCoordsRing P v.Completion).symm.toMeasurableEquiv
        (localVectorMeasure Root K v) (placeUnipotentHaar n v) :=
    ⟨(PatternUnipotent.homeomorphCoordsRing P v.Completion).symm.continuous.measurable,rfl⟩
  have hIF (v : Place K) : Integrable (F v) (localVectorMeasure Root K v) :=
    (hpres v).integrable_comp_of_integrable (hfI v)
  have hF1 (v : Place K) : (∫ z, F v z ∂localVectorMeasure Root K v)=1 := by
    exact ((hpres v).integral_comp' (f v)).trans (hf1 v)
  have hnorm (v : Place K) :
      (∫ z, ‖F v z‖ ∂localVectorMeasure Root K v)=1 := by
    rw [←hF1 v]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => Real.norm_of_nonneg (show 0≤F v z from hfn _ _)
  have hp : Multipliable (fun v : Place K => ∫ z, ‖F v z‖ ∂localVectorMeasure Root K v) := by
    simp only [hnorm]
    exact multipliable_one
  let μ := (dxVec Root K).map (toLocal Root K)
  let G (x : RestrictedVec Root K) := ∏ᶠ v : Place K, F v (x v)
  obtain ⟨hIG,hprod,_⟩ := (projective_map (ι:=Root) (K:=K)).integral F hIF hunit hp
  have hG1 : (∫ x, G x ∂μ)=1 := by
    have h := hprod
    change HasProd (fun v : Place K => ∫ z,F v z ∂localVectorMeasure Root K v)
      (∫ x,G x ∂μ) at h
    simp only [hF1] at h
    exact h.unique hasProd_one
  let e := (PatternUnipotent.homeomorphCoords P K).toMeasurableEquiv
  have he : MeasurePreserving e (PatternUnipotent.adelicHaar P K) (dxVec Root K) := by
    have he' : MeasurePreserving e.symm (dxVec Root K) (PatternUnipotent.adelicHaar P K) :=
      PatternUnipotent.measurePreserving_homeomorphCoords_symm P K
    exact he'.symm
  have hloc : MeasurePreserving (toLocal Root K) (dxVec Root K) μ :=
    ⟨(toLocal_continuous Root K).measurable,rfl⟩
  have hmp := hloc.comp he
  have hI' := hmp.integrable_comp_of_integrable hIG
  have heq : (fun u : U => ∏ᶠ v : Place K, f v (adelicUnipotentEval v u)) =
      G ∘ (toLocal Root K ∘ e) := rfl
  refine ⟨heq ▸ hI',?_⟩
  rw [heq]
  change (∫ u,G ((toLocal Root K ∘ e) u) ∂PatternUnipotent.adelicHaar P K)=1
  rw [←integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hIG.1),hmp.map_eq]
  exact hG1

end TruthMines.Core.NumberTheory.Automorphic.Global
end
