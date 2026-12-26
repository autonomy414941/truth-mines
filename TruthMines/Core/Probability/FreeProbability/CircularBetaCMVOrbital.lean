/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVWeights
public import TruthMines.Core.Probability.FreeProbability.BetaHermiteMatrix

/-! # Actual Haar orbital spectral parameters
The native Haar orbital law, actual row weights and endpoint moments
identify the CUE spectral law and its independent Dirichlet coordinates
with the measurable Verblunsky recovery map.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Real Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryWeylIntegration
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open TruthMines.Core.Probability.DirichletSimplex

/-- Measurable Verblunsky recovery directly from native unitary
endpoint matrix moments. -/
def unitaryParameters {n : ℕ} (U : UN (n+1)) : CMVParameterSpace n :=
  recoverParameters (endpointMoments U.val)

@[fun_prop] theorem measurable_unitaryParameters (n : ℕ) :
    Measurable (unitaryParameters (n:=n)) :=
  (measurable_recoverParameters n).comp ((continuous_endpointMoments n).measurable.comp continuous_subtype_val.measurable)

@[fun_prop] theorem continuous_fullWeights (n : ℕ) :
    Continuous (fullDirichletCoordinates (n:=n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i <;>
    simp only [fullDirichletCoordinates,Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop

/-- The actual moment sequence supplied by the ordered input spectral
nodes (no claim about their order) and the independent simplex chart. -/
def circleSpectralSignature {n : ℕ} (p : (Fin n→ℝ)×FullTorus (n+1)) : ℕ→ℂ :=
  fun k=>∑ i,(fullDirichletCoordinates p.1 i:ℂ)*un1Entry (p.2 i)^k

@[fun_prop] theorem measurable_circleSpectralSignature (n : ℕ) :
    Measurable (circleSpectralSignature (n:=n)) := by
  unfold circleSpectralSignature
  apply Measurable.of_eval
  intro k
  apply Finset.measurable_sum
  intro i _
  have hu : Measurable (fun p : (Fin n→ℝ)×FullTorus (n+1)=>fullDirichletCoordinates p.1 i) :=
    (((continuous_apply i).comp (continuous_fullWeights n)).comp continuous_fst).measurable
  have hz : Measurable (fun p : (Fin n→ℝ)×FullTorus (n+1)=>un1Entry (p.2 i)) :=
    ((continuous_un1Entry.comp (continuous_apply i : Continuous (fun z : FullTorus (n+1)=>z i))).comp continuous_snd).measurable
  exact (Complex.continuous_ofReal.measurable.comp hu).mul (hz.pow_const k)

def circleSpectralParameters {n : ℕ} (p : (Fin n→ℝ)×FullTorus (n+1)) : CMVParameterSpace n :=
  recoverParameters (circleSpectralSignature p)

@[fun_prop] theorem measurable_circleSpectralParameters (n : ℕ) :
    Measurable (circleSpectralParameters (n:=n)) :=
  (measurable_recoverParameters n).comp (measurable_circleSpectralSignature n)

theorem fullWeights_haar {n : ℕ} (U : UN (n+1)) (i : Fin (n+1)) :
    fullDirichletCoordinates (haarWeightPrefix U) i=Complex.normSq (U.val 0 i) := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · have hs := haarWeight_sum U
    rw [Fin.sum_univ_castSucc] at hs
    simp only [fullDirichletCoordinates,Fin.snoc_last,haarWeightPrefix]
    linarith
  · simp [fullDirichletCoordinates,haarWeightPrefix]

private theorem diagonalOrbit_pow {m : ℕ} (z : FullTorus m) (k : ℕ) :
    ((diagU z)^k).val=Matrix.diagonal (fun i=>un1Entry (z i)^k) := by
  induction k with
  | zero => simp [← Matrix.diagonal_one]
  | succ k ih =>
    rw [pow_succ]
    change (diagU z^k).val*Matrix.diagonal (fun i=>un1Entry (z i))=_
    rw [ih,Matrix.diagonal_mul_diagonal]
    congr 1

theorem endpointMoments_orbital {n : ℕ} (U : UN (n+1)) (z : FullTorus (n+1)) :
    endpointMoments (conjugationParam (U,z)).val=circleSpectralSignature (haarWeightPrefix U,z) := by
  funext k
  change ((conjugationParam (U,z))^k).val 0 0=_
  rw [conjugationParam,conj_pow]
  change (U.val*((diagU z)^k).val*U.valᴴ) 0 0=_
  rw [diagonalOrbit_pow,Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  simp only [circleSpectralSignature,fullWeights_haar]
  have h : U.val 0 i*star (U.val 0 i)=(Complex.normSq (U.val 0 i):ℂ) := by rw [Complex.star_def,Complex.mul_conj]
  rw [← h]
  ring

theorem unitaryParameters_orbital {n : ℕ} (U : UN (n+1)) (z : FullTorus (n+1)) :
    unitaryParameters (conjugationParam (U,z))=circleSpectralParameters (haarWeightPrefix U,z) := by
  rw [unitaryParameters,circleSpectralParameters,endpointMoments_orbital]

theorem cueLaw_ae_distinct_nodes (n : ℕ) :
    ∀ᵐ z ∂cueLaw (n+1),Function.Injective (fun i=>un1Entry (z i)) := by
  have hmeas : MeasurableSet {z : FullTorus (n+1) | Function.Injective fun i=>un1Entry (z i)} := by
    have he : {z : FullTorus (n+1) | Function.Injective fun i=>un1Entry (z i)}=
        ⋂ i,⋂ j,{z | un1Entry (z i)=un1Entry (z j) → i=j} := by ext z; simp [Function.Injective]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases h : i=j
    · simp [h]
    · have hm : MeasurableSet {z : FullTorus (n+1) | un1Entry (z i)=un1Entry (z j)} :=
        (isClosed_eq (continuous_un1Entry.comp (continuous_apply i : Continuous (fun z : FullTorus (n+1)=>z i)))
          (continuous_un1Entry.comp (continuous_apply j : Continuous (fun z : FullTorus (n+1)=>z j)))).measurableSet
      rw [show {z : FullTorus (n+1) | un1Entry (z i)=un1Entry (z j) → i=j}=
        {z : FullTorus (n+1) | un1Entry (z i)=un1Entry (z j)}ᶜ by ext z; simp [h]]
      exact hm.compl

  rw [ae_iff,show {z : FullTorus (n+1) | ¬ Function.Injective fun i=>un1Entry (z i)}=
      {z : FullTorus (n+1) | Function.Injective fun i=>un1Entry (z i)}ᶜ by rfl,
    cueLaw,withDensity_apply _ hmeas.compl]
  apply setLIntegral_eq_zero hmeas.compl
  intro z hz
  have hdet : (Matrix.vandermonde (fun i=>un1Entry (z i))).det=0 :=
    Classical.not_not.mp (fun h=>(hz : ¬ Function.Injective _)
      (Matrix.det_vandermonde_ne_zero_iff.mp h))
  simp [cueDensity,hdet]

/-- Genuine positive atomic spectral data on the supported open
simplex and the distinct complex unit-circle nodes. -/
def circleDataOfSpectral {n : ℕ} (p : (Fin n→ℝ)×FullTorus (n+1))
    (hw : p.1∈openDirichletSimplex n) (hz : Function.Injective (fun i=>un1Entry (p.2 i))) :
    CircleData (n+1) where
  z i:=un1Entry (p.2 i)
  w:=fullDirichletCoordinates p.1
  distinct:=hz
  unit:=fun i=>by rw [Complex.normSq_eq_norm_sq,un1Entry_norm,one_pow]
  weight_pos:=fun i=>by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [fullDirichletCoordinates,Fin.snoc_last]
      exact sub_pos.2 hw.2
    · simp only [fullDirichletCoordinates,Fin.snoc_castSucc]
      exact hw.1 j
  normed:=fullDirichletCoordinates_sum p.1

theorem circleSpectralParameters_actual {n : ℕ} (p : (Fin n→ℝ)×FullTorus (n+1))
    (hw : p.1∈openDirichletSimplex n) (hz : Function.Injective (fun i=>un1Entry (p.2 i))) :
    (circleSpectralParameters p).val=verblunsky (circleDataOfSpectral p hw hz) :=
  by
    unfold circleSpectralParameters circleSpectralSignature
    exact recoverParameters_atomic (circleDataOfSpectral p hw hz)

/-- For a Haar unitary, the true endpoint measure is generated by
independent CUE nodes and native Dirichlet(1) weights. -/
theorem unitaryParameters_cue_law (n : ℕ) :
    Measure.map (unitaryParameters (n:=n)) (unHaar (n+1))=
      Measure.map circleSpectralParameters ((dirichletLaw (fun _ : Fin (n+1)=>1)).prod (cueLaw (n+1))) := by
  haveI := cueLaw_probability (N:=n+1)
  rw [unHaar_eq_cue_orbital,Measure.map_map (measurable_unitaryParameters n) continuous_conjugationParam.measurable]
  have he : (unitaryParameters (n:=n)) ∘ conjugationParam=
      circleSpectralParameters ∘ Prod.map haarWeightPrefix id := by
    funext p
    exact unitaryParameters_orbital p.1 p.2
  rw [he,← Measure.map_map (measurable_circleSpectralParameters n) (by fun_prop),
    ← Measure.map_prod_map _ _ (measurable_haarWeightPrefix n) measurable_id,
    haarWeightPrefix_law,Measure.map_id]

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
