/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.GrossWittenWeights
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.Law

/-! # Independent circle samples and their logarithmic pair energies

The empirical and product measures here are genuine finite probability
measures on the same torus as the circular unitary ensemble.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open UnitaryWeylIntegration

def circleProduct (ν : Measure (UN 1)) (N : ℕ) : Measure (FullTorus N) :=
  Measure.pi fun _ => ν

instance instCircleProductProbability (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (N : ℕ) :
    IsProbabilityMeasure (circleProduct ν N) := by
  unfold circleProduct
  infer_instance

theorem circleProduct_mono {μ ν : Measure (UN 1)} (h : μ≤ν) (N : ℕ) :
    circleProduct μ N≤circleProduct ν N := by
  have hh : OuterMeasure.pi (fun _ : Fin N => μ.toOuterMeasure) ≤
    OuterMeasure.pi (fun _ : Fin N => ν.toOuterMeasure) := by
    apply OuterMeasure.le_pi.mpr
    intro s _
    exact (OuterMeasure.pi_pi_le _ s).trans (Finset.prod_le_prod (fun i _ => h (s i)))
  apply Measure.le_iff.mpr
  intro s hs
  unfold circleProduct
  rw [Measure.pi_def,Measure.pi_def,toMeasure_apply _ _ hs,toMeasure_apply _ _ hs]
  exact hh _

theorem circleProduct_smul (ν : Measure (UN 1)) [IsFiniteMeasure ν] (N : ℕ)
    {c : ℝ≥0∞} (hc : c≠⊤) :
    circleProduct (c • ν) N = c^N • circleProduct ν N := by
  let : IsFiniteMeasure (c • ν) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν _)⟩
  unfold circleProduct
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,Measure.pi_pi]
  simp [Measure.smul_apply,Finset.prod_mul_distrib]

theorem circleProduct_domination {ρ : UN 1 → ℝ} (M : ℝ)
    (hM : ∀ v, ρ v≤M) (N : ℕ) :
    circleProduct (circleWeightedHaar ρ) N ≤ ENNReal.ofReal M^N • fullHaar N := by
  have h : circleWeightedHaar ρ ≤ ENNReal.ofReal M • unHaar 1 := by
    rw [circleWeightedHaar,← withDensity_const]
    exact withDensity_mono (ae_of_all _ (fun v => ENNReal.ofReal_le_ofReal (hM v)))
  exact (circleProduct_mono h N).trans_eq (circleProduct_smul _ N ENNReal.ofReal_ne_top)

theorem circleProduct_eval (ν : Measure (UN 1)) [IsProbabilityMeasure ν] {N : ℕ} (i : Fin N) :
    MeasurePreserving (fun z : FullTorus N => z i) (circleProduct ν N) ν :=
  measurePreserving_eval (μ:=fun _ : Fin N => ν) i

theorem circleProduct_eval_pair (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    {N : ℕ} (i j : Fin N) (hij : i≠j) :
    MeasurePreserving (fun z : FullTorus N => (z i,z j)) (circleProduct ν N) (ν.prod ν) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => UN 1) i
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i
    have hf := (MeasurePreserving.id ν).prod (circleProduct_eval ν k)
    have hcomp := hf.comp he
    have hh : (Prod.map id (fun z : FullTorus n => z k)) ∘ e =
        fun z : FullTorus (n+1) => (z i,z j) := by
      funext z
      simp [e,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Fin.removeNth,hk]
    rw [← hh]
    exact hcomp

theorem circleProduct_ae_injective (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (N : ℕ) : ∀ᵐ z ∂circleProduct ν N, Function.Injective z := by
  have hdiag : (ν.prod ν) (Set.diagonal (UN 1))=0 := by
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    have he (v : UN 1) : Prod.mk v ⁻¹' Set.diagonal (UN 1)={v} := by
      ext w
      simp [Set.diagonal,eq_comm]
    simp_rw [he,measure_singleton,lintegral_zero]
  have hp (i j : Fin N) (hij : i≠j) : ∀ᵐ z ∂circleProduct ν N, z i≠z j := by
    rw [ae_iff]
    simp only [not_not]
    have h := circleProduct_eval_pair ν i j hij
    have hm := Measure.map_apply (μ:=circleProduct ν N) h.measurable isClosed_diagonal.measurableSet
    rw [h.map_eq,hdiag] at hm
    exact hm.symm
  have hp' (i j : Fin N) : ∀ᵐ z ∂circleProduct ν N, i≠j → z i≠z j := by
    by_cases hij : i=j
    · simp [hij]
    · filter_upwards [hp i j hij] with z hz _ using hz
  have hh : ∀ᵐ z ∂circleProduct ν N, ∀ i j : Fin N, i≠j → z i≠z j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hp' i
  filter_upwards [hh] with z hz i j hij
  by_contra h
  exact hz i j h hij

/-- Uniform probability on the N labeled eigenvalues, with multiplicity. -/
def circleEmpirical {N : ℕ} (z : FullTorus N) : Measure (UN 1) :=
  (N:ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (z i)

instance instCircleEmpiricalProbability {N : ℕ} [NeZero N] (z : FullTorus N) :
    IsProbabilityMeasure (circleEmpirical z) := by
  constructor
  rw [circleEmpirical,Measure.smul_apply]
  simp [Measure.finsetSum_apply,ENNReal.inv_mul_cancel,NeZero.ne N]

theorem circleEmpirical_integral {N : ℕ} (z : FullTorus N) (f : UN 1 → ℝ) :
    (∫ u, f u ∂circleEmpirical z)=(N:ℝ)⁻¹*∑ i, f (z i) := by
  unfold circleEmpirical
  rw [integral_smul_measure,integral_finsetSum_measure (by intro i _; exact integrable_dirac (by finiteness))]
  simp [integral_dirac,ENNReal.toReal_inv]

theorem circleEmpirical_regularEnergy {N : ℕ} (z : FullTorus N) (r : ℝ) :
    regularEnergy (circleEmpirical z) (circleEmpirical z) r =
      (N:ℝ)⁻¹^2*∑ i, ∑ j, regularLogKernel r (z i) (z j) := by
  unfold regularEnergy regularPotential
  simp_rw [circleEmpirical_integral,← Finset.mul_sum]
  ring

/-- The sum over all ordered distinct-label pairs. -/
def logPairSum {N : ℕ} (z : FullTorus N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, circleLogKernel (z i) (z j)

private theorem sum_offdiag_twice_upper {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hs : ∀ i j, f i j=f j i) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, f i j)=2*∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  have he (i : Fin N) : Finset.univ.erase i=Finset.Iio i ∪ Finset.Ioi i := by
    ext j
    simp
  have hd (i : Fin N) : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    apply Finset.disjoint_left.2
    intro j hj1 hj2
    simp only [Finset.mem_Iio,Finset.mem_Ioi] at hj1 hj2
    omega
  have hlow : (∑ i, ∑ j ∈ Finset.Iio i, f i j)=(∑ i, ∑ j ∈ Finset.Ioi i, f i j) := by
    have hio (i : Fin N) : Finset.Iio i=Finset.univ.filter (fun j => j < i) := by ext; simp
    have hoi (i : Fin N) : Finset.Ioi i=Finset.univ.filter (fun j => i < j) := by ext; simp
    simp_rw [hio,hoi,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  simp_rw [he,Finset.sum_union (hd _),Finset.sum_add_distrib,hlow]
  ring

theorem vandermonde_logPairSum {N : ℕ} {z : FullTorus N} (hz : Function.Injective z) :
    Real.log (‖(Matrix.vandermonde (fun i => un1Entry (z i))).det‖^2)=logPairSum z := by
  rw [Matrix.det_vandermonde,Real.log_pow,norm_prod,Real.log_prod]
  · simp_rw [norm_prod]
    have h (i : Fin N) : Real.log (∏ j ∈ Finset.Ioi i, ‖un1Entry (z j)-un1Entry (z i)‖) =
        ∑ j ∈ Finset.Ioi i, circleLogKernel (z i) (z j) := by
      rw [Real.log_prod]
      · apply Finset.sum_congr rfl
        intro j _
        rw [circleLogKernel,norm_sub_rev]
      · intro j hj
        exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h =>
          (Finset.mem_Ioi.mp hj).ne' (hz (un1Entry_injective h))))
    simp_rw [h]
    unfold logPairSum
    rw [sum_offdiag_twice_upper _ (fun i j => circleLogKernel_symm _ _)]
    norm_num
  · intro i _
    simp_rw [norm_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (fun h => (Finset.mem_Ioi.mp hj).ne' (hz (un1Entry_injective h)))))

theorem integrable_circleLogKernel_prod (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν)) :
    Integrable (Function.uncurry circleLogKernel) (ν.prod ν) := by
  apply (integrable_prod_iff measurable_circleLogKernel.aestronglyMeasurable).2
  refine ⟨ae_of_all _ hi,?_⟩
  have hb (u : UN 1) : (∫ v, ‖circleLogKernel u v‖ ∂ν)≤2*Real.log 2-logPotential ν u := by
    unfold logPotential
    rw [← show (∫ _ : UN 1, 2*Real.log 2 ∂ν)=2*Real.log 2 by simp,
      ← integral_sub (integrable_const _) (hi u)]
    apply integral_mono (hi u).norm ((integrable_const _).sub (hi u))
    intro v
    change ‖circleLogKernel u v‖≤2*Real.log 2-circleLogKernel u v
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [circleLogKernel_le u v,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have hmeas : AEStronglyMeasurable (fun u => ∫ v, ‖circleLogKernel u v‖ ∂ν) ν :=
    measurable_circleLogKernel.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  apply ((continuous_const.sub hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mono' hmeas
  filter_upwards [] with u
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hb u

theorem circleProduct_logPairSum_integrable (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν)) (N : ℕ) :
    Integrable (logPairSum (N:=N)) (circleProduct ν N) := by
  unfold logPairSum
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j hj
  have hij : i≠j := Ne.symm (Finset.mem_erase.mp hj).1
  exact (circleProduct_eval_pair ν i j hij).integrable_comp_of_integrable
    (integrable_circleLogKernel_prod ν hi hc)

theorem circleProduct_logPairSum_integral (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν)) (N : ℕ) :
    (∫ z, logPairSum z ∂circleProduct ν N)=
      (N:ℝ)*(N-1:ℕ)*(∫ u, logPotential ν u ∂ν) := by
  have hin (i j : Fin N) (hij : i≠j) :
      Integrable (fun z : FullTorus N => circleLogKernel (z i) (z j)) (circleProduct ν N) :=
    (circleProduct_eval_pair ν i j hij).integrable_comp_of_integrable
      (integrable_circleLogKernel_prod ν hi hc)
  have he (i j : Fin N) (hij : i≠j) :
      (∫ z : FullTorus N, circleLogKernel (z i) (z j) ∂circleProduct ν N) =
        ∫ u, logPotential ν u ∂ν := by
    have hh := circleProduct_eval_pair ν i j hij
    have hmap : (∫ z : FullTorus N, circleLogKernel (z i) (z j) ∂circleProduct ν N) =
        ∫ p, (Function.uncurry circleLogKernel) p ∂(ν.prod ν) := by
      rw [← hh.map_eq,integral_map hh.measurable.aemeasurable measurable_circleLogKernel.aestronglyMeasurable]
      rfl
    rw [hmap,integral_prod _ (integrable_circleLogKernel_prod ν hi hc)]
    rfl
  unfold logPairSum
  rw [integral_finsetSum]
  · have hsum (i : Fin N) :
        (∫ z : FullTorus N, ∑ j ∈ Finset.univ.erase i, circleLogKernel (z i) (z j) ∂circleProduct ν N) =
          (N-1:ℕ)*(∫ u, logPotential ν u ∂ν) := by
      rw [integral_finsetSum _ (fun j hj => hin i j (Ne.symm (Finset.mem_erase.mp hj).1))]
      rw [Finset.sum_congr rfl (fun j hj => he i j (Ne.symm (Finset.mem_erase.mp hj).1))]
      simp
    simp_rw [hsum]
    simp
    ring
  · intro i _
    exact integrable_finsetSum _ (fun j hj => hin i j (Ne.symm (Finset.mem_erase.mp hj).1))

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
