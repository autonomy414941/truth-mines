/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoSeamReplica
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Constructive boundary-response estimates

The row estimate concerns actual covariance integrals of local insertion
terms. The mixed term is controlled separately by the common interaction
representation. No assertion of decay in the interpolating states is
inferred from the identities alone. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

def squareMeasure : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))

instance : IsProbabilityMeasure squareMeasure := by
  unfold squareMeasure
  let : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply,Real.volume_Ioc]⟩
  infer_instance

theorem square_integral_eq_iterated (f : ℝ×ℝ→ℝ) (hf : Integrable f squareMeasure) :
    (∫ uv,f uv ∂squareMeasure)=(∫ u in (0:ℝ)..1,∫ v in (0:ℝ)..1,f (u,v)) := by
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact integral_prod f hf

theorem square_integrable_of_continuous (f : ℝ×ℝ→ℝ) (hf : Continuous f) :
    Integrable f squareMeasure := by
  unfold squareMeasure
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

variable {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem expectation_sum (μ : Measure Ω) (p : Ω→Coeff) (u v : ℝ)
    (B : ι→Ω→ℝ) (hB : ∀ i,Integrable (fun x=>B i x*weight (u,v) (p x)) μ) :
    expectation μ p u v (fun x=>∑ i,B i x) = ∑ i,expectation μ p u v (B i) := by
  unfold expectation
  simp_rw [Finset.sum_mul,integral_finsetSum _ (fun i _=>hB i),Finset.sum_div]

theorem covariance_sum_sum (μ : Measure Ω) (p : Ω→Coeff) (u v : ℝ)
    (B : ι→Ω→ℝ) (C : κ→Ω→ℝ)
    (hB : ∀ i,Integrable (fun x=>B i x*weight (u,v) (p x)) μ)
    (hC : ∀ j,Integrable (fun x=>C j x*weight (u,v) (p x)) μ)
    (hBC : ∀ i j,Integrable (fun x=>B i x*C j x*weight (u,v) (p x)) μ) :
    covariance μ p u v (fun x=>∑ i,B i x) (fun x=>∑ j,C j x) =
      ∑ i,∑ j,covariance μ p u v (B i) (C j) := by
  unfold covariance
  have he : (fun x=>(∑ i,B i x)*(∑ j,C j x)) =
    fun x=> ∑ i,∑ j,B i x*C j x := by
    funext x; rw [Finset.sum_mul];simp_rw [Finset.mul_sum]
  have hI (i : ι) : Integrable (fun x=>(∑ j,B i x*C j x)*weight (u,v) (p x)) μ := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _=>hBC i j
  rw [he,expectation_sum μ p u v _ hI,expectation_sum μ p u v B hB,
    expectation_sum μ p u v C hC]
  simp_rw [expectation_sum μ p u v _ (hBC _),Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]

variable (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
  (p : Ω→Coeff) (hp : Measurable p) {M : ℝ} (hb : ∀ᵐ x ∂μ,‖p x‖≤M)

include hp hb in
theorem mixedExpectation_continuous :
    Continuous (fun uv : ℝ×ℝ=>expectation μ p uv.1 uv.2 (fun x=>(p x).2.2.2)) := by
  have hF : Continuous (fun q : (ℝ×ℝ)×Coeff=>q.2.2.2.2*weight q.1 q.2) := by
    unfold weight action;fun_prop
  have hZ : Continuous (fun uv : ℝ×ℝ=>partition μ p uv.1 uv.2) :=
    paramIntegral_continuous μ p hp hb weight (by unfold weight action;fun_prop)
  exact (paramIntegral_continuous μ p hp hb (fun uv q=>q.2.2.2*weight uv q) hF).div hZ
    (fun uv=>(partition_pos μ p hp hb uv.1 uv.2).ne')

include hp hb in
theorem mixedExpectation_abs_le {C : ℝ} (_hC : 0≤C)
    (hW : ∀ᵐ x ∂μ, |(p x).2.2.2|≤C) (u v : ℝ) :
    |expectation μ p u v (fun x=>(p x).2.2.2)|≤C := by
  have hZ := partition_pos μ p hp hb u v
  have hI : Integrable (fun x=>(p x).2.2.2*weight (u,v) (p x)) μ :=
    param_integrable μ p hp hb (fun uv q=>q.2.2.2*weight uv q)
      (by unfold weight action;fun_prop) (u,v)
  have hWeight : Integrable (fun x=>weight (u,v) (p x)) μ :=
    param_integrable μ p hp hb weight (by unfold weight action;fun_prop) (u,v)
  have hpos (x : Ω) : 0<weight (u,v) (p x) := Real.exp_pos _
  have hInt : (∫ x,‖(p x).2.2.2*weight (u,v) (p x)‖ ∂μ)≤ C*partition μ p u v := by
    change _≤C*(∫ x,weight (u,v) (p x) ∂μ)
    rw [←integral_const_mul]
    refine integral_mono_ae hI.norm (hWeight.const_mul _) ?_
    filter_upwards [hW] with x hx
    rw [norm_mul,Real.norm_of_nonneg (hpos x).le,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (hpos x).le
  unfold expectation
  rw [abs_div,abs_of_pos hZ]
  exact (div_le_iff₀ hZ).mpr ((norm_integral_le_integral_norm _).trans hInt)

include hp hb in
/-- Actual integral row sum bound. The product-square integrals
are the ordinary doubly iterated integrals by Fubini. -/
theorem integrated_response_row_bound
    (B : ι→ℝ×ℝ→Ω→ℝ) (C : κ→ℝ×ℝ→Ω→ℝ)
    (hB : ∀ uv x, seamX uv.2 (p x)=∑ i,B i uv x)
    (hC : ∀ uv x, seamY uv.1 (p x)=∑ j,C j uv x)
    (hBI : ∀ uv i,Integrable (fun x=>B i uv x*weight uv (p x)) μ)
    (hCI : ∀ uv j,Integrable (fun x=>C j uv x*weight uv (p x)) μ)
    (hBCI : ∀ uv i j,Integrable (fun x=>B i uv x*C j uv x*weight uv (p x)) μ)
    (hI : ∀ i j,Integrable (fun uv=>covariance μ p uv.1 uv.2 (B i uv) (C j uv)) squareMeasure)
    {D R : ℝ}
    (hrow : ∀ i, (∑ j,∫ uv,|covariance μ p uv.1 uv.2 (B i uv) (C j uv)| ∂squareMeasure)≤D)
    (hrem : (∫ uv,|expectation μ p uv.1 uv.2 (fun x=>(p x).2.2.2)| ∂squareMeasure)≤R) :
    |∫ u in (0:ℝ)..1,∫ v in (0:ℝ)..1,response μ p u v|≤(Fintype.card ι:ℝ)*D+R := by
  let cov := fun (i:ι) (j:κ) uv=>covariance μ p uv.1 uv.2 (B i uv) (C j uv)
  let rem := fun uv:ℝ×ℝ=>expectation μ p uv.1 uv.2 (fun x=>(p x).2.2.2)
  let f := fun uv:ℝ×ℝ=>response μ p uv.1 uv.2
  have hR : Integrable f squareMeasure := square_integrable_of_continuous _ (response_continuous μ p hp hb)
  have hRem : Integrable (fun uv=>|rem uv|) squareMeasure :=
    square_integrable_of_continuous _ (mixedExpectation_continuous μ p hp hb).abs
  have hCov (i:ι)(j:κ) : Integrable (fun uv=>|cov i j uv|) squareMeasure := (hI i j).abs
  have hPoint (uv:ℝ×ℝ) : |f uv|≤(∑ i,∑ j,|cov i j uv|)+|rem uv| := by
    unfold f response
    rw [show (fun x=>seamX uv.2 (p x))=(fun x=>∑ i,B i uv x) from funext (hB uv),
      show (fun x=>seamY uv.1 (p x))=(fun x=>∑ j,C j uv x) from funext (hC uv),
      covariance_sum_sum μ p uv.1 uv.2 _ _ (hBI uv) (hCI uv) (hBCI uv)]
    change |(∑ i,∑ j,cov i j uv)-rem uv|≤_
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _)
  have hS : Integrable (fun uv=>∑ i,∑ j,|cov i j uv|) squareMeasure :=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hCov i j
  rw [←square_integral_eq_iterated f hR]
  calc
    _≤∫ uv,|f uv| ∂squareMeasure:=by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=squareMeasure) f)
    _≤∫ uv,(∑ i,∑ j,|cov i j uv|)+|rem uv| ∂squareMeasure:=
      integral_mono hR.abs (hS.add hRem) hPoint
    _=(∑ i,∑ j,∫ uv,|cov i j uv| ∂squareMeasure)+(∫ uv,|rem uv| ∂squareMeasure):=by
      rw [integral_add hS hRem,integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>hCov i j)]
      simp_rw [integral_finsetSum _ (fun j _=>hCov _ j)]
    _≤(Fintype.card ι:ℝ)*D+R:=by
      apply add_le_add _ hrem
      exact (sum_le_sum (fun i _=>hrow i)).trans (by simp)

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
