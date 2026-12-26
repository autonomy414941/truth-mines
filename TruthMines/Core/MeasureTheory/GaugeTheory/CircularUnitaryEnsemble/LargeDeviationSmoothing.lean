/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationEnergy

/-! # Fejér smoothing decreases the extended logarithmic cost and yields continuous logarithmic potentials. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Topology ENNReal BigOperators
open Set Filter MeasureTheory Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

theorem realMoment_smooth (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m j : ℕ) :
    realCircleMoment (smoothCircle ν m) j =
      realCircleMoment (fejerMeasure m) j*realCircleMoment ν j-
      imagCircleMoment (fejerMeasure m) j*imagCircleMoment ν j := by
  have hR : Continuous (fun u : UN 1 => (un1Entry u^j).re) :=
    Complex.continuous_re.comp (continuous_un1Entry.pow j)
  have hI : Continuous (fun u : UN 1 => (un1Entry u^j).im) :=
    Complex.continuous_im.comp (continuous_un1Entry.pow j)
  unfold realCircleMoment imagCircleMoment
  rw [integral_smoothCircle ν m hR]
  simp_rw [fejerApprox_translation,un1Entry_mul,mul_pow,Complex.mul_re,mul_sub]
  have hKR : Integrable (fun z => fejerKernel m z*(un1Entry z^j).re) (unHaar 1) :=
    ((continuous_fejerKernel m).mul hR).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKI : Integrable (fun z => fejerKernel m z*(un1Entry z^j).im) (unHaar 1) :=
    ((continuous_fejerKernel m).mul hI).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [← mul_assoc,integral_sub (hKR.mul_const _) (hKI.mul_const _),integral_mul_const,
    ← integral_fejerMeasure]
  have hi : Integrable (fun v => (un1Entry v^j).re) ν :=
    hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun v => (un1Entry v^j).im) ν :=
    hI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]

theorem imagMoment_smooth (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m j : ℕ) :
    imagCircleMoment (smoothCircle ν m) j =
      realCircleMoment (fejerMeasure m) j*imagCircleMoment ν j+
      imagCircleMoment (fejerMeasure m) j*realCircleMoment ν j := by
  have hR : Continuous (fun u : UN 1 => (un1Entry u^j).re) :=
    Complex.continuous_re.comp (continuous_un1Entry.pow j)
  have hI : Continuous (fun u : UN 1 => (un1Entry u^j).im) :=
    Complex.continuous_im.comp (continuous_un1Entry.pow j)
  unfold realCircleMoment imagCircleMoment
  rw [integral_smoothCircle ν m hI]
  simp_rw [fejerApprox_translation,un1Entry_mul,mul_pow,Complex.mul_im,mul_add]
  have hKR : Integrable (fun z => fejerKernel m z*(un1Entry z^j).re) (unHaar 1) :=
    ((continuous_fejerKernel m).mul hR).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKI : Integrable (fun z => fejerKernel m z*(un1Entry z^j).im) (unHaar 1) :=
    ((continuous_fejerKernel m).mul hI).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [← mul_assoc,integral_add (hKR.mul_const _) (hKI.mul_const _),integral_mul_const,
    ← integral_fejerMeasure]
  have hi : Integrable (fun v => (un1Entry v^j).re) ν :=
    hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun v => (un1Entry v^j).im) ν :=
    hI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hj.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]

theorem moment_sq_le_one (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (j : ℕ) :
    realCircleMoment ν j^2+imagCircleMoment ν j^2≤1 := by
  have hi : Integrable (fun u => un1Entry u^j) ν :=
    (continuous_un1Entry.pow j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : realCircleMoment ν j = (∫ u, un1Entry u^j ∂ν).re := by
    exact integral_re hi
  have h2 : imagCircleMoment ν j = (∫ u, un1Entry u^j ∂ν).im := by
    exact integral_im hi
  have hh := norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun u=>un1Entry u^j) (C:=1)
    (ae_of_all _ (fun u => by simp [un1Entry_norm]))
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at hh
  have hn := Complex.sq_norm (∫ u, un1Entry u^j ∂ν)
  rw [Complex.normSq_apply] at hn
  rw [h1,h2]
  nlinarith [norm_nonneg (∫ u, un1Entry u^j ∂ν)]

theorem smoothMoment_sq_le (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m j : ℕ) :
    realCircleMoment (smoothCircle ν m) j^2+imagCircleMoment (smoothCircle ν m) j^2≤
      realCircleMoment ν j^2+imagCircleMoment ν j^2 := by
  rw [realMoment_smooth,imagMoment_smooth]
  have hh : (realCircleMoment (fejerMeasure m) j*realCircleMoment ν j-
      imagCircleMoment (fejerMeasure m) j*imagCircleMoment ν j)^2+
      (realCircleMoment (fejerMeasure m) j*imagCircleMoment ν j+
        imagCircleMoment (fejerMeasure m) j*realCircleMoment ν j)^2 =
      (realCircleMoment (fejerMeasure m) j^2+imagCircleMoment (fejerMeasure m) j^2)*
      (realCircleMoment ν j^2+imagCircleMoment ν j^2) := by ring
  rw [hh]
  exact mul_le_of_le_one_left (by positivity) (moment_sq_le_one (fejerMeasure m) j)

theorem polynomialEnergy_smooth_ge (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (m : ℕ) {r : ℝ} (hr : 0≤r) (k : ℕ) :
    polynomialEnergy ν ν r k≤polynomialEnergy (smoothCircle ν m) (smoothCircle ν m) r k := by
  simp_rw [polynomialEnergy_moments,← pow_two]
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (smoothMoment_sq_le ν m (j+1)) (by positivity)

theorem regularEnergy_smooth_ge (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (m : ℕ) {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    regularEnergy ν ν r≤regularEnergy (smoothCircle ν m) (smoothCircle ν m) r :=
  le_of_tendsto_of_tendsto' (polynomialEnergy_tendsto ν ν hr hr1)
    (polynomialEnergy_tendsto (smoothCircle ν m) (smoothCircle ν m) hr hr1)
    (polynomialEnergy_smooth_ge ν m hr)


theorem weightedPotential_continuous {ρ : UN 1→ℝ} (hρ : Continuous ρ) (hn : ∀ u, 0≤ρ u)
    (hmean : (∫ u, ρ u ∂unHaar 1)=1) :
    Continuous (logPotential (circleWeightedHaar ρ)) := by
  let μ := circleWeightedHaar ρ
  let : IsProbabilityMeasure μ := circleWeightedHaar_probability hρ hn hmean
  let M := ‖(⟨ρ,hρ⟩ : C(UN 1,ℝ))‖
  have hM (u : UN 1) : ρ u≤M :=
    (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm ⟨ρ,hρ⟩ u)
  have hi (u : UN 1) : Integrable (circleLogKernel u) μ :=
    integrable_circleWeightedHaar hρ hn (integrable_circleLogKernel_haar u)
  have hbound (n : ℕ) (u : UN 1) :
      correctedPotential μ n u-logPotential μ u≤ -M*(Real.log (radialParameter n)/2) := by
    unfold correctedPotential logPotential
    rw [← integral_sub (integrable_correctedLogKernel μ n u) (hi u)]
    have he : (∫ v, (correctedLogKernel n u v-circleLogKernel u v) ∂μ)=
        ∫ v, ρ v*(correctedLogKernel n u v-circleLogKernel u v) ∂unHaar 1 :=
      integral_circleWeightedHaar hρ.measurable hn _
    rw [he]
    have hfi := (integrable_correctedLogKernel (unHaar 1) n u).sub (integrable_circleLogKernel_haar u)
    have hprod := hfi.bdd_mul hρ.aestronglyMeasurable
      (ae_of_all _ (ContinuousMap.norm_coe_le_norm (⟨ρ,hρ⟩ : C(UN 1,ℝ))))
    have hh := integral_mono_ae hprod (hfi.const_mul M) (by
      filter_upwards [(unHaar 1).ae_ne u] with v hv
      exact mul_le_mul_of_nonneg_right (hM v) (sub_nonneg.mpr (circleLogKernel_le_corrected n hv.symm)))
    have hur : (∫ v, M*(correctedLogKernel n u v-circleLogKernel u v) ∂unHaar 1)=
        -M*(Real.log (radialParameter n)/2) := by
      rw [integral_const_mul,integral_sub (integrable_correctedLogKernel (unHaar 1) n u)
        (integrable_circleLogKernel_haar u),integral_correctedLogKernel_haar,integral_circleLogKernel_haar]
      ring
    exact hh.trans_eq hur
  have ht : TendstoUniformly (correctedPotential μ) (logPotential μ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h := radialLog_tendsto.const_mul (-M)
    simp only [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds hε)] with n hn' u
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (correctedPotential_ge μ hi n u))]
    exact (hbound n u).trans_lt hn'
  exact ht.continuous (Eventually.of_forall (continuous_correctedPotential μ)).frequently

theorem trueCost_smooth_le (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m : ℕ) :
    trueCost (smoothCircle ν m)≤trueCost ν := by
  rw [trueCost_eq_iSup,trueCost_eq_iSup]
  apply iSup_mono
  intro n
  unfold correctedCost
  apply ENNReal.ofReal_le_ofReal
  apply sub_le_sub_left
  rw [correctedEnergy_eq,correctedEnergy_eq]
  exact sub_le_sub_right (regularEnergy_smooth_ge ν m (radialParameter_pos n).le
    (radialParameter_lt_one n)) _

def smoothProb (ν : ProbabilityMeasure (UN 1)) (m : ℕ) : ProbabilityMeasure (UN 1) :=
  ⟨smoothCircle ν.toMeasure m, inferInstance⟩

theorem smoothProb_tendsto (ν : ProbabilityMeasure (UN 1)) :
    Tendsto (smoothProb ν) atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  exact smoothCircle_tendsto ν.toMeasure f.continuous

theorem eventually_smoothProb_mem (V : C(UN 1,ℝ)) (ν : ProbabilityMeasure (UN 1))
    {G : Set (ProbabilityMeasure (UN 1))} (hG : IsOpen G) (hν : ν∈G)
    {a : ℝ≥0∞} (ha : unitaryCost V ν<a) :
    ∀ᶠ m : ℕ in atTop, smoothProb ν m∈G ∧ unitaryCost V (smoothProb ν m)<a := by
  have ht := smoothProb_tendsto ν
  have hc : Continuous (fieldCost V) := ENNReal.continuous_ofReal.comp
    (continuous_const.sub (ProbabilityMeasure.continuous_integral_continuousMap V))
  have hh' : Tendsto (fun m => trueCost ν.toMeasure+fieldCost V (smoothProb ν m)) atTop
      (𝓝 (unitaryCost V ν)) :=
    tendsto_const_nhds.add ((hc.tendsto ν).comp ht)
  filter_upwards [ht.eventually (hG.mem_nhds hν),hh'.eventually (Iio_mem_nhds ha)] with m hm he
  exact ⟨hm,lt_of_le_of_lt (add_le_add (trueCost_smooth_le ν.toMeasure m) le_rfl) he⟩


end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
