/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LogKernel

/-! # Boundary values of the circle Coulomb interaction

The corrected radial kernels decrease monotonically off the diagonal.
The mean-zero radial identities give integrability of the genuine
logarithmic singularity under circle Haar by monotone convergence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

def radialParameter (n : ℕ) : ℝ := 1-1/((n:ℝ)+2)

theorem radialParameter_pos (n : ℕ) : 0<radialParameter n := by
  unfold radialParameter
  have h := Nat.cast_nonneg (α:=ℝ) n
  rw [sub_pos,div_lt_one (by positivity)]
  linarith

theorem radialParameter_lt_one (n : ℕ) : radialParameter n<1 := by
  unfold radialParameter
  exact sub_lt_self _ (by positivity)

theorem radialParameter_tendsto : Tendsto radialParameter atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
    ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  have he : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
    convert h using 1
    funext n
    simp
    ring
  unfold radialParameter
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub he

theorem radialParameter_monotone : Monotone radialParameter := by
  intro i j hij
  unfold radialParameter
  have h : (i:ℝ)≤j := by exact_mod_cast hij
  gcongr

def correctedLogKernel (n : ℕ) (u v : UN 1) : ℝ :=
  regularLogKernel (radialParameter n) u v-Real.log (radialParameter n)/2

theorem continuous_correctedLogKernel (n : ℕ) :
    Continuous (Function.uncurry (correctedLogKernel n)) :=
  (continuous_regularLogKernel (radialParameter_pos n).le (radialParameter_lt_one n)).sub continuous_const

theorem correctedLogKernel_eq (n : ℕ) (u v : UN 1) :
    correctedLogKernel n u v =
      Real.log (‖un1Entry u-un1Entry v‖^2+1/(((n:ℝ)+1)*((n:ℝ)+2)))/2 := by
  unfold correctedLogKernel
  rw [regularLogKernel_corrected (radialParameter_pos n) (radialParameter_lt_one n)]
  congr 2
  unfold radialParameter
  have h1 : (n:ℝ)+1≠0 := by positivity
  have h2 : (n:ℝ)+2≠0 := by positivity
  have h3 : 1-1/((n:ℝ)+2)≠0 := (radialParameter_pos n).ne'
  field_simp [h1,h2,h3]
  ring_nf
  have h1' : (1:ℝ)+n≠0 := by positivity
  field_simp [h1']
  ring

theorem correctedLogKernel_antitone (u v : UN 1) :
    Antitone (fun n => correctedLogKernel n u v) := by
  intro i j hij
  change correctedLogKernel j u v≤correctedLogKernel i u v
  rw [correctedLogKernel_eq,correctedLogKernel_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  have h : (i:ℝ)≤j := by exact_mod_cast hij
  gcongr

theorem correctedLogKernel_le (n : ℕ) (u v : UN 1) :
    correctedLogKernel n u v≤Real.log 3 := by
  rw [correctedLogKernel_eq]
  have hd := norm_sub_le (un1Entry u) (un1Entry v)
  rw [un1Entry_norm,un1Entry_norm] at hd
  have hs : ‖un1Entry u-un1Entry v‖^2≤4 := by
    nlinarith [norm_nonneg (un1Entry u-un1Entry v)]
  have ht : 1/(((n:ℝ)+1)*((n:ℝ)+2))≤1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := Real.log_le_log (show 0<‖un1Entry u-un1Entry v‖^2+
      1/(((n:ℝ)+1)*((n:ℝ)+2)) by positivity)
    (show ‖un1Entry u-un1Entry v‖^2+1/(((n:ℝ)+1)*((n:ℝ)+2))≤3^2 by linarith)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem circleLogKernel_le_corrected (n : ℕ) {u v : UN 1} (h : u≠v) :
    circleLogKernel u v≤correctedLogKernel n u v :=
  circleLogKernel_le_regular_corrected (radialParameter_pos n) (radialParameter_lt_one n) h

theorem correctedLogKernel_tendsto {u v : UN 1} (h : u≠v) :
    Tendsto (fun n => correctedLogKernel n u v) atTop (𝓝 (circleLogKernel u v)) := by
  have hd : 0<‖un1Entry u-un1Entry v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => h (un1Entry_injective he)))
  have he : Tendsto (fun n => (1-radialParameter n)^2/radialParameter n) atTop (𝓝 0) := by
    have hh := (((tendsto_const_nhds (x:=(1:ℝ))).sub radialParameter_tendsto).pow 2).div
      radialParameter_tendsto one_ne_zero
    convert hh using 1
    simp
  have hf : Tendsto (fun n => ‖un1Entry u-un1Entry v‖^2+
      (1-radialParameter n)^2/radialParameter n) atTop
      (𝓝 (‖un1Entry u-un1Entry v‖^2)) := by
    simpa using ((tendsto_const_nhds (x:=‖un1Entry u-un1Entry v‖^2)).add he)
  have hg := ((Real.continuousAt_log (pow_ne_zero 2 hd.ne')).tendsto.comp hf).div_const 2
  have hl : Real.log (‖un1Entry u-un1Entry v‖^2)/2=circleLogKernel u v := by
    rw [Real.log_pow,circleLogKernel]
    norm_num
  rw [hl] at hg
  apply hg.congr
  intro n
  exact (regularLogKernel_corrected (radialParameter_pos n) (radialParameter_lt_one n) u v).symm

theorem radialLog_tendsto : Tendsto (fun n => Real.log (radialParameter n)/2) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    ((Real.continuousAt_log one_ne_zero).tendsto.comp radialParameter_tendsto).div_const 2

theorem regularLogKernel_tendsto {u v : UN 1} (h : u≠v) :
    Tendsto (fun n => regularLogKernel (radialParameter n) u v) atTop (𝓝 (circleLogKernel u v)) := by
  simpa [correctedLogKernel] using (correctedLogKernel_tendsto h).add radialLog_tendsto

theorem integrable_correctedLogKernel (μ : Measure (UN 1)) [IsFiniteMeasure μ] (n : ℕ) (u : UN 1) :
    Integrable (correctedLogKernel n u) μ :=
  ((continuous_correctedLogKernel n).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem measurable_circleLogKernel_left (u : UN 1) : Measurable (circleLogKernel u) :=
  measurable_circleLogKernel.comp (measurable_const.prodMk measurable_id)

theorem integral_correctedLogKernel_haar (n : ℕ) (u : UN 1) :
    (∫ v, correctedLogKernel n u v ∂unHaar 1) = -Real.log (radialParameter n)/2 := by
  unfold correctedLogKernel
  have hi : Integrable (regularLogKernel (radialParameter n) u) (unHaar 1) :=
    ((continuous_regularLogKernel (radialParameter_pos n).le (radialParameter_lt_one n)).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi (integrable_const _),
    integral_regularLogKernel (radialParameter_pos n).le (radialParameter_lt_one n)]
  simp [div_eq_mul_inv]

/-- Atomless Haar-integrability of the genuine logarithmic singularity. -/
theorem integrable_circleLogKernel_haar (u : UN 1) :
    Integrable (circleLogKernel u) (unHaar 1) := by
  let f : ℕ → UN 1 → ℝ := fun n v => Real.log 3-correctedLogKernel n u v
  let F : UN 1 → ℝ := fun v => Real.log 3-circleLogKernel u v
  have hfn (n : ℕ) (v : UN 1) : 0≤f n v := sub_nonneg.mpr (correctedLogKernel_le n u v)
  have hf (n : ℕ) : Integrable (f n) (unHaar 1) :=
    (integrable_const _).sub (integrable_correctedLogKernel _ n u)
  have hm : ∀ᵐ v ∂unHaar 1, Monotone (fun n => ENNReal.ofReal (f n v)) :=
    ae_of_all _ (fun v i j hij => ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (correctedLogKernel_antitone u v hij) _))
  have ht : ∀ᵐ v ∂unHaar 1, Tendsto (fun n => ENNReal.ofReal (f n v)) atTop
      (𝓝 (ENNReal.ofReal (F v))) := by
    filter_upwards [(unHaar 1).ae_ne u] with v hv
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.sub (correctedLogKernel_tendsto hv.symm))
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hf n).aemeasurable.ennreal_ofReal) hm ht
  have hbound (n : ℕ) : (∫⁻ v, ENNReal.ofReal (f n v) ∂unHaar 1)≤ENNReal.ofReal (Real.log 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ (hfn n))]
    apply ENNReal.ofReal_le_ofReal
    unfold f
    rw [integral_sub (integrable_const _) (integrable_correctedLogKernel _ n u),
      integral_correctedLogKernel_haar]
    have hlog := Real.log_nonpos (radialParameter_pos n).le (radialParameter_lt_one n).le
    simpa using (show Real.log 3-(-Real.log (radialParameter n)/2)≤Real.log 3 by linarith)
  have hfinite : (∫⁻ v, ENNReal.ofReal (F v) ∂unHaar 1)≠⊤ :=
    ((le_of_tendsto' hlim hbound).trans_lt ENNReal.ofReal_lt_top).ne
  have hF : Integrable F (unHaar 1) := (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_const.sub (measurable_circleLogKernel_left u)).aestronglyMeasurable)
    (ae_of_all _ (fun v => sub_nonneg.mpr ((circleLogKernel_le u v).trans
      (Real.log_le_log (by norm_num) (by norm_num)))))).mp hfinite
  convert (integrable_const (Real.log 3)).sub hF using 1
  funext v
  simp [F]


/-- Dominated convergence of the corrected Coulomb interaction after
multiplication by an arbitrary continuous test bounded by one, whenever
the target measure has no atom at the chosen pole and the true kernel
is integrable. -/
theorem integral_correctedLogKernel_tendsto (μ : Measure (UN 1)) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (u : UN 1) (hi : Integrable (circleLogKernel u) μ)
    {f : UN 1 → ℝ} (hf : Continuous f) (hb : ∀ v, ‖f v‖≤1) :
    Tendsto (fun n => ∫ v, correctedLogKernel n u v*f v ∂μ) atTop
      (𝓝 (∫ v, circleLogKernel u v*f v ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence
    (fun v => ‖circleLogKernel u v‖+‖correctedLogKernel 0 u v‖)
  · intro n
    exact (((continuous_correctedLogKernel n).comp
      (continuous_const.prodMk continuous_id)).mul hf).aestronglyMeasurable
  · exact hi.norm.add (integrable_correctedLogKernel μ 0 u).norm
  · intro n
    filter_upwards [μ.ae_ne u] with v hv
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hb v) (norm_nonneg _)).trans ?_
    rw [mul_one,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    have h1 := circleLogKernel_le_corrected n hv.symm
    have h2 := correctedLogKernel_antitone u v (Nat.zero_le n)
    change correctedLogKernel n u v≤correctedLogKernel 0 u v at h2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (circleLogKernel u v),abs_nonneg (correctedLogKernel 0 u v)]
    · linarith [le_abs_self (correctedLogKernel 0 u v),abs_nonneg (circleLogKernel u v)]
  · filter_upwards [μ.ae_ne u] with v hv
    exact (correctedLogKernel_tendsto hv.symm).mul_const (f v)

theorem integral_regularLogKernel_boundary_tendsto (μ : Measure (UN 1)) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (u : UN 1) (hi : Integrable (circleLogKernel u) μ)
    {f : UN 1 → ℝ} (hf : Continuous f) (hb : ∀ v, ‖f v‖≤1) :
    Tendsto (fun n => ∫ v, regularLogKernel (radialParameter n) u v*f v ∂μ) atTop
      (𝓝 (∫ v, circleLogKernel u v*f v ∂μ)) := by
  have h := (integral_correctedLogKernel_tendsto μ u hi hf hb).add
    (radialLog_tendsto.mul_const (∫ v, f v ∂μ))
  rw [zero_mul,add_zero] at h
  apply h.congr
  intro n
  have hi' : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun v => correctedLogKernel n u v*f v) μ :=
    hi'.bdd_mul ((continuous_correctedLogKernel n).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ (ContinuousMap.norm_coe_le_norm
        ⟨correctedLogKernel n u, (continuous_correctedLogKernel n).comp
        (continuous_const.prodMk continuous_id)⟩))
  rw [← integral_const_mul,← integral_add hc (hi'.const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with v
  unfold correctedLogKernel
  ring

theorem integral_circleLogKernel_haar (u : UN 1) :
    (∫ v, circleLogKernel u v ∂unHaar 1)=0 := by
  have h := integral_regularLogKernel_boundary_tendsto (unHaar 1) u
    (integrable_circleLogKernel_haar u) (f:=fun _ => 1) continuous_const (by simp)
  simp_rw [mul_one,integral_regularLogKernel (radialParameter_pos _).le (radialParameter_lt_one _)] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem integral_circleLogKernel_harmonic (j : ℕ) (hj : 0<j) (u : UN 1) :
    (∫ v, circleLogKernel u v*(un1Entry v^j).re ∂unHaar 1) =
      -((un1Entry u^j).re/(2*j)) := by
  have hb (v : UN 1) : ‖(un1Entry v^j).re‖≤1 := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (by simp [un1Entry_norm])
  have h := integral_regularLogKernel_boundary_tendsto (unHaar 1) u
    (integrable_circleLogKernel_haar u) (f:=fun v => (un1Entry v^j).re) (Complex.continuous_re.comp (continuous_un1Entry.pow j)) hb
  have he : (fun n => ∫ v, regularLogKernel (radialParameter n) u v*(un1Entry v^j).re ∂unHaar 1) =
      fun n => -(radialParameter n^j/j*(un1Entry u^j).re/2) := by
    funext n
    exact integral_regularLogKernel_harmonic (radialParameter_pos n).le (radialParameter_lt_one n) j hj u
  rw [he] at h
  have ht := ((((radialParameter_tendsto.pow j).div_const (j:ℝ)).mul_const
    (un1Entry u^j).re).div_const 2).neg
  have ht' : Tendsto (fun n => -(radialParameter n^j/j*(un1Entry u^j).re/2)) atTop
      (𝓝 (-((un1Entry u^j).re/(2*j)))) := by
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using ht
  exact tendsto_nhds_unique h ht'

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
