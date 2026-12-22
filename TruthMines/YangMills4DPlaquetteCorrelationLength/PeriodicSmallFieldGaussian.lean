/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.WilsonNormalForm
public import TruthMines.YangMills4DPlaquetteCorrelationLength.SUNLieChartAndHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-!
# Periodic Wilson small-field comparison

This module uses the existing Haar chart and the oriented Wilson quadratic
remainder to compare actual (cutoff) gauge integrals to their Gaussian
quadratic integrals without discarding periodic zero modes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Finset Set Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator BigOperators

private theorem opNorm_le_sqrt_hsNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A‖ ≤ Real.sqrt (TruthMines.Core.hsNormSq A) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  let y : EuclideanSpace ℂ (Fin N) := (EuclideanSpace.equiv _ _).symm (A *ᵥ x)
  change ‖y‖ ≤ Real.sqrt (TruthMines.Core.hsNormSq A) * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (TruthMines.Core.hsNormSq_nonneg A),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [TruthMines.Core.hsNormSq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hy : y i = ∑ j, A i j * x j := rfl
  rw [hy]
  have hnorm : ‖∑ j, A i j * x j‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
    simpa only [norm_mul] using (norm_sum_le (Finset.univ : Finset (Fin N)) fun j => A i j * x j)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖A i j‖) (fun j => ‖x j‖))

abbrev SUNChartVector (N : ℕ) := Fin (N ^ 2 - 1) → ℝ

abbrev PeriodicChartField (N : ℕ) (L : Fin 4 → ℕ) := Link4D L → SUNChartVector N

/-- Squared Euclidean norm in the existing orthonormal Haar chart. -/
noncomputable def chartSq {N : ℕ} (x : SUNChartVector N) : ℝ := ∑ a, (x a) ^ 2

/-- The four oriented coordinate increments of the native periodic plaquette. -/
def periodicCoordinateCoboundary {N : ℕ} {L : Fin 4 → ℕ} (x : PeriodicChartField N L)
    (p : Plaquette4D L) : SUNChartVector N :=
  x (p.1.1, p.1.2.1) + x (shiftSite p.1.1 p.1.2.1, p.1.2.2) -
    x (shiftSite p.1.1 p.1.2.2, p.1.2.1) - x (p.1.1, p.1.2.2)

/-- The unnormalised quadratic energy, retaining all zero modes on the torus. -/
noncomputable def periodicQuadraticAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (x : PeriodicChartField N L) : ℝ :=
  β / (2 * (N : ℝ)) * ∑ p : Plaquette4D L, chartSq (periodicCoordinateCoboundary x p)

/-- Componentwise application of the same exponential chart as in the one-link Haar theorem. -/
noncomputable def periodicExpChart {N : ℕ} {L : Fin 4 → ℕ} (hN1 : 1 ≤ N)
    (x : PeriodicChartField N L) : GaugeConfig N L :=
  fun e => sunExpCoord hN1 (x e)

private theorem chartSq_nonneg {N : ℕ} (x : SUNChartVector N) : 0 ≤ chartSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem curvature_chartSq {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ}
    (x : PeriodicChartField N L) (p : Plaquette4D L) :
    TruthMines.Core.hsNormSq (plaquetteLinearCurvature (fun e => suAlgOfCoord N (x e)) p) =
      chartSq (periodicCoordinateCoboundary x p) := by
  have h : plaquetteLinearCurvature (fun e => suAlgOfCoord N (x e)) p =
      Complex.I • suAlgOfCoord N (periodicCoordinateCoboundary x p) := by
    rw [plaquetteLinearCurvature, Fin.sum_univ_four]
    change Complex.I • suAlgOfCoord N (x (p.1.1, p.1.2.1)) +
      Complex.I • suAlgOfCoord N (x (shiftSite p.1.1 p.1.2.1, p.1.2.2)) +
      -(Complex.I • suAlgOfCoord N (x (shiftSite p.1.1 p.1.2.2, p.1.2.1))) +
      -(Complex.I • suAlgOfCoord N (x (p.1.1, p.1.2.2))) = _
    simp only [periodicCoordinateCoboundary, suAlgOfCoord_sub, suAlgOfCoord_add, smul_sub, smul_add]
    abel
  rw [h, TruthMines.Core.hsNormSq_smul, Complex.norm_I, one_pow, one_mul,
    hsNormSq_suAlgOfCoord hN1]
  rfl

private theorem chartPlaquetteBudget_le {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ}
    {x : PeriodicChartField N L} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : ∀ e, chartSq (x e) ≤ ρ ^ 2) (p : Plaquette4D L) :
    plaquetteExpBudget (fun e => suAlgOfCoord N (x e)) p ≤ 4 * ρ := by
  have ha (e : Link4D L) : ‖suAlgOfCoord N (x e)‖ ≤ ρ := by
    calc
      _ ≤ Real.sqrt (TruthMines.Core.hsNormSq (suAlgOfCoord N (x e))) := opNorm_le_sqrt_hsNormSq _
      _ ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt (by simpa [chartSq, hsNormSq_suAlgOfCoord hN1] using hx e)
      _ = ρ := Real.sqrt_sq hρ
  unfold plaquetteExpBudget
  calc
    _ ≤ ∑ _j : Fin 4, ρ := by
      refine Finset.sum_le_sum fun j _ => ?_
      fin_cases j <;>
        simpa [plaquetteSkewGenerators, norm_smul, Complex.norm_I] using ha _
    _ = _ := by simp

private theorem periodicAction_error {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {x : PeriodicChartField N L}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ∀ e, chartSq (x e) ≤ ρ ^ 2) :
    |wilsonAction β (periodicExpChart (by omega : 1 ≤ N) x) -
      periodicQuadraticAction β x| ≤
      64 * |β| * (Fintype.card (Plaquette4D L) : ℝ) * ρ ^ 3 := by
  have hN1 : 1 ≤ N := by omega
  let B : Link4D L → Matrix (Fin N) (Fin N) ℂ := fun e => suAlgOfCoord N (x e)
  have h := wilsonAction_quadratic_remainder hN B
    (fun e => suAlgOfCoord_isHermitian N (x e))
    (fun e => suAlgOfCoord_trace_eq_zero N (x e)) 1 β
  have hc : exponentialGaugeConfig B
      (fun e => suAlgOfCoord_isHermitian N (x e))
      (fun e => suAlgOfCoord_trace_eq_zero N (x e)) 1 =
      periodicExpChart hN1 x := rfl
  rw [hc] at h
  simp only [B, one_pow, mul_one, abs_one, curvature_chartSq hN1] at h
  unfold periodicQuadraticAction
  refine h.trans ?_
  have hs : ∑ p : Plaquette4D L, (plaquetteExpBudget B p) ^ 3 ≤
      ∑ _p : Plaquette4D L, (4 * ρ) ^ 3 := by
    refine Finset.sum_le_sum fun p _ => pow_le_pow_left₀ ?_ (chartPlaquetteBudget_le hN1 hρ hx p) 3
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc
    _ ≤ |β| * ∑ _p : Plaquette4D L, (4 * ρ) ^ 3 :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = _ := by simp [mul_pow]; ring

private theorem abs_log_le_two_mul {j d : ℝ} (hj : 1 / 2 ≤ j) (hd : |j - 1| ≤ d) :
    |Real.log j| ≤ 2 * d := by
  have hjp : 0 < j := by linarith
  have hdn : 0 ≤ d := le_trans (abs_nonneg _) hd
  have htop := Real.log_le_sub_one_of_pos hjp
  have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr hjp)
  rw [Real.log_inv] at hlow
  have hb : j⁻¹ - 1 ≤ 2 * d := by
    have hdiv : j⁻¹ - 1 = (1 - j) / j := by field_simp
    rw [hdiv, div_le_iff₀ hjp]
    have := (abs_le.mp hd).1
    nlinarith [mul_nonneg hdn (show 0 ≤ j - 1 / 2 by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hd).2]⟩

private theorem chartLogDensity_sum_bound {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (J : SUNChartVector N → ℝ) {C ρ : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ z, chartSq z ≤ ρ ^ 2 → 1 / 2 ≤ J z ∧ |J z - 1| ≤ C * chartSq z)
    {x : PeriodicChartField N L} (hx : ∀ e, chartSq (x e) ≤ ρ ^ 2) :
    |∑ e : Link4D L, Real.log (J (x e))| ≤
      2 * C * (Fintype.card (Link4D L) : ℝ) * ρ ^ 2 := by
  calc
    _ ≤ ∑ e : Link4D L, |Real.log (J (x e))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Link4D L, 2 * (C * ρ ^ 2) := by
      refine Finset.sum_le_sum fun e _ => ?_
      obtain ⟨ha, hb⟩ := hJ (x e) (hx e)
      exact (abs_log_le_two_mul ha hb).trans (by gcongr; exact hx e)
    _ = _ := by simp; ring


/-- Real source mass in the quadratic comparison, before any normalization
of the zero modes. -/
noncomputable def periodicGaussianWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x : PeriodicChartField N L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-periodicQuadraticAction β x))

/-- The finite-volume logarithmic error for Haar and action together. -/
noncomputable def periodicSmallFieldError {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (C β ρ : ℝ) : ℝ :=
  2 * C * (Fintype.card (Link4D L) : ℝ) * ρ ^ 2 +
  64 * |β| * (Fintype.card (Plaquette4D L) : ℝ) * ρ ^ 3

private theorem continuous_chartSq {N : ℕ} : Continuous (@chartSq N) := by
  unfold chartSq
  fun_prop

theorem measurable_periodicGaussianWeight {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) : Measurable (@periodicGaussianWeight N L _ β) := by
  refine Continuous.measurable ?_ |>.ennreal_ofReal
  unfold periodicQuadraticAction periodicCoordinateCoboundary chartSq
  fun_prop

private theorem finite_chartBall {N : ℕ} {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure ((volume : Measure (SUNChartVector N)).restrict {z | chartSq z < r ^ 2}) := by
  have hs : {z : SUNChartVector N | chartSq z < r ^ 2} ⊆ Metric.closedBall 0 r := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    have hi : (z i) ^ 2 ≤ chartSq z :=
      Finset.single_le_sum (fun a _ => sq_nonneg (z a)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hr.le, sq_abs]
    exact hi.trans hz.le
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (measure_mono hs).trans_lt (isCompact_closedBall (0 : SUNChartVector N) r).measure_lt_top

private theorem bounded_chartDensity_integrable {N : ℕ} {r : ℝ} (hr : 0 < r)
    (C : ℝ) (hC : 0 ≤ C) (J : SUNChartVector N → ℝ) (hJ : Continuous J) :
    Integrable (fun z => C * min 2 (max 0 (J z)))
      ((volume : Measure (SUNChartVector N)).restrict {z | chartSq z < r ^ 2}) := by
  let : IsFiniteMeasure ((volume : Measure (SUNChartVector N)).restrict
      {z | chartSq z < r ^ 2}) := finite_chartBall hr
  refine ⟨(continuous_const.mul (continuous_const.min (continuous_const.max hJ))).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C * 2) (Filter.Eventually.of_forall fun z => ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg hC (le_min (by norm_num) (le_max_left _ _)))]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hC

/-- The cutoff defined by the global extension of the inverse chart is
exactly the exponential image of the chosen coordinate window inside the
original chart. -/
theorem periodic_cutoff_eq_exp_image {N : ℕ} {L : Fin 4 → ℕ} (hN1 : 1 ≤ N)
    (B : Set (SUNChartVector N)) (V : Set (SUN N)) (Φ : SUN N → SUNChartVector N)
    (hleft : ∀ z ∈ B, sunExpCoord hN1 z ∈ V ∧ Φ (sunExpCoord hN1 z) = z)
    (hright : ∀ U ∈ V, sunExpCoord hN1 (Φ U) = U)
    (D : Set (PeriodicChartField N L)) (hDB : D ⊆ Set.univ.pi (fun _ => B)) :
    ((fun U e => Φ (U e)) ⁻¹' D) ∩ Set.univ.pi (fun _ => V) =
      periodicExpChart hN1 '' D := by
  ext U
  constructor
  · rintro ⟨hD, hVU⟩
    exact ⟨fun e => Φ (U e), hD, funext fun e => hright (U e) (Set.mem_univ_pi.mp hVU e)⟩
  · rintro ⟨x, hx, rfl⟩
    have hxB (e : Link4D L) : x e ∈ B := Set.mem_univ_pi.mp (hDB hx) e
    have hround : (fun e => Φ (periodicExpChart hN1 x e)) = x :=
      funext fun e => (hleft (x e) (hxB e)).2
    exact ⟨by change (fun e => Φ (periodicExpChart hN1 x e)) ∈ D; rwa [hround],
      Set.mem_univ_pi.mpr fun e => (hleft (x e) (hxB e)).1⟩

/-- Change variables in the actual restricted Wilson measure and compare its
weighted integral to the periodic Maxwell quadratic integral.  The chart
radius and single-link normalization depend only on the rank.  The domain
and the nonnegative observable need not be products.  The comparison does
not posit a positive-definite unconstrained periodic precision. -/
theorem exists_periodic_wilson_smallField_integral {N : ℕ} (hN : 2 ≤ N) :
    ∃ (r c C : ℝ) (V : Set (SUN N)) (Φ : SUN N → SUNChartVector N),
      0 < r ∧ 0 < c ∧ 0 < C ∧ IsOpen V ∧ Continuous Φ ∧ (1 : SUN N) ∈ V ∧
      (∀ z, chartSq z < r ^ 2 → sunExpCoord (by omega : 1 ≤ N) z ∈ V ∧
        Φ (sunExpCoord (by omega : 1 ≤ N) z) = z) ∧
      (∀ U ∈ V, chartSq (Φ U) < r ^ 2 ∧ sunExpCoord (by omega : 1 ≤ N) (Φ U) = U) ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β ρ : ℝ),
        0 ≤ ρ → ρ < r → ∀ (D : Set (PeriodicChartField N L)),
        MeasurableSet D → (∀ x ∈ D, ∀ e, chartSq (x e) ≤ ρ ^ 2) →
        ∀ (F : GaugeConfig N L → ℝ≥0∞), Measurable F →
        let Uset : Set (GaugeConfig N L) :=
          ((fun U e => Φ (U e)) ⁻¹' D) ∩ Set.univ.pi (fun _ => V)
        let W := ∫⁻ U in Uset, ENNReal.ofReal (boltzmannWeight β U) * F U ∂configHaar N L
        let G := ∫⁻ x in D, periodicGaussianWeight β x *
          F (periodicExpChart (by omega : 1 ≤ N) x) ∂volume
        let δ := periodicSmallFieldError (L := L) C β ρ
        let κ := c ^ Fintype.card (Link4D L)
        Uset = periodicExpChart (by omega : 1 ≤ N) '' D ∧
        ENNReal.ofReal (κ * Real.exp (-δ)) * G ≤ W ∧ W ≤ ENNReal.ofReal (κ * Real.exp δ) * G := by
  classical
  let hN1 : 1 ≤ N := by omega
  obtain ⟨r, _, c, C, V, Φ, J, hr, _, _, hc, hC, hV, h1, hΦ, hJ, _, hleft, hright, hJac, hint⟩ :=
    exists_sunHaar_localChart hN
  refine ⟨r, c, C, V, Φ, hr, hc, hC, hV, hΦ, h1, hleft, hright, ?_⟩
  intro L _ β ρ hρ hrρ D hD hDR F hF
  dsimp only
  let B : Set (SUNChartVector N) := {z | chartSq z < r ^ 2}
  let j : SUNChartVector N → ℝ := fun z => c * min 2 (max 0 (J z))
  let ψ : SUNChartVector N → SUN N := sunExpCoord hN1
  let ψP : PeriodicChartField N L → GaugeConfig N L := periodicExpChart hN1
  let δ := periodicSmallFieldError (L := L) C β ρ
  let κ := c ^ Fintype.card (Link4D L)
  let Gx : PeriodicChartField N L → ℝ≥0∞ :=
    fun x => periodicGaussianWeight β x * F (ψP x)
  let fW : GaugeConfig N L → ℝ≥0∞ :=
    fun U => ENNReal.ofReal (boltzmannWeight β U) * F U
  have hB : MeasurableSet B := measurableSet_lt continuous_chartSq.measurable measurable_const
  have hψ : Measurable ψ := (continuous_sunExpCoord hN1).measurable
  have hψP : Measurable ψP :=
    Measurable.of_eval (fun e => hψ.comp (measurable_pi_apply e))
  have hj : Continuous j := continuous_const.mul (continuous_const.min (continuous_const.max hJ))
  have hjn (z : SUNChartVector N) : 0 ≤ j z :=
    mul_nonneg hc.le (le_min (by norm_num) (le_max_left _ _))
  have hjI : Integrable j (volume.restrict B) := bounded_chartDensity_integrable hr c hc.le J hJ
  have hjOn (z : SUNChartVector N) (hz : z ∈ B) : 0 ≤ J z ∧ j z = c * J z := by
    obtain ⟨hlo, hhi, _, _⟩ := hJac z hz
    have hp : 0 ≤ J z := by linarith
    exact ⟨hp, by simp [j, max_eq_right hp, min_eq_right (show J z ≤ 2 by linarith)]⟩
  have hmap : ((volume.restrict B).withDensity (fun x => ENNReal.ofReal (j x))).map ψ =
      (sunHaar N).restrict V :=
    one_link_chart_map volume (sunHaar N) ψ hψ j J hJ.measurable c hc.le B hB V hjOn
      (fun f hf => hint hf)
  have hDB : D ⊆ Set.univ.pi (fun _ : Link4D L => B) := by
    intro x hx
    exact Set.mem_univ_pi.mpr fun e =>
      (hDR x hx e).trans_lt (pow_lt_pow_left₀ hrρ hρ (by decide))
  have hfW : Measurable fW :=
    (continuous_boltzmannWeight β).measurable.ennreal_ofReal.mul hF
  have hGx : Measurable Gx := (measurable_periodicGaussianWeight β).mul (hF.comp hψP)
  have hsub := finite_product_chart_lintegral volume (sunHaar N) ψ hψ Φ hΦ.measurable j
    hjn hj.measurable B hB V hjI hmap (fun x hx => (hleft x hx).2) D hD hDB fW hfW
  refine ⟨periodic_cutoff_eq_exp_image hN1 B V Φ hleft
    (fun U hU => (hright U hU).2) D hDB, ?_⟩
  change ENNReal.ofReal (κ * Real.exp (-δ)) * (∫⁻ x in D, Gx x ∂volume) ≤ _ ∧
    _ ≤ ENNReal.ofReal (κ * Real.exp δ) * (∫⁻ x in D, Gx x ∂volume)
  change _ ≤ (∫⁻ u in ((fun u e => Φ (u e)) ⁻¹' D) ∩ Set.univ.pi (fun _ => V), fW u
    ∂Measure.pi (fun _ : Link4D L => sunHaar N)) ∧
    (∫⁻ u in ((fun u e => Φ (u e)) ⁻¹' D) ∩ Set.univ.pi (fun _ => V), fW u
    ∂Measure.pi (fun _ : Link4D L => sunHaar N)) ≤ _
  rw [hsub]
  have hscale (a b : ℝ) :
      ENNReal.ofReal (κ * Real.exp a) * ENNReal.ofReal (Real.exp b) =
        ENNReal.ofReal (κ * Real.exp (a + b)) := by
    rw [← ENNReal.ofReal_mul (by dsimp [κ]; positivity), mul_assoc, ← Real.exp_add]
  have hlocal (x : PeriodicChartField N L) (hx : x ∈ D) :
      ENNReal.ofReal (κ * Real.exp (-δ)) * Gx x ≤
        ENNReal.ofReal (∏ e, j (x e)) * fW (ψP x) ∧
      ENNReal.ofReal (∏ e, j (x e)) * fW (ψP x) ≤
        ENNReal.ofReal (κ * Real.exp δ) * Gx x := by
    let ℓ := ∑ e : Link4D L, Real.log (J (x e))
    have hjx (e : Link4D L) : x e ∈ B := Set.mem_univ_pi.mp (hDB hx) e
    have hprod : ∏ e : Link4D L, j (x e) = κ * Real.exp ℓ := by
      rw [show ∏ e : Link4D L, j (x e) = ∏ e : Link4D L, c * J (x e) from
        Finset.prod_congr rfl fun e _ => (hjOn (x e) (hjx e)).2,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      dsimp only [κ, ℓ]
      rw [Real.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun e _ => (Real.exp_log (by linarith [(hJac (x e) (hjx e)).1])).symm
    have hlog : |ℓ| ≤ 2 * C * (Fintype.card (Link4D L) : ℝ) * ρ ^ 2 := by
      refine chartLogDensity_sum_bound J hC.le (fun z hz => ?_) (hDR x hx)
      have hzr : z ∈ B := hz.trans_lt (pow_lt_pow_left₀ hrρ hρ (by decide))
      exact ⟨(hJac z hzr).1, (hJac z hzr).2.2.2⟩
    have hact := periodicAction_error hN β hρ (hDR x hx)
    have hb := abs_le.mp hact
    have hjb := abs_le.mp hlog
    have hlo : -δ - periodicQuadraticAction β x ≤ ℓ - wilsonAction β (ψP x) := by
      dsimp [δ, periodicSmallFieldError, ψP]
      linarith [hb.2, hjb.1]
    have hhi : ℓ - wilsonAction β (ψP x) ≤ δ - periodicQuadraticAction β x := by
      dsimp [δ, periodicSmallFieldError, ψP]
      linarith [hb.1, hjb.2]
    have hκ : 0 ≤ κ := pow_nonneg hc.le _
    simp only [Gx, fW, periodicGaussianWeight, boltzmannWeight, hprod, ← mul_assoc, hscale,
      ← sub_eq_add_neg]
    constructor <;> gcongr
  constructor
  · rw [← lintegral_const_mul _ hGx]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    exact (hlocal x hx).1
  · rw [← lintegral_const_mul _ hGx]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    exact (hlocal x hx).2

end TruthMines.YangMills4DPlaquetteCorrelationLength
