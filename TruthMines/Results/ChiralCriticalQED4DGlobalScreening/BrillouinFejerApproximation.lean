/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinPeriodicIntegral

/-! # Four-dimensional product Fejér approximate identities

Only boundedness and continuity at the target momentum are needed,
not continuity everywhere on the Brillouin torus.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Set Filter Topology MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

def brillouinFejerKernel (N : ℕ) (q : Fin 4 → ℝ) : ℝ :=
  ∏ μ : Fin 4,Bott.fejerKernel N (q μ)

theorem continuous_brillouinFejerKernel (N : ℕ) : Continuous (brillouinFejerKernel N) := by
  unfold brillouinFejerKernel
  exact continuous_finsetProd _ fun i _ => (Bott.continuous_fejerKernel N).comp (continuous_apply i)

theorem brillouinFejerKernel_nonneg (N : ℕ) (q : Fin 4 → ℝ) : 0 ≤ brillouinFejerKernel N q :=
  Finset.prod_nonneg fun i _ => Bott.fejerKernel_nonneg N (q i)

theorem integral_fejerKernel_Icc (N : ℕ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi,Bott.fejerKernel N t = 2*Real.pi := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
    -Real.pi ≤ Real.pi)]
  have h := Bott.integral_fejerKernel N
  have hp : (2*Real.pi:ℝ) ≠ 0 := by positivity
  field_simp [hp] at h
  exact h

theorem integral_brillouinFejerKernel (N : ℕ) :
    ∫ q in brillouinZone4D,brillouinFejerKernel N q = (2*Real.pi)^4 := by
  unfold brillouinFejerKernel
  rw [brillouinZone_measure_pi,integral_fintype_prod_eq_prod (fun _ : Fin 4 => Bott.fejerKernel N)]
  simp_rw [integral_fejerKernel_Icc]
  simp

def brillouinFejerTailCap (N : ℕ) (δ : ℝ) (μ : Fin 4) (q : Fin 4 → ℝ) : ℝ :=
  ∏ i : Fin 4,if i=μ then (N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2 else Bott.fejerKernel N (q i)

theorem brillouinFejerTailCap_nonneg (N : ℕ) (δ : ℝ) (μ : Fin 4) (q : Fin 4 → ℝ) :
    0 ≤ brillouinFejerTailCap N δ μ q := by
  unfold brillouinFejerTailCap
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · positivity
  · exact Bott.fejerKernel_nonneg N _

theorem continuous_brillouinFejerTailCap (N : ℕ) (δ : ℝ) (μ : Fin 4) :
    Continuous (brillouinFejerTailCap N δ μ) := by
  unfold brillouinFejerTailCap
  apply continuous_finsetProd
  intro i _
  by_cases h : i=μ
  · simp [h,continuous_const]
  · simp only [ite_eq_right h]
    exact (Bott.continuous_fejerKernel N).comp
      (show Continuous (fun q : Fin 4 → ℝ => q i) from continuous_apply i)

theorem brillouinFejerKernel_le_tailCap (N : ℕ) {δ : ℝ} (hd : 0 < δ) (hdp : δ < Real.pi)
    {q : Fin 4 → ℝ} (hq : q ∈ brillouinZone4D) (μ : Fin 4) (hm : δ ≤ |q μ|) :
    brillouinFejerKernel N q ≤ brillouinFejerTailCap N δ μ q := by
  unfold brillouinFejerKernel brillouinFejerTailCap
  apply Finset.prod_le_prod₀ (fun i _ => Bott.fejerKernel_nonneg _ _)
  intro i _
  by_cases hi : i=μ
  · subst i
    rw [ite_eq_left rfl]
    exact Bott.fejerKernel_tail_le N hd hdp hm (abs_le.mpr (hq μ (Set.mem_univ μ)))
  · simp [hi]

theorem integral_brillouinFejerTailCap (N : ℕ) (δ : ℝ) (μ : Fin 4) :
    (∫ q in brillouinZone4D,brillouinFejerTailCap N δ μ q) =
      (N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2*(2*Real.pi)^4 := by
  unfold brillouinFejerTailCap
  rw [brillouinZone_measure_pi,integral_fintype_prod_eq_prod
    (fun i : Fin 4 => fun t : ℝ => if i=μ then (N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2 else Bott.fejerKernel N t)]
  have he (i : Fin 4) : (∫ t in Set.Icc (-Real.pi) Real.pi,
    if i=μ then (N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2 else Bott.fejerKernel N t) =
      (if i=μ then (N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2 else 1)*(2*Real.pi) := by
    by_cases h : i=μ
    · simp only [h,ite_true]
      rw [setIntegral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal
        (by linarith [Real.pi_pos]),smul_eq_mul]
      ring
    · simp [h,integral_fejerKernel_Icc]
  simp_rw [he,Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single μ]
  · simp only [ite_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  · intro i _ hi; simp [hi]
  · simp

theorem brillouinFejerAverage_tendsto (K : (Fin 4 → ℝ) → ℝ) (hm : Measurable K)
    (C : ℝ) (hbound : ∀ q, ‖K q‖ ≤ C) (hcont : ContinuousAt K 0) :
    Tendsto (fun N => ((2*Real.pi)^4)⁻¹ *
        ∫ q in brillouinZone4D,brillouinFejerKernel N q*K q) atTop (𝓝 (K 0)) := by
  let V : ℝ := (2*Real.pi)^4
  have hVp : 0 < V := by dsimp [V]; positivity
  have hC : 0 ≤ C := (norm_nonneg (K 0)).trans (hbound 0)
  have hI (N : ℕ) : IntegrableOn (fun q => brillouinFejerKernel N q*K q) brillouinZone4D := by
    have hker := (continuous_brillouinFejerKernel N).continuousOn.integrableOn_compact
      (μ := volume) isCompact_brillouinZone4D
    apply (hker.const_mul C).mono' ((continuous_brillouinFejerKernel N).measurable.mul hm).aestronglyMeasurable
    exact Eventually.of_forall fun q => by
      change ‖brillouinFejerKernel N q*K q‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (brillouinFejerKernel_nonneg N q),mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbound q) (brillouinFejerKernel_nonneg N q)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨d,hd,hnear⟩ := Metric.continuousAt_iff.mp hcont (ε/2) (by positivity)
  let δ := min d (Real.pi/2)
  have hd' : 0 < δ := lt_min hd (by positivity)
  have hdp : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hclose (q : Fin 4 → ℝ) (hq : ∀ i, |q i| < δ) : |K q-K 0| < ε/2 := by
    apply hnear
    apply lt_of_lt_of_le ((dist_pi_lt_iff hd').mpr fun i => by simpa [Real.dist_eq] using hq i)
    exact min_le_left _ _
  have ht : Tendsto (fun N : ℕ => 8*C*((N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2)) atTop (𝓝 0) := by
    have hN : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hN
    simpa [one_div] using (tendsto_const_nhds (x := 8*C)).mul (h.mul
      (tendsto_const_nhds (x := (2/Real.sin (δ/2))^2)))
  obtain ⟨N₀,hN₀⟩ := Metric.tendsto_atTop.mp ht (ε/2) (by positivity)
  refine ⟨N₀,fun N hN => ?_⟩
  have hker := (continuous_brillouinFejerKernel N).continuousOn.integrableOn_compact
      (μ := volume) isCompact_brillouinZone4D
  have hdiff : IntegrableOn (fun q => brillouinFejerKernel N q*(K q-K 0)) brillouinZone4D := by
    convert (hI N).sub (hker.const_mul (K 0)) using 1
    funext q
    change brillouinFejerKernel N q*(K q-K 0) = brillouinFejerKernel N q*K q-K 0*brillouinFejerKernel N q
    ring
  have htail := fun i => (continuous_brillouinFejerTailCap N δ i).continuousOn.integrableOn_compact
      (μ := volume) isCompact_brillouinZone4D
  have hdom (q : Fin 4 → ℝ) (hq : q∈brillouinZone4D) :
      ‖brillouinFejerKernel N q*(K q-K 0)‖ ≤ ε/2*brillouinFejerKernel N q +
        (2*C)*(∑ i,brillouinFejerTailCap N δ i q) := by
    rw [norm_mul,Real.norm_of_nonneg (brillouinFejerKernel_nonneg N q),Real.norm_eq_abs]
    by_cases hsmall : ∀ i, |q i|<δ
    · have h := mul_le_mul_of_nonneg_left (hclose q hsmall).le (brillouinFejerKernel_nonneg N q)
      have hn : 0 ≤ (2*C)*(∑ i,brillouinFejerTailCap N δ i q) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => brillouinFejerTailCap_nonneg _ _ _ _)
      linarith
    · push Not at hsmall
      obtain ⟨i,hi⟩ := hsmall
      have habs : |K q-K 0| ≤ 2*C := by
        calc
          _ ≤ |K q|+|K 0| := abs_sub _ _
          _ ≤ _ := by
            have hq' : |K q| ≤ C := hbound q
            have h0 : |K 0| ≤ C := hbound 0
            linarith
      have hc : brillouinFejerKernel N q ≤ ∑ j,brillouinFejerTailCap N δ j q :=
        (brillouinFejerKernel_le_tailCap N hd' hdp hq i hi).trans
        (Finset.single_le_sum (f := fun j => brillouinFejerTailCap N δ j q)
          (fun j _ => brillouinFejerTailCap_nonneg N δ j q) (Finset.mem_univ i))
      have h := (mul_le_mul_of_nonneg_left habs (brillouinFejerKernel_nonneg N q)).trans
        (mul_le_mul_of_nonneg_right hc (by positivity))
      have hn : 0≤ε/2*brillouinFejerKernel N q :=
        mul_nonneg (by positivity) (brillouinFejerKernel_nonneg N q)
      linarith
  rw [Real.dist_eq]
  have he : V⁻¹*(∫ q in brillouinZone4D,brillouinFejerKernel N q*K q)-K 0 =
      V⁻¹*(∫ q in brillouinZone4D,brillouinFejerKernel N q*(K q-K 0)) := by
    simp_rw [mul_sub]
    rw [integral_sub (hI N) (by simpa [mul_comm] using hker.const_mul (K 0)),
      integral_mul_const,integral_brillouinFejerKernel]
    field_simp [hVp.ne']
    ring
  change |V⁻¹*(∫ q in brillouinZone4D,brillouinFejerKernel N q*K q)-K 0|<ε
  rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr hVp.le),← Real.norm_eq_abs]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hVp.le)) ?_
  have hi : (∫ q in brillouinZone4D, ‖brillouinFejerKernel N q*(K q-K 0)‖) ≤
      ∫ q in brillouinZone4D, ε/2*brillouinFejerKernel N q+
        (2*C)*(∑ i,brillouinFejerTailCap N δ i q) := by
    apply integral_mono_ae hdiff.norm ((hker.const_mul (ε/2)).add
      ((integrable_finsetSum Finset.univ (fun i _ => htail i)).const_mul (2*C)))
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with q hq
    exact hdom q hq
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hVp.le)) ?_
  rw [integral_add (hker.const_mul (ε/2)) ((integrable_finsetSum Finset.univ (fun i _ => htail i)).const_mul (2*C)),
    integral_const_mul,integral_brillouinFejerKernel,integral_const_mul,
    integral_finsetSum _ (fun i _ => htail i)]
  simp_rw [integral_brillouinFejerTailCap,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change V⁻¹*(ε/2*V + 2*C*(4*((N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2*V))) < ε
  have hr := hN₀ N hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hr
  have he' : V⁻¹*(ε/2*V + 2*C*(4*((N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2*V))) =
      ε/2+8*C*((N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2) := by field_simp [hVp.ne']; ring
  rw [he']
  linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
