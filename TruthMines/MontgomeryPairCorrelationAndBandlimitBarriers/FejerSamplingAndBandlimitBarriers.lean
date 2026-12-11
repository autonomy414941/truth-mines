import TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers.ParabolicQuinticSimpleZeroKernel

/-!
# Fejér Cosine Sampling Engine and Universal Boas–Kac / Neyman–Pearson `[-1, 1]` Bandlimit Barriers

This module proves the reusable one-period Fejér cosine sampling concentration theorem, the
Boas–Kac peak inequality `1 ≤ gHat 0`, and the two-tier Neyman–Pearson `[-1, 1]` bandlimit
barriers (`9 / 8` for general real spectra and `5 / 4` for non-negative spectra).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers

open Filter MeasureTheory Set
open scoped Topology BigOperators

noncomputable section

private lemma ite_true_local {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_local {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs
  rfl

section FejerSamplingAndUniversalBandlimitBarriers

/-- Symmetric Dirichlet cosine sum `D_m(t) = 1 + 2 ∑_{j=0}^{m-1} cos(2 π (j + 1) t)`. -/
def dirichletCosineKernel (m : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)

/-- Symmetric Fejér cosine kernel `F_K(t) = (1 / K) ∑_{m=0}^{K-1} D_m(t)`. -/
def fejerCosineKernel (K : ℕ) (t : ℝ) : ℝ :=
  (∑ m ∈ Finset.range K, dirichletCosineKernel m t) / (K : ℝ)

lemma dirichletCosineKernel_mul_sin (m : ℕ) (t : ℝ) :
    Real.sin (Real.pi * t) * dirichletCosineKernel m t =
      Real.sin ((2 * (m : ℝ) + 1) * Real.pi * t) := by
  induction m with
  | zero =>
    simp [dirichletCosineKernel]
  | succ k ih =>
    unfold dirichletCosineKernel at ih ⊢
    rw [Finset.sum_range_succ]
    have hcalc :
        Real.sin (Real.pi * t) *
          (1 + 2 * (∑ j ∈ Finset.range k, Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) +
            Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t))) =
        Real.sin (Real.pi * t) *
          (1 + 2 * ∑ j ∈ Finset.range k, Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)) +
          2 * Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) := by
      ring
    rw [hcalc, ih]
    have hadd := Real.sin_add (2 * ((k : ℝ) + 1) * Real.pi * t) (Real.pi * t)
    have hsub := Real.sin_sub (2 * ((k : ℝ) + 1) * Real.pi * t) (Real.pi * t)
    have harg_plus :
        2 * ((k : ℝ) + 1) * Real.pi * t + Real.pi * t =
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * t := by
      push_cast; ring
    have harg_minus :
        2 * ((k : ℝ) + 1) * Real.pi * t - Real.pi * t =
          (2 * (k : ℝ) + 1) * Real.pi * t := by
      ring
    have harg_cos :
        2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t = 2 * ((k : ℝ) + 1) * Real.pi * t := by
      push_cast; ring
    rw [harg_plus] at hadd
    rw [harg_minus] at hsub
    rw [harg_cos]
    linarith

/-- **Exact Telescoping Fejér Trigonometric Identity**:
for every `K ≥ 1` and `t ∈ ℝ`,
`K * sin(π t)² * fejerCosineKernel K t = sin(K π t)²`. -/
theorem fejerCosineKernel_mul_sin_sq {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    (K : ℝ) * Real.sin (Real.pi * t) ^ 2 * fejerCosineKernel K t =
      Real.sin ((K : ℝ) * Real.pi * t) ^ 2 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold fejerCosineKernel
  have hmul_clean :
      (K : ℝ) * Real.sin (Real.pi * t) ^ 2 *
        ((∑ m ∈ Finset.range K, dirichletCosineKernel m t) / (K : ℝ)) =
      Real.sin (Real.pi * t) ^ 2 * ∑ m ∈ Finset.range K, dirichletCosineKernel m t := by
    field_simp [hK_ne]
  rw [hmul_clean, Finset.mul_sum]
  have hterm : ∀ m : ℕ,
      Real.sin (Real.pi * t) ^ 2 * dirichletCosineKernel m t =
        (Real.cos (2 * (m : ℝ) * Real.pi * t) -
          Real.cos (2 * ((m + 1 : ℕ) : ℝ) * Real.pi * t)) / 2 := by
    intro m
    have hd := dirichletCosineKernel_mul_sin m t
    have hsq :
        Real.sin (Real.pi * t) ^ 2 * dirichletCosineKernel m t =
          Real.sin (Real.pi * t) * (Real.sin (Real.pi * t) * dirichletCosineKernel m t) := by
      ring
    rw [hsq, hd]
    have hcm := Real.cos_sub ((2 * (m : ℝ) + 1) * Real.pi * t) (Real.pi * t)
    have hcp := Real.cos_add ((2 * (m : ℝ) + 1) * Real.pi * t) (Real.pi * t)
    have ha1 : (2 * (m : ℝ) + 1) * Real.pi * t - Real.pi * t = 2 * (m : ℝ) * Real.pi * t := by
      ring
    have ha2 :
        (2 * (m : ℝ) + 1) * Real.pi * t + Real.pi * t =
          2 * ((m + 1 : ℕ) : ℝ) * Real.pi * t := by
      push_cast; ring
    rw [ha1] at hcm
    rw [ha2] at hcp
    linarith
  simp_rw [hterm]
  have htele : ∀ n : ℕ,
      (∑ m ∈ Finset.range n,
        (Real.cos (2 * (m : ℝ) * Real.pi * t) -
          Real.cos (2 * ((m + 1 : ℕ) : ℝ) * Real.pi * t)) / 2) =
      (1 - Real.cos (2 * (n : ℝ) * Real.pi * t)) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [htele K]
  have hdouble : 2 * (K : ℝ) * Real.pi * t = 2 * ((K : ℝ) * Real.pi * t) := by ring
  rw [hdouble, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq ((K : ℝ) * Real.pi * t)]

/-- Pointwise non-negativity `0 ≤ fejerCosineKernel K t` for all `K ≥ 1` and all `t ∈ ℝ`. -/
theorem fejerCosineKernel_nonneg {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    0 ≤ fejerCosineKernel K t := by
  have hcont : Continuous (fejerCosineKernel K) := by
    unfold fejerCosineKernel dirichletCosineKernel
    continuity
  -- Non-negative everywhere where sin(π t) ≠ 0, and by continuity at integer points too!
  by_cases hsin : Real.sin (Real.pi * t) ≠ 0
  · have hpos_den : 0 < (K : ℝ) * Real.sin (Real.pi * t) ^ 2 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_ne_zero hsin)
    have hid := fejerCosineKernel_mul_sin_sq hK t
    have hnn : 0 ≤ (K : ℝ) * Real.sin (Real.pi * t) ^ 2 * fejerCosineKernel K t := by
      rw [hid]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_right hnn hpos_den
  · rw [not_ne_iff] at hsin
    -- Evaluate at t_n = t + 1 / (2 * (n + 2)) → t where sin(π t_n) ≠ 0!
    -- Wait: since sin(π t) = 0, cos(π t)^2 = 1 and sin(2π (j+1) t) = 0, actually cos(2π (j+1) t) = 1!
    -- Wait: sin(π t) = 0 means cos(2 π k t) = 1 for EVERY integer k ≥ 1!
    have hcos_two_pi : ∀ k : ℕ, Real.cos (2 * Real.pi * ((k : ℝ) * t)) = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hstep :
            2 * Real.pi * (((m + 1 : ℕ) : ℝ) * t) =
              2 * Real.pi * ((m : ℝ) * t) + 2 * (Real.pi * t) := by
          push_cast; ring
        have hc2 : Real.cos (2 * (Real.pi * t)) = 1 := by
          rw [Real.cos_two_mul', hsin]
          have := Real.sin_sq_add_cos_sq (Real.pi * t)
          rw [hsin] at this
          linarith
        have hs2 : Real.sin (2 * (Real.pi * t)) = 0 := by
          rw [Real.sin_two_mul, hsin, mul_zero, zero_mul]
        rw [hstep, Real.cos_add, ih, hc2, hs2]
        ring
    unfold fejerCosineKernel dirichletCosineKernel
    refine div_nonneg (Finset.sum_nonneg fun m _ => ?_) (Nat.cast_nonneg K)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) := by
      refine Finset.sum_nonneg fun j _ => ?_
      have harg : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t = 2 * Real.pi * (((j + 1 : ℕ) : ℝ) * t) := by
        ring
      rw [harg, hcos_two_pi (j + 1)]
      norm_num
    linarith

/-- Exact one-period integral `∫ α in (-1/(2s))..(1/(2s)), fejerCosineKernel K (s * α) = 1 / s`
for any `K ≥ 1` and `s > 0`. -/
lemma fejerCosineKernel_period_integral {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs : 0 < s) :
    (∫ α in (-1 / (2 * s))..(1 / (2 * s)), fejerCosineKernel K (s * α)) = 1 / s := by
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos_zero : ∀ k : ℕ, 1 ≤ k →
      (∫ α in (-1 / (2 * s))..(1 / (2 * s)), Real.cos (2 * Real.pi * (k : ℝ) * (s * α))) = 0 := by
    intro k hk
    let ω : ℝ := 2 * Real.pi * (k : ℝ) * s
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hω_ne : ω ≠ 0 := by positivity
    let F_c : ℝ → ℝ := fun α => Real.sin (ω * α) / ω
    have hderiv : ∀ α ∈ Set.uIcc (-1 / (2 * s)) (1 / (2 * s)),
        HasDerivAt F_c (Real.cos (ω * α)) α := by
      intro α _
      have hωx : HasDerivAt (fun x : ℝ => ω * x) (ω * 1) α := (hasDerivAt_id' α).const_mul ω
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * α) * (ω * 1)) α :=
        (Real.hasDerivAt_sin (ω * α)).comp α hωx
      convert hsin.div_const ω using 1
      field_simp [hω_ne]
    have hint : IntervalIntegrable (fun α : ℝ => Real.cos (ω * α)) volume
        (-1 / (2 * s)) (1 / (2 * s)) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hcongr :
        (∫ α in (-1 / (2 * s))..(1 / (2 * s)), Real.cos (2 * Real.pi * (k : ℝ) * (s * α))) =
          ∫ α in (-1 / (2 * s))..(1 / (2 * s)), Real.cos (ω * α) := by
      refine intervalIntegral.integral_congr fun α _ => ?_
      dsimp [ω]; ring_nf
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F_c, ω]
    have h_hi : 2 * Real.pi * (k : ℝ) * s * (1 / (2 * s)) = (k : ℝ) * Real.pi := by
      field_simp [hs_ne]
    have h_lo : 2 * Real.pi * (k : ℝ) * s * (-1 / (2 * s)) = -((k : ℝ) * Real.pi) := by
      field_simp [hs_ne]
    rw [h_hi, h_lo, Real.sin_neg, Real.sin_nat_mul_pi]
    simp
  have hdir_int : ∀ m : ℕ,
      (∫ α in (-1 / (2 * s))..(1 / (2 * s)), dirichletCosineKernel m (s * α)) = 1 / s := by
    intro m
    unfold dirichletCosineKernel
    have hc1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1 / (2 * s)) (1 / (2 * s)) :=
      continuous_const.intervalIntegrable _ _
    have hcsum : IntervalIntegrable
        (fun α : ℝ => 2 * ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (s * α)))
        volume (-1 / (2 * s)) (1 / (2 * s)) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc1 hcsum, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun j _ =>
        (by continuity : Continuous _).intervalIntegrable _ _)]
    have hsum_z :
        (∑ j ∈ Finset.range m,
          ∫ α in (-1 / (2 * s))..(1 / (2 * s)),
            Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (s * α))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => hcos_zero (j + 1) (by omega)
    rw [hsum_z, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp [hs_ne]
    try ring
  unfold fejerCosineKernel
  have hdiv_rewrite :
      (fun α : ℝ => (∑ m ∈ Finset.range K, dirichletCosineKernel m (s * α)) / (K : ℝ)) =
        fun α : ℝ => (1 / (K : ℝ)) * ∑ m ∈ Finset.range K, dirichletCosineKernel m (s * α) := by
    funext α; ring
  rw [hdiv_rewrite, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun m _ =>
      (by unfold dirichletCosineKernel; continuity : Continuous _).intervalIntegrable _ _)]
  simp_rw [hdir_int]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hK_ne, hs_ne]

set_option maxHeartbeats 600000 in
private lemma continuous_fejerCosineKernel_mul (K : ℕ) (s : ℝ) :
    Continuous (fun α : ℝ => fejerCosineKernel K (s * α)) := by
  unfold fejerCosineKernel dirichletCosineKernel
  continuity

private lemma fejer_mid_bound {K : ℕ} (hK1 : 1 ≤ K) {s B δ ε : ℝ} (hs : 0 < s)
    (hδ_pos : 0 < δ) (hδ_lt_per : δ < 1 / (2 * s)) (hlo_B : 1 / (2 * s) < B)
    {ψ : ℝ → ℝ} (_hψ_cont : ContinuousOn ψ (Set.Icc (-B) B))
    (hε_close : ∀ α ∈ Set.Icc (-B) B, |α| ≤ δ → |ψ α - ψ 0| ≤ ε * s / 2)
    (hψF_int : IntervalIntegrable (fun α : ℝ => (ψ α - ψ 0) * fejerCosineKernel K (s * α)) volume (-δ) δ) :
    |∫ α in (-δ)..δ, (ψ α - ψ 0) * fejerCosineKernel K (s * α)| ≤ ε / 2 := by
  have hF_cont := continuous_fejerCosineKernel_mul K s
  have hδ_lt_B : δ < B := lt_trans hδ_lt_per hlo_B
  have hεs_nonneg : 0 ≤ ε * s / 2 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-B) B := ⟨by linarith, by linarith⟩
    have h0 := hε_close 0 h0_mem (by rw [abs_zero]; exact le_of_lt hδ_pos)
    have : 0 ≤ |ψ 0 - ψ 0| := abs_nonneg _
    linarith
  calc |∫ α in (-δ)..δ, (ψ α - ψ 0) * fejerCosineKernel K (s * α)|
      ≤ ∫ α in (-δ)..δ, |(ψ α - ψ 0) * fejerCosineKernel K (s * α)| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ α in (-δ)..δ, (ε * s / 2) * fejerCosineKernel K (s * α) :=
        intervalIntegral.integral_mono_on (by linarith) hψF_int.abs
          ((continuous_const.mul hF_cont).intervalIntegrable _ _)
          (fun α hα => by
            rw [abs_mul, abs_of_nonneg (fejerCosineKernel_nonneg hK1 (s * α))]
            refine mul_le_mul_of_nonneg_right ?_ (fejerCosineKernel_nonneg hK1 (s * α))
            have hα_B : α ∈ Set.Icc (-B) B := ⟨by linarith [hα.1], by linarith [hα.2]⟩
            have hα_abs : |α| ≤ δ := abs_le.mpr ⟨hα.1, hα.2⟩
            exact hε_close α hα_B hα_abs)
    _ = (ε * s / 2) * ∫ α in (-δ)..δ, fejerCosineKernel K (s * α) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (ε * s / 2) * ∫ α in (-1 / (2 * s))..(1 / (2 * s)), fejerCosineKernel K (s * α) := by
        refine mul_le_mul_of_nonneg_left ?_ hεs_nonneg
        have hdecomp :
            (∫ α in (-1 / (2 * s))..(1 / (2 * s)), fejerCosineKernel K (s * α)) =
              (∫ α in (-1 / (2 * s))..(-δ), fejerCosineKernel K (s * α)) +
              (∫ α in (-δ)..δ, fejerCosineKernel K (s * α)) +
              (∫ α in δ..(1 / (2 * s)), fejerCosineKernel K (s * α)) := by
          have ha := (intervalIntegral.integral_add_adjacent_intervals
            (hF_cont.intervalIntegrable (μ := volume) (-1 / (2 * s)) (-δ))
            (hF_cont.intervalIntegrable (μ := volume) (-δ) δ)).symm
          have hb := (intervalIntegral.integral_add_adjacent_intervals
            (hF_cont.intervalIntegrable (μ := volume) (-1 / (2 * s)) δ)
            (hF_cont.intervalIntegrable (μ := volume) δ (1 / (2 * s)))).symm
          linarith
        have h1 := intervalIntegral.integral_nonneg (μ := volume)
          (by rw [neg_div]; linarith [hδ_lt_per] : -1 / (2 * s) ≤ -δ)
          (fun α _ => fejerCosineKernel_nonneg hK1 (s * α))
        have h2 := intervalIntegral.integral_nonneg (μ := volume) (le_of_lt hδ_lt_per)
          (fun α _ => fejerCosineKernel_nonneg hK1 (s * α))
        linarith
    _ = (ε * s / 2) * (1 / s) := by rw [fejerCosineKernel_period_integral hK1 hs]
    _ = ε / 2 := by field_simp [ne_of_gt hs]

private lemma fejer_tail_bound_left {K : ℕ} (hK1 : 1 ≤ K) {s B δ M c_sin : ℝ}
    (_hK_pos : (0 : ℝ) < (K : ℝ)) (hc_sin_pos : 0 < c_sin) (hM_pos : 0 < M)
    (hδ_pos : 0 < δ) (hδ_lt_B : δ < B) {ψ : ℝ → ℝ}
    (hM_bound : ∀ α ∈ Set.Icc (-B) B, |ψ α - ψ 0| ≤ M)
    (hfej_tail : ∀ α : ℝ, δ ≤ |α| → |α| ≤ B → fejerCosineKernel K (s * α) ≤ 1 / ((K : ℝ) * c_sin))
    (hψF_int : IntervalIntegrable (fun α : ℝ => (ψ α - ψ 0) * fejerCosineKernel K (s * α)) volume (-B) (-δ)) :
    |∫ α in (-B)..(-δ), (ψ α - ψ 0) * fejerCosineKernel K (s * α)| ≤
      B * M / ((K : ℝ) * c_sin) := by
  calc |∫ α in (-B)..(-δ), (ψ α - ψ 0) * fejerCosineKernel K (s * α)|
      ≤ ∫ α in (-B)..(-δ), |(ψ α - ψ 0) * fejerCosineKernel K (s * α)| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ _α in (-B)..(-δ), (M / ((K : ℝ) * c_sin)) :=
        intervalIntegral.integral_mono_on (by linarith) hψF_int.abs
          (continuous_const.intervalIntegrable _ _)
          (fun α hα => by
            rw [abs_mul, abs_of_nonneg (fejerCosineKernel_nonneg hK1 _)]
            have hm_eq : M / ((K : ℝ) * c_sin) = M * (1 / ((K : ℝ) * c_sin)) := by ring
            rw [hm_eq]
            refine mul_le_mul (hM_bound α ⟨hα.1, by linarith [hα.2]⟩)
              (hfej_tail α (by rw [abs_of_nonpos (by linarith [hα.2])]; linarith [hα.2])
                (by rw [abs_of_nonpos (by linarith [hα.2])]; linarith [hα.1]))
              (fejerCosineKernel_nonneg hK1 _) (le_of_lt hM_pos))
    _ = (-δ - (-B)) * (M / ((K : ℝ) * c_sin)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ B * (M / ((K : ℝ) * c_sin)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B * M / ((K : ℝ) * c_sin) := by ring

private lemma fejer_tail_bound_right {K : ℕ} (hK1 : 1 ≤ K) {s B δ M c_sin : ℝ}
    (_hK_pos : (0 : ℝ) < (K : ℝ)) (hc_sin_pos : 0 < c_sin) (hM_pos : 0 < M)
    (hδ_pos : 0 < δ) (hδ_lt_B : δ < B) {ψ : ℝ → ℝ}
    (hM_bound : ∀ α ∈ Set.Icc (-B) B, |ψ α - ψ 0| ≤ M)
    (hfej_tail : ∀ α : ℝ, δ ≤ |α| → |α| ≤ B → fejerCosineKernel K (s * α) ≤ 1 / ((K : ℝ) * c_sin))
    (hψF_int : IntervalIntegrable (fun α : ℝ => (ψ α - ψ 0) * fejerCosineKernel K (s * α)) volume δ B) :
    |∫ α in δ..B, (ψ α - ψ 0) * fejerCosineKernel K (s * α)| ≤
      B * M / ((K : ℝ) * c_sin) := by
  calc |∫ α in δ..B, (ψ α - ψ 0) * fejerCosineKernel K (s * α)|
      ≤ ∫ α in δ..B, |(ψ α - ψ 0) * fejerCosineKernel K (s * α)| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ _α in δ..B, (M / ((K : ℝ) * c_sin)) :=
        intervalIntegral.integral_mono_on (by linarith) hψF_int.abs
          (continuous_const.intervalIntegrable _ _)
          (fun α hα => by
            rw [abs_mul, abs_of_nonneg (fejerCosineKernel_nonneg hK1 _)]
            have hm_eq : M / ((K : ℝ) * c_sin) = M * (1 / ((K : ℝ) * c_sin)) := by ring
            rw [hm_eq]
            refine mul_le_mul (hM_bound α ⟨by linarith [hα.1], hα.2⟩)
              (hfej_tail α (by rw [abs_of_nonneg (by linarith [hα.1])]; exact hα.1)
                (by rw [abs_of_nonneg (by linarith [hα.1])]; exact hα.2))
              (fejerCosineKernel_nonneg hK1 _) (le_of_lt hM_pos))
    _ = (B - δ) * (M / ((K : ℝ) * c_sin)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ B * (M / ((K : ℝ) * c_sin)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B * M / ((K : ℝ) * c_sin) := by ring

private lemma fejer_period_diff_bound {K : ℕ} (hK1 : 1 ≤ K) {s B δ c_sin : ℝ}
    (hs : 0 < s) (_hK_pos : (0 : ℝ) < (K : ℝ)) (hc_sin_pos : 0 < c_sin)
    (hδ_pos : 0 < δ) (hδ_lt_per : δ < 1 / (2 * s)) (hlo_B : 1 / (2 * s) < B)
    (hfej_tail : ∀ α : ℝ, δ ≤ |α| → |α| ≤ B → fejerCosineKernel K (s * α) ≤ 1 / ((K : ℝ) * c_sin)) :
    |(∫ α in (-B)..B, fejerCosineKernel K (s * α)) - 1 / s| ≤
      2 * B / ((K : ℝ) * c_sin) := by
  have hF_cont := continuous_fejerCosineKernel_mul K s
  have hB_decomp :
      (∫ α in (-B)..B, fejerCosineKernel K (s * α)) =
        (∫ α in (-B)..(-1 / (2 * s)), fejerCosineKernel K (s * α)) +
        (∫ α in (-1 / (2 * s))..(1 / (2 * s)), fejerCosineKernel K (s * α)) +
        (∫ α in (1 / (2 * s))..B, fejerCosineKernel K (s * α)) := by
    have ha := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (-B) (-1 / (2 * s)))
      (hF_cont.intervalIntegrable (μ := volume) (-1 / (2 * s)) (1 / (2 * s)))).symm
    have hb := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (-B) (1 / (2 * s)))
      (hF_cont.intervalIntegrable (μ := volume) (1 / (2 * s)) B)).symm
    linarith
  rw [hB_decomp, fejerCosineKernel_period_integral hK1 hs]
  have h_l_nn := intervalIntegral.integral_nonneg (μ := volume)
    (by rw [neg_div]; linarith [hlo_B] : -B ≤ -1 / (2 * s))
    (fun α _ => fejerCosineKernel_nonneg hK1 (s * α))
  have h_r_nn := intervalIntegral.integral_nonneg (μ := volume) (le_of_lt hlo_B)
    (fun α _ => fejerCosineKernel_nonneg hK1 (s * α))
  have h_l_hi :
      (∫ α in (-B)..(-1 / (2 * s)), fejerCosineKernel K (s * α)) ≤ B / ((K : ℝ) * c_sin) := by
    have hneg_per : -1 / (2 * s) = -(1 / (2 * s)) := neg_div _ _
    calc (∫ α in (-B)..(-1 / (2 * s)), fejerCosineKernel K (s * α))
        ≤ ∫ _α in (-B)..(-1 / (2 * s)), (1 / ((K : ℝ) * c_sin)) :=
          intervalIntegral.integral_mono_on (by linarith [hneg_per, hlo_B])
            (hF_cont.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable _ _)
            (fun α hα => hfej_tail α
              (by rw [abs_of_nonpos (by linarith [hα.2, hneg_per, hδ_pos, hδ_lt_per])]; linarith [hα.2, hneg_per, hδ_lt_per])
              (by rw [abs_of_nonpos (by linarith [hα.2, hneg_per, hδ_pos, hδ_lt_per])]; linarith [hα.1]))
      _ = (-1 / (2 * s) - (-B)) * (1 / ((K : ℝ) * c_sin)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ B * (1 / ((K : ℝ) * c_sin)) :=
          mul_le_mul_of_nonneg_right (by
            have : 0 < 1 / (2 * s) := div_pos zero_lt_one (by linarith)
            linarith) (by positivity)
      _ = B / ((K : ℝ) * c_sin) := by ring
  have h_r_hi :
      (∫ α in (1 / (2 * s))..B, fejerCosineKernel K (s * α)) ≤ B / ((K : ℝ) * c_sin) := by
    calc (∫ α in (1 / (2 * s))..B, fejerCosineKernel K (s * α))
        ≤ ∫ _α in (1 / (2 * s))..B, (1 / ((K : ℝ) * c_sin)) :=
          intervalIntegral.integral_mono_on (le_of_lt hlo_B)
            (hF_cont.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable _ _)
            (fun α hα => hfej_tail α
              (by rw [abs_of_nonneg (by linarith [hα.1, hδ_pos, hδ_lt_per])]; linarith [hα.1, hδ_lt_per])
              (by rw [abs_of_nonneg (by linarith [hα.1, hδ_pos, hδ_lt_per])]; exact hα.2))
      _ = (B - 1 / (2 * s)) * (1 / ((K : ℝ) * c_sin)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ B * (1 / ((K : ℝ) * c_sin)) :=
          mul_le_mul_of_nonneg_right (by
            have : 0 < 1 / (2 * s) := div_pos zero_lt_one (by linarith)
            linarith) (by positivity)
      _ = B / ((K : ℝ) * c_sin) := by ring
  have hsum_eq :
      (∫ α in (-B)..(-1 / (2 * s)), fejerCosineKernel K (s * α)) + 1 / s +
        (∫ α in (1 / (2 * s))..B, fejerCosineKernel K (s * α)) - 1 / s =
      (∫ α in (-B)..(-1 / (2 * s)), fejerCosineKernel K (s * α)) +
        (∫ α in (1 / (2 * s))..B, fejerCosineKernel K (s * α)) := by ring
  rw [hsum_eq, abs_of_nonneg (by linarith)]
  have h_two : B / ((K : ℝ) * c_sin) + B / ((K : ℝ) * c_sin) = 2 * B / ((K : ℝ) * c_sin) := by ring
  linarith

/-- **One-Period Fejér Cosine Sampling Concentration**:
for any `s > 0` and `B` strictly between `1 / (2 * s)` and `1 / s`, and any continuous `ψ` on
`[-B, B]`, `∫ α in (-B)..B, ψ α * fejerCosineKernel K (s * α) → ψ 0 / s` as `K → ∞`. -/
lemma tendsto_integral_mul_fejerCosineKernel
    {s B : ℝ} (hs : 0 < s) (hlo_B : 1 / (2 * s) < B) (hhi_B : B < 1 / s)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc (-B) B)) :
    Tendsto (fun K : ℕ => ∫ α in (-B)..B, ψ α * fejerCosineKernel K (s * α))
      atTop (nhds (ψ 0 / s)) := by
  have hB_pos : 0 < B := lt_trans (div_pos zero_lt_one (by linarith)) hlo_B
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-B) B := ⟨by linarith, by linarith⟩
  have hcont0 : ContinuousWithinAt ψ (Set.Icc (-B) B) 0 := hψ_cont 0 h0_mem
  rw [Metric.continuousWithinAt_iff] at hcont0
  obtain ⟨δ₀, hδ₀_pos, hδ₀_close⟩ := hcont0 (ε * s / 2) (by positivity)
  let δ : ℝ := min (δ₀ / 2) (1 / (4 * s))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (div_pos zero_lt_one (by linarith))
  have hδ_lt_per : δ < 1 / (2 * s) := by
    have : δ ≤ 1 / (4 * s) := min_le_right _ _
    have h4 : 1 / (4 * s) < 1 / (2 * s) :=
      div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith)
    linarith
  have hδ_lt_B : δ < B := lt_trans hδ_lt_per hlo_B
  have hε_close : ∀ α ∈ Set.Icc (-B) B, |α| ≤ δ → |ψ α - ψ 0| ≤ ε * s / 2 := by
    intro α hα hα_abs
    have hdist : dist α 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero]
      have : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
    have hd := hδ₀_close hα hdist
    rw [Real.dist_eq] at hd
    exact le_of_lt hd
  obtain ⟨α_max, hα_max_mem, hα_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -B ≤ B))
      ((hψ_cont.sub continuousOn_const).norm)
  let M : ℝ := ‖ψ α_max - ψ 0‖ + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ α ∈ Set.Icc (-B) B, |ψ α - ψ 0| ≤ M := by
    intro α hα
    have hle : ‖ψ α - ψ 0‖ ≤ ‖ψ α_max - ψ 0‖ := hα_max hα
    have hM_def : M = ‖ψ α_max - ψ 0‖ + 1 := rfl
    rw [Real.norm_eq_abs] at hle
    linarith
  obtain ⟨α_min, hα_min_mem, hα_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_of_lt hδ_lt_B))
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
  let c_sin : ℝ := Real.sin (Real.pi * s * α_min) ^ 2
  have hc_sin_pos : 0 < c_sin := by
    have h1 : 0 < Real.pi * s * α_min := by
      have : 0 < α_min := lt_of_lt_of_le hδ_pos hα_min_mem.1
      positivity
    have h2 : Real.pi * s * α_min < Real.pi := by
      have hsB : s * B < 1 := by linarith [(lt_div_iff₀ hs).mp hhi_B]
      have hle : α_min ≤ B := hα_min_mem.2
      have : s * α_min < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (le_of_lt hs)) hsB
      nlinarith [Real.pi_pos]
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hsin_sq_ge : ∀ α : ℝ, δ ≤ |α| → |α| ≤ B → c_sin ≤ Real.sin (Real.pi * (s * α)) ^ 2 := by
    intro α hlo hhi
    have heq_sq : Real.sin (Real.pi * (s * α)) ^ 2 = Real.sin (Real.pi * s * |α|) ^ 2 := by
      rcases le_total 0 α with hnn | hnp
      · rw [abs_of_nonneg hnn]; ring_nf
      · rw [abs_of_nonpos hnp]
        have : Real.pi * (s * α) = -(Real.pi * s * -α) := by ring
        rw [this, Real.sin_neg, neg_sq]
    rw [heq_sq]
    exact hα_min ⟨hlo, hhi⟩
  let tailConst : ℝ := (2 * B * M + 2 * B * (|ψ 0| + 1)) / c_sin
  have htail_pos : 0 < tailConst := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max 1 (2 * tailConst / ε))
  filter_upwards [eventually_ge_atTop K₀] with K hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK₀
    have hk0 : 1 < K₀ := by exact_mod_cast this
    omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail_lt : tailConst / (K : ℝ) < ε / 2 := by
    have hgt : 2 * tailConst / ε < (K : ℝ) := by
      have h1 : 2 * tailConst / ε < (K₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK₀
      have h2 : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hmul : 2 * tailConst < ε * (K : ℝ) := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    rw [div_lt_iff₀ hK_pos]
    linarith
  have hfej_tail : ∀ α : ℝ, δ ≤ |α| → |α| ≤ B →
      fejerCosineKernel K (s * α) ≤ 1 / ((K : ℝ) * c_sin) := by
    intro α hlo hhi
    have hsin_ge := hsin_sq_ge α hlo hhi
    have hid := fejerCosineKernel_mul_sin_sq hK1 (s * α)
    have hsin_le1 : Real.sin ((K : ℝ) * Real.pi * (s * α)) ^ 2 ≤ 1 := by
      have habs := Real.abs_sin_le_one ((K : ℝ) * Real.pi * (s * α))
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin ((K : ℝ) * Real.pi * (s * α)))]
    have hnn := fejerCosineKernel_nonneg hK1 (s * α)
    have hprod_le : (K : ℝ) * c_sin * fejerCosineKernel K (s * α) ≤ 1 := by
      calc (K : ℝ) * c_sin * fejerCosineKernel K (s * α)
          ≤ (K : ℝ) * Real.sin (Real.pi * (s * α)) ^ 2 * fejerCosineKernel K (s * α) := by nlinarith
        _ = Real.sin ((K : ℝ) * Real.pi * (s * α)) ^ 2 := hid
        _ ≤ 1 := hsin_le1
    exact (le_div_iff₀' (mul_pos hK_pos hc_sin_pos)).mpr hprod_le
  have hF_cont := continuous_fejerCosineKernel_mul K s
  have hψF_int : ∀ a b : ℝ, -B ≤ a → a ≤ b → b ≤ B →
      IntervalIntegrable (fun α : ℝ => (ψ α - ψ 0) * fejerCosineKernel K (s * α)) volume a b := by
    intro a b ha hab hb
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact ((hψ_cont.mono fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩).sub
      continuousOn_const).mul hF_cont.continuousOn
  have hlinear_split :
      (∫ α in (-B)..B, ψ α * fejerCosineKernel K (s * α)) -
        ψ 0 * (∫ α in (-B)..B, fejerCosineKernel K (s * α)) =
      ∫ α in (-B)..B, (ψ α - ψ 0) * fejerCosineKernel K (s * α) := by
    have h1 : IntervalIntegrable (fun α : ℝ => ψ α * fejerCosineKernel K (s * α)) volume (-B) B := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith : -B ≤ B)]
      exact hψ_cont.mul hF_cont.continuousOn
    have h2 : IntervalIntegrable (fun α : ℝ => ψ 0 * fejerCosineKernel K (s * α)) volume (-B) B :=
      (continuous_const.mul hF_cont).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun α _ => by ring
  have hsplit3 :
      (∫ α in (-B)..B, (ψ α - ψ 0) * fejerCosineKernel K (s * α)) =
        (∫ α in (-B)..(-δ), (ψ α - ψ 0) * fejerCosineKernel K (s * α)) +
        (∫ α in (-δ)..δ, (ψ α - ψ 0) * fejerCosineKernel K (s * α)) +
        (∫ α in δ..B, (ψ α - ψ 0) * fejerCosineKernel K (s * α)) := by
    have ha := (intervalIntegral.integral_add_adjacent_intervals
      (hψF_int (-B) (-δ) (le_refl _) (by linarith) (by linarith))
      (hψF_int (-δ) δ (by linarith) (by linarith) (by linarith))).symm
    have hb := (intervalIntegral.integral_add_adjacent_intervals
      (hψF_int (-B) δ (le_refl _) (by linarith) (by linarith))
      (hψF_int δ B (by linarith) (by linarith) (le_refl _))).symm
    linarith
  have hmid_bound := fejer_mid_bound hK1 hs hδ_pos hδ_lt_per hlo_B hψ_cont hε_close
    (hψF_int (-δ) δ (by linarith) (by linarith) (by linarith))
  have hleft_tail := fejer_tail_bound_left hK1 hK_pos hc_sin_pos hM_pos hδ_pos hδ_lt_B hM_bound
    hfej_tail (hψF_int (-B) (-δ) (le_refl _) (by linarith) (by linarith))
  have hright_tail := fejer_tail_bound_right hK1 hK_pos hc_sin_pos hM_pos hδ_pos hδ_lt_B hM_bound
    hfej_tail (hψF_int δ B (by linarith) (by linarith) (le_refl _))
  have hper_diff := fejer_period_diff_bound hK1 hs hK_pos hc_sin_pos hδ_pos hδ_lt_per hlo_B hfej_tail
  rw [Real.dist_eq]
  have htot_eq :
      (∫ α in (-B)..B, ψ α * fejerCosineKernel K (s * α)) - ψ 0 / s =
        (∫ α in (-B)..(-δ), (ψ α - ψ 0) * fejerCosineKernel K (s * α)) +
        (∫ α in (-δ)..δ, (ψ α - ψ 0) * fejerCosineKernel K (s * α)) +
        (∫ α in δ..B, (ψ α - ψ 0) * fejerCosineKernel K (s * α)) +
        ψ 0 * ((∫ α in (-B)..B, fejerCosineKernel K (s * α)) - 1 / s) := by
    have : ψ 0 / s = ψ 0 * (1 / s) := by ring
    linarith [hlinear_split, hsplit3, this]
  rw [htot_eq]
  have hψ0_err :
      |ψ 0 * ((∫ α in (-B)..B, fejerCosineKernel K (s * α)) - 1 / s)| ≤
        (|ψ 0| + 1) * (2 * B / ((K : ℝ) * c_sin)) := by
    rw [abs_mul]
    exact mul_le_mul (by linarith) hper_diff (abs_nonneg _) (by positivity)
  have htail_sum :
      B * M / ((K : ℝ) * c_sin) + B * M / ((K : ℝ) * c_sin) +
        (|ψ 0| + 1) * (2 * B / ((K : ℝ) * c_sin)) =
      tailConst / (K : ℝ) := by
    dsimp [tailConst]
    field_simp [ne_of_gt hK_pos, ne_of_gt hc_sin_pos]
    ring
  have habs_add : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
      _ ≤ |a + b| + |c| + |d| := by linarith [abs_add_le (a + b) c]
      _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]
  calc |(∫ α in (-B)..(-δ), (ψ α - ψ 0) * fejerCosineKernel K (s * α)) +
        (∫ α in (-δ)..δ, (ψ α - ψ 0) * fejerCosineKernel K (s * α)) +
        (∫ α in δ..B, (ψ α - ψ 0) * fejerCosineKernel K (s * α)) +
        ψ 0 * ((∫ α in (-B)..B, fejerCosineKernel K (s * α)) - 1 / s)|
      ≤ |∫ α in (-B)..(-δ), (ψ α - ψ 0) * fejerCosineKernel K (s * α)| +
        |∫ α in (-δ)..δ, (ψ α - ψ 0) * fejerCosineKernel K (s * α)| +
        |∫ α in δ..B, (ψ α - ψ 0) * fejerCosineKernel K (s * α)| +
        |ψ 0 * ((∫ α in (-B)..B, fejerCosineKernel K (s * α)) - 1 / s)| :=
        habs_add _ _ _ _
    _ ≤ B * M / ((K : ℝ) * c_sin) + ε / 2 + B * M / ((K : ℝ) * c_sin) +
        (|ψ 0| + 1) * (2 * B / ((K : ℝ) * c_sin)) := by
        linarith [hleft_tail, hmid_bound, hright_tail, hψ0_err]
    _ = ε / 2 + tailConst / (K : ℝ) := by linarith [htail_sum]
    _ < ε := by linarith [htail_lt]

/-- Exact expansion of `∫ α in (-B)..B, ψ α * fejerCosineKernel K (s * α)` in terms of the cosine
transform `Ψ u = ∫ α in (-B)..B, ψ α * cos(2 π α u)`. -/
lemma integral_mul_fejerCosineKernel_eq_transform_avg
    {B : ℝ} (hB : 0 ≤ B) {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc (-B) B))
    (s : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    let Ψ : ℝ → ℝ := fun u => ∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * u)
    (∫ α in (-B)..B, ψ α * fejerCosineKernel K (s * α)) =
      (∑ m ∈ Finset.range K,
        (Ψ 0 + 2 * ∑ j ∈ Finset.range m, Ψ (s * ((j + 1 : ℕ) : ℝ)))) / (K : ℝ) := by
  intro Ψ
  have hIdir : ∀ m : ℕ,
      (∫ α in (-B)..B, ψ α * dirichletCosineKernel m (s * α)) =
        Ψ 0 + 2 * ∑ j ∈ Finset.range m, Ψ (s * ((j + 1 : ℕ) : ℝ)) := by
    intro m
    have h1 : IntervalIntegrable ψ volume (-B) B := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le (by linarith : -B ≤ B)]
    have hterm_int : ∀ j : ℕ,
        IntervalIntegrable (fun α : ℝ => ψ α * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (s * α)))
          volume (-B) B := by
      intro j
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith : -B ≤ B)]
      exact hψ_cont.mul (by continuity : Continuous _).continuousOn
    have h2 : IntervalIntegrable
        (fun α : ℝ => 2 * ∑ j ∈ Finset.range m,
          ψ α * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (s * α))) volume (-B) B := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith : -B ≤ B)]
      exact continuousOn_const.mul (continuousOn_finsetSum (Finset.range m) fun j _ =>
        hψ_cont.mul (by continuity : Continuous _).continuousOn)
    have hexp :
        (∫ α in (-B)..B, ψ α * dirichletCosineKernel m (s * α)) =
          (∫ α in (-B)..B, ψ α) +
          ∫ α in (-B)..B, 2 * ∑ j ∈ Finset.range m,
            ψ α * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (s * α)) := by
      rw [← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun α _ => ?_
      unfold dirichletCosineKernel
      have hpull : ψ α * ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (s * α)) =
          ∑ j ∈ Finset.range m, ψ α * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (s * α)) :=
        Finset.mul_sum _ _ _
      linarith
    rw [hexp, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun j _ => hterm_int j)]
    have hΨ0 : (∫ α in (-B)..B, ψ α) = Ψ 0 := by
      dsimp [Ψ]; simp
    rw [hΨ0]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [Ψ]
    refine intervalIntegral.integral_congr fun α _ => ?_
    have : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (s * α) =
        2 * Real.pi * α * (s * ((j + 1 : ℕ) : ℝ)) := by ring
    rw [this]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew :
      (fun α : ℝ => ψ α * fejerCosineKernel K (s * α)) =
        fun α : ℝ => (1 / (K : ℝ)) * ∑ m ∈ Finset.range K, ψ α * dirichletCosineKernel m (s * α) := by
    funext α
    unfold fejerCosineKernel
    have hpull : ψ α * ∑ m ∈ Finset.range K, dirichletCosineKernel m (s * α) =
        ∑ m ∈ Finset.range K, ψ α * dirichletCosineKernel m (s * α) :=
      Finset.mul_sum _ _ _
    rw [← hpull]
    ring
  have hdir_int : ∀ m : ℕ,
      IntervalIntegrable (fun α : ℝ => ψ α * dirichletCosineKernel m (s * α)) volume (-B) B := by
    intro m
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith : -B ≤ B)]
    exact hψ_cont.mul (by unfold dirichletCosineKernel; continuity : Continuous _).continuousOn
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun m _ => hdir_int m)]
  simp_rw [hIdir]
  ring

/-- **Reusable Bandlimited Fejér Sampling Lower Bound**:
if `ψ` is continuous on `[-B, B]`, `s ∈ (1 / (2 B), 1 / B)`, and its cosine transform
`Ψ u = ∫ α in (-B)..B, ψ α * cos(2 π α u)` satisfies `0 ≤ Ψ (s * (j + 1))` for all `j : ℕ`, then
`s * Ψ 0 ≤ ψ 0`. -/
theorem bandlimited_fejer_sampling_lower_bound
    {B s : ℝ} (hB : 0 < B) (hs_lo : 1 / (2 * B) < s) (hs_hi : s < 1 / B)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc (-B) B))
    (hΨ_nonneg : ∀ j : ℕ,
      0 ≤ ∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * (s * ((j + 1 : ℕ) : ℝ)))) :
    s * (∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * 0)) ≤ ψ 0 := by
  have hs_pos : 0 < s := lt_trans (div_pos zero_lt_one (by linarith)) hs_lo
  have hlo_B : 1 / (2 * s) < B := by
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ (by linarith : 0 < 2 * B)).mp hs_lo
    linarith
  have hhi_B : B < 1 / s := by
    rw [lt_div_iff₀ hs_pos]
    have := (lt_div_iff₀ hB).mp hs_hi
    linarith
  have hlim := tendsto_integral_mul_fejerCosineKernel hs_pos hlo_B hhi_B hψ_cont
  let Ψ0 : ℝ := ∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * 0)
  have hge : ∀ᶠ K : ℕ in atTop, Ψ0 ≤ ∫ α in (-B)..B, ψ α * fejerCosineKernel K (s * α) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    rw [integral_mul_fejerCosineKernel_eq_transform_avg (le_of_lt hB) hψ_cont s hK]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hK_pos]
    have hconst : Ψ0 * (K : ℝ) = ∑ _m ∈ Finset.range K, Ψ0 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum fun m _ => ?_
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m,
        ∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * (s * ((j + 1 : ℕ) : ℝ))) :=
      Finset.sum_nonneg (fun j _ => hΨ_nonneg j)
    dsimp [Ψ0]
    linarith
  have hle_div : Ψ0 ≤ ψ 0 / s := ge_of_tendsto hlim hge
  have := (le_div_iff₀ hs_pos).mp hle_div
  linarith

/-- **Reusable Bandlimited Fejér Sampling Upper Bound**:
if `ψ` is continuous on `[-B, B]`, `s ∈ (1 / (2 B), 1 / B)`, and its cosine transform
`Ψ u = ∫ α in (-B)..B, ψ α * cos(2 π α u)` satisfies `Ψ (s * (j + 1)) ≤ 0` for all `j : ℕ`, then
`ψ 0 ≤ s * Ψ 0`. -/
theorem bandlimited_fejer_sampling_upper_bound
    {B s : ℝ} (hB : 0 < B) (hs_lo : 1 / (2 * B) < s) (hs_hi : s < 1 / B)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc (-B) B))
    (hΨ_nonpos : ∀ j : ℕ,
      (∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * (s * ((j + 1 : ℕ) : ℝ)))) ≤ 0) :
    ψ 0 ≤ s * (∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * 0)) := by
  have hneg_cont : ContinuousOn (fun x => -ψ x) (Set.Icc (-B) B) := hψ_cont.neg
  have hneg := bandlimited_fejer_sampling_lower_bound hB hs_lo hs_hi hneg_cont (fun j => by
    have hrew :
        (∫ α in (-B)..B, -ψ α * Real.cos (2 * Real.pi * α * (s * ((j + 1 : ℕ) : ℝ)))) =
          -(∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * (s * ((j + 1 : ℕ) : ℝ)))) := by
      simp_rw [neg_mul]
      exact intervalIntegral.integral_neg
    rw [hrew]
    linarith [hΨ_nonpos j])
  have hrew0 :
      (∫ α in (-B)..B, -ψ α * Real.cos (2 * Real.pi * α * 0)) =
        -(∫ α in (-B)..B, ψ α * Real.cos (2 * Real.pi * α * 0)) := by
    simp_rw [neg_mul]
    exact intervalIntegral.integral_neg
  rw [hrew0] at hneg
  linarith

/-- **Boas–Kac Spectral Peak Lower Bound (`1 ≤ gHat 0`)**:
for every continuous `gHat : ℝ → ℝ` on `[-1, 1]` whose cosine transform
`g = bandlimitedCosineKernel gHat` is pointwise non-negative on `ℝ` and normalized by `g 0 = 1`,
`1 ≤ gHat 0`. -/
theorem bandlimited_nonneg_peak_ge_one
    {gHat : ℝ → ℝ} (hcont : ContinuousOn gHat (Set.Icc (-1) 1))
    (hnonneg : ∀ u : ℝ, 0 ≤ bandlimitedCosineKernel gHat u)
    (hnorm : bandlimitedCosineKernel gHat 0 = 1) :
    1 ≤ gHat 0 := by
  by_contra hlt
  replace hlt : gHat 0 < 1 := lt_of_not_ge hlt
  let s : ℝ := max (3 / 4 : ℝ) ((gHat 0 + 1) / 2)
  have hs_lo : 1 / (2 * (1 : ℝ)) < s := by
    have : (3 / 4 : ℝ) ≤ s := le_max_left _ _
    linarith
  have hs_hi : s < 1 / (1 : ℝ) := by
    unfold s
    rw [max_lt_iff]
    exact ⟨by norm_num, by linarith⟩
  have hle := bandlimited_fejer_sampling_lower_bound zero_lt_one hs_lo hs_hi hcont
    (fun j => hnonneg (s * ((j + 1 : ℕ) : ℝ)))
  change s * bandlimitedCosineKernel gHat 0 ≤ gHat 0 at hle
  rw [hnorm, mul_one] at hle
  have : (gHat 0 + 1) / 2 ≤ s := le_max_right _ _
  linarith

/-- **Universal `9 / 8` Bandlimit Barrier for General Signed Spectra (`|gHat α| ≤ gHat 0`)**:
for every even continuous `gHat : ℝ → ℝ` on `[-1, 1]` satisfying `g(u) ≥ 0` on `ℝ`, `g(0) = 1`,
and the Fourier-inversion bound `|gHat α| ≤ gHat 0` on `[0, 1]`,
`bandlimitedSimpleZeroFunctional gHat ≥ 9 / 8` (and hence `2 - B(gHat) ≤ 7 / 8 < 1`). -/
theorem bandlimited_montgomery_functional_ge_nine_eighths
    {gHat : ℝ → ℝ} (hcont : ContinuousOn gHat (Set.Icc (-1) 1))
    (heven : ∀ α : ℝ, gHat (-α) = gHat α)
    (hnonneg : ∀ u : ℝ, 0 ≤ bandlimitedCosineKernel gHat u)
    (hnorm : bandlimitedCosineKernel gHat 0 = 1)
    (hbound : ∀ α ∈ Set.Icc (0 : ℝ) 1, |gHat α| ≤ gHat 0) :
    (9 / 8 : ℝ) ≤ bandlimitedSimpleZeroFunctional gHat ∧
      2 - bandlimitedSimpleZeroFunctional gHat ≤ 7 / 8 := by
  have hM_ge : 1 ≤ gHat 0 := bandlimited_nonneg_peak_ge_one hcont hnonneg hnorm
  let M : ℝ := gHat 0
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let c : ℝ := 1 / 2 + 1 / (4 * M)
  have hc_lo : 0 ≤ c := by dsimp [c]; positivity
  have hc_hi : c ≤ 1 := by
    dsimp [c]
    have : 1 / (4 * M) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  -- Half-interval integral ∫_0^1 gHat α = 1 / 2
  have hcont_pos : ContinuousOn gHat (Set.Icc 0 1) :=
    hcont.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  have hhalf_norm : (∫ α in (0 : ℝ)..1, gHat α) = 1 / 2 := by
    have h1 : bandlimitedCosineKernel gHat 0 = ∫ α in (-1 : ℝ)..1, gHat α := by
      unfold bandlimitedCosineKernel; simp
    have hi_l : IntervalIntegrable gHat volume (-1) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    have hi_r : IntervalIntegrable gHat volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hcont_pos
    have hsp := (intervalIntegral.integral_add_adjacent_intervals hi_l hi_r).symm
    have hsym : (∫ α in (-1 : ℝ)..0, gHat α) = ∫ α in (0 : ℝ)..1, gHat α := by
      have hcomp := intervalIntegral.integral_comp_neg gHat (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [neg_zero, heven] at hcomp
      exact hcomp.symm
    linarith [hnorm, h1, hsp, hsym]
  -- Neyman–Pearson bathtub lower bound on ∫_0^1 (α - c) gHat α
  let npWeight : ℝ → ℝ := fun α => if α ≤ c then M * (α - c) else -M * (α - c)
  have hpt_np : ∀ α ∈ Set.Icc (0 : ℝ) 1, npWeight α ≤ (α - c) * gHat α := by
    intro α hα
    obtain ⟨h_lo, h_hi⟩ := abs_le.mp (hbound α hα)
    dsimp [npWeight]
    by_cases hle : α ≤ c
    · rw [ite_true_local hle]
      nlinarith
    · rw [ite_false_local hle]
      nlinarith
  have hi_ghat_sub : IntervalIntegrable (fun α : ℝ => (α - c) * gHat α) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((continuousOn_id.sub continuousOn_const).mul hcont_pos)
  have hi_l_np : IntervalIntegrable (fun α : ℝ => (α - c) * gHat α) volume 0 c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hc_lo]
    exact ((continuousOn_id.sub continuousOn_const).mul
      (hcont_pos.mono fun x hx => ⟨hx.1, hx.2.trans hc_hi⟩))
  have hi_r_np : IntervalIntegrable (fun α : ℝ => (α - c) * gHat α) volume c 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hc_hi]
    exact ((continuousOn_id.sub continuousOn_const).mul
      (hcont_pos.mono fun x hx => ⟨hc_lo.trans hx.1, hx.2⟩))
  have h_l_ge :
      -M * c ^ 2 / 2 ≤ ∫ α in (0 : ℝ)..c, (α - c) * gHat α := by
    have hmono :
        (∫ α in (0 : ℝ)..c, M * (α - c)) ≤ ∫ α in (0 : ℝ)..c, (α - c) * gHat α :=
      intervalIntegral.integral_mono_on hc_lo
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        hi_l_np
        (fun α hα => by
          have := hpt_np α ⟨hα.1, hα.2.trans hc_hi⟩
          dsimp [npWeight] at this
          rwa [ite_true_local hα.2] at this)
    let F_l : ℝ → ℝ := fun α => M * (α ^ 2 / 2 - c * α)
    have hd_l : ∀ α ∈ Set.uIcc (0 : ℝ) c, HasDerivAt F_l (M * (α - c)) α := by
      intro α _
      convert (((hasDerivAt_pow 2 α).div_const 2).sub
        ((hasDerivAt_id' α).const_mul c)).const_mul M using 1
      ring
    have hev_l : (∫ α in (0 : ℝ)..c, M * (α - c)) = -M * c ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_l
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
      dsimp [F_l]; ring
    linarith
  have h_r_ge :
      -M * (1 - c) ^ 2 / 2 ≤ ∫ α in c..1, (α - c) * gHat α := by
    have hmono :
        (∫ α in c..1, -M * (α - c)) ≤ ∫ α in c..1, (α - c) * gHat α :=
      intervalIntegral.integral_mono_on hc_hi
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        hi_r_np
        (fun α hα => by
          obtain ⟨h_lo, _⟩ := abs_le.mp (hbound α ⟨hc_lo.trans hα.1, hα.2⟩)
          nlinarith [hα.1])
    let F_r : ℝ → ℝ := fun α => -M * (α ^ 2 / 2 - c * α)
    have hd_r : ∀ α ∈ Set.uIcc c 1, HasDerivAt F_r (-M * (α - c)) α := by
      intro α _
      convert (((hasDerivAt_pow 2 α).div_const 2).sub
        ((hasDerivAt_id' α).const_mul c)).const_mul (-M) using 1
      ring
    have hev_r : (∫ α in c..1, -M * (α - c)) = -M * (1 - c) ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_r
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
      dsimp [F_r]; ring
    linarith
  have hcomb_np :
      -M * c ^ 2 / 2 - M * (1 - c) ^ 2 / 2 ≤ ∫ α in (0 : ℝ)..1, (α - c) * gHat α := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals hi_l_np hi_r_np).symm
    linarith
  -- Expand ∫_0^1 (α - c) gHat α = ∫_0^1 α gHat α - c * (1 / 2)
  have hi_ag : IntervalIntegrable (fun α : ℝ => α * gHat α) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_id.mul hcont_pos
  have hi_cg : IntervalIntegrable (fun α : ℝ => c * gHat α) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_const.mul hcont_pos
  have hexp_np :
      (∫ α in (0 : ℝ)..1, (α - c) * gHat α) =
        (∫ α in (0 : ℝ)..1, α * gHat α) - c / 2 := by
    have hsub :
        (∫ α in (0 : ℝ)..1, (α - c) * gHat α) =
          (∫ α in (0 : ℝ)..1, α * gHat α) - ∫ α in (0 : ℝ)..1, c * gHat α := by
      rw [← intervalIntegral.integral_sub hi_ag hi_cg]
      exact intervalIntegral.integral_congr fun α _ => by ring
    rw [hsub, intervalIntegral.integral_const_mul, hhalf_norm]
    ring
  -- Connect ∫_{-1}^1 |α| gHat α = 2 * ∫_0^1 α gHat α
  have hfull_abs :
      (∫ α in (-1 : ℝ)..1, |α| * gHat α) = 2 * ∫ α in (0 : ℝ)..1, α * gHat α := by
    have hi_abs_l : IntervalIntegrable (fun α : ℝ => |α| * gHat α) volume (-1) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact continuous_abs.continuousOn.mul (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    have hi_abs_r : IntervalIntegrable (fun α : ℝ => |α| * gHat α) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact continuous_abs.continuousOn.mul hcont_pos
    have hsp := (intervalIntegral.integral_add_adjacent_intervals hi_abs_l hi_abs_r).symm
    have hsym :
        (∫ α in (-1 : ℝ)..0, |α| * gHat α) = ∫ α in (0 : ℝ)..1, |α| * gHat α := by
      have hcomp := intervalIntegral.integral_comp_neg (fun α : ℝ => |α| * gHat α)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [neg_zero, abs_neg, heven] at hcomp
      exact hcomp.symm
    have hpos :
        (∫ α in (0 : ℝ)..1, |α| * gHat α) = ∫ α in (0 : ℝ)..1, α * gHat α := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      rw [abs_of_nonneg hα.1]
    linarith [hsp, hsym, hpos]
  have hfunc_ge :
      1 / 2 + M / 2 + 1 / (8 * M) ≤ bandlimitedSimpleZeroFunctional gHat := by
    unfold bandlimitedSimpleZeroFunctional
    rw [hfull_abs]
    have halg :
        M + 2 * (c / 2 - M * c ^ 2 / 2 - M * (1 - c) ^ 2 / 2) =
          1 / 2 + M / 2 + 1 / (8 * M) := by
      dsimp [c]
      field_simp [ne_of_gt hM_pos]
      ring
    change M + 2 * ∫ α in (0 : ℝ)..1, α * gHat α ≥ _
    linarith [hcomb_np, hexp_np, halg]
  have hnine_eighths : (9 / 8 : ℝ) ≤ 1 / 2 + M / 2 + 1 / (8 * M) := by
    have hdiff :
        1 / 2 + M / 2 + 1 / (8 * M) - 9 / 8 = (M - 1) * (4 * M - 1) / (8 * M) := by
      field_simp [ne_of_gt hM_pos]
      ring
    have hnum_nn : 0 ≤ (M - 1) * (4 * M - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hquo_nn : 0 ≤ (M - 1) * (4 * M - 1) / (8 * M) :=
      div_nonneg hnum_nn (by positivity)
    linarith
  exact ⟨le_trans hnine_eighths hfunc_ge, by linarith⟩

/-- **Universal `5 / 4` Bandlimit Barrier for Non-Negative Spectra (`0 ≤ gHat α ≤ gHat 0`)**:
if additionally `0 ≤ gHat α` on `[0, 1]`, then
`bandlimitedSimpleZeroFunctional gHat ≥ 5 / 4` (and hence `2 - B(gHat) ≤ 3 / 4 < 1`). -/
theorem bandlimited_nonneg_spectrum_functional_ge_five_fourths
    {gHat : ℝ → ℝ} (hcont : ContinuousOn gHat (Set.Icc (-1) 1))
    (heven : ∀ α : ℝ, gHat (-α) = gHat α)
    (hnonneg : ∀ u : ℝ, 0 ≤ bandlimitedCosineKernel gHat u)
    (hnorm : bandlimitedCosineKernel gHat 0 = 1)
    (hspec_lo : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gHat α)
    (hspec_hi : ∀ α ∈ Set.Icc (0 : ℝ) 1, gHat α ≤ gHat 0) :
    (5 / 4 : ℝ) ≤ bandlimitedSimpleZeroFunctional gHat ∧
      2 - bandlimitedSimpleZeroFunctional gHat ≤ 3 / 4 := by
  have hM_ge : 1 ≤ gHat 0 := bandlimited_nonneg_peak_ge_one hcont hnonneg hnorm
  let M : ℝ := gHat 0
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let c : ℝ := 1 / (2 * M)
  have hc_lo : 0 ≤ c := by dsimp [c]; positivity
  have hc_hi : c ≤ 1 := by
    dsimp [c]
    have : 1 / (2 * M) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hcont_pos : ContinuousOn gHat (Set.Icc 0 1) :=
    hcont.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  have hhalf_norm : (∫ α in (0 : ℝ)..1, gHat α) = 1 / 2 := by
    have h1 : bandlimitedCosineKernel gHat 0 = ∫ α in (-1 : ℝ)..1, gHat α := by
      unfold bandlimitedCosineKernel; simp
    have hi_l : IntervalIntegrable gHat volume (-1) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    have hi_r : IntervalIntegrable gHat volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hcont_pos
    have hsp := (intervalIntegral.integral_add_adjacent_intervals hi_l hi_r).symm
    have hsym : (∫ α in (-1 : ℝ)..0, gHat α) = ∫ α in (0 : ℝ)..1, gHat α := by
      have hcomp := intervalIntegral.integral_comp_neg gHat (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [neg_zero, heven] at hcomp
      exact hcomp.symm
    linarith [hnorm, h1, hsp, hsym]
  -- Pointwise: on [0, c], (α - c) * gHat α ≥ M * (α - c); on [c, 1], (α - c) * gHat α ≥ 0!
  have hi_l_np : IntervalIntegrable (fun α : ℝ => (α - c) * gHat α) volume 0 c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hc_lo]
    exact ((continuousOn_id.sub continuousOn_const).mul
      (hcont_pos.mono fun x hx => ⟨hx.1, hx.2.trans hc_hi⟩))
  have hi_r_np : IntervalIntegrable (fun α : ℝ => (α - c) * gHat α) volume c 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hc_hi]
    exact ((continuousOn_id.sub continuousOn_const).mul
      (hcont_pos.mono fun x hx => ⟨hc_lo.trans hx.1, hx.2⟩))
  have h_l_ge : -M * c ^ 2 / 2 ≤ ∫ α in (0 : ℝ)..c, (α - c) * gHat α := by
    have hmono :
        (∫ α in (0 : ℝ)..c, M * (α - c)) ≤ ∫ α in (0 : ℝ)..c, (α - c) * gHat α :=
      intervalIntegral.integral_mono_on hc_lo
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        hi_l_np
        (fun α hα => by
          have hhi := hspec_hi α ⟨hα.1, hα.2.trans hc_hi⟩
          nlinarith [hα.2])
    let F_l : ℝ → ℝ := fun α => M * (α ^ 2 / 2 - c * α)
    have hd_l : ∀ α ∈ Set.uIcc (0 : ℝ) c, HasDerivAt F_l (M * (α - c)) α := by
      intro α _
      convert (((hasDerivAt_pow 2 α).div_const 2).sub
        ((hasDerivAt_id' α).const_mul c)).const_mul M using 1
      ring
    have hev_l : (∫ α in (0 : ℝ)..c, M * (α - c)) = -M * c ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_l
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
      dsimp [F_l]; ring
    linarith
  have h_r_ge : 0 ≤ ∫ α in c..1, (α - c) * gHat α :=
    intervalIntegral.integral_nonneg hc_hi fun α hα =>
      mul_nonneg (by linarith [hα.1]) (hspec_lo α ⟨hc_lo.trans hα.1, hα.2⟩)
  have hi_ag : IntervalIntegrable (fun α : ℝ => α * gHat α) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_id.mul hcont_pos
  have hi_cg : IntervalIntegrable (fun α : ℝ => c * gHat α) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_const.mul hcont_pos
  have hexp_np :
      (∫ α in (0 : ℝ)..1, (α - c) * gHat α) =
        (∫ α in (0 : ℝ)..1, α * gHat α) - c / 2 := by
    have hsub :
        (∫ α in (0 : ℝ)..1, (α - c) * gHat α) =
          (∫ α in (0 : ℝ)..1, α * gHat α) - ∫ α in (0 : ℝ)..1, c * gHat α := by
      rw [← intervalIntegral.integral_sub hi_ag hi_cg]
      exact intervalIntegral.integral_congr fun α _ => by ring
    rw [hsub, intervalIntegral.integral_const_mul, hhalf_norm]
    ring
  have hsp_np := (intervalIntegral.integral_add_adjacent_intervals hi_l_np hi_r_np).symm
  have hfull_abs :
      (∫ α in (-1 : ℝ)..1, |α| * gHat α) = 2 * ∫ α in (0 : ℝ)..1, α * gHat α := by
    have hi_abs_l : IntervalIntegrable (fun α : ℝ => |α| * gHat α) volume (-1) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact continuous_abs.continuousOn.mul (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    have hi_abs_r : IntervalIntegrable (fun α : ℝ => |α| * gHat α) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact continuous_abs.continuousOn.mul hcont_pos
    have hsp := (intervalIntegral.integral_add_adjacent_intervals hi_abs_l hi_abs_r).symm
    have hsym :
        (∫ α in (-1 : ℝ)..0, |α| * gHat α) = ∫ α in (0 : ℝ)..1, |α| * gHat α := by
      have hcomp := intervalIntegral.integral_comp_neg (fun α : ℝ => |α| * gHat α)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [neg_zero, abs_neg, heven] at hcomp
      exact hcomp.symm
    have hpos :
        (∫ α in (0 : ℝ)..1, |α| * gHat α) = ∫ α in (0 : ℝ)..1, α * gHat α := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      rw [abs_of_nonneg hα.1]
    linarith [hsp, hsym, hpos]
  have hfunc_ge : M + 1 / (4 * M) ≤ bandlimitedSimpleZeroFunctional gHat := by
    unfold bandlimitedSimpleZeroFunctional
    rw [hfull_abs]
    have halg : M + 2 * (c / 2 - M * c ^ 2 / 2) = M + 1 / (4 * M) := by
      dsimp [c]
      field_simp [ne_of_gt hM_pos]
      ring
    change M + 2 * ∫ α in (0 : ℝ)..1, α * gHat α ≥ _
    linarith [h_l_ge, h_r_ge, hsp_np, hexp_np, halg]
  have hfive_fourths : (5 / 4 : ℝ) ≤ M + 1 / (4 * M) := by
    have hdiff : M + 1 / (4 * M) - 5 / 4 = (M - 1) * (4 * M - 1) / (4 * M) := by
      field_simp [ne_of_gt hM_pos]
      ring
    have hquo_nn : 0 ≤ (M - 1) * (4 * M - 1) / (4 * M) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  exact ⟨le_trans hfive_fourths hfunc_ge, by linarith⟩

end FejerSamplingAndUniversalBandlimitBarriers

end

end TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers
