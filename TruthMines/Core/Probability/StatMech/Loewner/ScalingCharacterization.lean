module

public import TruthMines.Core.Probability.StatMech.Loewner.WienerMeasure
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Brownian motion is characterized by scaling and stationary independent increments

Let `μ` be a probability measure on `C(ℝ≥0, ℝ)` which is invariant under Brownian scaling
`U ↦ a U (· / a ^ 2)` for all `a > 0`, and such that for all `s` the path `U (s + ·) - U s` has the
law `μ` and, for `s > 0`, is independent of `U` up to time `s`. Then `μ` is the law of `√κ B` for a
Brownian motion `B` and some `κ ≥ 0` (`exists_eq_map_wienerMeasure`).

Let `φ` be the characteristic function of `U 1`. The hypotheses give `φ (√n x) = φ x ^ n`, hence
`n (1 - |φ (1 / √n)| ^ 2)` is bounded. By Fatou's lemma `U 1` is square-integrable
(`memLp_two_of_charFun_bound`). Its mean `m` satisfies `√2 m = 2 m`, so `m = 0`, and then the
central limit theorem shows that `φ` is Gaussian. No drift appears, because it does not have the
Brownian scaling.

Reference: O. Schramm, *Scaling limits of loop-erased random walks and uniform spanning trees*,
Israel J. Math. 118 (2000) 221–288, where this step is used for the driving function.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ## Square-integrability from the characteristic function -/

private theorem tendsto_mul_one_sub_cos (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.cos ((√n)⁻¹ * z))) atTop (𝓝 (z ^ 2 / 2)) := by
  have hsq (n : ℕ) : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have h0 : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * z) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const z
  have h1 : ∀ᶠ n : ℕ in atTop, |(√(n : ℝ))⁻¹ * z| ≤ 1 := by
    filter_upwards [(Metric.tendsto_nhds.1 h0) 1 one_pos] with n hn
    rw [Real.dist_0_eq_abs] at hn
    exact hn.le
  have h2 : Tendsto (fun n : ℕ ↦ z ^ 4 * (5 / 96) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (z ^ 4 * (5 / 96))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h3 := Real.cos_bound hn
  have h4 : (n : ℝ) * (1 - Real.cos ((√n)⁻¹ * z)) - z ^ 2 / 2 =
      -(n * (Real.cos ((√n)⁻¹ * z) - (1 - ((√n)⁻¹ * z) ^ 2 / 2))) := by
    have : ((√(n : ℝ))⁻¹ * z) ^ 2 = z ^ 2 / n := by rw [mul_pow, inv_pow, hsq]; ring
    rw [this]
    field_simp
    ring
  have h5 : |(√(n : ℝ))⁻¹ * z| ^ 4 = z ^ 4 / n ^ 2 := by
    rw [pow_abs, abs_of_nonneg (by positivity), mul_pow, inv_pow,
      show (√(n : ℝ)) ^ 4 = ((√(n : ℝ)) ^ 2) ^ 2 by ring, hsq]
    ring
  rw [h4, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn0']
  calc (n : ℝ) * |Real.cos ((√n)⁻¹ * z) - (1 - ((√n)⁻¹ * z) ^ 2 / 2)|
      ≤ n * (z ^ 4 / n ^ 2 * (5 / 96)) := by
        rw [← h5]
        gcongr
    _ = z ^ 4 * (5 / 96) * (n : ℝ)⁻¹ := by field_simp

/-- `E cos (u (X - X')) = |φ u| ^ 2` for independent `X` and `X'` with the characteristic function
`φ`. -/
private theorem integral_cos_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℝ) :
    ∫ p : ℝ × ℝ, Real.cos (u * (p.1 - p.2)) ∂(ν.prod ν) = ‖charFun ν u‖ ^ 2 := by
  have h1 : ∫ p : ℝ × ℝ,
      Complex.exp (u * p.1 * Complex.I) * Complex.exp ((-u : ℝ) * p.2 * Complex.I) ∂(ν.prod ν) =
        charFun ν u * charFun ν (-u) := by
    rw [integral_prod_mul (fun x : ℝ ↦ Complex.exp (u * x * Complex.I))
      (fun x : ℝ ↦ Complex.exp ((-u : ℝ) * x * Complex.I)), charFun_apply_real, charFun_apply_real]
  have hint : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (u * p.1 * Complex.I) *
      Complex.exp ((-u : ℝ) * p.2 * Complex.I)) (ν.prod ν) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [charFun_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re hint] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [RCLike.re_eq_complex_re]
  rw [← Complex.exp_add, show (u : ℂ) * p.1 * Complex.I + (-u : ℝ) * p.2 * Complex.I =
    ((u * (p.1 - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- If `n (1 - |φ (1 / √n)| ^ 2)` is bounded for the characteristic function `φ` of a probability
measure on the real line, then the measure has a finite second moment. -/
theorem memLp_two_of_charFun_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] {C : ℝ}
    (hC : ∀ n : ℕ, n * (1 - ‖charFun ν (√n)⁻¹‖ ^ 2) ≤ C) : MemLp id 2 ν := by
  have h1 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 2 / 2) ∂(ν.prod ν) ≤ ENNReal.ofReal C := by
    calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 2 / 2) ∂(ν.prod ν)
        = ∫⁻ p : ℝ × ℝ, liminf (fun n : ℕ ↦
            ENNReal.ofReal (n * (1 - Real.cos ((√n)⁻¹ * (p.1 - p.2))))) atTop ∂(ν.prod ν) := by
          refine lintegral_congr fun p ↦ Eq.symm ?_
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            (tendsto_mul_one_sub_cos (p.1 - p.2))).liminf_eq
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ p : ℝ × ℝ,
            ENNReal.ofReal (n * (1 - Real.cos ((√n)⁻¹ * (p.1 - p.2)))) ∂(ν.prod ν)) atTop :=
          lintegral_liminf_le fun n ↦ by fun_prop
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal C) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          have hcos : Integrable (fun p : ℝ × ℝ ↦ Real.cos ((√n)⁻¹ * (p.1 - p.2))) (ν.prod ν) :=
            Integrable.of_bound (C := 1) (by fun_prop)
              (Eventually.of_forall fun p ↦ Real.abs_cos_le_one _)
          have hint : Integrable (fun p : ℝ × ℝ ↦
              (n : ℝ) * (1 - Real.cos ((√n)⁻¹ * (p.1 - p.2)))) (ν.prod ν) :=
            ((integrable_const 1).sub hcos).const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun p ↦
              mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 (Real.cos_le_one _))),
            integral_const_mul, integral_sub (integrable_const 1) hcos, integral_cos_sub]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa using hC n
      _ = ENNReal.ofReal C := by simp
  rw [lintegral_prod _ (by fun_prop)] at h1
  have h2 : Measurable fun x : ℝ ↦ ∫⁻ y, ENNReal.ofReal ((x - y) ^ 2 / 2) ∂ν :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) ^ 2 / 2))
      (by fun_prop)
  obtain ⟨x, hx⟩ := (ae_lt_top h2 (h1.trans_lt ENNReal.ofReal_lt_top).ne).exists
  have h3 : MemLp (fun y ↦ x - y) 2 ν := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦ sq_nonneg _)]
    have h4 (y : ℝ) : ENNReal.ofReal ((x - y) ^ 2) = 2 * ENNReal.ofReal ((x - y) ^ 2 / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    simp_rw [h4]
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top (by simp) hx
  have h5 := (memLp_const x).sub h3
  refine h5.ae_eq (Eventually.of_forall fun y ↦ ?_)
  simp

/-- A probability measure on the real line whose characteristic function satisfies
`φ (√n x) = φ x ^ n` and which has mean zero as soon as it is square-integrable is a centred
Gaussian measure. -/
theorem exists_eq_gaussianReal (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hpow : ∀ (n : ℕ) (x : ℝ), charFun ν (√n * x) = charFun ν x ^ n)
    (hmean : MemLp id 2 ν → ∫ x, x ∂ν = 0) : ∃ κ : ℝ≥0, ν = gaussianReal 0 κ := by
  have hpow' (n : ℕ) (hn : n ≠ 0) (x : ℝ) : charFun ν ((√n)⁻¹ * x) ^ n = charFun ν x := by
    rw [← hpow, mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.2 (by positivity))]
  have hcont : Tendsto (fun n : ℕ ↦ charFun ν ((√n)⁻¹ * 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * 1) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using ((continuous_charFun (μ := ν)).tendsto 0).comp h1
  have hne : charFun ν 1 ≠ 0 := by
    obtain ⟨n, hn, hn0⟩ := ((hcont.eventually_ne one_ne_zero).and (eventually_ne_atTop 0)).exists
    rw [← hpow' n hn0]
    exact pow_ne_zero n hn
  have hL2 : MemLp id 2 ν := by
    refine memLp_two_of_charFun_bound ν (C := -2 * Real.log ‖charFun ν 1‖) fun n ↦ ?_
    have hlog : Real.log ‖charFun ν 1‖ ≤ 0 :=
      Real.log_nonpos (norm_nonneg _) (norm_charFun_le_one _)
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul]
      linarith
    have h1 := hpow' n hn 1
    rw [mul_one] at h1
    have h2 : 0 < ‖charFun ν (√n)⁻¹‖ := by
      refine norm_pos_iff.2 fun h ↦ hne ?_
      rw [← h1, h, zero_pow hn]
    rw [← h1, norm_pow, Real.log_pow]
    have h3 := Real.log_le_sub_one_of_pos (pow_pos h2 2)
    rw [Real.log_pow] at h3
    push_cast at h3
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hm := hmean hL2
  set v := ∫ x, x ^ 2 ∂ν with hv
  have hv0 : 0 ≤ v := integral_nonneg fun x ↦ sq_nonneg x
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) ν := hL2.integrable_sq
  rcases hv0.eq_or_lt with h0 | h0
  · refine ⟨0, ?_⟩
    have h1 : (fun x : ℝ ↦ x ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg x) hint).1 h0.symm
    have h2 : id =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h1] with x hx
      simpa using hx
    rw [gaussianReal_zero_var, ← Measure.map_id (μ := ν), Measure.map_congr h2]
    simp
  · refine ⟨v.toNNReal, Measure.ext_of_charFun (funext fun x ↦ ?_)⟩
    have hs : √v ≠ 0 := Real.sqrt_ne_zero'.2 h0
    have h1 := tendsto_charFun_inv_sqrt_mul_pow (P := ν) (X := fun y ↦ (√v)⁻¹ * y)
      (by fun_prop) (by rw [integral_const_mul, hm, mul_zero])
      (by
        simp only [Pi.pow_apply, mul_pow]
        rw [integral_const_mul, ← hv, inv_pow, Real.sq_sqrt hv0, inv_mul_cancel₀ h0.ne']) (√v * x)
    have h2 : Tendsto (fun n : ℕ ↦
        charFun (ν.map fun y ↦ (√v)⁻¹ * y) ((√n)⁻¹ * (√v * x)) ^ n) atTop (𝓝 (charFun ν x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have h3 := charFun_map_mul (μ := ν) (√v)⁻¹ ((√n)⁻¹ * (√v * x))
      rw [h3, ← hpow' n hn x]
      congr 2
      field_simp
    rw [tendsto_nhds_unique h2 h1, charFun_gaussianReal]
    congr 1
    push_cast
    have h3 : ((√v : ℝ) : ℂ) ^ 2 = v := by exact_mod_cast Real.sq_sqrt hv0
    rw [mul_pow, h3, Real.coe_toNNReal v hv0]
    simp only [mul_zero, zero_mul, zero_sub]
    ring

/-! ## Independence of a sequence from independence of the past -/

/-- Random variables `D 0, D 1, …` are independent if for every `i` the variable `D i` is
independent of a `σ`-algebra for which all `D j` with `j < i` are measurable. -/
theorem iIndepFun_of_indep_past {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ} {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ i j, j < i → Measurable[m i] (D j))
    (hind : ∀ i, Indep (m i) (MeasurableSpace.comap (D i) inferInstance) P) : iIndepFun D P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hS ih =>
    intro hsets
    have hi : i ∉ S := fun h ↦ (hS i h).false
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih fun j hj ↦
      hsets j (Finset.mem_insert_of_mem hj), Set.inter_comm, mul_comm]
    refine (Indep_iff _ _ _).1 (hind i) _ _ ?_ ⟨_, hsets i (Finset.mem_insert_self _ _), rfl⟩
    exact @Finset.measurableSet_biInter _ _ (m i) _ S fun j hj ↦
      hm i j (hS j hj) (hsets j (Finset.mem_insert_of_mem hj))

/-! ## The characterization -/

/-- **Characterization of Brownian motion by its scaling**: a probability measure on the space of
continuous paths which is invariant under Brownian scaling by all `a > 0`, and for which the
increments after each time `s` have the same law as the path and are independent of the path up to
time `s`, is the law of `√κ B` for a Brownian motion `B` and some `κ ≥ 0`. The independence is
assumed for `s > 0` only; for `s = 0` it follows, since the other hypotheses imply that the path
starts at `0`. -/
theorem exists_eq_map_wienerMeasure (μ : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure μ]
    (hscale : ∀ a : ℝ≥0, 0 < a → μ.map (scalePath a) = μ)
    (hshift : ∀ s, μ.map (shiftPath s) = μ)
    (hind : ∀ s, 0 < s → IndepFun (stopPath s) (shiftPath s) μ) :
    ∃ κ : ℝ≥0, μ = wienerMeasure.map fun B ↦ √(κ : ℝ) • B := by
  have hev (t : ℝ≥0) : Measurable fun f : C(ℝ≥0, ℝ) ↦ f t := ContinuousMap.measurable_eval t
  -- the path starts at `0`
  have h0 : ∀ᵐ f ∂μ, f 0 = 0 := by
    rw [← hshift 0, ae_map_iff (measurable_shiftPath 0).aemeasurable
      (measurableSet_eq_fun (hev 0) measurable_const)]
    simp
  have hind' (s : ℝ≥0) : IndepFun (stopPath s) (shiftPath s) μ := by
    rcases eq_or_ne s 0 with rfl | hs
    · refine (indepFun_const_left (0 : C(ℝ≥0, ℝ)) (shiftPath 0)).congr ?_ .rfl
      filter_upwards [h0] with f hf
      ext t
      simp [hf]
    · exact hind s (pos_iff_ne_zero.2 hs)
  set ν := μ.map fun f ↦ f 1 with hν
  have : IsProbabilityMeasure ν := by
    rw [hν, Measure.isProbabilityMeasure_map_iff (hev 1).aemeasurable]
    infer_instance
  -- the law at time `t`
  have hlaw (t : ℝ≥0) : μ.map (fun f ↦ f t) = ν.map (√(t : ℝ) * ·) := by
    rw [hν, Measure.map_map (by fun_prop) (hev 1)]
    rcases eq_or_ne t 0 with rfl | ht
    · refine Measure.map_congr ?_
      filter_upwards [h0] with f hf
      simp [hf]
    · conv_lhs => rw [← hscale (NNReal.sqrt t) (NNReal.sqrt_pos.2 (pos_iff_ne_zero.2 ht)),
        Measure.map_map (hev t) (measurable_scalePath _)]
      congr 1
      ext f
      simp [NNReal.sq_sqrt, div_self ht]
  have hinc (s t : ℝ≥0) : μ.map (fun f ↦ f (s + t) - f s) = μ.map fun f ↦ f t := by
    conv_rhs => rw [← hshift s, Measure.map_map (hev t) (measurable_shiftPath s)]
    rfl
  have hindep (s t : ℝ≥0) : IndepFun (fun f : C(ℝ≥0, ℝ) ↦ f s) (fun f ↦ f (s + t) - f s) μ := by
    have h1 := (hind' s).comp (hev s) (hev t)
    simpa [Function.comp_def] using h1
  have hchar (t : ℝ≥0) (x : ℝ) : charFun (μ.map fun f ↦ f t) x = charFun ν (√(t : ℝ) * x) := by
    rw [hlaw, charFun_map_mul]
  have hpow (n : ℕ) (x : ℝ) : charFun ν (√n * x) = charFun ν x ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (hindep n 1).charFun_map_fun_add_eq_mul (hev _).aemeasurable
        (show Measurable fun f : C(ℝ≥0, ℝ) ↦ f (n + 1) - f n from
          (hev _).sub (hev _)).aemeasurable
      have h2 := congrFun h1 x
      simp only [add_sub_cancel, Pi.mul_apply] at h2
      rw [hinc, hchar (n + 1) x, hchar n x, hchar 1 x] at h2
      push_cast at h2 ⊢
      rw [h2, ih, pow_succ]
      simp
  -- the mean vanishes
  have hmean (hL2 : MemLp id 2 ν) : ∫ x, x ∂ν = 0 := by
    have hint : Integrable (fun x : ℝ ↦ x) ν := hL2.integrable one_le_two
    have h1 (t : ℝ≥0) : Integrable (fun f : C(ℝ≥0, ℝ) ↦ f t) μ := by
      have : Integrable (fun x : ℝ ↦ x) (μ.map fun f ↦ f t) := by
        rw [hlaw, integrable_map_measure (by fun_prop) (by fun_prop)]
        exact hint.const_mul _
      exact (integrable_map_measure (by fun_prop) (hev t).aemeasurable).1 this
    have h2 (t : ℝ≥0) : ∫ f, f t ∂μ = √(t : ℝ) * ∫ x, x ∂ν := by
      have h3 : ∫ x, x ∂(μ.map fun f ↦ f t) = ∫ f, f t ∂μ :=
        integral_map (hev t).aemeasurable (by fun_prop)
      rw [← h3, hlaw, integral_map (by fun_prop) (by fun_prop), integral_const_mul]
    have h3 : ∫ f : C(ℝ≥0, ℝ), (f (1 + 1) - f 1) ∂μ = ∫ f, f 1 ∂μ := by
      have h4 : ∫ x, x ∂(μ.map fun f ↦ f (1 + 1) - f 1) = ∫ f : C(ℝ≥0, ℝ), (f (1 + 1) - f 1) ∂μ :=
        integral_map ((hev _).sub (hev _)).aemeasurable (by fun_prop)
      rw [← h4, hinc, integral_map (hev 1).aemeasurable (by fun_prop)]
    rw [integral_sub (h1 _) (h1 _), h2, h2] at h3
    have h5 : (√((1 + 1 : ℝ≥0) : ℝ)) ^ 2 = 2 := by
      rw [Real.sq_sqrt (by positivity)]
      norm_num
    have h6 : √((1 : ℝ≥0) : ℝ) = 1 := by simp
    rw [h6] at h3
    have h7 : (√((1 + 1 : ℝ≥0) : ℝ) - 2) * ∫ x, x ∂ν = 0 := by linarith
    rcases mul_eq_zero.1 h7 with h8 | h8
    · rw [show √((1 + 1 : ℝ≥0) : ℝ) = 2 by linarith] at h5
      norm_num at h5
    · exact h8
  obtain ⟨κ, hκ⟩ := exists_eq_gaussianReal ν hpow hmean
  have hgauss (t : ℝ≥0) : μ.map (fun f ↦ f t) = gaussianReal 0 (κ * t) := by
    rw [hlaw, hκ, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [mul_comm]
  refine ⟨κ, ?_⟩
  rcases eq_or_ne κ 0 with rfl | hκ0
  · -- the path is constant
    have h1 (t : ℝ≥0) : ∀ᵐ f ∂μ, f t = 0 := by
      have h2 := hgauss t
      rw [zero_mul, gaussianReal_zero_var] at h2
      have h3 : ∀ᵐ x ∂(μ.map fun f ↦ f t), x = 0 := by
        rw [h2, ae_dirac_eq]
        exact eventually_pure.2 rfl
      exact ae_of_ae_map (hev t).aemeasurable h3
    refine measure_continuousMap_ext fun I ↦ ?_
    have h2 : (fun f : C(ℝ≥0, ℝ) ↦ I.restrict (f ·)) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [ae_all_iff.2 fun i : I ↦ h1 i] with f hf using funext hf
    rw [Measure.map_congr h2, Measure.map_map (measurable_restrict_continuousMap I) (by fun_prop)]
    have h3 : ((fun f : C(ℝ≥0, ℝ) ↦ I.restrict (f ·)) ∘ fun B : C(ℝ≥0, ℝ) ↦
        √((0 : ℝ≥0) : ℝ) • B) = fun _ ↦ 0 := by
      ext f i
      simp
    rw [h3, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  · have hs : √(κ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    have hincr : HasIndepIncrements (fun (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) ↦ f t) μ := by
      refine HasIndepIncrements.of_nat fun t ht _ ↦ iIndepFun_of_indep_past
        (m := fun i ↦ MeasurableSpace.comap (stopPath (t i)) inferInstance) (fun i j hij ↦ ?_)
        fun i ↦ ?_
      · have h1 : (fun f : C(ℝ≥0, ℝ) ↦ f (t (j + 1)) - f (t j)) =
            (fun g ↦ g (t (j + 1)) - g (t j)) ∘ stopPath (t i) := by
          ext f
          simp [min_eq_left (ht (Nat.succ_le_of_lt hij)), min_eq_left (ht hij.le)]
        rw [h1]
        exact ((hev _).sub (hev _)).comp (comap_measurable _)
      · have h1 : (fun f : C(ℝ≥0, ℝ) ↦ f (t (i + 1)) - f (t i)) =
            (fun g ↦ g (t (i + 1) - t i)) ∘ shiftPath (t i) := by
          ext f
          simp [add_tsub_cancel_of_le (ht i.le_succ)]
        rw [h1]
        exact (hind' (t i)).comp measurable_id (hev _)
    have hB : IsBrownianReal (fun t (f : C(ℝ≥0, ℝ)) ↦ ((√(κ : ℝ))⁻¹ • f) t) μ := by
      refine ⟨(hincr.smul (√(κ : ℝ))⁻¹).isPreBrownianReal_of_hasLaw fun t ↦ ⟨by fun_prop, ?_⟩,
        Eventually.of_forall fun f ↦ ((√(κ : ℝ))⁻¹ • f).continuous⟩
      have h1 : (fun f : C(ℝ≥0, ℝ) ↦ ((√(κ : ℝ))⁻¹ • f) t) =
        (fun x ↦ (√(κ : ℝ))⁻¹ * x) ∘ fun f ↦ f t := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (hev t), hgauss, gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext
        have h2 : (√(κ : ℝ)) ^ 2 = κ := Real.sq_sqrt κ.coe_nonneg
        push_cast
        rw [inv_pow, h2]
        field_simp
    have h1 := ((hasLaw_wienerMeasure_iff (by fun_prop)).2 hB).map_eq
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    have h2 : ((fun B : C(ℝ≥0, ℝ) ↦ √(κ : ℝ) • B) ∘ fun f ↦ (√(κ : ℝ))⁻¹ • f) = id := by
      ext f t
      simp [mul_inv_cancel_left₀ hs]
    rw [h2, Measure.map_id]

end TruthMines.Core.Probability.StatMech
