module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerScaleLimit
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Weak Schwartz compactness and linear-order Schwinger estimates

The common cutoff refinement is the seminorm-polar Alaoglu--Bourbaki proof.
The moving-test lattice translation estimate works before passing to that
refinement. The final exponential product Lebesgue bound discharges the
order-dependent OS II test norm without changing the existing test spaces.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open scoped SchwartzMap Topology ENNReal NNReal

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

noncomputable section

/-- The canonical finite product of four-dimensional Lebesgue measures
is add-Haar and has temperate growth. Naming the product Haar measure
explicitly avoids a typeclass search failure under the pinned Mathlib. -/
theorem testVolumeHasTemperateGrowth (n : ℕ) :
    (volume : Measure (Fin n → Euclidean4)).HasTemperateGrowth := by
  let h : (volume : Measure (Fin n → Euclidean4)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin n => (volume : Measure Euclidean4))).IsAddHaarMeasure
    infer_instance
  exact Measure.IsAddHaarMeasure.instHasTemperateGrowth

local instance testVolumeTemperate (n : ℕ) :
    (volume : Measure (Fin n → Euclidean4)).HasTemperateGrowth :=
  testVolumeHasTemperateGrowth n

local notation "Tuple" n => (Fin n → Euclidean4)

private theorem dominatedUltrafilterLimit {I E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (u : Ultrafilter I) (F : I → E →Lₚₜ[ℂ] ℂ)
    (p : Seminorm ℂ E) (hp : Continuous p)
    (h : ∀ x, ∀ᶠ i in (u : Filter I), ‖F i x‖ ≤ p x) :
    ∃ A : E →Lₚₜ[ℂ] ℂ, Tendsto F (u : Filter I) (𝓝 A) ∧ ∀ x, ‖A x‖ ≤ p x := by
  have hEval (x : E) : ∃ z ∈ Metric.closedBall (0 : ℂ) (p x),
      Tendsto (fun i => F i x) (u : Filter I) (𝓝 z) := by
    have hm : ((u.map (fun i => F i x) : Ultrafilter ℂ) : Filter ℂ) ≤
        𝓟 (Metric.closedBall (0 : ℂ) (p x)) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact (h x).mono fun i hi => by simpa [Metric.mem_closedBall, dist_zero_right] using hi
    obtain ⟨z, hz, hzlim⟩ :=
      (isCompact_closedBall (0 : ℂ) (p x)).ultrafilter_le_nhds _ hm
    exact ⟨z, hz, hzlim⟩
  choose A hA hConv using hEval
  have hbound (x : E) : ‖A x‖ ≤ p x := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hA x
  have hadd (x y : E) : A (x+y) = A x + A y := by
    apply tendsto_nhds_unique (hConv (x+y))
    simpa only [map_add] using (hConv x).add (hConv y)
  have hsmul (c : ℂ) (x : E) : A (c • x) = c • A x := by
    apply tendsto_nhds_unique (hConv (c • x))
    simpa only [map_smul] using (hConv x).const_smul c
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := A
      map_add' := hadd
      map_smul' := hsmul }
  have hb (x : E) : ‖L x‖ ≤ p x := hbound x
  have hL0 : ContinuousAt L 0 := by
    rw [ContinuousAt, map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hp0 : Tendsto p (𝓝 (0 : E)) (𝓝 0) := by
      simpa only [ContinuousAt, map_zero] using hp.continuousAt (x := (0 : E))
    exact squeeze_zero (fun _ => norm_nonneg _) hb hp0
  let C : E →L[ℂ] ℂ := ⟨L, continuous_of_continuousAt_zero L.toAddMonoidHom hL0⟩
  let D : E →Lₚₜ[ℂ] ℂ := C.toPointwiseConvergenceCLM _ _ _ _
  exact ⟨D, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr hConv, hbound⟩

/-- One cutoff ultrafilter captures a weak limit for all orders and labels.
The hypotheses concern the actual smeared tests, so the cutoff distributions need
not be given by bounded densities or be regular at coincident arguments. -/
theorem exists_schwingerPointwiseScaleLimit_of_seminorm_bounds
    {I Label : Type*} {l : Filter I} [l.NeBot] (F : I → Family Label)
    (p : (n : ℕ) → (Fin n → Label) → Seminorm ℂ (Test n))
    (hp : ∀ n w, Continuous (p n w))
    (h : ∀ n w x, ∀ᶠ i in l, ‖F i n w x‖ ≤ p n w x) :
    ∃ u : Ultrafilter I, (u : Filter I) ≤ l ∧
      ∃ A : Family Label, PointwiseScaleConvergence F (u : Filter I) A ∧
        ∀ n w x, ‖A n w x‖ ≤ p n w x := by
  let u := Ultrafilter.of l
  have hu : (u : Filter I) ≤ l := Ultrafilter.of_le l
  have hA (n : ℕ) (w : Fin n → Label) :
      ∃ A : 𝓢'(Fin n → EuclideanSpace ℝ (Fin 4), ℂ),
        Tendsto (fun i => F i n w) (u : Filter I) (𝓝 A) ∧ ∀ x, ‖A x‖ ≤ p n w x :=
    dominatedUltrafilterLimit u (fun i => F i n w) (p n w) (hp n w)
      (fun x => (h n w x).filter_mono hu)
  choose A hConv hBound using hA
  exact ⟨u, hu, A, hConv, hBound⟩

/-- Physical translation vector associated to an integer lattice shift at mesh `a`. -/
def latticeDisplacement (a : ℝ) (k : Fin 4 → ℤ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun μ => a * (k μ : ℝ))

private def snapToCell (a : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℤ :=
  fun μ => ⌊p μ / a⌋

private theorem cellDisplacement_tendsto {I : Type*} {l : Filter I}
    (a : I → ℝ) (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (p : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun i => latticeDisplacement (a i) (snapToCell (a i) p)) l (𝓝 p) := by
  unfold latticeDisplacement
  have h : Tendsto (fun i μ => a i * ((snapToCell (a i) p μ : ℤ) : ℝ)) l
      (𝓝 (fun μ => p μ)) := by
    apply tendsto_pi_nhds.2
    intro μ
    have hlo : Tendsto (fun i => p μ - a i) l (𝓝 (p μ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos] with i hi
      change p μ - a i ≤ a i * (⌊p μ / a i⌋ : ℝ)
      have hh := (div_lt_iff₀ hi).mp (Int.lt_floor_add_one (p μ / a i))
      nlinarith only [hh]
    · filter_upwards [hpos] with i hi
      change a i * (⌊p μ / a i⌋ : ℝ) ≤ p μ
      rw [mul_comm]
      exact (le_div_iff₀ hi).mp (Int.floor_le _)
  exact (PiLp.continuous_toLp 2 (β := fun _ : Fin 4 => ℝ)).continuousAt.tendsto.comp h

private theorem continuous_diagonalTranslationTest (n : ℕ) (φ : Test n) :
    Continuous (fun t : Euclidean4 => translationTest n t φ) := by
  have hEq : (fun t : Euclidean4 => translationTest n t φ) =
      fun t : Euclidean4 => φ.compSubConstCLM ℂ (fun _ : Fin n => -t) := by
    funext t
    ext x
    simp only [translationTest_apply, SchwartzMap.compSubConstCLM_apply]
    congr 1
    funext j
    simp
  rw [hEq]
  exact (translation_parameter_continuous φ).comp (continuous_pi fun _ => continuous_neg)


/-- Translation recovery at the level of the moving-test defect in Proposition
15.1 of Fernández--Fröhlich--Sokal. Domination is uniform over the test on a
cutoff tail; unlike a pointwise bound on moment densities, this also applies to
singular cutoff distributions such as lattice combs. -/
theorem schwingerTranslationDefect_tendsto_of_latticeInvariant
    {I Label : Type*} {l : Filter I} (F : I → Family Label)
    (a : I → ℝ) (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (n : ℕ) (w : Fin n → Label) (p : Seminorm ℂ (Test n)) (hp : Continuous p)
    (hb : ∀ᶠ i in l, ∀ ψ : Test n, ‖F i n w ψ‖ ≤ p ψ)
    (ht : ∀ᶠ i in l, ∀ (k : Fin 4 → ℤ) (ψ : Test n),
      F i n w (translationTest n (latticeDisplacement (a i) k) ψ) = F i n w ψ)
    (φ : Test n) (t : Euclidean4) :
    Tendsto (fun i => F i n w φ - F i n w (translationTest n t φ)) l (𝓝 0) := by
  let q i := latticeDisplacement (a i) (snapToCell (a i) t)
  let T (s : Euclidean4) := translationTest n s φ
  have hT : Tendsto (fun i => T (q i)) l (𝓝 (T t)) :=
    (continuous_diagonalTranslationTest n φ).continuousAt.tendsto.comp
      (cellDisplacement_tendsto a ha hpos t)
  have hz : Tendsto (fun i => T (q i) - T t) l (𝓝 0) := by
    simpa only [sub_self] using hT.sub (tendsto_const_nhds (x := T t))
  have hp0 : Tendsto p (𝓝 (0 : Test n)) (𝓝 0) := by
    simpa only [map_zero] using hp.tendsto 0
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ (hp0.comp hz)
  filter_upwards [hb, ht] with i hi hj
  have hq : F i n w (T (q i)) = F i n w φ := hj (snapToCell (a i) t) φ
  change ‖F i n w φ - F i n w (T t)‖ ≤ p (T (q i) - T t)
  rw [← hq, ← map_sub]
  exact hi _

local notation "weight4" => (fun x : Euclidean4 => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-3 : ℝ))

private theorem weight4_integrable : Integrable weight4 := by
  have hf : (Module.finrank ℝ Euclidean4 : ℝ) < 6 := by simp [Euclidean4]; norm_num
  convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hf using 1
  norm_num

private theorem weight4_nonnegative (x : Euclidean4) : 0 ≤ weight4 x :=
  Real.rpow_nonneg (by positivity) _

private theorem product_weight_le_osWeight {n : ℕ} (x : Fin n → Euclidean4) :
    ∏ i : Fin n, ((1 : ℝ) + ‖x i‖ ^ 2) ^ 3 ≤ osWeight (6 * n) x := by
  let R : ℝ := 1 + ∑ j : Fin n, ‖x j‖ ^ 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  calc
    _ ≤ ∏ _i : Fin n, R ^ 3 := by
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
      apply pow_le_pow_left₀ (by positivity)
      change 1 + ‖x i‖ ^ 2 ≤ 1 + ∑ j : Fin n, ‖x j‖ ^ 2
      gcongr
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
    _ = R ^ (3*n) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    _ = osWeight (6*n) x := by
      change R ^ (3*n) = Real.sqrt R ^ (6*n)
      rw [show R ^ (3*n) = ((Real.sqrt R)^2)^(3*n) by rw [Real.sq_sqrt hR], ← pow_mul]
      congr 1
      omega

private theorem norm_le_weight_product {n : ℕ} (f : Test n) (x : Fin n → Euclidean4) :
    ‖f x‖ ≤ osGrowthNorm (6*n) f * ∏ i : Fin n, weight4 (x i) := by
  have h := osGrowthNorm_ge_weightedDerivative (j := 0) f (Nat.zero_le (6*n)) x Fin.elim0
  simp only [iteratedFDeriv_zero_apply] at h
  let W : ℝ := ∏ i : Fin n, ((1 : ℝ) + ‖x i‖ ^ 2) ^ 3
  have hW : 0 < W := by
    exact Finset.prod_pos fun i _ => by positivity
  have hEq : (∏ i : Fin n, weight4 (x i)) = W⁻¹ := by
    simp only [Real.rpow_neg (by positivity : 0 ≤ (1:ℝ) + ‖x _‖ ^ 2), Real.rpow_ofNat]
    simp only [W, Finset.prod_inv_distrib]
  rw [hEq, ← div_eq_mul_inv, le_div_iff₀ hW, mul_comm]
  exact (mul_le_mul_of_nonneg_right (product_weight_le_osWeight x) (norm_nonneg _)).trans h

/-- A linear-order OS II Schwartz bound for the full product Lebesgue integral. -/
theorem schwinger_integral_norm_le_product_OS {n : ℕ} (f : Test n) :
    (∫ x, ‖f x‖) ≤ (∫ x, weight4 x) ^ n * osGrowthNorm (6*n) f := by
  let g (x : Fin n → Euclidean4) := ∏ i : Fin n, weight4 (x i)
  have hg : Integrable g := Integrable.fintype_prod (fun _ => weight4_integrable)
  have h := integral_mono f.integrable.norm (hg.const_mul (osGrowthNorm (6*n) f))
    (norm_le_weight_product f)
  rw [integral_const_mul] at h
  change (∫ x, ‖f x‖) ≤ osGrowthNorm (6*n) f * (∫ x, g x) at h
  rw [mul_comm] at h
  have hi : (∫ x, g x) = (∫ x, weight4 x) ^ n := by
    simpa only [Fintype.card_fin, g] using
      (integral_fintype_prod_volume_eq_pow (ι := Fin n) weight4)
  rwa [hi] at h

/-- The continuous seminorm given by a multiple of the Lebesgue L¹ norm. -/
noncomputable def boundaryL1Seminorm (n : ℕ) (C : ℝ≥0) : Seminorm ℂ (Test n) :=
  C • (normSeminorm ℂ (Lp ℂ 1 (volume : Measure (Tuple n)))).comp
    (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Tuple n))).toLinearMap

theorem continuous_boundaryL1Seminorm (n : ℕ) (C : ℝ≥0) :
    Continuous (boundaryL1Seminorm n C) :=
  continuous_const.mul (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Tuple n))).continuous.norm

private theorem exp_le_factorial_envelope (C : ℝ) (hC : 0 ≤ C) :
    ∃ A b : ℝ, 0 < A ∧ 0 ≤ b ∧ ∀ n : ℕ,
      C ^ n ≤ A * (n.factorial : ℝ) ^ b := by
  have hpow (n : ℕ) : (2 : ℝ)^n ≤ 2 * (n.factorial : ℝ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      by_cases hz : n = 0
      · subst n
        norm_num
      · rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        calc
          _ ≤ (2 * (n.factorial : ℝ)) * 2 := mul_le_mul_of_nonneg_right ih (by norm_num)
          _ ≤ _ := by nlinarith [show 0 ≤ ((n : ℝ) - 1) * (n.factorial : ℝ) by positivity]
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨(2 : ℝ)^q, (q : ℝ), by positivity, by positivity, fun n => ?_⟩
  rw [Real.rpow_natCast, ← mul_pow]
  calc
    _ ≤ ((2:ℝ)^q)^n := pow_le_pow_left₀ hC hq.le _
    _ = ((2:ℝ)^n)^q := by rw [← pow_mul, ← pow_mul, Nat.mul_comm q n]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hpow n) _


/-- An exponential envelope on the cutoff L¹ bounds gives the OS II
linear-order, factorial-growth bound for all arities, including degree zero. -/
theorem exists_osGrowthNorm_of_exponential_L1 {Label : Type*} (F : Family Label)
    (B : ℝ≥0) (h : ∀ n w (f : Test n), ‖F n w f‖ ≤ boundaryL1Seminorm n (B^n) f) :
    ∃ A b : ℝ, 0 < A ∧ 0 ≤ b ∧
      ∀ n w (f : Test n), ‖F n w f‖ ≤ A * (n.factorial : ℝ)^b * osGrowthNorm (6*n) f := by
  let C : ℝ := (B : ℝ) * ∫ x, weight4 x
  have hC : 0 ≤ C := mul_nonneg B.2 (integral_nonneg weight4_nonnegative)
  obtain ⟨A₀, b, hA₀, hb, hfac⟩ := exp_le_factorial_envelope C hC
  refine ⟨A₀, b, hA₀, hb, ?_⟩
  intro n w f
  have hF := h n w f
  change ‖F n w f‖ ≤ (B : ℝ)^n * ‖f.toLp 1 (volume : Measure (Tuple n))‖ at hF
  rw [SchwartzMap.norm_toLp_one] at hF
  refine hF.trans ?_
  calc
    _ ≤ (B : ℝ)^n * ((∫ x, weight4 x)^n * osGrowthNorm (6*n) f) :=
      mul_le_mul_of_nonneg_left (schwinger_integral_norm_le_product_OS f) (by positivity)
    _ = C^n * osGrowthNorm (6*n) f := by
      change _ = ((B : ℝ) * (∫ x, weight4 x))^n * osGrowthNorm (6*n) f
      rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfac n) (osGrowthNorm_nonneg _ _)

end

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
