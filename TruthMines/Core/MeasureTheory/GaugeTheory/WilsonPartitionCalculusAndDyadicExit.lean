module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonDoublingChiSqAndSlabChecks

/-!
# Periodic Wilson Partition Calculus, `4n` Symmetrized Two-Operator Sandwich, Dyadic First-Exit Openness, and Crossing-Strip Spectral Pinch

Machine-checked foundations extending `Lattice4DWilson` and `WilsonDoublingChiSqAndSlabChecks`
for the one-shape period-doubling and dyadic physical-pressure route:

1. **Exact Coupling Calculus of `partitionFunction`, `wilsonExpectation`, and `doublingDefect`**:
   - `partitionFunction_zero : partitionFunction N L 0 = 1`, `doublingDefect_zero`,
     `hasDerivAt_partitionFunction`, `continuous_partitionFunction`,
     `hasDerivAt_log_partitionFunction`, `hasDerivAt_wilsonExpectation`,
     second-derivative variance nonnegativity `hasDerivAt_neg_wilsonExpectation_action`
     (`(log Z)''(β) = Var(S_1) ≥ 0`), and `hasDerivAt_doublingDefect`.
2. **Exact `L = 4n` Symmetrized Two-Operator Spectral Sandwich & Doubling-Angle Derivative**:
   - `symmetrized_fourN_spectral_weight_eq` and `symmetrized_fourN_spectral_sandwich`
     (`x^{2n-1} y^{2n-1} ≤ x^{2n-2} y^{2n-2} ((x+y)/2)^2 ≤ (x^{2n-2} y^{2n} + x^{2n} y^{2n-2})/2`),
     bridging dyadic periods `L = 2^k = 4n` (`k ≥ 2`) to pure integer-power cut variances;
   - `hasDerivAt_doublingAngle` (`ψ(x) = arccos(exp(-x/2))` has `ψ'(x) = 1 / (2 √(exp x - 1))`
     for `x > 0`) and `abs_doublingAngle_comp_deriv_le`.
3. **Unconditional Dyadic Openness, Compact Uniform Doubly-Exponential Decay, and Shape-4 Flux Bound**:
   - `dyadicGoodSet_isOpen`, `zero_mem_dyadicGoodSet`, `dyadic_uniform_tendsto_on_compact`
     (uniform convergence along the single universal dyadic tower `k → ∞` on every compact subset
     of the good coupling set), and `shapeFour_flux_lt_one_eighth_of_defect_le_sixteenth`
     (`4 F ≤ 2 (1 - √(15/17)) < 1/8` whenever `d ≤ 1/16`).
4. **Two-Sided Crossing-Strip Spectral Excitation Pinch and Thermal-Weight Sandwich**:
   - `spectral_doublingDefect_bounds`, `excited_sum_ge_exp_sub_one`,
     `excited_sum_le_exp_two_mul_sub_one`, and `strip_thermal_weight_diff_sandwich`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Filter Topology
open WilsonTransfer
open scoped BigOperators

/-! ## Section 1: Coupling Calculus of `partitionFunction`, `wilsonExpectation`, and `doublingDefect` -/

theorem wilsonAction_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) :
    wilsonAction 0 U = 0 := by
  simp [wilsonAction]

theorem wilsonAction_eq_mul_one {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U = β * wilsonAction 1 U := by
  unfold wilsonAction
  ring

theorem boltzmannWeight_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) :
    boltzmannWeight 0 U = 1 := by
  simp [boltzmannWeight, wilsonAction_zero]

/-- At zero coupling `β = 0`, the unmodified 4D `SU(N)` Wilson partition function equals `1`
on every finite periodic 4-box `L`. -/
theorem partitionFunction_zero (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    partitionFunction N L 0 = 1 := by
  unfold partitionFunction
  simp [boltzmannWeight_zero, Measure.real, measure_univ]

theorem continuous_joint_boltzmannWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (fun p : ℝ × GaugeConfig N L => boltzmannWeight p.1 p.2) := by
  have hact : Continuous (fun p : ℝ × GaugeConfig N L => wilsonAction p.1 p.2) := by
    have h1 : (fun p : ℝ × GaugeConfig N L => wilsonAction p.1 p.2) =
        fun p => p.1 * wilsonAction 1 p.2 := by
      funext p
      exact wilsonAction_eq_mul_one p.1 p.2
    rw [h1]
    exact continuous_fst.mul ((continuous_wilsonAction 1).comp continuous_snd)
  exact Real.continuous_exp.comp hact.neg

theorem hasDerivAt_boltzmannWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) (β : ℝ) :
    HasDerivAt (fun b => boltzmannWeight b U)
      (-(wilsonAction 1 U * boltzmannWeight β U)) β := by
  have hlin : HasDerivAt (fun b : ℝ => -(b * wilsonAction 1 U)) (-wilsonAction 1 U) β :=
    (((hasDerivAt_id' β).mul_const (wilsonAction 1 U)).fun_neg).congr_deriv (by ring)
  have hexp : HasDerivAt (fun b : ℝ => Real.exp (-(b * wilsonAction 1 U)))
      (Real.exp (-(β * wilsonAction 1 U)) * (-wilsonAction 1 U)) β :=
    hlin.exp
  have hfun : (fun b : ℝ => boltzmannWeight b U) =
      fun b => Real.exp (-(b * wilsonAction 1 U)) := by
    funext b
    unfold boltzmannWeight
    rw [wilsonAction_eq_mul_one b U]
  rw [hfun]
  refine hexp.congr_deriv ?_
  unfold boltzmannWeight
  rw [wilsonAction_eq_mul_one β U]
  ring

/-- Parametric differentiation under `configHaar N L` for `∫ F(U) exp(-β S_1(U)) dU`. -/
theorem hasDerivAt_integral_mul_boltzmannWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt (fun b => ∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L))
      (-(∫ U : GaugeConfig N L,
          (F U * wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L))) β := by
  let G (b : ℝ) (U : GaugeConfig N L) : ℝ := F U * boltzmannWeight b U
  let G' (b : ℝ) (U : GaugeConfig N L) : ℝ := -((F U * wilsonAction 1 U) * boltzmannWeight b U)
  have hG_cont (b : ℝ) : Continuous (G b) := hF.mul (continuous_boltzmannWeight b)
  have hG'_joint : Continuous (fun p : ℝ × GaugeConfig N L => G' p.1 p.2) :=
    (((hF.comp continuous_snd).mul ((continuous_wilsonAction 1).comp continuous_snd)).mul
      continuous_joint_boltzmannWeight).neg
  have hDG (U : GaugeConfig N L) (b : ℝ) : HasDerivAt (fun s => G s U) (G' b U) b := by
    have h1 := (hasDerivAt_boltzmannWeight U b).const_mul (F U)
    convert h1 using 1
    dsimp [G']
    ring
  have hCpt := (isCompact_closedBall β 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (GaugeConfig N L)))
  obtain ⟨C, hC⟩ := hCpt.exists_bound_of_continuousOn hG'_joint.continuousOn
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := configHaar N L) (F := G) (F' := G') (s := Metric.ball β 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds β zero_lt_one)
    (Eventually.of_forall fun b => (hG_cont b).aestronglyMeasurable)
    ((hG_cont β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hG'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun U b hb => hC (b, U) ⟨Metric.ball_subset_closedBall hb, mem_univ U⟩)
    (integrable_const C)
    (Eventually.of_forall fun U b _ => hDG U b)).2
  simpa [G, G', integral_neg] using hInt

/-- Exact coupling derivative of the 4D `SU(N)` Wilson partition function. -/
theorem hasDerivAt_partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (partitionFunction N L)
      (-(∫ U : GaugeConfig N L, wilsonAction 1 U * boltzmannWeight β U ∂(configHaar N L))) β := by
  have h := hasDerivAt_integral_mul_boltzmannWeight (N := N) (L := L)
    (F := fun _ => (1 : ℝ)) continuous_const β
  have hfun : partitionFunction N L =
      fun b => ∫ U : GaugeConfig N L, (1 : ℝ) * boltzmannWeight b U ∂(configHaar N L) := by
    funext b
    simp [partitionFunction]
  rw [hfun]
  simpa using h

theorem differentiable_partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Differentiable ℝ (partitionFunction N L) :=
  fun β => (hasDerivAt_partitionFunction N L β).differentiableAt

theorem continuous_partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Continuous (partitionFunction N L) :=
  (differentiable_partitionFunction N L).continuous

/-- Exact logarithmic derivative `(log Z_{N,L})'(β) = -⟨S_1⟩_{N,L,β}`. -/
theorem hasDerivAt_log_partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (fun b => Real.log (partitionFunction N L b))
      (-wilsonExpectation N L β (wilsonAction 1)) β := by
  have hZ := partitionFunction_pos N L β
  have hd := (Real.hasDerivAt_log hZ.ne').comp β (hasDerivAt_partitionFunction N L β)
  change HasDerivAt (fun b => Real.log (partitionFunction N L b)) _ β at hd
  refine hd.congr_deriv ?_
  unfold wilsonExpectation
  ring

/-- Exact coupling derivative of any continuous Wilson Gibbs expectation:
`d/dβ ⟨F⟩_{N,L,β} = ⟨F⟩⟨S_1⟩ - ⟨F · S_1⟩ = -Cov_{N,L,β}(F, S_1)`. -/
theorem hasDerivAt_wilsonExpectation (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt (fun b => wilsonExpectation N L b F)
      (wilsonExpectation N L β F * wilsonExpectation N L β (wilsonAction 1) -
        wilsonExpectation N L β (fun U => F U * wilsonAction 1 U)) β := by
  have hZ : partitionFunction N L β ≠ 0 := (partitionFunction_pos N L β).ne'
  have hnum := hasDerivAt_integral_mul_boltzmannWeight (N := N) (L := L) hF β
  have hden := hasDerivAt_partitionFunction N L β
  have hdiv := hnum.div hden hZ
  change HasDerivAt (fun b => wilsonExpectation N L b F) _ β at hdiv
  refine hdiv.congr_deriv ?_
  unfold wilsonExpectation
  field_simp [hZ]
  ring

/-- Convexity / specific-heat identity for `log Z_{N,L}(β)`:
`d/dβ (-⟨S_1⟩_{N,L,β}) = ⟨S_1^2⟩ - ⟨S_1⟩^2 ≥ 0`. -/
theorem hasDerivAt_neg_wilsonExpectation_action
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (fun b => -wilsonExpectation N L b (wilsonAction 1))
      (wilsonExpectation N L β (fun U => (wilsonAction 1 U) ^ 2) -
        (wilsonExpectation N L β (wilsonAction 1)) ^ 2) β ∧
      0 ≤ wilsonExpectation N L β (fun U => (wilsonAction 1 U) ^ 2) -
        (wilsonExpectation N L β (wilsonAction 1)) ^ 2 := by
  have hd := (hasDerivAt_wilsonExpectation N L (continuous_wilsonAction 1) β).fun_neg
  refine ⟨?_, ?_⟩
  · refine hd.congr_deriv ?_
    have hsq_fn : (fun U : GaugeConfig N L => wilsonAction 1 U * wilsonAction 1 U) =
        fun U => (wilsonAction 1 U) ^ 2 := by
      funext U; ring
    rw [hsq_fn]
    ring
  · set m := wilsonExpectation N L β (wilsonAction 1)
    have hZ := partitionFunction_pos N L β
    have hint1 : Integrable (fun U : GaugeConfig N L =>
        wilsonAction 1 U * boltzmannWeight β U) (configHaar N L) :=
      ((continuous_wilsonAction 1).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun U : GaugeConfig N L =>
        (wilsonAction 1 U) ^ 2 * boltzmannWeight β U) (configHaar N L) :=
      (((continuous_wilsonAction 1).pow 2).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint0 : Integrable (fun U : GaugeConfig N L => boltzmannWeight β U) (configHaar N L) :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ (∫ U : GaugeConfig N L,
        (wilsonAction 1 U - m) ^ 2 * boltzmannWeight β U ∂(configHaar N L)) /
          partitionFunction N L β := by
      refine div_nonneg ?_ hZ.le
      refine integral_nonneg fun U => mul_nonneg (sq_nonneg _) (boltzmannWeight_pos β U).le
    have hexpand : (∫ U : GaugeConfig N L,
        (wilsonAction 1 U - m) ^ 2 * boltzmannWeight β U ∂(configHaar N L)) /
          partitionFunction N L β =
        wilsonExpectation N L β (fun U => (wilsonAction 1 U) ^ 2) - m ^ 2 := by
      have hint_2m : Integrable (fun U : GaugeConfig N L =>
          (2 * m) * (wilsonAction 1 U * boltzmannWeight β U)) (configHaar N L) :=
        hint1.const_mul (2 * m)
      have hint_m2 : Integrable (fun U : GaugeConfig N L =>
          m ^ 2 * boltzmannWeight β U) (configHaar N L) :=
        hint0.const_mul (m ^ 2)
      have hint_diff : Integrable (fun U : GaugeConfig N L =>
          (wilsonAction 1 U) ^ 2 * boltzmannWeight β U -
            (2 * m) * (wilsonAction 1 U * boltzmannWeight β U)) (configHaar N L) :=
        hint2.sub hint_2m
      have hInt_eq : (∫ U : GaugeConfig N L,
          (wilsonAction 1 U - m) ^ 2 * boltzmannWeight β U ∂(configHaar N L)) =
          (∫ U, (wilsonAction 1 U) ^ 2 * boltzmannWeight β U ∂(configHaar N L)) -
            (2 * m) * (∫ U, wilsonAction 1 U * boltzmannWeight β U ∂(configHaar N L)) +
              m ^ 2 * partitionFunction N L β := by
        have hfun : (fun U : GaugeConfig N L => (wilsonAction 1 U - m) ^ 2 * boltzmannWeight β U) =
            fun U => ((wilsonAction 1 U) ^ 2 * boltzmannWeight β U -
              (2 * m) * (wilsonAction 1 U * boltzmannWeight β U)) +
                m ^ 2 * boltzmannWeight β U := by
          funext U; ring
        rw [hfun]
        have ha := integral_add hint_diff hint_m2
        have hs := integral_sub hint2 hint_2m
        rw [ha, hs, integral_const_mul, integral_const_mul]
        rfl
      rw [hInt_eq]
      have hm_eq : (∫ U, wilsonAction 1 U * boltzmannWeight β U ∂(configHaar N L)) =
          m * partitionFunction N L β := by
        dsimp [m, wilsonExpectation]
        field_simp [hZ.ne']
      rw [hm_eq]
      unfold wilsonExpectation
      field_simp [hZ.ne']
      ring
    rwa [hexpand] at hnn

/-- At `β = 0`, the period-doubling defect `doublingDefect N L μ b 0` vanishes identically. -/
theorem doublingDefect_zero
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] :
    doublingDefect N L μ b 0 = 0 := by
  simp [doublingDefect, partitionFunction_zero]

/-- Exact coupling derivative of the period-doubling defect:
`A_L'(β) = (1/2) ⟨S_1⟩_{2b, β} - ⟨S_1⟩_{b, β}`. -/
theorem hasDerivAt_doublingDefect
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] (β : ℝ) :
    HasDerivAt (doublingDefect N L μ b)
      ((1 / 2 : ℝ) * wilsonExpectation N (Function.update L μ (2 * b)) β (wilsonAction 1) -
        wilsonExpectation N (Function.update L μ b) β (wilsonAction 1)) β := by
  have h1 := hasDerivAt_log_partitionFunction N (Function.update L μ b) β
  have h2 := (hasDerivAt_log_partitionFunction N (Function.update L μ (2 * b)) β).const_mul
    (1 / 2 : ℝ)
  have hsub := h1.fun_sub h2
  change HasDerivAt (doublingDefect N L μ b) _ β at hsub
  exact hsub.congr_deriv (by ring)

/-! ## Section 2: `L = 4n` Symmetrized Two-Operator Sandwich and Doubling-Angle Derivative -/

/-- Exact spectral identity for the `L = 4n` site-centered 2-step transfer derivative
`H̃ = (T H + H T) / 2`: averaging the antipodal `2n` weight `x^{2n-1} y^{2n-1}` and the
`2n - 1` weight `(x^{2n-2} y^{2n} + x^{2n} y^{2n-2}) / 2` yields
`x^{2n-2} y^{2n-2} ((x + y) / 2)^2`. -/
theorem symmetrized_fourN_spectral_weight_eq {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    (x ^ (2 * n - 1) * y ^ (2 * n - 1) +
        (x ^ (2 * n - 2) * y ^ (2 * n) + x ^ (2 * n) * y ^ (2 * n - 2)) / 2) / 2 =
      x ^ (2 * n - 2) * y ^ (2 * n - 2) * ((x + y) / 2) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 2 * (m + 1) - 2 = 2 * m := by omega
  have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h3 : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [h1, h2, h3]
  simp only [pow_add, pow_one, sq]
  ring

/-- AM-GM spectral sandwich for `L = 4n` (`n ≥ 1`, `x, y ≥ 0`):
`G_L(2n) ≤ Var_P(h̃_n) = (G_L(2n) + G_L(2n-1)) / 2 ≤ G_L(2n-1)` mode by mode. -/
theorem symmetrized_fourN_spectral_sandwich {n : ℕ} (hn : 1 ≤ n)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (2 * n - 1) * y ^ (2 * n - 1) ≤
        x ^ (2 * n - 2) * y ^ (2 * n - 2) * ((x + y) / 2) ^ 2 ∧
      x ^ (2 * n - 2) * y ^ (2 * n - 2) * ((x + y) / 2) ^ 2 ≤
        (x ^ (2 * n - 2) * y ^ (2 * n) + x ^ (2 * n) * y ^ (2 * n - 2)) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 2 * (m + 1) - 2 = 2 * m := by omega
  have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h3 : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [h1, h2, h3]
  have hbase : 0 ≤ x ^ (2 * m) * y ^ (2 * m) :=
    mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)
  have hdiff_nn : 0 ≤ x ^ (2 * m) * y ^ (2 * m) * ((x - y) ^ 2 / 4) :=
    mul_nonneg hbase (div_nonneg (sq_nonneg _) (by norm_num))
  have hid1 : x ^ (2 * m) * y ^ (2 * m) * ((x + y) / 2) ^ 2 -
      x ^ (2 * m + 1) * y ^ (2 * m + 1) =
        x ^ (2 * m) * y ^ (2 * m) * ((x - y) ^ 2 / 4) := by
    simp only [pow_add, pow_one, sq]; ring
  have hid2 : (x ^ (2 * m) * y ^ (2 * m + 2) + x ^ (2 * m + 2) * y ^ (2 * m)) / 2 -
      x ^ (2 * m) * y ^ (2 * m) * ((x + y) / 2) ^ 2 =
        x ^ (2 * m) * y ^ (2 * m) * ((x - y) ^ 2 / 4) := by
    simp only [pow_add, sq]; ring
  exact ⟨by linarith, by linarith⟩

/-- The one-shape period-doubling angle `ψ(x) = arccos(exp(-x / 2))`. -/
noncomputable def doublingAngle (x : ℝ) : ℝ :=
  Real.arccos (Real.exp (-x / 2))

/-- For `x > 0`, `ψ(x) = arccos(exp(-x / 2))` is differentiable with derivative
`1 / (2 * √(exp x - 1))`. -/
theorem hasDerivAt_doublingAngle {x : ℝ} (hx : 0 < x) :
    HasDerivAt doublingAngle (1 / (2 * Real.sqrt (Real.exp x - 1))) x := by
  have hneg : -x / 2 < 0 := by linarith
  have hu_pos : 0 < Real.exp (-x / 2) := Real.exp_pos _
  have hu_lt : Real.exp (-x / 2) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hne_neg1 : Real.exp (-x / 2) ≠ -1 := by linarith
  have hne_pos1 : Real.exp (-x / 2) ≠ 1 := ne_of_lt hu_lt
  have hinner : HasDerivAt (fun y : ℝ => Real.exp (-y / 2))
      (Real.exp (-x / 2) * (-1 / 2)) x := by
    have hlin : HasDerivAt (fun y : ℝ => -y / 2) (-1 / 2) x := by
      simpa [neg_div] using ((hasDerivAt_id x).fun_neg).div_const (2 : ℝ)
    exact hlin.exp
  have hcomp := (Real.hasDerivAt_arccos hne_neg1 hne_pos1).comp x hinner
  change HasDerivAt doublingAngle _ x at hcomp
  refine hcomp.congr_deriv ?_
  have hexp_gt1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hexp_sub_pos : 0 < Real.exp x - 1 := by linarith
  have hsq_exp : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hcancel : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod_eq : Real.exp (-x / 2) * Real.sqrt (Real.exp x - 1) =
      Real.sqrt (1 - Real.exp (-x / 2) ^ 2) := by
    calc Real.exp (-x / 2) * Real.sqrt (Real.exp x - 1)
        = Real.sqrt (Real.exp (-x / 2) ^ 2) * Real.sqrt (Real.exp x - 1) := by
            rw [Real.sqrt_sq hu_pos.le]
      _ = Real.sqrt (Real.exp (-x / 2) ^ 2 * (Real.exp x - 1)) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (1 - Real.exp (-x / 2) ^ 2) := by
            congr 1
            rw [hsq_exp]
            calc Real.exp (-x) * (Real.exp x - 1)
                = Real.exp (-x) * Real.exp x - Real.exp (-x) := by ring
              _ = 1 - Real.exp (-x) := by rw [hcancel]
  have hsqrt_pos : 0 < Real.sqrt (Real.exp x - 1) := Real.sqrt_pos.mpr hexp_sub_pos
  rw [← hprod_eq]
  field_simp [hu_pos.ne', hsqrt_pos.ne']

/-- Chain-rule bound `|(ψ ∘ A)'(b)| ≤ (L / 2) √G` whenever `0 < A b` and
`|A'| ≤ L √G √(exp(A b) - 1)`. Applies identically to both `L = 4m + 2` (`G = G_L(L/2)`) and
`L = 4n` (`G = (G_L(2n) + G_L(2n-1)) / 2`). -/
theorem abs_doublingAngle_comp_deriv_le
    {A : ℝ → ℝ} {b A' L G : ℝ}
    (hA_pos : 0 < A b)
    (hA_deriv : HasDerivAt A A' b)
    (hbound : |A'| ≤ L * Real.sqrt G * Real.sqrt (Real.exp (A b) - 1)) :
    HasDerivAt (fun s => doublingAngle (A s))
      (A' / (2 * Real.sqrt (Real.exp (A b) - 1))) b ∧
      |A' / (2 * Real.sqrt (Real.exp (A b) - 1))| ≤ (L / 2) * Real.sqrt G := by
  have hd := (hasDerivAt_doublingAngle hA_pos).comp b hA_deriv
  change HasDerivAt (fun s => doublingAngle (A s)) _ b at hd
  have hexp_sub_pos : 0 < Real.exp (A b) - 1 := by
    have h1 := Real.one_lt_exp_iff.mpr hA_pos
    linarith
  have hden_pos : 0 < 2 * Real.sqrt (Real.exp (A b) - 1) :=
    mul_pos two_pos (Real.sqrt_pos.mpr hexp_sub_pos)
  refine ⟨hd.congr_deriv (by ring), ?_⟩
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc |A'| ≤ L * Real.sqrt G * Real.sqrt (Real.exp (A b) - 1) := hbound
    _ = (L / 2) * Real.sqrt G * (2 * Real.sqrt (Real.exp (A b) - 1)) := by ring

/-! ## Section 3: Unconditional Dyadic First-Exit Openness, Compact Uniform Decay, and Shape-4 Flux -/

/-- The dyadically good coupling set `{b | ∃ k : ℕ, d k b < 1 / 16}` for a sequence of continuous
purity-defect functionals `d k` (such as `d(N, b, 2^k)` on `2^k × (4 · 2^k)^3`). -/
def dyadicGoodSet (d : ℕ → ℝ → ℝ) : Set ℝ :=
  {b : ℝ | ∃ k : ℕ, d k b < 1 / 16}

theorem dyadicGoodSet_isOpen {d : ℕ → ℝ → ℝ} (hcont : ∀ k, Continuous (d k)) :
    IsOpen (dyadicGoodSet d) := by
  have heq : dyadicGoodSet d = ⋃ k : ℕ, {b : ℝ | d k b < 1 / 16} := by
    ext b; simp [dyadicGoodSet]
  rw [heq]
  exact isOpen_iUnion fun k => isOpen_lt (hcont k) continuous_const

theorem zero_mem_dyadicGoodSet {d : ℕ → ℝ → ℝ} (h0 : ∃ k, d k 0 = 0) :
    (0 : ℝ) ∈ dyadicGoodSet d := by
  rcases h0 with ⟨k, hk⟩
  exact ⟨k, by rw [hk]; norm_num⟩

/-- Because every tail `{k ≥ k₀}` of the dyadic tower `{2^k}` belongs to a single universal
sequence, quadratic dyadic contraction `d k b ≤ 1/16 ⇒ 15 * d (k + j) b ≤ (15 * d k b)^(2^j)`
upgrades pointwise membership `K ⊆ dyadicGoodSet d` on any compact set `K` to **uniform**
convergence `d m b → 0` across `b ∈ K` as `m → ∞` (requiring no legacy interpolation across
non-dyadic aspect shapes). -/
theorem dyadic_uniform_tendsto_on_compact
    {d : ℕ → ℝ → ℝ}
    (hcont : ∀ k, Continuous (d k))
    (hnn : ∀ k b, 0 ≤ d k b)
    (hiter : ∀ k j b, d k b ≤ 1 / 16 →
      15 * d (k + j) b ≤ (15 * d k b) ^ (2 ^ j : ℕ))
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ dyadicGoodSet d) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ b ∈ K, d m b < ε := by
  have hcover : K ⊆ ⋃ k : ℕ, {b : ℝ | d k b < 1 / 16} := by
    intro b hb
    rcases hsub hb with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun k : ℕ => {b : ℝ | d k b < 1 / 16})
    (fun k => isOpen_lt (hcont k) continuous_const) hcover
  let K₀ : ℕ := t.sup id
  intro ε hε
  have htend : Tendsto (fun j : ℕ => (15 / 16 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨K₀ + J, fun m hm b hb => ?_⟩
  have hb_union := ht hb
  simp only [mem_iUnion] at hb_union
  rcases hb_union with ⟨k, hkt, hdk⟩
  have hdk' : d k b < 1 / 16 := hdk
  have hk_le : k ≤ K₀ := Finset.le_sup (f := id) hkt
  have hJ_le : J ≤ m - k := by omega
  have hm_eq : k + (m - k) = m := by omega
  have hstep := hiter k (m - k) b hdk'.le
  rw [hm_eq] at hstep
  have h15_le : 15 * d k b ≤ 15 / 16 := by linarith
  have hpow1 : (15 * d k b) ^ (2 ^ (m - k) : ℕ) ≤ (15 / 16 : ℝ) ^ (2 ^ (m - k) : ℕ) :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (hnn k b)) h15_le _
  have hexp_ge : J ≤ (2 ^ (m - k) : ℕ) :=
    hJ_le.trans (Nat.lt_two_pow_self).le
  have hpow2 : (15 / 16 : ℝ) ^ (2 ^ (m - k) : ℕ) ≤ (15 / 16 : ℝ) ^ J :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
  have hdm_le : d m b ≤ (15 / 16 : ℝ) ^ J := by
    have h15_dm : 15 * d m b ≤ (15 / 16 : ℝ) ^ J :=
      (hstep.trans hpow1).trans hpow2
    have hdm_nn := hnn m b
    linarith
  have hJ_lt : (15 / 16 : ℝ) ^ J < ε := by
    have hdist := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) J)] at hdist
    exact hdist
  exact lt_of_le_of_lt hdm_le hJ_lt

/-- On the shape-4 dyadic threshold `d ≤ 1 / 16` (`Σ₂ = 1 / (1 + d) ≥ 16 / 17`), the neutral
electric-flux weight `Q₀ ≥ 1 / 2` satisfying `1 / (1 + d) ≤ Q₀^2 + (1 - Q₀)^2` forces
`4 * F ≤ 2 * (1 - √(15 / 17)) < 1 / 8` for every single-stack odd flux `F ≤ 1 - Q₀`, directly
activating `CenterFlux.tomboulisYaffe_static_quark` on shape `t × (4t)^3`. -/
theorem shapeFour_flux_lt_one_eighth_of_defect_le_sixteenth
    {d Q₀ F : ℝ}
    (hd_nn : 0 ≤ d) (hd_le : d ≤ 1 / 16)
    (hQ₀_half : 1 / 2 ≤ Q₀)
    (hquad : 1 / (1 + d) ≤ Q₀ ^ 2 + (1 - Q₀) ^ 2)
    (hF : F ≤ 1 - Q₀) :
    4 * F ≤ 2 * (1 - Real.sqrt (15 / 17)) ∧
      2 * (1 - Real.sqrt (15 / 17)) < 1 / 8 := by
  have h16_17 : (16 / 17 : ℝ) ≤ 1 / (1 + d) := by
    have hpos : 0 < 1 + d := by linarith
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith
  have hsq : (15 / 68 : ℝ) ≤ (Q₀ - 1 / 2) ^ 2 := by
    have hcomb : (16 / 17 : ℝ) ≤ Q₀ ^ 2 + (1 - Q₀) ^ 2 := h16_17.trans hquad
    nlinarith
  have hroot_eq : Real.sqrt (15 / 68 : ℝ) = Real.sqrt (15 / 17) / 2 := by
    have hsplit : (15 / 68 : ℝ) = (15 / 17 : ℝ) * ((1 / 2 : ℝ) ^ 2) := by norm_num
    rw [hsplit, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hQ_sub : Real.sqrt (15 / 17) / 2 ≤ Q₀ - 1 / 2 := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by linarith), hroot_eq] at h1
    exact h1
  refine ⟨by linarith, ?_⟩
  have h15_16 : (15 / 16 : ℝ) < Real.sqrt (15 / 17) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 15 / 16 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ## Section 4: Two-Sided Crossing-Strip Spectral Excitation Pinch & Thermal-Weight Sandwich -/

/-- Two-sided spectral bounds on `A_L = log(1 + Σ₁(L)) - (1/2) log(1 + Σ₁(2L))` whenever
`0 ≤ Σ₁(2L) ≤ Σ₁(L)^2`:
`(1/2) log((1 + Σ₁)^2 / (1 + Σ₁^2)) ≤ A_L ≤ log(1 + Σ₁)`. -/
theorem spectral_doublingDefect_bounds {S₁ S₁_two : ℝ}
    (hS₁ : 0 ≤ S₁) (hS₂_nn : 0 ≤ S₁_two) (hS₂_le : S₁_two ≤ S₁ ^ 2) :
    (1 / 2 : ℝ) * Real.log ((1 + S₁) ^ 2 / (1 + S₁ ^ 2)) ≤
        Real.log (1 + S₁) - (1 / 2 : ℝ) * Real.log (1 + S₁_two) ∧
      Real.log (1 + S₁) - (1 / 2 : ℝ) * Real.log (1 + S₁_two) ≤
        Real.log (1 + S₁) := by
  have h1 : 0 < 1 + S₁ := by linarith
  have h2 : 0 < 1 + S₁_two := by linarith
  have h3 : 0 < 1 + S₁ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hlog_le : Real.log (1 + S₁_two) ≤ Real.log (1 + S₁ ^ 2) :=
      Real.log_le_log h2 (by linarith)
    rw [Real.log_div (pow_ne_zero 2 h1.ne') h3.ne', Real.log_pow]
    push_cast
    linarith
  · have hlog_nn : 0 ≤ Real.log (1 + S₁_two) :=
      Real.log_nonneg (by linarith)
    linarith

/-- Crossing-strip lower bound on the excited partition sum: `A_L ≥ α` forces `Σ₁(L) ≥ exp α - 1`. -/
theorem excited_sum_ge_exp_sub_one {S₁ S₁_two α : ℝ}
    (hS₁ : 0 ≤ S₁) (hS₂_nn : 0 ≤ S₁_two)
    (hA : α ≤ Real.log (1 + S₁) - (1 / 2 : ℝ) * Real.log (1 + S₁_two)) :
    Real.exp α - 1 ≤ S₁ := by
  have hle : α ≤ Real.log (1 + S₁) := by
    have hlog_nn : 0 ≤ Real.log (1 + S₁_two) := Real.log_nonneg (by linarith)
    linarith
  have hexp := Real.exp_le_exp.mpr hle
  rw [Real.exp_log (by linarith)] at hexp
  linarith

/-- Universal spectral upper bound `Σ₁(L) ≤ exp(2 A_L) - 1` whenever the vacuum thermal weight
`w₀ = 1 / (1 + Σ₁(L))` dominates `Σ₂ = exp(-2 A_L)` (which holds for every nonnegative spectrum
with `λ₀ = max_i λ_i`, since `∑ w_i^2 ≤ w₀ ∑ w_i = w₀`). -/
theorem excited_sum_le_exp_two_mul_sub_one {S₁ A : ℝ}
    (hS₁ : 0 ≤ S₁)
    (hw₀ : Real.exp (-2 * A) ≤ 1 / (1 + S₁)) :
    S₁ ≤ Real.exp (2 * A) - 1 := by
  have h1 : 0 < 1 + S₁ := by linarith
  have hexp_pos : 0 < Real.exp (-2 * A) := Real.exp_pos _
  have hmul : (1 + S₁) * Real.exp (-2 * A) ≤ 1 := (le_div_iff₀' h1).mp hw₀
  have hcancel : Real.exp (-2 * A) * Real.exp (2 * A) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (2 * A)).le
  calc S₁ = (1 + S₁) * (Real.exp (-2 * A) * Real.exp (2 * A)) - 1 := by
        rw [hcancel]; ring
    _ = ((1 + S₁) * Real.exp (-2 * A)) * Real.exp (2 * A) - 1 := by ring
    _ ≤ 1 * Real.exp (2 * A) - 1 := by linarith
    _ = Real.exp (2 * A) - 1 := by ring

/-- Crossing-strip thermal-weight difference sandwich (`DFX-2(a)`): whenever `w₀, w_i ≥ 0`,
`w₀ + w_i ≤ 1`, `exp(-2 A) ≤ w₀`, `w_i_two = exp(2 A) * w_i^2`, and `exp(2 A) - 1 ≤ η`,
every excited thermal weight satisfies `(1 - η) * w_i ≤ w_i - w_i_two ≤ w_i` (in particular
`(15 / 16) * w_i ≤ w_i - w_i_two ≤ w_i` on the shape-4 strip `d ≤ 1 / 16`). -/
theorem strip_thermal_weight_diff_sandwich
    {w₀ w_i A η : ℝ}
    (hw_i : 0 ≤ w_i)
    (hsum : w₀ + w_i ≤ 1)
    (hw₀ : Real.exp (-2 * A) ≤ w₀)
    (hη : Real.exp (2 * A) - 1 ≤ η) :
    (1 - η) * w_i ≤ w_i - Real.exp (2 * A) * w_i ^ 2 ∧
      w_i - Real.exp (2 * A) * w_i ^ 2 ≤ w_i := by
  have hexp_pos : 0 < Real.exp (2 * A) := Real.exp_pos _
  have hcancel : Real.exp (2 * A) * Real.exp (-2 * A) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hwi_le : w_i ≤ 1 - Real.exp (-2 * A) := by linarith
  have hexp_wi : Real.exp (2 * A) * w_i ≤ η := by
    calc Real.exp (2 * A) * w_i
        ≤ Real.exp (2 * A) * (1 - Real.exp (-2 * A)) :=
          mul_le_mul_of_nonneg_left hwi_le hexp_pos.le
      _ = Real.exp (2 * A) - Real.exp (2 * A) * Real.exp (-2 * A) := by ring
      _ = Real.exp (2 * A) - 1 := by rw [hcancel]
      _ ≤ η := hη
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hexp_wi hw_i
    nlinarith
  · have hnn : 0 ≤ Real.exp (2 * A) * w_i ^ 2 := mul_nonneg hexp_pos.le (sq_nonneg w_i)
    linarith

/-- Sharpened crossing-strip Cauchy–Schwarz lower bound (`DFX-3`): on any measurable subset
`E` of finite positive measure `0 < μ.real E` (`μ E < ⊤`), if `g` and `g^2` are integrable on `E`
and `2 * d ≤ ∫ b in E, g b ∂μ` with `0 ≤ d`, then
`4 * d^2 / μ.real E ≤ ∫ b in E, (g b)^2 ∂μ`. Whenever a finite critical point squeezes the
crossing strip measure `μ.real E_L → 0` as `L → ∞`, the squared-covariance integral diverges as
`≥ 4 * d^2 / μ.real E_L → +∞`. -/
theorem crossing_strip_sq_integral_ge_div_measure
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Set α} (hfin : μ E < ⊤) (hm_pos : 0 < μ.real E)
    {g : α → ℝ} (hg1 : IntegrableOn g E μ) (hg2 : IntegrableOn (fun b => (g b) ^ 2) E μ)
    {d : ℝ} (hd : 0 ≤ d) (hge : 2 * d ≤ ∫ b in E, g b ∂μ) :
    4 * d ^ 2 / μ.real E ≤ ∫ b in E, (g b) ^ 2 ∂μ := by
  have : Fact (μ E < ⊤) := ⟨hfin⟩
  set mE := μ.real E
  set I1 := ∫ b in E, g b ∂μ
  set c := I1 / mE
  have hint_const : IntegrableOn (fun _ : α => c ^ 2) E μ := integrableOn_const
  have hint_2c : IntegrableOn (fun b : α => (2 * c) * g b) E μ := hg1.const_mul (2 * c)
  have hint_diff : IntegrableOn (fun b : α => (g b) ^ 2 - (2 * c) * g b) E μ := hg2.sub hint_2c
  have hnn : 0 ≤ ∫ b in E, (g b - c) ^ 2 ∂μ :=
    integral_nonneg fun b => sq_nonneg (g b - c)
  have hexp : (∫ b in E, (g b - c) ^ 2 ∂μ) =
      (∫ b in E, (g b) ^ 2 ∂μ) - (2 * c) * I1 + c ^ 2 * mE := by
    have hfun : (fun b : α => (g b - c) ^ 2) =
        fun b => ((g b) ^ 2 - (2 * c) * g b) + c ^ 2 := by
      funext b; ring
    rw [hfun]
    have ha := integral_add (μ := μ.restrict E) hint_diff hint_const
    have hs := integral_sub (μ := μ.restrict E) hg2 hint_2c
    rw [ha, hs, integral_const_mul]
    simp [mE, I1, Measure.real]
    ring
  have hcs : I1 ^ 2 / mE ≤ ∫ b in E, (g b) ^ 2 ∂μ := by
    have hsimp : (∫ b in E, (g b) ^ 2 ∂μ) - (2 * c) * I1 + c ^ 2 * mE =
        (∫ b in E, (g b) ^ 2 ∂μ) - I1 ^ 2 / mE := by
      dsimp [c]
      field_simp [hm_pos.ne']
      ring
    linarith
  have h4d : 4 * d ^ 2 ≤ I1 ^ 2 := by nlinarith
  exact (div_le_div_of_nonneg_right h4d hm_pos.le).trans hcs

end TruthMines.Core.MeasureTheory.GaugeTheory
