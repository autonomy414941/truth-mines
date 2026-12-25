module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TruthMines.Results.AngularGaussianModes.Defs

/-!
# Radial Gaussian Integrals, Integration by Parts, and Threshold Bounds

This module establishes the foundational analytic properties of `radialIntegral j D b`,
`radialMoment j b`, and `criticalThreshold d b`:

* `radialIntegrand_le_dom`: uniform exponential domination on `r ≥ 0` over any parameter box
  `D ≥ D₀ > 0`, `b ≤ B`;
* `integrableOn_radialIntegrand`: `IntegrableOn` over `Set.Ioi 0` for all `j : ℕ`, `D > 0`, `b`;
* `radialIntegral_pos` and `radialMoment_pos`: strict positivity;
* `radialIntegral_strictAnti_D`: strict monotonicity in the precision `D > 0`;
* `radialMoment_recurrence`: integration by parts `M_{j+1}(b) = j M_{j-1}(b) + b M_j(b)` for `j ≥ 1`;
* `criticalThreshold_bounds`: `0 < H_d(-α) < 1 < H_d(α)` for all `d ≥ 2` and `α > 0`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace TruthMines.Results.AngularGaussianModes

/-! ### Elementary exponential domination -/

/-- For every `r ≥ 0` and `j : ℕ`, `r ^ j ≤ j! * exp r`. -/
lemma pow_le_factorial_mul_exp {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    r ^ j ≤ (Nat.factorial j : ℝ) * Real.exp r := by
  have hsum := Real.sum_le_exp_of_nonneg hr (j + 1)
  have hterm : r ^ j / (Nat.factorial j : ℝ) ≤
      ∑ k ∈ Finset.range (j + 1), r ^ k / (Nat.factorial k : ℝ) := by
    refine Finset.single_le_sum (f := fun k ↦ r ^ k / (Nat.factorial k : ℝ))
      (fun k _ ↦ div_nonneg (pow_nonneg hr k) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hle : r ^ j / (Nat.factorial j : ℝ) ≤ Real.exp r := le_trans hterm hsum
  have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  exact (div_le_iff₀ hfac).mp hle |>.trans_eq (mul_comm _ _)

/-- Completing the square: for `D > 0`, `-D * r^2 / 2 + b * r ≤ b^2 / (2 * D)`. -/
lemma quad_linear_le {D b r : ℝ} (hD : 0 < D) :
    -D * r ^ 2 / 2 + b * r ≤ b ^ 2 / (2 * D) := by
  have h2D : 0 < 2 * D := by linarith
  rw [le_div_iff₀ h2D]
  nlinarith [sq_nonneg (D * r - b)]

/-- Universal exponential domination for tilted radial Gaussian integrands:
for `0 < D₀ ≤ D`, `b ≤ B`, and `0 ≤ r`,
`r ^ j * exp (-D r^2 / 2 + b r) ≤ (j! * exp ((B + 2)^2 / (2 * D₀))) * exp (-r)`. -/
lemma radialIntegrand_le_dom {j : ℕ} {D₀ D B b r : ℝ}
    (hD₀ : 0 < D₀) (hD : D₀ ≤ D) (hb : b ≤ B) (hr : 0 ≤ r) :
    r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r) ≤
      ((Nat.factorial j : ℝ) * Real.exp ((B + 2) ^ 2 / (2 * D₀))) * Real.exp (-r) := by
  have hexp_arg : -D * r ^ 2 / 2 + b * r ≤ (B + 2) ^ 2 / (2 * D₀) - 2 * r := by
    have h1 : -D * r ^ 2 / 2 + b * r ≤ -D₀ * r ^ 2 / 2 + B * r := by
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith
    have h2 : -D₀ * r ^ 2 / 2 + (B + 2) * r ≤ (B + 2) ^ 2 / (2 * D₀) := quad_linear_le hD₀
    linarith
  have hpow : r ^ j ≤ (Nat.factorial j : ℝ) * Real.exp r := pow_le_factorial_mul_exp hr j
  have hexp_le : Real.exp (-D * r ^ 2 / 2 + b * r) ≤
      Real.exp ((B + 2) ^ 2 / (2 * D₀) - 2 * r) :=
    Real.exp_le_exp.mpr hexp_arg
  calc r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r)
      ≤ ((Nat.factorial j : ℝ) * Real.exp r) * Real.exp ((B + 2) ^ 2 / (2 * D₀) - 2 * r) :=
        mul_le_mul hpow hexp_le (le_of_lt (Real.exp_pos _))
          (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
    _ = ((Nat.factorial j : ℝ) * Real.exp ((B + 2) ^ 2 / (2 * D₀))) * Real.exp (-r) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- `r ↦ exp (-r)` is integrable on `Set.Ioi 0`. -/
lemma integrableOn_exp_neg_Ioi_zero : IntegrableOn (fun r : ℝ ↦ Real.exp (-r)) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -1) (by linarith) (0 : ℝ)
  simpa using h

/-- For every `j : ℕ`, `D > 0`, and `b : ℝ`, the tilted radial Gaussian integrand is integrable on
`Set.Ioi 0`. -/
lemma integrableOn_radialIntegrand (j : ℕ) {D : ℝ} (hD : 0 < D) (b : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r)) (Set.Ioi 0) := by
  let C : ℝ := (Nat.factorial j : ℝ) * Real.exp ((b + 2) ^ 2 / (2 * D))
  have hdom : IntegrableOn (fun r : ℝ ↦ C * Real.exp (-r)) (Set.Ioi 0) :=
    integrableOn_exp_neg_Ioi_zero.const_mul C
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r)) (volume.restrict (Set.Ioi 0)) := by
    have hcont : Continuous (fun r : ℝ ↦ r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r)) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 j) (le_of_lt (Real.exp_pos _)))]
  exact radialIntegrand_le_dom hD le_rfl le_rfl hr0

/-! ### Positivity and strict monotonicity in precision `D` -/

/-- Helper: if `g` is integrable and nonnegative on `Ioi 0`, and bounded below by `c > 0` on
`Ioo a b` (`0 ≤ a < b`), then `0 < ∫ r in Ioi 0, g r`. -/
lemma setIntegral_Ioi_pos_of_lower_bound {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioi 0))
    (hg_nn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ g r)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c)
    (hlow : ∀ r ∈ Set.Ioo a b, c ≤ g r) :
    0 < ∫ r in Set.Ioi (0 : ℝ), g r := by
  have hsub : Set.Ioo a b ⊆ Set.Ioi 0 := fun r hr ↦ lt_of_le_of_lt ha hr.1
  have h1 : ∫ r in Set.Ioo a b, c ≤ ∫ r in Set.Ioo a b, g r := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hg_int.mono_set hsub)
      measurableSet_Ioo hlow
  have h2 : ∫ r in Set.Ioo a b, g r ≤ ∫ r in Set.Ioi (0 : ℝ), g r := by
    refine setIntegral_mono_set hg_int ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hg_nn r hr
  have hconst : ∫ r in Set.Ioo a b, c = (b - a) * c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  have hpos : 0 < (b - a) * c := mul_pos (by linarith) hc
  linarith

/-- Strict positivity of `radialIntegral j D b` for all `j : ℕ`, `D > 0`, `b : ℝ`. -/
lemma radialIntegral_pos (j : ℕ) {D : ℝ} (hD : 0 < D) (b : ℝ) :
    0 < radialIntegral j D b := by
  unfold radialIntegral
  refine setIntegral_Ioi_pos_of_lower_bound (integrableOn_radialIntegrand j hD b)
    (fun r hr ↦ mul_nonneg (pow_nonneg (le_of_lt hr) j) (le_of_lt (Real.exp_pos _)))
    (a := 1) (b := 2) (c := Real.exp (-D * 2 - 2 * |b|))
    (by norm_num) (by norm_num) (Real.exp_pos _) ?_
  intro r hr
  have hr1 : 1 ≤ r := le_of_lt hr.1
  have hr2 : r ≤ 2 := le_of_lt hr.2
  have hpow : (1 : ℝ) ≤ r ^ j := one_le_pow₀ hr1
  have harg : -D * 2 - 2 * |b| ≤ -D * r ^ 2 / 2 + b * r := by
    have hbr : -2 * |b| ≤ b * r := by
      have h1 : -(|b| * r) ≤ b * r := by
        have := neg_abs_le b
        nlinarith
      have h2 : |b| * r ≤ 2 * |b| := by nlinarith [abs_nonneg b]
      linarith
    have hr2' : r ^ 2 ≤ 4 := by nlinarith
    nlinarith
  calc Real.exp (-D * 2 - 2 * |b|)
      = 1 * Real.exp (-D * 2 - 2 * |b|) := (one_mul _).symm
    _ ≤ r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r) :=
        mul_le_mul hpow (Real.exp_le_exp.mpr harg) (le_of_lt (Real.exp_pos _)) (by positivity)

lemma radialMoment_pos (j : ℕ) (b : ℝ) : 0 < radialMoment j b := by
  rw [radialMoment_eq_radialIntegral]
  exact radialIntegral_pos j zero_lt_one b

/-- `radialIntegral j D b` is strictly decreasing in the precision `D > 0`. -/
lemma radialIntegral_strictAnti_D (j : ℕ) {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (h12 : D₁ < D₂) (b : ℝ) :
    radialIntegral j D₂ b < radialIntegral j D₁ b := by
  have hD₂ : 0 < D₂ := lt_trans hD₁ h12
  have hint1 := integrableOn_radialIntegrand j hD₁ b
  have hint2 := integrableOn_radialIntegrand j hD₂ b
  have hsub_eq : radialIntegral j D₁ b - radialIntegral j D₂ b =
      ∫ r in Set.Ioi (0 : ℝ),
        (r ^ j * Real.exp (-D₁ * r ^ 2 / 2 + b * r) -
         r ^ j * Real.exp (-D₂ * r ^ 2 / 2 + b * r)) := by
    unfold radialIntegral
    exact (integral_sub hint1 hint2).symm
  suffices hpos : 0 < radialIntegral j D₁ b - radialIntegral j D₂ b by linarith
  rw [hsub_eq]
  have hdiff_pos : 0 < 1 - Real.exp (-(D₂ - D₁) / 2) := by
    have hlt : Real.exp (-(D₂ - D₁) / 2) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  refine setIntegral_Ioi_pos_of_lower_bound (hint1.sub hint2) ?_
    (a := 1) (b := 2) (c := Real.exp (-D₁ * 2 - 2 * |b|) * (1 - Real.exp (-(D₂ - D₁) / 2)))
    (by norm_num) (by norm_num) (mul_pos (Real.exp_pos _) hdiff_pos) ?_
  · intro r hr
    have hle : -D₂ * r ^ 2 / 2 + b * r ≤ -D₁ * r ^ 2 / 2 + b * r := by
      have : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith
    have hexp := Real.exp_le_exp.mpr hle
    have hpow : 0 ≤ r ^ j := pow_nonneg (le_of_lt hr) j
    nlinarith
  · intro r hr
    have hr1 : 1 ≤ r := le_of_lt hr.1
    have hr2 : r ≤ 2 := le_of_lt hr.2
    have hpow : (1 : ℝ) ≤ r ^ j := one_le_pow₀ hr1
    have hfac : r ^ j * Real.exp (-D₁ * r ^ 2 / 2 + b * r) -
        r ^ j * Real.exp (-D₂ * r ^ 2 / 2 + b * r) =
        r ^ j * Real.exp (-D₁ * r ^ 2 / 2 + b * r) * (1 - Real.exp (-(D₂ - D₁) * r ^ 2 / 2)) := by
      have hexp2 : Real.exp (-D₂ * r ^ 2 / 2 + b * r) =
          Real.exp (-D₁ * r ^ 2 / 2 + b * r) * Real.exp (-(D₂ - D₁) * r ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp2]
      ring
    rw [hfac]
    have hpart1 : Real.exp (-D₁ * 2 - 2 * |b|) ≤ r ^ j * Real.exp (-D₁ * r ^ 2 / 2 + b * r) := by
      have harg : -D₁ * 2 - 2 * |b| ≤ -D₁ * r ^ 2 / 2 + b * r := by
        have hbr : -2 * |b| ≤ b * r := by
          have h1 : -(|b| * r) ≤ b * r := by nlinarith [neg_abs_le b]
          have h2 : |b| * r ≤ 2 * |b| := by nlinarith [abs_nonneg b]
          linarith
        have hr2' : r ^ 2 ≤ 4 := by nlinarith
        nlinarith
      calc Real.exp (-D₁ * 2 - 2 * |b|)
          = 1 * Real.exp (-D₁ * 2 - 2 * |b|) := (one_mul _).symm
        _ ≤ r ^ j * Real.exp (-D₁ * r ^ 2 / 2 + b * r) :=
            mul_le_mul hpow (Real.exp_le_exp.mpr harg) (le_of_lt (Real.exp_pos _)) (by positivity)
    have hpart2 : 1 - Real.exp (-(D₂ - D₁) / 2) ≤ 1 - Real.exp (-(D₂ - D₁) * r ^ 2 / 2) := by
      have harg : -(D₂ - D₁) * r ^ 2 / 2 ≤ -(D₂ - D₁) / 2 := by
        have hr2' : 1 ≤ r ^ 2 := by nlinarith
        nlinarith
      linarith [Real.exp_le_exp.mpr harg]
    exact mul_le_mul hpart1 hpart2 (le_of_lt hdiff_pos)
      (mul_nonneg (pow_nonneg (by linarith) j) (le_of_lt (Real.exp_pos _)))

/-! ### Integration by parts and threshold ordering `0 < H_d(-α) < 1 < H_d(α)` -/

/-- Integration-by-parts recurrence `M_{j+1}(b) = j M_{j-1}(b) + b M_j(b)` for all `j ≥ 1`. -/
theorem radialMoment_recurrence {j : ℕ} (hj : 1 ≤ j) (b : ℝ) :
    radialMoment (j + 1) b = (j : ℝ) * radialMoment (j - 1) b + b * radialMoment j b := by
  let g : ℝ → ℝ := fun r ↦ r ^ j * Real.exp (-(r ^ 2) / 2 + b * r)
  let g' : ℝ → ℝ := fun r ↦
    (j : ℝ) * (r ^ (j - 1) * Real.exp (-(r ^ 2) / 2 + b * r)) +
      b * (r ^ j * Real.exp (-(r ^ 2) / 2 + b * r)) -
      r ^ (j + 1) * Real.exp (-(r ^ 2) / 2 + b * r)
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' r) r := by
    intro r _
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ j) ((j : ℝ) * r ^ (j - 1)) r := by
      simpa using hasDerivAt_pow j r
    have hinner : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2 + b * x) (-r + b) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
          simpa using hasDerivAt_pow 2 r
        convert (hsq.neg.div_const 2) using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ ↦ b * x) b r := by
        simpa using (hasDerivAt_id r).const_mul b
      exact h1.add h2
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2 + b * x))
        (Real.exp (-(r ^ 2) / 2 + b * r) * (-r + b)) r := hinner.exp
    convert hpow.mul hexp using 1
    dsimp only [g']
    rw [pow_succ]
    ring
  have hint_m1 : IntegrableOn (fun r : ℝ ↦ r ^ (j - 1) * Real.exp (-(r ^ 2) / 2 + b * r)) (Set.Ioi 0) := by
    simpa [neg_mul, one_mul] using integrableOn_radialIntegrand (j - 1) zero_lt_one b
  have hint_0 : IntegrableOn (fun r : ℝ ↦ r ^ j * Real.exp (-(r ^ 2) / 2 + b * r)) (Set.Ioi 0) := by
    simpa [neg_mul, one_mul] using integrableOn_radialIntegrand j zero_lt_one b
  have hint_p1 : IntegrableOn (fun r : ℝ ↦ r ^ (j + 1) * Real.exp (-(r ^ 2) / 2 + b * r)) (Set.Ioi 0) := by
    simpa [neg_mul, one_mul] using integrableOn_radialIntegrand (j + 1) zero_lt_one b
  have hg'_int : IntegrableOn g' (Set.Ioi 0) :=
    ((hint_m1.const_mul (j : ℝ)).add (hint_0.const_mul b)).sub hint_p1
  have htend : Tendsto g atTop (nhds 0) := by
    let C : ℝ := (Nat.factorial j : ℝ) * Real.exp ((b + 2) ^ 2 / 2)
    have hupper : Tendsto (fun r : ℝ ↦ C * Real.exp (-r)) atTop (nhds 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact mul_nonneg (pow_nonneg hr j) (le_of_lt (Real.exp_pos _))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hdom := radialIntegrand_le_dom (j := j) (D₀ := 1) (D := 1) (B := b) (b := b)
        zero_lt_one le_rfl le_rfl hr
      simpa [g, C] using hdom
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htend
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [zero_pow (by omega), zero_mul]
  rw [hg0, sub_zero] at hftc
  have hsplit : (∫ r in Set.Ioi (0 : ℝ), g' r) =
      (j : ℝ) * radialMoment (j - 1) b + b * radialMoment j b - radialMoment (j + 1) b := by
    have h12 : IntegrableOn (fun r : ℝ ↦
        (j : ℝ) * (r ^ (j - 1) * Real.exp (-(r ^ 2) / 2 + b * r)) +
        b * (r ^ j * Real.exp (-(r ^ 2) / 2 + b * r))) (Set.Ioi 0) :=
      (hint_m1.const_mul (j : ℝ)).add (hint_0.const_mul b)
    dsimp only [g']
    rw [integral_sub h12 hint_p1, integral_add (hint_m1.const_mul (j : ℝ)) (hint_0.const_mul b),
      integral_const_mul, integral_const_mul]
    rfl
  linarith

/-- Explicit decomposition `H_d(b) = 1 + b * M_d(b) / (d * M_{d-1}(b))` for `d ≥ 2`. -/
theorem criticalThreshold_eq_one_add {d : ℕ} (hd : 2 ≤ d) (b : ℝ) :
    criticalThreshold d b = 1 + b * radialMoment d b / ((d : ℝ) * radialMoment (d - 1) b) := by
  unfold criticalThreshold
  rw [radialMoment_recurrence (by omega : 1 ≤ d) b]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < radialMoment (d - 1) b := radialMoment_pos (d - 1) b
  have hden_ne : (d : ℝ) * radialMoment (d - 1) b ≠ 0 := ne_of_gt (mul_pos hd_pos hm_pos)
  rw [add_div, div_self hden_ne]

/-- **Theorem part (a)**: for every `d ≥ 2` and `α > 0`, `0 < H_d(-α) < 1 < H_d(α)`. -/
theorem criticalThreshold_bounds {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) :
    0 < criticalThreshold d (-α) ∧
    criticalThreshold d (-α) < 1 ∧
    1 < criticalThreshold d α := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold criticalThreshold
    exact div_pos (radialMoment_pos (d + 1) (-α)) (mul_pos hd_pos (radialMoment_pos (d - 1) (-α)))
  · rw [criticalThreshold_eq_one_add hd (-α)]
    have hneg : (-α) * radialMoment d (-α) / ((d : ℝ) * radialMoment (d - 1) (-α)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (radialMoment_pos d (-α)))
        (mul_pos hd_pos (radialMoment_pos (d - 1) (-α)))
    linarith
  · rw [criticalThreshold_eq_one_add hd α]
    have hpos : 0 < α * radialMoment d α / ((d : ℝ) * radialMoment (d - 1) α) :=
      div_pos (mul_pos hα (radialMoment_pos d α)) (mul_pos hd_pos (radialMoment_pos (d - 1) α))
    linarith

end TruthMines.Results.AngularGaussianModes

end
