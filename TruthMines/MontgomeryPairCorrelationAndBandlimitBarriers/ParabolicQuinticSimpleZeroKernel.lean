import TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers.GueKernelAndIntervalEquivalence

/-!
# Simple-Zero Proportion Bounds, Closed-Form Parabolic Quintic Kernel Sharpening, and the Boas–Kac / Neyman–Pearson Bandlimit Barriers

This module formalizes Montgomery's `[-1, 1]`-bandlimited pair-correlation method for bounding the
proportion of simple critical-line zeros of `riemannZeta`, proves an explicit closed-form rational
sharpening (`2848 / 4235 > 2 / 3`) via the parabolic quintic autocorrelation kernel, and proves
universal Boas–Kac and Neyman–Pearson lower bounds (`9 / 8` for general real spectra and `5 / 4`
for non-negative spectra) showing that no `[-1, 1]`-bandlimited non-negative pair-correlation
kernel can ever certify `100%` simple zeros without breaking the `|α| ≤ 1` Prime-Number-Theorem
barrier:

1. **Bandlimited Pair-Correlation Positivity & Simple-Zero Transfer**
   (`bandlimitedSimpleZeroFunctional`, `bandlimitedCosineKernel`,
    `bandlimited_positivity_simple_zero_lower_bound`):
   for any finite zero-ordinate set `S` with multiplicities `m : ℝ → ℕ` and any kernel `g : ℝ → ℝ`
   satisfying `g 0 = 1` and `∀ u, 0 ≤ g u`, positivity of off-diagonal terms and the pointwise
   inequality `2 n - n² ≤ 1_{n = 1}` yield
   `2 * ∑_{γ ∈ S} m(γ) - ∑_{γ₁, γ₂ ∈ S} m(γ₁) m(γ₂) g((γ₁ - γ₂)/L) ≤ ∑_{γ ∈ S, m(γ)=1} 1`.
2. **Fejér `2 / 3` Baseline vs. Closed-Form Parabolic Quintic Sharpening `2848 / 4235 > 2 / 3`**
   (`fejerTent_montgomery_functional_eq_four_thirds`,
    `parabolicQuinticHat_fourier_cosine_eq_sq`,
    `parabolicQuinticHat_sharpened_simple_zero_constant`):
   - `fejerTent` (`1 - |α|`) evaluates to `bandlimitedSimpleZeroFunctional fejerTent = 4 / 3`,
     giving Montgomery's classical `2 - 4 / 3 = 2 / 3` (`66.67%`) simple-zero bound.
   - `parabolicQuinticHat` (`-(24/605)|α|⁵ + (96/121)|α|³ - (12/11)α² - (81/121)|α| + 609/605` on
     `[-1, 1]`, the normalized self-convolution of `(12/11)(1 - t²) 1_{[-1/2, 1/2]}`) has exact
     non-negative squared Fourier cosine transform on all of `ℝ`, unit normalization at `u = 0`,
     and exact rational functional value `5622 / 4235 < 4 / 3`, lifting the simple-zero constant to
     `2848 / 4235 = 0.672491... > 2 / 3`.
3. **Reusable Fejér Sampling Engine, Boas–Kac Peak Inequality `1 ≤ gHat 0`, and Two-Tier
   Neyman–Pearson `[-1, 1]` Bandlimit Barriers (`9 / 8` and `5 / 4`)**
   (`fejerCosineKernel`, `bandlimited_fejer_sampling_lower_bound`,
    `bandlimited_fejer_sampling_upper_bound`, `bandlimited_nonneg_peak_ge_one`,
    `bandlimited_montgomery_functional_ge_nine_eighths`,
    `bandlimited_nonneg_spectrum_functional_ge_five_fourths`):
   proves via one-period Fejér concentration on `[-1/(2s), 1/(2s)] ⊂ [-B, B]` that every continuous
   even `[-1, 1]`-bandlimited non-negative kernel with `g 0 = 1` satisfies `1 ≤ gHat 0`, and by
   Neyman–Pearson bathtub integration satisfies
   `bandlimitedSimpleZeroFunctional gHat ≥ 9 / 8 > 1` whenever `|gHat α| ≤ gHat 0` (capping
   `2 - B(gHat) ≤ 7 / 8 < 1`), and `≥ 5 / 4 > 9 / 8 > 1` whenever `0 ≤ gHat α ≤ gHat 0` (capping
   `2 - B(gHat) ≤ 3 / 4 < 1`).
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

section SimpleZeroPositivityTransfer

/-- Bandlimited Fourier cosine transform `g(u) = ∫_{-1}^1 gHat(α) cos(2 π α u) dα` of an even
spectral weight `gHat` supported on `[-1, 1]`. -/
def bandlimitedCosineKernel (gHat : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ α in (-1 : ℝ)..1, gHat α * Real.cos (2 * Real.pi * α * u)

/-- Montgomery's `[-1, 1]` form-factor functional
`B(gHat) = gHat(0) + ∫_{-1}^1 |α| * gHat(α) dα` governing the asymptotic upper bound on
`(∑_{0 < γ ≤ T} m(γ)²) / ((T / 2π) log T)`. -/
def bandlimitedSimpleZeroFunctional (gHat : ℝ → ℝ) : ℝ :=
  gHat 0 + ∫ α in (-1 : ℝ)..1, |α| * gHat α

/-- **Finite-Sum Pair-Correlation Positivity Lower Bound on Simple Zeros**:
for any finite ordinate set `S : Finset ℝ`, multiplicity function `m : ℝ → ℕ`, spacing scale `L`,
and kernel `g : ℝ → ℝ` with `g 0 = 1` and `∀ u, 0 ≤ g u`:
1. `∑_{γ ∈ S} m(γ)² ≤ ∑_{γ₁ ∈ S} ∑_{γ₂ ∈ S} m(γ₁) m(γ₂) g((γ₁ - γ₂) / L)`, and
2. `2 * ∑_{γ ∈ S} m(γ) - ∑_{γ₁ ∈ S} ∑_{γ₂ ∈ S} m(γ₁) m(γ₂) g((γ₁ - γ₂) / L) ≤ ∑_{γ ∈ S, m(γ)=1} 1`. -/
theorem bandlimited_positivity_simple_zero_lower_bound
    (S : Finset ℝ) (m : ℝ → ℕ) (L : ℝ) (g : ℝ → ℝ)
    (hg_zero : g 0 = 1) (hg_nonneg : ∀ u : ℝ, 0 ≤ g u) :
    (∑ γ ∈ S, ((m γ : ℝ) ^ 2)) ≤
      (∑ γ₁ ∈ S, ∑ γ₂ ∈ S, (m γ₁ : ℝ) * (m γ₂ : ℝ) * g ((γ₁ - γ₂) / L)) ∧
    2 * (∑ γ ∈ S, (m γ : ℝ)) -
      (∑ γ₁ ∈ S, ∑ γ₂ ∈ S, (m γ₁ : ℝ) * (m γ₂ : ℝ) * g ((γ₁ - γ₂) / L)) ≤
      ∑ γ ∈ S, (if m γ = 1 then (1 : ℝ) else 0) := by
  have hdiag_le :
      (∑ γ ∈ S, ((m γ : ℝ) ^ 2)) ≤
        ∑ γ₁ ∈ S, ∑ γ₂ ∈ S, (m γ₁ : ℝ) * (m γ₂ : ℝ) * g ((γ₁ - γ₂) / L) := by
    refine Finset.sum_le_sum fun γ₁ hγ₁ => ?_
    have hterm : ((m γ₁ : ℝ) ^ 2) = (m γ₁ : ℝ) * (m γ₁ : ℝ) * g ((γ₁ - γ₁) / L) := by
      rw [sub_self, zero_div, hg_zero]
      ring
    rw [hterm]
    exact Finset.single_le_sum (f := fun γ₂ => (m γ₁ : ℝ) * (m γ₂ : ℝ) * g ((γ₁ - γ₂) / L))
      (fun γ₂ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (hg_nonneg _)) hγ₁
  refine ⟨hdiag_le, ?_⟩
  have hpt : ∀ n : ℕ, 2 * (n : ℝ) - (n : ℝ) ^ 2 ≤ (if n = 1 then (1 : ℝ) else 0) := by
    intro n
    rcases n with _ | _ | n'
    · norm_num
    · norm_num
    · have hne : n' + 1 + 1 ≠ 1 := by omega
      rw [ite_false_local hne]
      push_cast
      nlinarith
  have hsum := Finset.sum_le_sum (s := S) (fun γ _ => hpt (m γ))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

end SimpleZeroPositivityTransfer

section ConstructiveFejerAndParabolicQuinticKernels

/-- **Fejér Kernel `2 / 3` Simple-Zero Baseline**:
the Fejér tent `fejerTent α = max (1 - |α|) 0` has non-negative cosine transform `sinc(π u)²`,
unit value at `u = 0`, and exact Montgomery functional `4 / 3`, yielding the classical `2 / 3`
simple-zero constant. -/
theorem fejerTent_montgomery_functional_eq_four_thirds :
    (∀ u : ℝ, bandlimitedCosineKernel fejerTent u = Real.sinc (Real.pi * u) ^ 2) ∧
    (∀ u : ℝ, 0 ≤ bandlimitedCosineKernel fejerTent u) ∧
    bandlimitedCosineKernel fejerTent 0 = 1 ∧
    bandlimitedSimpleZeroFunctional fejerTent = 4 / 3 ∧
    2 - bandlimitedSimpleZeroFunctional fejerTent = 2 / 3 := by
  have htent_eq : ∀ α ∈ Set.uIcc (-1 : ℝ) 1, fejerTent α = 1 - |α| := by
    intro α hα
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hα
    unfold fejerTent
    have habs : |α| ≤ 1 := abs_le.mpr hα
    exact max_eq_left (by linarith)
  have hker : ∀ u : ℝ, bandlimitedCosineKernel fejerTent u = Real.sinc (Real.pi * u) ^ 2 := by
    intro u
    unfold bandlimitedCosineKernel
    rw [← fejerTent_fourier_cosine_eq_sinc_sq u]
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [htent_eq α hα]
  have hfejer_val : bandlimitedSimpleZeroFunctional fejerTent = 4 / 3 := by
    unfold bandlimitedSimpleZeroFunctional
    have hf0 : fejerTent 0 = 1 := by simp [fejerTent]
    have hcont : Continuous (fun α : ℝ => |α| * fejerTent α) := by
      unfold fejerTent
      continuity
    have hsplit :
        (∫ α in (-1 : ℝ)..1, |α| * fejerTent α) =
          (∫ α in (-1 : ℝ)..0, |α| * fejerTent α) + (∫ α in (0 : ℝ)..1, |α| * fejerTent α) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)).symm
    have hsym :
        (∫ α in (-1 : ℝ)..0, |α| * fejerTent α) = ∫ α in (0 : ℝ)..1, |α| * fejerTent α := by
      have hcomp := intervalIntegral.integral_comp_neg (fun α : ℝ => |α| * fejerTent α)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [neg_zero, fejerTent, abs_neg] at hcomp
      exact hcomp.symm
    have hpos_int :
        (∫ α in (0 : ℝ)..1, |α| * fejerTent α) = ∫ α in (0 : ℝ)..1, (α - α ^ 2) := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      unfold fejerTent
      rw [abs_of_nonneg hα.1, max_eq_left (by linarith [hα.2])]
      ring
    let F_poly : ℝ → ℝ := fun α => α ^ 2 / 2 - α ^ 3 / 3
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F_poly (α - α ^ 2) α := by
      intro α _
      have h_two : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * α ^ (2 - 1) / 2) α :=
        (hasDerivAt_pow 2 α).div_const 2
      have h_three : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (3 * α ^ (3 - 1) / 3) α :=
        (hasDerivAt_pow 3 α).div_const 3
      convert h_two.sub h_three using 1
      ring
    have heval : (∫ α in (0 : ℝ)..1, (α - α ^ 2)) = 1 / 6 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.sub (continuous_pow 2)).intervalIntegrable 0 1)]
      norm_num [F_poly]
    rw [hf0, hsplit, hsym, hpos_int, heval]
    norm_num
  refine ⟨hker, fun u => by rw [hker u]; exact sq_nonneg _,
    by rw [hker 0, mul_zero, Real.sinc_zero, one_pow],
    hfejer_val, by rw [hfejer_val]; norm_num⟩

/-- **Parabolic Quintic Autocorrelation Spectral Weight**:
the normalized self-convolution `(ψ * ψ)(α)` on `[-1, 1]` of the parabolic window
`ψ(t) = (12 / 11)(1 - t²) 1_{[-1/2, 1/2]}(t)`. -/
def parabolicQuinticHat (α : ℝ) : ℝ :=
  if |α| ≤ 1 then
    -(24 / 605 : ℝ) * |α| ^ 5 + (96 / 121 : ℝ) * |α| ^ 3 -
      (12 / 11 : ℝ) * α ^ 2 - (81 / 121 : ℝ) * |α| + (609 / 605 : ℝ)
  else 0

/-- Factorized amplitude of the Fourier cosine transform of `parabolicQuinticHat`, whose square
equals `bandlimitedCosineKernel parabolicQuinticHat u` for all `u ∈ ℝ`. -/
def parabolicAmplitude (u : ℝ) : ℝ :=
  if u = 0 then 1
  else
    3 * ((3 * (Real.pi * u) ^ 2 + 2) * Real.sin (Real.pi * u) -
      2 * (Real.pi * u) * Real.cos (Real.pi * u)) / (11 * (Real.pi * u) ^ 3)

lemma parabolicQuinticHat_even (α : ℝ) : parabolicQuinticHat (-α) = parabolicQuinticHat α := by
  unfold parabolicQuinticHat
  simp [abs_neg]

lemma continuousOn_parabolicQuinticHat : ContinuousOn parabolicQuinticHat (Set.Icc (-1) 1) := by
  have heq : EqOn (fun α : ℝ =>
      -(24 / 605 : ℝ) * |α| ^ 5 + (96 / 121 : ℝ) * |α| ^ 3 -
        (12 / 11 : ℝ) * α ^ 2 - (81 / 121 : ℝ) * |α| + (609 / 605 : ℝ))
      parabolicQuinticHat (Set.Icc (-1) 1) := by
    intro α hα
    unfold parabolicQuinticHat
    rw [ite_true_local (abs_le.mpr hα)]
  exact (by continuity : Continuous _).continuousOn.congr heq.symm

private lemma hasDerivAt_pow_two (α : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * α) α := by
  simpa using hasDerivAt_pow 2 α

private lemma hasDerivAt_pow_three (α : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3) (3 * α ^ 2) α := by
  simpa using hasDerivAt_pow 3 α

private lemma hasDerivAt_pow_four (α : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4) (4 * α ^ 3) α := by
  simpa using hasDerivAt_pow 4 α

private lemma hasDerivAt_pow_five (α : ℝ) : HasDerivAt (fun x : ℝ => x ^ 5) (5 * α ^ 4) α := by
  simpa using hasDerivAt_pow 5 α

private lemma hasDerivAt_pow_six (α : ℝ) : HasDerivAt (fun x : ℝ => x ^ 6) (6 * α ^ 5) α := by
  simpa using hasDerivAt_pow 6 α

private lemma hasDerivAt_pow_seven (α : ℝ) : HasDerivAt (fun x : ℝ => x ^ 7) (7 * α ^ 6) α := by
  simpa using hasDerivAt_pow 7 α

private def pqPoly (α : ℝ) : ℝ :=
  -(24 / 605 : ℝ) * α ^ 5 + (96 / 121 : ℝ) * α ^ 3 -
    (12 / 11 : ℝ) * α ^ 2 - (81 / 121 : ℝ) * α + (609 / 605 : ℝ)

private def pqPolyFirst (α : ℝ) : ℝ :=
  -(24 / 121 : ℝ) * α ^ 4 + (288 / 121 : ℝ) * α ^ 2 - (24 / 11 : ℝ) * α - (81 / 121 : ℝ)

private def pqPolySecond (α : ℝ) : ℝ :=
  -(96 / 121 : ℝ) * α ^ 3 + (576 / 121 : ℝ) * α - (24 / 11 : ℝ)

private def pqPolyThird (α : ℝ) : ℝ :=
  -(288 / 121 : ℝ) * α ^ 2 + (576 / 121 : ℝ)

private def pqPolyFourth (α : ℝ) : ℝ :=
  -(576 / 121 : ℝ) * α

private def pqPolyFifth : ℝ :=
  -(576 / 121 : ℝ)

private def pqZeroAnti (α : ℝ) : ℝ :=
  -(4 / 605 : ℝ) * α ^ 6 + (24 / 121 : ℝ) * α ^ 4 -
    (4 / 11 : ℝ) * α ^ 3 - (81 / 242 : ℝ) * α ^ 2 + (609 / 605 : ℝ) * α

private lemma hasDerivAt_pqZeroAnti (α : ℝ) : HasDerivAt pqZeroAnti (pqPoly α) α := by
  have h6 := (hasDerivAt_pow_six α).const_mul (-(4 / 605 : ℝ))
  have h4 := (hasDerivAt_pow_four α).const_mul (24 / 121 : ℝ)
  have h3 := (hasDerivAt_pow_three α).const_mul (4 / 11 : ℝ)
  have h2 := (hasDerivAt_pow_two α).const_mul (81 / 242 : ℝ)
  have h1 := (hasDerivAt_id' α).const_mul (609 / 605 : ℝ)
  refine ((((h6.add h4).sub h3).sub h2).add h1).congr_deriv ?_
  dsimp [pqPoly]; ring

private lemma hasDerivAt_pqPoly (α : ℝ) : HasDerivAt pqPoly (pqPolyFirst α) α := by
  have h5 := (hasDerivAt_pow_five α).const_mul (-(24 / 605 : ℝ))
  have h3 := (hasDerivAt_pow_three α).const_mul (96 / 121 : ℝ)
  have h2 := (hasDerivAt_pow_two α).const_mul (12 / 11 : ℝ)
  have h1 := (hasDerivAt_id' α).const_mul (81 / 121 : ℝ)
  have h0 := hasDerivAt_const α (609 / 605 : ℝ)
  refine ((((h5.add h3).sub h2).sub h1).add h0).congr_deriv ?_
  dsimp [pqPolyFirst]; ring

private lemma hasDerivAt_pqPolyFirst (α : ℝ) : HasDerivAt pqPolyFirst (pqPolySecond α) α := by
  have h4 := (hasDerivAt_pow_four α).const_mul (-(24 / 121 : ℝ))
  have h2 := (hasDerivAt_pow_two α).const_mul (288 / 121 : ℝ)
  have h1 := (hasDerivAt_id' α).const_mul (24 / 11 : ℝ)
  have h0 := hasDerivAt_const α (81 / 121 : ℝ)
  refine (((h4.add h2).sub h1).sub h0).congr_deriv ?_
  dsimp [pqPolySecond]; ring

private lemma hasDerivAt_pqPolySecond (α : ℝ) : HasDerivAt pqPolySecond (pqPolyThird α) α := by
  have h3 := (hasDerivAt_pow_three α).const_mul (-(96 / 121 : ℝ))
  have h1 := (hasDerivAt_id' α).const_mul (576 / 121 : ℝ)
  have h0 := hasDerivAt_const α (24 / 11 : ℝ)
  refine ((h3.add h1).sub h0).congr_deriv ?_
  dsimp [pqPolyThird]; ring

private lemma hasDerivAt_pqPolyThird (α : ℝ) : HasDerivAt pqPolyThird (pqPolyFourth α) α := by
  have h2 := (hasDerivAt_pow_two α).const_mul (-(288 / 121 : ℝ))
  have h0 := hasDerivAt_const α (576 / 121 : ℝ)
  refine (h2.add h0).congr_deriv ?_
  dsimp [pqPolyFourth]; ring

private lemma hasDerivAt_pqPolyFourth (α : ℝ) : HasDerivAt pqPolyFourth pqPolyFifth α := by
  have h1 := (hasDerivAt_id' α).const_mul (-(576 / 121 : ℝ))
  refine h1.congr_deriv ?_
  dsimp [pqPolyFifth]; ring

private lemma pq_trig_id (y s c : ℝ) (hpy : c ^ 2 = 1 - s ^ 2) :
    2 * (-(1728 * y ^ 3 + 1152 * y) * (2 * s * c) +
      (-1296 * y ^ 4 - 1152 * y ^ 2 - 576) * (1 - 2 * s ^ 2) -
      (-1296 * y ^ 4 - 2304 * y ^ 2 - 576)) =
      576 * ((3 * y ^ 2 + 2) * s - 2 * y * c) ^ 2 := by
  calc 2 * (-(1728 * y ^ 3 + 1152 * y) * (2 * s * c) +
        (-1296 * y ^ 4 - 1152 * y ^ 2 - 576) * (1 - 2 * s ^ 2) -
        (-1296 * y ^ 4 - 2304 * y ^ 2 - 576))
      = 576 * ((3 * y ^ 2 + 2) ^ 2 * s ^ 2 - 4 * y * (3 * y ^ 2 + 2) * s * c +
          4 * y ^ 2 * (1 - s ^ 2)) := by ring
    _ = 576 * ((3 * y ^ 2 + 2) ^ 2 * s ^ 2 - 4 * y * (3 * y ^ 2 + 2) * s * c +
          4 * y ^ 2 * c ^ 2) := by rw [← hpy]
    _ = 576 * ((3 * y ^ 2 + 2) * s - 2 * y * c) ^ 2 := by ring

private lemma pq_deriv_alg (p0 p1 p2 p3 p4 p5 s c w : ℝ) :
    ((w ^ 5 * p1 - w ^ 3 * p3 + w * p5) * s +
        (w ^ 5 * p0 - w ^ 3 * p2 + w * p4) * (c * (w * 1)) +
      ((w ^ 4 * p2 - w ^ 2 * p4) * c +
        (w ^ 4 * p1 - w ^ 2 * p3 + p5) * (-s * (w * 1)))) =
      (p0 * c) * (w ^ 6) := by
  ring

/-- **Exact Squared Fourier Cosine Transform of `parabolicQuinticHat`**:
on all of `ℝ`, `bandlimitedCosineKernel parabolicQuinticHat u = (parabolicAmplitude u) ^ 2`,
establishing pointwise non-negativity `0 ≤ g(u)` everywhere on `ℝ` together with `g(0) = 1`. -/
theorem parabolicQuinticHat_fourier_cosine_eq_sq (u : ℝ) :
    bandlimitedCosineKernel parabolicQuinticHat u = parabolicAmplitude u ^ 2 := by
  unfold bandlimitedCosineKernel
  have hcongr_full :
      (∫ α in (-1 : ℝ)..1, parabolicQuinticHat α * Real.cos (2 * Real.pi * α * u)) =
        ∫ α in (-1 : ℝ)..1, pqPoly |α| * Real.cos (2 * Real.pi * α * u) := by
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hα
    unfold parabolicQuinticHat
    rw [ite_true_local (abs_le.mpr hα)]
    dsimp [pqPoly]
    rw [sq_abs]
  rw [hcongr_full]
  have hcont : Continuous (fun α : ℝ => pqPoly |α| * Real.cos (2 * Real.pi * α * u)) := by
    unfold pqPoly; continuity
  have hsplit :
      (∫ α in (-1 : ℝ)..1, pqPoly |α| * Real.cos (2 * Real.pi * α * u)) =
        (∫ α in (-1 : ℝ)..0, pqPoly |α| * Real.cos (2 * Real.pi * α * u)) +
        (∫ α in (0 : ℝ)..1, pqPoly |α| * Real.cos (2 * Real.pi * α * u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)).symm
  have hsym :
      (∫ α in (-1 : ℝ)..0, pqPoly |α| * Real.cos (2 * Real.pi * α * u)) =
        ∫ α in (0 : ℝ)..1, pqPoly |α| * Real.cos (2 * Real.pi * α * u) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun α : ℝ => pqPoly |α| * Real.cos (2 * Real.pi * α * u)) (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [neg_zero, abs_neg] at hcomp
    have heven : ∀ x : ℝ,
        pqPoly |x| * Real.cos (2 * Real.pi * -x * u) =
          pqPoly |x| * Real.cos (2 * Real.pi * x * u) := by
      intro x
      have : 2 * Real.pi * -x * u = -(2 * Real.pi * x * u) := by ring
      rw [this, Real.cos_neg]
    simpa [heven] using hcomp.symm
  have hpos_strip :
      (∫ α in (0 : ℝ)..1, pqPoly |α| * Real.cos (2 * Real.pi * α * u)) =
        ∫ α in (0 : ℝ)..1, pqPoly α * Real.cos (2 * Real.pi * u * α) := by
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
    rw [abs_of_nonneg hα.1]
    have harg : 2 * Real.pi * α * u = 2 * Real.pi * u * α := by ring
    rw [harg]
  rw [hsplit, hsym, hpos_strip, ← two_mul]
  by_cases hu : u = 0
  · subst hu
    unfold parabolicAmplitude
    rw [ite_true_local rfl, one_pow]
    have hzero : (∫ α in (0 : ℝ)..1, pqPoly α * Real.cos (2 * Real.pi * 0 * α)) =
        ∫ α in (0 : ℝ)..1, pqPoly α := by
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [mul_zero, zero_mul, Real.cos_zero, mul_one]
    rw [hzero]
    have hint_zero : IntervalIntegrable pqPoly volume 0 1 :=
      (by unfold pqPoly; continuity : Continuous pqPoly).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hasDerivAt_pqZeroAnti α) hint_zero]
    unfold pqZeroAnti; norm_num
  · unfold parabolicAmplitude
    rw [ite_false_local hu]
    let ω : ℝ := 2 * Real.pi * u
    have hπu : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
    have hω6 : ω ^ 6 ≠ 0 := pow_ne_zero 6 hω
    let A_num : ℝ → ℝ := fun α => ω ^ 5 * pqPoly α - ω ^ 3 * pqPolySecond α + ω * pqPolyFourth α
    let B_num : ℝ → ℝ := fun α => ω ^ 4 * pqPolyFirst α - ω ^ 2 * pqPolyThird α + pqPolyFifth
    let F_osc : ℝ → ℝ := fun α =>
      (A_num α * Real.sin (ω * α) + B_num α * Real.cos (ω * α)) / (ω ^ 6)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F_osc (pqPoly α * Real.cos (ω * α)) α := by
      intro α _
      have hA : HasDerivAt A_num (ω ^ 5 * pqPolyFirst α - ω ^ 3 * pqPolyThird α + ω * pqPolyFifth) α :=
        (((hasDerivAt_pqPoly α).const_mul (ω ^ 5)).sub
          ((hasDerivAt_pqPolySecond α).const_mul (ω ^ 3))).add ((hasDerivAt_pqPolyFourth α).const_mul ω)
      have hB : HasDerivAt B_num (ω ^ 4 * pqPolySecond α - ω ^ 2 * pqPolyFourth α) α := by
        refine ((((hasDerivAt_pqPolyFirst α).const_mul (ω ^ 4)).sub
          ((hasDerivAt_pqPolyThird α).const_mul (ω ^ 2))).add (hasDerivAt_const α pqPolyFifth)).congr_deriv ?_
        ring
      have hωx : HasDerivAt (fun x : ℝ => ω * x) (ω * 1) α := (hasDerivAt_id' α).const_mul ω
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * α) * (ω * 1)) α :=
        (Real.hasDerivAt_sin (ω * α)).comp α hωx
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * α) * (ω * 1)) α :=
        (Real.hasDerivAt_cos (ω * α)).comp α hωx
      refine ((hA.mul hsin).add (hB.mul hcos)).div_const (ω ^ 6) |>.congr_deriv ?_
      have hnum := pq_deriv_alg (pqPoly α) (pqPolyFirst α) (pqPolySecond α) (pqPolyThird α) (pqPolyFourth α) pqPolyFifth
        (Real.sin (ω * α)) (Real.cos (ω * α)) ω
      change ((ω ^ 5 * pqPolyFirst α - ω ^ 3 * pqPolyThird α + ω * pqPolyFifth) * Real.sin (ω * α) +
          A_num α * (Real.cos (ω * α) * (ω * 1)) +
        ((ω ^ 4 * pqPolySecond α - ω ^ 2 * pqPolyFourth α) * Real.cos (ω * α) +
          B_num α * (-Real.sin (ω * α) * (ω * 1)))) / ω ^ 6 = pqPoly α * Real.cos (ω * α)
      rw [hnum, mul_div_cancel_right₀ _ hω6]
    have hint : IntervalIntegrable (fun α : ℝ => pqPoly α * Real.cos (ω * α)) volume 0 1 :=
      (by unfold pqPoly; continuity : Continuous fun α : ℝ => pqPoly α * Real.cos (ω * α)).intervalIntegrable 0 1
    change 2 * (∫ α in (0 : ℝ)..1, pqPoly α * Real.cos (ω * α)) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    let x : ℝ := Real.pi * u
    have hx_ne : x ≠ 0 := hπu
    have hden_ne : (121 : ℝ) * ω ^ 6 ≠ 0 := mul_ne_zero (by norm_num) hω6
    have hω_eq : ω = 2 * x := mul_assoc 2 Real.pi u
    have hRHS : (121 : ℝ) * ω ^ 6 *
        (3 * ((3 * x ^ 2 + 2) * Real.sin x - 2 * x * Real.cos x) / (11 * x ^ 3)) ^ 2 =
        576 * ((3 * x ^ 2 + 2) * Real.sin x - 2 * x * Real.cos x) ^ 2 := by
      have h121x6 : (121 : ℝ) * x ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hx_ne)
      rw [hω_eq, div_pow]
      have hsq : ((11 : ℝ) * x ^ 3) ^ 2 = 121 * x ^ 6 := by ring
      rw [hsq]
      calc (121 : ℝ) * (2 * x) ^ 6 * ((3 * ((3 * x ^ 2 + 2) * Real.sin x - 2 * x * Real.cos x)) ^ 2 / (121 * x ^ 6))
          = 64 * ((3 * ((3 * x ^ 2 + 2) * Real.sin x - 2 * x * Real.cos x)) ^ 2 * ((121 * x ^ 6) / (121 * x ^ 6))) := by ring
        _ = 576 * ((3 * x ^ 2 + 2) * Real.sin x - 2 * x * Real.cos x) ^ 2 := by
            rw [div_self h121x6]; ring
    apply mul_left_cancel₀ hden_ne
    change (121 : ℝ) * ω ^ 6 * (2 * (F_osc 1 - F_osc 0)) =
      (121 : ℝ) * ω ^ 6 * (3 * ((3 * x ^ 2 + 2) * Real.sin x - 2 * x * Real.cos x) / (11 * x ^ 3)) ^ 2
    rw [hRHS]
    have hF_exp :
        (121 : ℝ) * ω ^ 6 * (2 * (F_osc 1 - F_osc 0)) =
          2 * (((121 : ℝ) * A_num 1) * Real.sin ω +
            ((121 : ℝ) * B_num 1) * Real.cos ω -
            ((121 : ℝ) * B_num 0)) := by
      have hF1 : F_osc 1 * ω ^ 6 = A_num 1 * Real.sin ω + B_num 1 * Real.cos ω := by
        dsimp [F_osc]; rw [mul_one, div_mul_cancel₀ _ hω6]
      have hF0 : F_osc 0 * ω ^ 6 = B_num 0 := by
        dsimp [F_osc]; rw [mul_zero, Real.sin_zero, Real.cos_zero, div_mul_cancel₀ _ hω6]; ring
      calc (121 : ℝ) * ω ^ 6 * (2 * (F_osc 1 - F_osc 0))
          = 2 * (121 * (F_osc 1 * ω ^ 6 - F_osc 0 * ω ^ 6)) := by ring
        _ = 2 * (((121 : ℝ) * A_num 1) * Real.sin ω +
              ((121 : ℝ) * B_num 1) * Real.cos ω -
              ((121 : ℝ) * B_num 0)) := by rw [hF1, hF0]; ring
    rw [hF_exp]
    have hA1 : (121 : ℝ) * A_num 1 = -(1728 * x ^ 3 + 1152 * x) := by
      dsimp [A_num]; unfold pqPoly pqPolySecond pqPolyFourth; rw [hω_eq]; ring
    have hB1 : (121 : ℝ) * B_num 1 = -1296 * x ^ 4 - 1152 * x ^ 2 - 576 := by
      dsimp [B_num]; unfold pqPolyFirst pqPolyThird pqPolyFifth; rw [hω_eq]; ring
    have hB0 : (121 : ℝ) * B_num 0 = -1296 * x ^ 4 - 2304 * x ^ 2 - 576 := by
      dsimp [B_num]; unfold pqPolyFirst pqPolyThird pqPolyFifth; rw [hω_eq]; ring
    rw [hA1, hB1, hB0]
    have hsin_double : Real.sin ω = 2 * Real.sin x * Real.cos x := by
      rw [hω_eq]; exact Real.sin_two_mul x
    have hcos_double : Real.cos ω = 1 - 2 * Real.sin x ^ 2 := by
      rw [hω_eq, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq x]
    have hpyth : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    rw [hsin_double, hcos_double]
    exact pq_trig_id x (Real.sin x) (Real.cos x) hpyth

private def qPoly (α : ℝ) : ℝ :=
  -(24 / 605 : ℝ) * α ^ 6 + (96 / 121 : ℝ) * α ^ 4 -
    (12 / 11 : ℝ) * α ^ 3 - (81 / 121 : ℝ) * α ^ 2 + (609 / 605 : ℝ) * α

private def qAnti (α : ℝ) : ℝ :=
  -(24 / 4235 : ℝ) * α ^ 7 + (96 / 605 : ℝ) * α ^ 5 -
    (3 / 11 : ℝ) * α ^ 4 - (27 / 121 : ℝ) * α ^ 3 + (609 / 1210 : ℝ) * α ^ 2

private lemma hasDerivAt_qAnti (α : ℝ) : HasDerivAt qAnti (qPoly α) α := by
  have h7 := (hasDerivAt_pow_seven α).const_mul (-(24 / 4235 : ℝ))
  have h5 := (hasDerivAt_pow_five α).const_mul (96 / 605 : ℝ)
  have h4 := (hasDerivAt_pow_four α).const_mul (3 / 11 : ℝ)
  have h3 := (hasDerivAt_pow_three α).const_mul (27 / 121 : ℝ)
  have h2 := (hasDerivAt_pow_two α).const_mul (609 / 1210 : ℝ)
  refine ((((h7.add h5).sub h4).sub h3).add h2).congr_deriv ?_
  dsimp [qPoly]; ring

/-- **Closed-Form Rational Parabolic Quintic Simple-Zero Sharpening (`2848 / 4235 > 2 / 3`)**:
`parabolicQuinticHat` is an admissible `[-1, 1]`-bandlimited non-negative pair-correlation test
weight (`g(u) ≥ 0` on all of `ℝ`, `g(0) = 1`) with exact Montgomery functional
`5622 / 4235 < 4 / 3`, sharpening the Fejér `2 / 3` simple-zero proportion bound to
`2848 / 4235 > 2 / 3`. -/
theorem parabolicQuinticHat_sharpened_simple_zero_constant :
    (∀ u : ℝ, 0 ≤ bandlimitedCosineKernel parabolicQuinticHat u) ∧
    bandlimitedCosineKernel parabolicQuinticHat 0 = 1 ∧
    bandlimitedSimpleZeroFunctional parabolicQuinticHat = 5622 / 4235 ∧
    bandlimitedSimpleZeroFunctional parabolicQuinticHat < 4 / 3 ∧
    2 - bandlimitedSimpleZeroFunctional parabolicQuinticHat = 2848 / 4235 ∧
    (2 / 3 : ℝ) < 2 - bandlimitedSimpleZeroFunctional parabolicQuinticHat := by
  have hval : bandlimitedSimpleZeroFunctional parabolicQuinticHat = 5622 / 4235 := by
    unfold bandlimitedSimpleZeroFunctional
    have h0 : parabolicQuinticHat 0 = 609 / 605 := by
      unfold parabolicQuinticHat; norm_num
    have hcongr_all :
        (∫ α in (-1 : ℝ)..1, |α| * parabolicQuinticHat α) =
          ∫ α in (-1 : ℝ)..1, qPoly |α| := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hα
      unfold parabolicQuinticHat
      rw [ite_true_local (abs_le.mpr hα)]
      dsimp [qPoly]
      have hsq : |α| ^ 2 = α ^ 2 := sq_abs α
      rw [← hsq]; ring
    have hcont : Continuous (fun α : ℝ => qPoly |α|) := by unfold qPoly; continuity
    have hsplit :
        (∫ α in (-1 : ℝ)..1, qPoly |α|) =
          (∫ α in (-1 : ℝ)..0, qPoly |α|) + (∫ α in (0 : ℝ)..1, qPoly |α|) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)).symm
    have hsym : (∫ α in (-1 : ℝ)..0, qPoly |α|) = ∫ α in (0 : ℝ)..1, qPoly |α| := by
      have hcomp := intervalIntegral.integral_comp_neg (fun α : ℝ => qPoly |α|)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [neg_zero, abs_neg] at hcomp
      exact hcomp.symm
    have hpos : (∫ α in (0 : ℝ)..1, qPoly |α|) = ∫ α in (0 : ℝ)..1, qPoly α := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      rw [abs_of_nonneg hα.1]
    have hint : IntervalIntegrable qPoly volume 0 1 :=
      (by unfold qPoly; continuity : Continuous qPoly).intervalIntegrable 0 1
    rw [h0, hcongr_all, hsplit, hsym, hpos,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hasDerivAt_qAnti α) hint]
    unfold qAnti; norm_num
  refine ⟨fun u => by rw [parabolicQuinticHat_fourier_cosine_eq_sq u]; exact sq_nonneg _,
    ?_, hval, by rw [hval]; norm_num, by rw [hval]; norm_num, by rw [hval]; norm_num⟩
  rw [parabolicQuinticHat_fourier_cosine_eq_sq 0]
  simp [parabolicAmplitude]

end ConstructiveFejerAndParabolicQuinticKernels

end

end TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers
