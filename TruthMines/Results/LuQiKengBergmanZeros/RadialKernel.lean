module

public import TruthMines.Results.LuQiKengBergmanZeros.Hartogs
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Explicit Reproducing Kernel for the Radial Weight `f(z) = 1 - |z|` (Lemma 2.3)

This module proves Lemma 2.3 of `papers/lu-qi-keng-bergman-kernel-zeros/main.tex`:

1. `radialWeight z := 1 - ‖z‖` and `isHartogsWeight_radialWeight`.
2. `radialKernelG v := 12 * (1 + v) / (1 - v) ^ 4` and
   `radialKernelG' v := 12 * (5 + 3 * v) / (1 - v) ^ 5`, with derivative `hasDerivAt_radialKernelG`,
   power series `hasSum_radialKernelG` (`∑ 2(n+1)(n+2)(2n+3) v^n`), and uniform bounds
   `‖G v‖ ≤ G ρ`, `‖G' v‖ ≤ G' ρ` for `‖v‖ ≤ ρ < 1`, including `G(3/4) = 5376 < 2^13` and
   `G'(3/4) = 89088 < 2^17`.
3. `integral_radialWeight_sq`: `∫ z in unitDisk, (2 * π)⁻¹ * (1 - ‖z‖)^2 = 1 / 12`.
4. `weightedKernel_radialWeight`: for `p, q ∈ 𝔻`,
   `weightedKernel radialWeight p q = radialKernelG (p * starRingEnd ℂ q)`, proved directly from
   Mathlib's 1D Taylor series `Complex.hasSum_taylorSeries_on_ball`, polar coordinates, and
   `weightedKernel_unique_reproducing`.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Real ENNReal

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Definitions and basic algebraic / analytic bounds for `G` and `G'` -/

/-- The unperturbed radial weight `f(z) = 1 - ‖z‖` on `𝔻`. -/
noncomputable def radialWeight (z : ℂ) : ℝ := 1 - ‖z‖

lemma isHartogsWeight_radialWeight : IsHartogsWeight radialWeight where
  continuousOn := (continuous_const.sub continuous_norm).continuousOn
  pos := fun z hz ↦ by
    have : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    unfold radialWeight; linarith
  bounded := ⟨1, fun z _ ↦ by unfold radialWeight; linarith [norm_nonneg z]⟩

/-- The explicit radial Bergman kernel profile `G(v) = 12 (1 + v) / (1 - v)⁴`. -/
noncomputable def radialKernelG (v : ℂ) : ℂ := 12 * (1 + v) / (1 - v) ^ 4

/-- Real-valued version `G(x) = 12 (1 + x) / (1 - x)⁴`. -/
noncomputable def radialKernelGReal (x : ℝ) : ℝ := 12 * (1 + x) / (1 - x) ^ 4

/-- The complex derivative `G'(v) = 12 (5 + 3 v) / (1 - v)⁵`. -/
noncomputable def radialKernelG' (v : ℂ) : ℂ := 12 * (5 + 3 * v) / (1 - v) ^ 5

/-- Real-valued version `G'(x) = 12 (5 + 3 x) / (1 - x)⁵`. -/
noncomputable def radialKernelG'Real (x : ℝ) : ℝ := 12 * (5 + 3 * x) / (1 - x) ^ 5

/-- Taylor coefficients `a_n = 2 (n + 1)(n + 2)(2 n + 3)` of `G(v)`. -/
def radialCoeff (n : ℕ) : ℝ := 2 * (n + 1 : ℝ) * (n + 2 : ℝ) * (2 * n + 3 : ℝ)

lemma radialCoeff_pos (n : ℕ) : 0 < radialCoeff n := by
  unfold radialCoeff; positivity

lemma radialKernelG_ofReal (x : ℝ) :
    radialKernelG (x : ℂ) = (radialKernelGReal x : ℂ) := by
  simp [radialKernelG, radialKernelGReal]

lemma radialKernelG_conj (v : ℂ) :
    starRingEnd ℂ (radialKernelG v) = radialKernelG (starRingEnd ℂ v) := by
  simp [radialKernelG, map_div₀, map_mul, map_add, map_sub, map_pow, map_ofNat]

lemma hasDerivAt_radialKernelG {v : ℂ} (hv : v ≠ 1) :
    HasDerivAt radialKernelG (radialKernelG' v) v := by
  unfold radialKernelG radialKernelG'
  have h1 : HasDerivAt (fun z : ℂ ↦ 12 * (1 + z)) 12 v := by
    simpa using ((hasDerivAt_id v).const_add (1 : ℂ)).const_mul (12 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ 4) (-4 * (1 - v) ^ 3) v := by
    have hsub0 : HasDerivAt (fun z : ℂ ↦ 1 - z) (0 - 1 : ℂ) v :=
      (hasDerivAt_const v (1 : ℂ)).sub (hasDerivAt_id v)
    rw [zero_sub] at hsub0
    convert hsub0.pow 4 using 1
    ring
  have hne : 1 - v ≠ 0 := sub_ne_zero.mpr hv.symm
  have hdiv := h1.div h2 (pow_ne_zero 4 hne)
  convert hdiv using 1
  field_simp [hne]
  ring

lemma norm_radialKernelG_le {v : ℂ} {ρ : ℝ} (hρ1 : ρ < 1) (hv : ‖v‖ ≤ ρ) :
    ‖radialKernelG v‖ ≤ radialKernelGReal ρ := by
  unfold radialKernelG radialKernelGReal
  have hρ0 : 0 ≤ ρ := (norm_nonneg v).trans hv
  have hden : 1 - ρ ≤ ‖1 - v‖ := by
    have h1 : 1 - ‖v‖ ≤ ‖1 - v‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) v
    linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hnum : ‖1 + v‖ ≤ 1 + ρ := by
    have h1 : ‖1 + v‖ ≤ 1 + ‖v‖ := by simpa using norm_add_le (1 : ℂ) v
    linarith
  rw [norm_div, norm_mul, norm_pow]
  have h12 : ‖(12 : ℂ)‖ = (12 : ℝ) := by norm_num
  rw [h12]
  have hpow : (1 - ρ) ^ 4 ≤ ‖1 - v‖ ^ 4 := pow_le_pow_left₀ h1ρ.le hden 4
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hpow

lemma norm_radialKernelG'_le {v : ℂ} {ρ : ℝ} (hρ1 : ρ < 1) (hv : ‖v‖ ≤ ρ) :
    ‖radialKernelG' v‖ ≤ radialKernelG'Real ρ := by
  unfold radialKernelG' radialKernelG'Real
  have hρ0 : 0 ≤ ρ := (norm_nonneg v).trans hv
  have hden : 1 - ρ ≤ ‖1 - v‖ := by
    have h1 : 1 - ‖v‖ ≤ ‖1 - v‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) v
    linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hnum : ‖5 + 3 * v‖ ≤ 5 + 3 * ρ := by
    have h1 : ‖5 + 3 * v‖ ≤ ‖(5 : ℂ)‖ + ‖(3 : ℂ) * v‖ := norm_add_le _ _
    have h5 : ‖(5 : ℂ)‖ = 5 := by norm_num
    have h3 : ‖(3 : ℂ) * v‖ = 3 * ‖v‖ := by rw [norm_mul]; norm_num
    linarith
  rw [norm_div, norm_mul, norm_pow]
  have h12 : ‖(12 : ℂ)‖ = (12 : ℝ) := by norm_num
  rw [h12]
  have hpow : (1 - ρ) ^ 5 ≤ ‖1 - v‖ ^ 5 := pow_le_pow_left₀ h1ρ.le hden 5
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hpow

lemma radialKernelGReal_three_quarters : radialKernelGReal (3 / 4) = 5376 := by
  unfold radialKernelGReal; norm_num

lemma radialKernelG'Real_three_quarters : radialKernelG'Real (3 / 4) = 89088 := by
  unfold radialKernelG'Real; norm_num

lemma radialKernelGReal_three_quarters_lt : radialKernelGReal (3 / 4) < 2 ^ 13 := by
  rw [radialKernelGReal_three_quarters]; norm_num

lemma radialKernelG'Real_three_quarters_lt : radialKernelG'Real (3 / 4) < 2 ^ 17 := by
  rw [radialKernelG'Real_three_quarters]; norm_num

/-! ### Power series of `G(v)` on `‖v‖ < 1` -/

lemma summable_radialCoeff_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ radialCoeff n * r ^ n) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 0 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 0 hnorm
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have h3 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 hnorm
  have hcomb : Summable (fun n : ℕ ↦
      4 * ((n : ℝ) ^ 3 * r ^ n) + 18 * ((n : ℝ) ^ 2 * r ^ n) +
      26 * ((n : ℝ) ^ 1 * r ^ n) + 12 * ((n : ℝ) ^ 0 * r ^ n)) :=
    (((h3.mul_left 4).add (h2.mul_left 18)).add (h1.mul_left 26)).add (h0.mul_left 12)
  refine hcomb.congr (fun n ↦ ?_)
  unfold radialCoeff
  ring

lemma summable_radialCoeff_mul_pow {v : ℂ} (hv : ‖v‖ < 1) :
    Summable (fun n : ℕ ↦ (radialCoeff n : ℂ) * v ^ n) := by
  refine Summable.of_norm ?_
  have h := summable_radialCoeff_norm (norm_nonneg v) hv
  refine h.congr (fun n ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radialCoeff_pos n)]

private lemma hasSum_mul_one_sub {f : ℕ → ℂ} {v s : ℂ}
    (hf : HasSum (fun n ↦ f n * v ^ n) s) :
    HasSum (fun n ↦ (f n - (if n = 0 then 0 else f (n - 1))) * v ^ n) ((1 - v) * s) := by
  have hshift : HasSum (fun n ↦ (if n = 0 then (0 : ℂ) else f (n - 1)) * v ^ n) (v * s) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, add_tsub_cancel_right]
    have hmul := hf.mul_left v
    refine hmul.congr_fun (fun n ↦ ?_)
    ring
  have hsub := hf.sub hshift
  rw [show s - v * s = (1 - v) * s by ring] at hsub
  refine hsub.congr_fun (fun n ↦ ?_)
  ring

/-- Power series expansion `G(v) = ∑_{n=0}^∞ 2(n+1)(n+2)(2n+3) v^n` for `‖v‖ < 1`. -/
theorem hasSum_radialKernelG {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ ↦ (radialCoeff n : ℂ) * v ^ n) (radialKernelG v) := by
  obtain ⟨S, hS⟩ := summable_radialCoeff_mul_pow hv
  have h1 : HasSum (fun n : ℕ ↦ (12 * ((n : ℂ) + 1) ^ 2) * v ^ n) ((1 - v) * S) := by
    refine (hasSum_mul_one_sub hS).congr_fun (fun n ↦ ?_)
    congr 1
    cases n with
    | zero => simp [radialCoeff]; ring
    | succ k => simp [radialCoeff]; ring
  have h2 : HasSum (fun n : ℕ ↦ (12 * (2 * (n : ℂ) + 1)) * v ^ n) ((1 - v) ^ 2 * S) := by
    have := hasSum_mul_one_sub h1
    rw [show (1 - v) * ((1 - v) * S) = (1 - v) ^ 2 * S by ring] at this
    refine this.congr_fun (fun n ↦ ?_)
    congr 1
    cases n with
    | zero => simp
    | succ k => simp; ring
  have h3 : HasSum (fun n : ℕ ↦ ((if n = 0 then (12 : ℂ) else 24)) * v ^ n) ((1 - v) ^ 3 * S) := by
    have := hasSum_mul_one_sub h2
    rw [show (1 - v) * ((1 - v) ^ 2 * S) = (1 - v) ^ 3 * S by ring] at this
    refine this.congr_fun (fun n ↦ ?_)
    congr 1
    cases n with
    | zero => simp
    | succ k => simp; ring
  have h4 : HasSum (fun n : ℕ ↦ ((if n = 0 then (12 : ℂ) else if n = 1 then 12 else 0)) * v ^ n)
      ((1 - v) ^ 4 * S) := by
    have := hasSum_mul_one_sub h3
    rw [show (1 - v) * ((1 - v) ^ 3 * S) = (1 - v) ^ 4 * S by ring] at this
    refine this.congr_fun (fun n ↦ ?_)
    congr 1
    match n with
    | 0 => simp
    | 1 => norm_num
    | k + 2 => simp
  have hfin : HasSum (fun n : ℕ ↦ ((if n = 0 then (12 : ℂ) else if n = 1 then 12 else 0)) * v ^ n)
      (12 * (1 + v)) := by
    have hsum : HasSum (fun n : ℕ ↦ ((if n = 0 then (12 : ℂ) else if n = 1 then 12 else 0)) * v ^ n)
        (∑ n ∈ Finset.range 2, ((if n = 0 then (12 : ℂ) else if n = 1 then 12 else 0)) * v ^ n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn ↦ by
        simp only [Finset.mem_range, not_lt] at hn
        have h0 : n ≠ 0 := by omega
        have h1' : n ≠ 1 := by omega
        simp [h0, h1'])
    simpa [Finset.sum_range_succ, mul_add, add_mul] using hsum
  have heq : (1 - v) ^ 4 * S = 12 * (1 + v) := h4.unique hfin
  have h1v_ne : 1 - v ≠ 0 := by
    intro h0
    have : v = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hv
    exact lt_irrefl 1 hv
  have hS_eq : S = radialKernelG v := by
    unfold radialKernelG
    rw [eq_div_iff (pow_ne_zero 4 h1v_ne), mul_comm]
    exact heq
  rwa [← hS_eq]

/-! ### Elementary radial and angular integrals -/

/-- Radial monomial integral `∫₀¹ r^{2n+1} (1 - r)² dr = (2(n+1)(n+2)(2n+3))⁻¹`. -/
lemma integral_radial_monomial (n : ℕ) :
    ∫ r in (0 : ℝ)..(1 : ℝ), r ^ (2 * n + 1) * (1 - r) ^ 2 = (radialCoeff n)⁻¹ := by
  have hexp : ∀ r : ℝ, r ^ (2 * n + 1) * (1 - r) ^ 2 =
      r ^ (2 * n + 1) - 2 * r ^ (2 * n + 2) + r ^ (2 * n + 3) := fun r ↦ by ring
  simp_rw [hexp]
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 * n + 1)) volume 0 1 :=
    (continuous_pow _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ 2 * r ^ (2 * n + 2)) volume 0 1 :=
    (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 * n + 3)) volume 0 1 :=
    (continuous_pow _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  unfold radialCoeff
  have h1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have h3 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2, h3]
  ring

/-- Angular orthogonality integral `∫_{-π}^π exp(i k θ) dθ = 2π` if `k = 0`, else `0`. -/
lemma integral_exp_int_circle (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, mul_one, Complex.real_smul]
    push_cast; ring
  · simp only [hk, ↓reduceIte]
    have hki : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ ((k : ℂ) * Complex.I)⁻¹ * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have harg : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (t : ℂ) * Complex.I) ((k : ℂ) * Complex.I) θ := by
        have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        simpa [mul_assoc, mul_comm] using (hid.const_mul (k : ℂ)).mul_const Complex.I
      have hexp := harg.cexp
      have hmul := hexp.const_mul ((k : ℂ) * Complex.I)⁻¹
      convert hmul using 1
      field_simp [hki]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_eq : Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (k : ℂ) * (Real.pi : ℂ) * Complex.I =
          (k : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hexp_eq]

/-- Total weighted area `∫_𝔻 (1 - |z|)² dm = 1 / 12` (Lemma 2.3). -/
theorem integral_radialWeight_sq :
    ∫ z in unitDisk, (2 * Real.pi)⁻¹ * (radialWeight z) ^ 2 = 1 / 12 := by
  have hpolar :
      ∫ z in unitDisk, (2 * Real.pi)⁻¹ * (radialWeight z) ^ 2 =
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_unitDisk,
      ← Complex.integral_comp_polarCoord_symm]
    trans ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2)
    · rw [polarCoord_target,
        ← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      congr 1; ext ⟨ρ, θ⟩
      by_cases hmem : ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ∈ Set.Ioo (-Real.pi) Real.pi
      · have h1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hmem.1.1, hmem.2⟩
        have h2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
        have hdisk : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∈ unitDisk := by
          rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
            abs_of_pos hmem.1.1]
          exact hmem.1.2
        simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hdisk,
          smul_eq_mul, radialWeight, Complex.norm_polarCoord_symm, abs_of_pos hmem.1.1]
      · by_cases h1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
        · have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
          have hnotlt : ¬ ρ < 1 := fun hlt ↦ hmem ⟨⟨h1.1, hlt⟩, h1.2⟩
          have hdisk : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∉ unitDisk := by
            rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
              abs_of_pos h1.1]
            exact hnotlt
          simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem hdisk, smul_zero]
        · have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
          simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · rfl
  rw [hpolar]
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2)) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
  have hinner : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∫ _ in Set.Ioo (-Real.pi) Real.pi, ρ * ((2 * Real.pi)⁻¹ * (1 - ρ) ^ 2) =
        ρ * (1 - ρ) ^ 2 := by
    intro ρ _
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  have h0 := integral_radial_monomial 0
  simp only [mul_zero, zero_add, pow_one, radialCoeff, Nat.cast_zero] at h0
  rw [h0]
  norm_num

/-! ### Reproducing kernel of `H_f` (Lemma 2.3) -/

/-- Helper: for any holomorphic function `G` on `unitDisk`, the Taylor coefficients
`c_n = (n!)⁻¹ * iteratedDeriv n G 0` satisfy `Summable (fun n ↦ ‖c_n‖ * r^n)` for every `0 ≤ r < 1`. -/
private lemma summable_taylorCoeff_norm {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G unitDisk)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖((n.factorial : ℂ))⁻¹ * iteratedDeriv n G 0‖ * r ^ n) := by
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by simp only [ρ]; linarith
  have hrρ : r < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hmem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
    exact hρ1
  have hsum := Complex.hasSum_taylorSeries_on_ball hG hmem
  have hto0 : Tendsto (fun n : ℕ ↦ ‖((n.factorial : ℂ))⁻¹ * iteratedDeriv n G 0 * (ρ : ℂ) ^ n‖)
      atTop (𝓝 0) := by
    have h1 := hsum.summable.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h1
    simpa [sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using h1.norm
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖((n.factorial : ℂ))⁻¹ * iteratedDeriv n G 0‖ * ρ ^ n ≤ B := by
    rcases Metric.tendsto_atTop.mp hto0 1 one_pos with ⟨N, hN⟩
    let g_fn : ℕ → ℝ := fun n ↦ ‖((n.factorial : ℂ))⁻¹ * iteratedDeriv n G 0‖ * ρ ^ n
    let B₀ : ℝ := (Finset.range (N + 1)).sup' (by simp) g_fn
    refine ⟨max B₀ 1, by positivity, fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · have hmem' : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
      exact (Finset.le_sup' g_fn hmem').trans (le_max_left _ _)
    · have hn' : N ≤ n := by omega
      have hlt : ‖((n.factorial : ℂ))⁻¹ * iteratedDeriv n G 0 * (ρ : ℂ) ^ n‖ < 1 := by
        simpa [dist_zero_right] using hN n hn'
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos] at hlt
      exact hlt.le.trans (le_max_right _ _)
  rcases hbdd with ⟨B, hB0, hB⟩
  have hgeom : Summable (fun n : ℕ ↦ B * (r / ρ) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ_pos).mpr hrρ)).mul_left B
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  have hpow : r ^ n = ρ ^ n * (r / ρ) ^ n := by
    calc r ^ n = (ρ * (r / ρ)) ^ n := by rw [mul_div_cancel₀ _ hρ_pos.ne']
      _ = ρ ^ n * (r / ρ) ^ n := mul_pow _ _ _
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB n) (by positivity)

/-- **Lemma 2.3 (Radial Bergman kernel)**: The reproducing kernel of `H_f` (`f(z) = 1 - |z|`)
is `k_f(p, q) = G(p * conj q) = 12 (1 + p * conj q) / (1 - p * conj q)⁴`. -/
theorem weightedKernel_radialWeight {p q : ℂ} (hp : p ∈ unitDisk) (hq : q ∈ unitDisk) :
    weightedKernel radialWeight p q = radialKernelG (p * starRingEnd ℂ q) := by
  have hq_lt : ‖q‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hq
  let K : ℂ → ℂ := fun z ↦ radialKernelG (z * starRingEnd ℂ q)
  have hK_diff : DifferentiableOn ℂ K unitDisk := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    have hzq_lt : ‖z * starRingEnd ℂ q‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg z, norm_nonneg q]
    have hzq_ne : z * starRingEnd ℂ q ≠ 1 := by
      intro h1; rw [h1, norm_one] at hzq_lt; exact lt_irrefl 1 hzq_lt
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ w * starRingEnd ℂ q) z :=
      differentiableAt_id.mul_const _
    exact ((hasDerivAt_radialKernelG hzq_ne).differentiableAt.comp z hlin).differentiableWithinAt
  have hK_mem : MemLp K 2 (weightedDiskMeasure radialWeight) := by
    have hfin : IsFiniteMeasure (weightedDiskMeasure radialWeight) := by
      constructor
      rw [weightedDiskMeasure, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
        MeasureTheory.setLIntegral_univ]
      have hle : ∀ z ∈ unitDisk, weightDensity radialWeight z ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ := by
        intro z hz
        simp only [weightDensity, Set.indicator_of_mem hz]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : radialWeight z ≤ 1 := by unfold radialWeight; linarith [norm_nonneg z]
        have h0 : 0 ≤ radialWeight z := (isHartogsWeight_radialWeight.pos z hz).le
        have hsq : radialWeight z ^ 2 ≤ 1 := by nlinarith
        nlinarith [inv_nonneg.mpr (show 0 ≤ 2 * Real.pi by positivity)]
      calc
        ∫⁻ z in unitDisk, weightDensity radialWeight z
          ≤ ∫⁻ _ in unitDisk, ENNReal.ofReal (2 * Real.pi)⁻¹ :=
            MeasureTheory.setLIntegral_mono' measurableSet_unitDisk hle
        _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * volume unitDisk := by
            rw [MeasureTheory.setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    have hK_meas_vol : AEStronglyMeasurable K (volume.restrict unitDisk) :=
      hK_diff.continuousOn.aestronglyMeasurable measurableSet_unitDisk
    have hK_meas : AEStronglyMeasurable K (weightedDiskMeasure radialWeight) :=
      ⟨hK_meas_vol.mk K, hK_meas_vol.stronglyMeasurable_mk,
        (ae_weightedDiskMeasure_iff isHartogsWeight_radialWeight).mpr hK_meas_vol.ae_eq_mk⟩
    refine MemLp.of_bound hK_meas (radialKernelGReal ‖q‖) ?_
    filter_upwards [(ae_weightedDiskMeasure_iff isHartogsWeight_radialWeight).mpr
      (ae_restrict_mem measurableSet_unitDisk)] with z hz
    have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    have hzq_le : ‖z * starRingEnd ℂ q‖ ≤ ‖q‖ := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg z, norm_nonneg q]
    exact norm_radialKernelG_le hq_lt hzq_le
  -- Prove the reproducing identity for every g : weightedSubspace radialWeight
  have hrep : ∀ g : weightedSubspace radialWeight,
      weightedRepFun g q =
        ∫ z, starRingEnd ℂ (K z) * weightedRepFun g z ∂(weightedDiskMeasure radialWeight) := by
    intro g
    let G := weightedRepFun g
    have hG_diff : DifferentiableOn ℂ G unitDisk := weightedRepFun_differentiableOn g
    let c : ℕ → ℂ := fun n ↦ ((n.factorial : ℂ))⁻¹ * iteratedDeriv n G 0
    have hG_taylor : ∀ z ∈ unitDisk, HasSum (fun n ↦ c n * z ^ n) (G z) := by
      intro z hz
      simpa [c, sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
        Complex.hasSum_taylorSeries_on_ball hG_diff hz
    -- Rewrite the weighted integral into polar coordinates
    rw [integral_weightedDiskMeasure isHartogsWeight_radialWeight]
    have hint_disk : IntegrableOn (fun z : ℂ ↦ ((2 * Real.pi)⁻¹ * radialWeight z ^ 2 : ℝ) •
        (starRingEnd ℂ (K z) * G z)) unitDisk := by
      have hinner_int : Integrable (fun z ↦ inner ℂ ((toWeightedSubspace K hK_diff hK_mem).1 z) (g.1 z))
          (weightedDiskMeasure radialWeight) := MeasureTheory.L2.integrable_inner _ _
      have h1 : Integrable (fun z ↦ starRingEnd ℂ (K z) * G z) (weightedDiskMeasure radialWeight) := by
        refine hinner_int.congr ?_
        filter_upwards [(ae_weightedDiskMeasure_iff isHartogsWeight_radialWeight).mpr
            (ae_restrict_mem measurableSet_unitDisk),
          weightedRepFun_ae_eq (toWeightedSubspace K hK_diff hK_mem),
          weightedRepFun_ae_eq g] with z hz hk hg'
        rw [hk, hg', weightedRepFun_toWeightedSubspace isHartogsWeight_radialWeight hK_diff hK_mem hz,
          RCLike.inner_apply']
      have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ((2 * Real.pi)⁻¹ * radialWeight z ^ 2 : ℝ) •
          (starRingEnd ℂ (K z) * G z)) (volume.restrict unitDisk) := by
        have hcont : ContinuousOn (fun z : ℂ ↦ ((2 * Real.pi)⁻¹ * radialWeight z ^ 2 : ℝ) •
            (starRingEnd ℂ (K z) * G z)) unitDisk :=
          (continuousOn_const.mul (isHartogsWeight_radialWeight.continuousOn.pow 2)).smul
            ((Complex.continuous_conj.comp_continuousOn hK_diff.continuousOn).mul hG_diff.continuousOn)
        exact hcont.aestronglyMeasurable measurableSet_unitDisk
      refine ⟨hmeas, ?_⟩
      rw [HasFiniteIntegral]
      have hfin1 : ∫⁻ z, ‖starRingEnd ℂ (K z) * G z‖ₑ ∂(weightedDiskMeasure radialWeight) < ⊤ := h1.2
      have hKG_ae : AEMeasurable (fun z ↦ ‖starRingEnd ℂ (K z) * G z‖ₑ) (volume.restrict unitDisk) :=
        (((Complex.continuous_conj.comp_continuousOn hK_diff.continuousOn).mul hG_diff.continuousOn).aestronglyMeasurable
          measurableSet_unitDisk).enorm
      rw [weightedDiskMeasure, MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
        (measurable_weightDensity isHartogsWeight_radialWeight).aemeasurable hKG_ae] at hfin1
      have hcongr : ∫⁻ z in unitDisk, ‖((2 * Real.pi)⁻¹ * radialWeight z ^ 2 : ℝ) •
          (starRingEnd ℂ (K z) * G z)‖ₑ =
          ∫⁻ z in unitDisk, weightDensity radialWeight z * ‖starRingEnd ℂ (K z) * G z‖ₑ := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_unitDisk (fun z hz ↦ ?_)
        have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ * radialWeight z ^ 2 := by positivity
        simp only [weightDensity, Set.indicator_of_mem hz]
        simp_rw [← ofReal_norm]
        rw [← ENNReal.ofReal_mul hnonneg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      rw [hcongr]
      exact hfin1
    have hpolar :
        ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * radialWeight z ^ 2 : ℝ) • (starRingEnd ℂ (K z) * G z) =
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2) : ℝ) •
            (starRingEnd ℂ (K (circleMap 0 p.1 p.2)) * G (circleMap 0 p.1 p.2)) := by
      rw [← MeasureTheory.integral_indicator measurableSet_unitDisk,
        ← Complex.integral_comp_polarCoord_symm]
      trans ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2) : ℝ) •
            (starRingEnd ℂ (K (circleMap 0 p.1 p.2)) * G (circleMap 0 p.1 p.2))
      · rw [polarCoord_target,
          ← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
          ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
        congr 1; ext ⟨ρ, θ⟩
        by_cases hmem : ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ∈ Set.Ioo (-Real.pi) Real.pi
        · have h1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hmem.1.1, hmem.2⟩
          have h2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
          have hdisk : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∈ unitDisk := by
            rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
              abs_of_pos hmem.1.1]
            exact hmem.1.2
          have hcm : (Complex.polarCoord.symm (ρ, θ) : ℂ) = circleMap 0 ρ θ := by
            simpa using (circleMap_eq_add_polarCoord_symm 0 ρ θ).symm
          simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hdisk]
          rw [radialWeight, Complex.norm_polarCoord_symm, abs_of_pos hmem.1.1, hcm, smul_smul]
        · by_cases h1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
          · have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
            have hnotlt : ¬ ρ < 1 := fun hlt ↦ hmem ⟨⟨h1.1, hlt⟩, h1.2⟩
            have hdisk : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∉ unitDisk := by
              rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
                abs_of_pos h1.1]
              exact hnotlt
            simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem hdisk, smul_zero]
          · have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
            simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · rfl
    -- Integrability on Ioo 0 1 ×ˢ Ioo (-π) π via polar change of variables of the norm
    have hint_rect : IntegrableOn (fun p : ℝ × ℝ ↦
        (p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2) : ℝ) •
          (starRingEnd ℂ (K (circleMap 0 p.1 p.2)) * G (circleMap 0 p.1 p.2)))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
          (p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2) : ℝ) •
            (starRingEnd ℂ (K (circleMap 0 p.1 p.2)) * G (circleMap 0 p.1 p.2)))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        have hcmap : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
          unfold circleMap; fun_prop
        have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2)
            (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) unitDisk := by
          intro ⟨ρ, θ⟩ ⟨hρ, _⟩
          rw [unitDisk, Metric.mem_ball, dist_zero_right]
          simpa [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ.1] using hρ.2
        exact (continuousOn_fst.mul (continuousOn_const.mul ((continuousOn_const.sub continuousOn_fst).pow 2))).smul
          ((Complex.continuous_conj.comp_continuousOn (hK_diff.continuousOn.comp hcmap.continuousOn hmaps)).mul
            (hG_diff.continuousOn.comp hcmap.continuousOn hmaps))
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          (p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2) : ℝ) •
            (starRingEnd ℂ (K (circleMap 0 p.1 p.2)) * G (circleMap 0 p.1 p.2)))
          (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
        hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      refine ⟨hmeas, ?_⟩
      have hfin : ∫⁻ z in unitDisk, ‖((2 * Real.pi)⁻¹ * radialWeight z ^ 2 : ℝ) •
          (starRingEnd ℂ (K z) * G z)‖ₑ < ⊤ := hint_disk.2
      rw [← MeasureTheory.lintegral_indicator measurableSet_unitDisk] at hfin
      have hpol_lin := Complex.lintegral_comp_polarCoord_symm
        (unitDisk.indicator fun z : ℂ ↦ ‖((2 * Real.pi)⁻¹ * radialWeight z ^ 2 : ℝ) •
          (starRingEnd ℂ (K z) * G z)‖ₑ)
      rw [← hpol_lin] at hfin
      have hlin_eq :
          ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
            ‖(p.1 * ((2 * Real.pi)⁻¹ * (1 - p.1) ^ 2) : ℝ) •
              (starRingEnd ℂ (K (circleMap 0 p.1 p.2)) * G (circleMap 0 p.1 p.2))‖ₑ =
          ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 * (unitDisk.indicator fun z : ℂ ↦
              ‖((2 * Real.pi)⁻¹ * radialWeight z ^ 2 : ℝ) •
                (starRingEnd ℂ (K z) * G z)‖ₑ) (Complex.polarCoord.symm p) := by
        rw [polarCoord_target,
          ← MeasureTheory.lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
          ← MeasureTheory.lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
        congr 1; ext ⟨ρ, θ⟩
        by_cases hmem : ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ∈ Set.Ioo (-Real.pi) Real.pi
        · have h1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hmem.1.1, hmem.2⟩
          have h2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
          have hdisk : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∈ unitDisk := by
            rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
              abs_of_pos hmem.1.1]
            exact hmem.1.2
          have hcm : (Complex.polarCoord.symm (ρ, θ) : ℂ) = circleMap 0 ρ θ := by
            simpa using (circleMap_eq_add_polarCoord_symm 0 ρ θ).symm
          simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hdisk]
          rw [hcm]
          have hnorm_cm : ‖circleMap 0 ρ θ‖ = ρ := by
            simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hmem.1.1]
          simp_rw [← ofReal_norm]
          have hρ0 : 0 < ρ := hmem.1.1
          rw [← ENNReal.ofReal_mul hρ0.le]
          congr 1
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, radialWeight, hnorm_cm,
            abs_of_nonneg (by positivity : 0 ≤ ρ * ((2 * Real.pi)⁻¹ * (1 - ρ) ^ 2)),
            abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ * (1 - ρ) ^ 2)]
          ring
        · by_cases h1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
          · have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
            have hnotlt : ¬ ρ < 1 := fun hlt ↦ hmem ⟨⟨h1.1, hlt⟩, h1.2⟩
            have hdisk : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∉ unitDisk := by
              rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
                abs_of_pos h1.1]
              exact hnotlt
            simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem hdisk, mul_zero]
          · have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
            simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [HasFiniteIntegral, hlin_eq]
      exact hfin
    rw [hpolar, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_rect]
    -- Compute the inner angular integral for each ρ ∈ (0, 1)
    have hinner : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        (∫ θ in Set.Ioo (-Real.pi) Real.pi,
          (ρ * ((2 * Real.pi)⁻¹ * (1 - ρ) ^ 2) : ℝ) •
            (starRingEnd ℂ (K (circleMap 0 ρ θ)) * G (circleMap 0 ρ θ))) =
        ∑' n : ℕ, (radialCoeff n : ℂ) * c n * q ^ n * ((ρ ^ (2 * n + 1) * (1 - ρ) ^ 2 : ℝ) : ℂ) := by
      intro ρ ⟨hρ0, hρ1⟩
      rw [MeasureTheory.integral_smul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      -- First compute ∫_{-π}^π (conj (circleMap 0 ρ θ))^n * G (circleMap 0 ρ θ) = 2π * c_n * ρ^(2n)
      have hmode : ∀ n : ℕ,
          (∫ θ in (-Real.pi)..Real.pi,
            (starRingEnd ℂ (circleMap 0 ρ θ)) ^ n * G (circleMap 0 ρ θ)) =
          (2 * Real.pi : ℂ) * c n * (ρ : ℂ) ^ (2 * n) := by
        intro n
        have hterm_eq : ∀ θ : ℝ,
            (starRingEnd ℂ (circleMap 0 ρ θ)) ^ n * G (circleMap 0 ρ θ) =
            ∑' m : ℕ, c m * (ρ : ℂ) ^ (n + m) *
              Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) := by
          intro θ
          have hmem_d : circleMap 0 ρ θ ∈ unitDisk := by
            rw [unitDisk, Metric.mem_ball, dist_zero_right]
            simpa [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0] using hρ1
          have hsumG := (hG_taylor (circleMap 0 ρ θ) hmem_d).mul_left
            ((starRingEnd ℂ (circleMap 0 ρ θ)) ^ n)
          rw [← hsumG.tsum_eq]
          congr 1; ext m
          have hcm : circleMap 0 ρ θ = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
            simp [circleMap]
          have hconj_cm : starRingEnd ℂ (circleMap 0 ρ θ) =
              (ρ : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
            rw [hcm, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
            simp
          rw [hconj_cm, hcm, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          have hexp_mul :
              Complex.exp ((n : ℂ) * (-(θ : ℂ) * Complex.I)) *
                Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) =
              Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1; push_cast; ring
          calc
            (ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * (-(θ : ℂ) * Complex.I)) *
                (c m * ((ρ : ℂ) ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I))))
              = c m * ((ρ : ℂ) ^ n * (ρ : ℂ) ^ m) *
                  (Complex.exp ((n : ℂ) * (-(θ : ℂ) * Complex.I)) *
                    Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
            _ = c m * (ρ : ℂ) ^ (n + m) *
                  Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) := by
                rw [← pow_add, hexp_mul]
        simp_rw [hterm_eq]
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
          (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
          (F := fun m θ ↦ c m * (ρ : ℂ) ^ (n + m) *
            Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I))
          (fun m ↦ by
            have hcont : Continuous (fun θ : ℝ ↦ c m * (ρ : ℂ) ^ (n + m) *
                Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)) := by fun_prop
            exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self)
          (by
            have hsum_c := (summable_taylorCoeff_norm hG_diff hρ0.le hρ1).mul_left
              ((2 * Real.pi) * ρ ^ n)
            refine hsum_c.congr (fun m ↦ ?_)
            have hnorm_pt : ∀ θ : ℝ, ‖c m * (ρ : ℂ) ^ (n + m) *
                Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)‖ =
                ‖c m‖ * ρ ^ (n + m) := fun θ ↦ by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hρ0]
              have hexp1 : ‖Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
                have harg : (((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I =
                    ((((m : ℤ) - (n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              rw [hexp1, mul_one]
            simp_rw [hnorm_pt]
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), pow_add]
            simp only [c]; ring)
        rw [← hswap]
        have heval_m : ∀ m : ℕ,
            (∫ θ in Set.Ioc (-Real.pi) Real.pi,
              c m * (ρ : ℂ) ^ (n + m) *
                Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)) =
            if m = n then (2 * Real.pi : ℂ) * c n * (ρ : ℂ) ^ (2 * n) else 0 := by
          intro m
          rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
            intervalIntegral.integral_const_mul]
          have harg : (fun θ : ℝ ↦ Complex.exp ((((m : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)) =
              (fun θ : ℝ ↦ Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
            ext θ; simp
          rw [harg, integral_exp_int_circle ((m : ℤ) - (n : ℤ))]
          by_cases hmn : m = n
          · subst hmn
            simp only [sub_self, ↓reduceIte]
            rw [two_mul]; ring
          · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
            simp [hmn, hne]
        simp_rw [heval_m]
        rw [tsum_ite_eq]
      -- Expand starRingEnd ℂ (K (circleMap 0 ρ θ)) * G (circleMap 0 ρ θ) via hasSum_radialKernelG
      have hK_exp : ∀ θ : ℝ,
          starRingEnd ℂ (K (circleMap 0 ρ θ)) * G (circleMap 0 ρ θ) =
          ∑' n : ℕ, (radialCoeff n : ℂ) * q ^ n *
            ((starRingEnd ℂ (circleMap 0 ρ θ)) ^ n * G (circleMap 0 ρ θ)) := by
        intro θ
        have hv : ‖starRingEnd ℂ (circleMap 0 ρ θ) * q‖ < 1 := by
          rw [norm_mul, Complex.norm_conj]
          have hnorm_cm : ‖circleMap 0 ρ θ‖ = ρ := by
            simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0]
          rw [hnorm_cm]
          nlinarith [norm_nonneg q]
        have hKeq : starRingEnd ℂ (K (circleMap 0 ρ θ)) =
            radialKernelG (starRingEnd ℂ (circleMap 0 ρ θ) * q) := by
          simp [K, radialKernelG_conj]
        rw [hKeq]
        have hsumK := (hasSum_radialKernelG hv).mul_right (G (circleMap 0 ρ θ))
        rw [← hsumK.tsum_eq]
        congr 1; ext n
        rw [mul_pow]; ring
      simp_rw [hK_exp]
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      -- Bound G on the compact circle of radius ρ
      have hG_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, ‖G (circleMap 0 ρ θ)‖ ≤ M := by
        have hcomp : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
        have hsub : Metric.sphere (0 : ℂ) ρ ⊆ unitDisk := by
          intro z hz
          rw [Metric.mem_sphere, dist_zero_right] at hz
          rw [unitDisk, Metric.mem_ball, dist_zero_right, hz]
          exact hρ1
        obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn (hG_diff.continuousOn.mono hsub)
        refine ⟨max M₀ 0, le_max_right _ _, fun θ ↦
          (hM₀ _ (circleMap_mem_sphere hρ0 θ)).trans (le_max_left _ _)⟩
      rcases hG_bdd with ⟨MG, hMG0, hMG⟩
      have hmaps_Icc : Set.MapsTo (circleMap 0 ρ) (Set.Icc (-Real.pi) Real.pi) unitDisk := by
        intro θ _
        rw [unitDisk, Metric.mem_ball, dist_zero_right]
        simpa [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0] using hρ1
      have hswap2 := MeasureTheory.integral_tsum_of_summable_integral_norm
        (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
        (F := fun n θ ↦ (radialCoeff n : ℂ) * q ^ n *
          ((starRingEnd ℂ (circleMap 0 ρ θ)) ^ n * G (circleMap 0 ρ θ)))
        (fun n ↦ by
          have hcont : ContinuousOn (fun θ : ℝ ↦ (radialCoeff n : ℂ) * q ^ n *
              ((starRingEnd ℂ (circleMap 0 ρ θ)) ^ n * G (circleMap 0 ρ θ)))
              (Set.Icc (-Real.pi) Real.pi) :=
            continuousOn_const.mul
              (((Complex.continuous_conj.comp (continuous_circleMap 0 ρ)).pow n).continuousOn.mul
                (hG_diff.continuousOn.comp (continuous_circleMap 0 ρ).continuousOn hmaps_Icc))
          exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
        (by
          have hsum_dom := (summable_radialCoeff_norm (by positivity : 0 ≤ ρ * ‖q‖)
            (by nlinarith [norm_nonneg q])).mul_left (2 * Real.pi * MG)
          refine Summable.of_nonneg_of_le
            (fun n ↦ MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
            (fun n ↦ ?_) hsum_dom
          have hle_pt : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi,
              ‖(radialCoeff n : ℂ) * q ^ n *
                ((starRingEnd ℂ (circleMap 0 ρ θ)) ^ n * G (circleMap 0 ρ θ))‖ ≤
              radialCoeff n * (ρ * ‖q‖) ^ n * MG := by
            intro θ _
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (radialCoeff_pos n), Complex.norm_conj]
            have hnorm_cm : ‖circleMap 0 ρ θ‖ = ρ := by
              simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0]
            rw [hnorm_cm, mul_pow]
            have hrc0 : 0 ≤ radialCoeff n := (radialCoeff_pos n).le
            calc
              radialCoeff n * ‖q‖ ^ n * (ρ ^ n * ‖G (circleMap 0 ρ θ)‖)
                = radialCoeff n * (ρ ^ n * ‖q‖ ^ n) * ‖G (circleMap 0 ρ θ)‖ := by ring
              _ ≤ radialCoeff n * (ρ ^ n * ‖q‖ ^ n) * MG :=
                  mul_le_mul_of_nonneg_left (hMG θ) (by positivity)
          have h1 := MeasureTheory.setIntegral_mono_on (μ := volume)
            (by
              have hcont : ContinuousOn (fun θ : ℝ ↦ (radialCoeff n : ℂ) * q ^ n *
                  ((starRingEnd ℂ (circleMap 0 ρ θ)) ^ n * G (circleMap 0 ρ θ)))
                  (Set.Icc (-Real.pi) Real.pi) :=
                continuousOn_const.mul
                  (((Complex.continuous_conj.comp (continuous_circleMap 0 ρ)).pow n).continuousOn.mul
                    (hG_diff.continuousOn.comp (continuous_circleMap 0 ρ).continuousOn hmaps_Icc))
              exact ((hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).norm)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc hle_pt
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at h1
          linarith)
      rw [← hswap2]
      have hterm_val : ∀ n : ℕ,
          (∫ θ in Set.Ioc (-Real.pi) Real.pi,
            (radialCoeff n : ℂ) * q ^ n *
              ((starRingEnd ℂ (circleMap 0 ρ θ)) ^ n * G (circleMap 0 ρ θ))) =
          (radialCoeff n : ℂ) * q ^ n * ((2 * Real.pi : ℂ) * c n * (ρ : ℂ) ^ (2 * n)) := by
        intro n
        rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_const_mul, hmode n]
      simp_rw [hterm_val]
      rw [Complex.real_smul, ← tsum_mul_left]
      congr 1; ext n
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast
      field_simp [hpi_ne]
      rw [pow_succ]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner]
    -- Now interchange ∫ ρ ∈ (0, 1) and ∑' n
    have hswap_r := MeasureTheory.integral_tsum_of_summable_integral_norm
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (F := fun n ρ ↦ (radialCoeff n : ℂ) * c n * q ^ n *
        ((ρ ^ (2 * n + 1) * (1 - ρ) ^ 2 : ℝ) : ℂ))
      (fun n ↦ by
        have hcont : Continuous (fun ρ : ℝ ↦ (radialCoeff n : ℂ) * c n * q ^ n *
            ((ρ ^ (2 * n + 1) * (1 - ρ) ^ 2 : ℝ) : ℂ)) := by fun_prop
        exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioo_subset_Icc_self)
      (by
        have hsum_q := summable_taylorCoeff_norm hG_diff (norm_nonneg q) hq_lt
        refine hsum_q.congr (fun n ↦ ?_)
        have hnorm_r : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
            ‖(radialCoeff n : ℂ) * c n * q ^ n *
              ((ρ ^ (2 * n + 1) * (1 - ρ) ^ 2 : ℝ) : ℂ)‖ =
            (radialCoeff n * ‖c n‖ * ‖q‖ ^ n) * (ρ ^ (2 * n + 1) * (1 - ρ) ^ 2) := by
          intro ρ ⟨hρ0, _⟩
          rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (radialCoeff_pos n),
            abs_of_nonneg (by positivity)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hnorm_r,
          MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num), integral_radial_monomial n]
        have hrc_ne : radialCoeff n ≠ 0 := (radialCoeff_pos n).ne'
        simp only [c]
        field_simp [hrc_ne])
    rw [← hswap_r]
    have hterm_r : ∀ n : ℕ,
        (∫ ρ in Set.Ioo (0 : ℝ) 1,
          (radialCoeff n : ℂ) * c n * q ^ n * ((ρ ^ (2 * n + 1) * (1 - ρ) ^ 2 : ℝ) : ℂ)) =
        c n * q ^ n := by
      intro n
      rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_ofReal,
        integral_radial_monomial n]
      have hrc_ne : (radialCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radialCoeff_pos n).ne'
      push_cast
      field_simp [hrc_ne]
    simp_rw [hterm_r]
    exact (hG_taylor q hq).tsum_eq.symm
  exact (weightedKernel_unique_reproducing isHartogsWeight_radialWeight hq hK_diff hK_mem hrep hp).symm

end TruthMines.LuQiKengBergmanZeros
