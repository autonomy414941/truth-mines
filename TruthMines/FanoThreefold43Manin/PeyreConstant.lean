module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.FanoThreefold43Manin.Torsor

/-!
# Positivity and Structure of Peyre's Constant `c_Peyre(X)` for Smooth Fano Threefold No. 4-3

This module establishes the archimedean, non-archimedean, and effective-cone components of Peyre's
leading Tamagawa constant

`peyreConstant = (alphaPeyre / 6) * omegaInfty * eulerProductAdic`

for Mori–Mukai smooth Fano threefold **No. 4-3** `X = Bl_C(ℙ¹_ℚ × ℙ¹_ℚ × ℙ¹_ℚ)`:

1. **Adic Euler product convergence and positivity (`tendsto_eulerProductAdic_and_pos`)**:
   Every prime factor `localEulerFactor p = (1 - p⁻¹)⁴ (p + 1)(p² + 3 p + 1) / p³` satisfies
   `1 / 4 ≤ localEulerFactor p` and `|localEulerFactor p - 1| ≤ 6 / p²`, yielding absolute
   convergence of `∏_p localEulerFactor p` to `eulerProductAdic > 0`.
2. **Squarefree torsor perturbation `w̃ = 1 * h` (`sieveBaseConst_mul_tsum_sievePerturbH_eq`)**:
   Factoring out the unramified base product `sieveBaseConst = ∏_p (p - 1)³ (p + 1)(p + 2) / p⁵ > 0`,
   the local torsor GCD weight `w̃(p^r) = (p² - 1) / (p (p + 2))` (`r ≥ 1`) satisfies `w̃ = 1 * h`
   where `h` (`sievePerturbH`) is multiplicative, supported on squarefree integers, and satisfies
   `h(p) = -(2 p + 1) / (p (p + 2))` and `sieveBaseConst * ∑' d, h(d) / d = eulerProductAdic`.
3. **Archimedean Tamagawa integral (`integrable_omegaIntegrand`, `omegaInfty_pos`)**:
   The `3D` real Tamagawa density integrand `omegaIntegrand` is Lebesgue integrable on `ℝ³` with
   `0 < omegaInfty`, proving `0 < peyreConstant` (`peyreConstant_pos_impl`).
4. **Symmetry-folded `3D` effective-cone scale volume (`foldedConeIntegral_eq_five_div_144`)**:
   Integrating the logarithmic torsor scale thickness
   `min(a + b, 1 + 2 a - 2 b) - max(0, 2 a + 2 b - 1)` over `0 ≤ a ≤ b ≤ 1 / 2` yields
   `5 / 144 = alphaPeyre / 6`.
-/

open Finset Filter MeasureTheory Set
open scoped Topology ENNReal Classical

@[expose] public noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Section 1: Non-Archimedean Euler Product `0 < eulerProductAdic` -/

lemma localEulerFactor_eq_one_sub {p : ℕ} (hp : 2 ≤ p) :
    localEulerFactor p =
      1 - (6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1) /
        (p : ℝ) ^ 7 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  unfold localEulerFactor
  field_simp [hp_ne]
  ring

lemma one_fourth_le_localEulerFactor {p : ℕ} (hp : p.Prime) :
    (1 / 4 : ℝ) ≤ localEulerFactor p := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hgt2
  · unfold localEulerFactor
    norm_num
  · have hp3 : 3 ≤ p := hgt2
    have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    rw [localEulerFactor_eq_one_sub hp.two_le]
    have hp7 : (0 : ℝ) < (p : ℝ) ^ 7 := by positivity
    have hnum_le :
        6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1 ≤
          6 * (p : ℝ) ^ 5 := by
      have h1 : 0 ≤ (p : ℝ) ^ 2 * (5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - 6) + 1 := by
        have : 0 ≤ 5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - 6 := by nlinarith
        positivity
      linarith
    have hdiv_le :
        (6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1) /
          (p : ℝ) ^ 7 ≤ (2 / 3 : ℝ) := by
      rw [div_le_iff₀ hp7]
      calc 6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1
          ≤ 6 * (p : ℝ) ^ 5 := hnum_le
        _ ≤ (2 / 3 : ℝ) * (p : ℝ) ^ 7 := by
            have : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
            have hp5 : (0 : ℝ) ≤ (p : ℝ) ^ 5 := by positivity
            nlinarith
    linarith

lemma abs_localEulerFactor_sub_one_le {p : ℕ} (hp : p.Prime) :
    |localEulerFactor p - 1| ≤ 6 / (p : ℝ) ^ 2 := by
  have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp7_pos : (0 : ℝ) < (p : ℝ) ^ 7 := by positivity
  rw [localEulerFactor_eq_one_sub hp.two_le]
  have hsub :
      1 - (6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1) /
        (p : ℝ) ^ 7 - 1 =
      -((6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1) /
        (p : ℝ) ^ 7) := by ring
  rw [hsub, abs_neg]
  have hnum_nn :
      0 ≤ 6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1 := by
    have h1 : 0 ≤ ((p : ℝ) - 2) * (6 * (p : ℝ) + 7) + 9 := by nlinarith
    have h2 : 0 ≤ 6 * (p : ℝ) ^ 2 - 1 := by nlinarith
    have hid : 6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1 =
        (p : ℝ) ^ 3 * (((p : ℝ) - 2) * (6 * (p : ℝ) + 7) + 9) + (6 * (p : ℝ) ^ 2 - 1) := by ring
    rw [hid]
    exact add_nonneg (mul_nonneg (by positivity) h1) h2
  have hnum_le :
      6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1 ≤
        6 * (p : ℝ) ^ 5 := by
    have : 0 ≤ (p : ℝ) ^ 2 * (5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - 6) + 1 := by
      have : 0 ≤ 5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - 6 := by nlinarith
      positivity
    linarith
  rw [abs_of_nonneg (div_nonneg hnum_nn hp7_pos.le)]
  calc (6 * (p : ℝ) ^ 5 - 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 1) /
          (p : ℝ) ^ 7
      ≤ (6 * (p : ℝ) ^ 5) / (p : ℝ) ^ 7 :=
        div_le_div_of_nonneg_right hnum_le hp7_pos.le
    _ = 6 / (p : ℝ) ^ 2 := by
        field_simp [hp_pos.ne']

private lemma abs_log_le_four_mul_abs_sub_one {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) :
    |Real.log x| ≤ 4 * |x - 1| := by
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt 1 x with hge1 | hlt1
  · rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (sub_nonneg.mpr hge1)]
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  · rw [abs_of_neg (Real.log_neg hx_pos hlt1), abs_of_neg (sub_neg.mpr hlt1)]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h1
    have h2 : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
    rw [h2] at h1
    have h3 : (1 - x) / x ≤ 4 * (1 - x) := by
      rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      calc x⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx
        _ = 4 := by norm_num
    linarith

/-- The partial products `∏_{p ≤ N, p prime} localEulerFactor p` converge to `eulerProductAdic`
as `N → ∞`, and `0 < eulerProductAdic`. -/
theorem tendsto_eulerProductAdic_and_pos :
    Tendsto
      (fun N : ℕ =>
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, localEulerFactor p)
      atTop (𝓝 eulerProductAdic) ∧
    0 < eulerProductAdic := by
  let g : ℕ → ℝ := fun n => if n.Prime then Real.log (localEulerFactor n) else 0
  have hg_summable : Summable g := by
    have hp2 : Summable fun n : ℕ => (24 : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 24
    refine Summable.of_norm_bounded hp2 fun n => ?_
    rw [Real.norm_eq_abs]
    dsimp [g]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte]
      calc |Real.log (localEulerFactor n)|
          ≤ 4 * |localEulerFactor n - 1| :=
            abs_log_le_four_mul_abs_sub_one (one_fourth_le_localEulerFactor hp)
        _ ≤ 4 * (6 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_localEulerFactor_sub_one_le hp) (by norm_num)
        _ = 24 * ((n : ℝ) ^ 2)⁻¹ := by ring
    · simp only [hp, ↓reduceIte, abs_zero]
      positivity
  have hsum_tendsto := hg_summable.hasSum.tendsto_sum_nat
  have hexp_tendsto :
      Tendsto (fun N : ℕ => Real.exp (∑ n ∈ Finset.range (N + 1), g n))
        atTop (𝓝 (Real.exp (∑' n : ℕ, g n))) :=
    (Real.continuous_exp.tendsto _).comp (hsum_tendsto.comp (tendsto_add_atTop_nat 1))
  have hprod_eq : ∀ N : ℕ,
      Real.exp (∑ n ∈ Finset.range (N + 1), g n) =
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, localEulerFactor p := by
    intro N
    have hsum_filter : (∑ n ∈ Finset.range (N + 1), g n) =
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (localEulerFactor p) := by
      dsimp [g]
      rw [← Finset.sum_filter]
    rw [hsum_filter, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact Real.exp_log (lt_of_lt_of_le (by norm_num) (one_fourth_le_localEulerFactor hp_prime))
  simp_rw [hprod_eq] at hexp_tendsto
  have hlim_eq : eulerProductAdic = Real.exp (∑' n : ℕ, g n) := by
    unfold eulerProductAdic
    exact hexp_tendsto.limUnder_eq
  rw [← hlim_eq] at hexp_tendsto
  exact ⟨hexp_tendsto, by rw [hlim_eq]; exact Real.exp_pos _⟩

/-! ### Section 2: Unramified Torsor Base Constant and Squarefree Perturbation `w̃ = 1 * h` -/

/-- Unramified local density `D_p(0) = (p - 1)³ (p + 1)(p + 2) / p⁵` at prime `p` of primitive
triples `(x, y, z) ∈ (ℤ²_prim)³` with `p ∤ gcd(F₁(x, y), F₂(x, y, z))`. -/
def sieveBaseFactor (p : ℕ) : ℝ :=
  (((p : ℝ) - 1) ^ 3 * ((p : ℝ) + 1) * ((p : ℝ) + 2)) / ((p : ℝ) ^ 5)

lemma sieveBaseFactor_eq_one_sub {p : ℕ} (hp : 2 ≤ p) :
    sieveBaseFactor p =
      1 - (4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 5 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  unfold sieveBaseFactor
  field_simp [hp_pos.ne']
  ring

lemma one_fourth_le_sieveBaseFactor {p : ℕ} (hp : p.Prime) :
    (1 / 4 : ℝ) ≤ sieveBaseFactor p := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hgt2
  · unfold sieveBaseFactor; norm_num
  · have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt2
    rw [sieveBaseFactor_eq_one_sub hp.two_le]
    have hp5 : (0 : ℝ) < (p : ℝ) ^ 5 := by positivity
    have hdiv :
        (4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 5 ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hp5]
      have h1 : 4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2 ≤ 4 * (p : ℝ) ^ 3 := by
        nlinarith
      have h2 : 4 * (p : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * (p : ℝ) ^ 5 := by
        have : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        have hp3 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
        nlinarith
      linarith
    linarith

lemma abs_sieveBaseFactor_sub_one_le {p : ℕ} (hp : p.Prime) :
    |sieveBaseFactor p - 1| ≤ 4 / (p : ℝ) ^ 2 := by
  have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp5_pos : (0 : ℝ) < (p : ℝ) ^ 5 := by positivity
  rw [sieveBaseFactor_eq_one_sub hp.two_le]
  have hsub :
      1 - (4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 5 - 1 =
        -((4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 5) := by ring
  rw [hsub, abs_neg]
  have hnn : 0 ≤ 4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2 := by
    have hid : 4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2 =
        (p : ℝ) * (2 * (p : ℝ) * (2 * (p : ℝ) - 1) - 3) + 2 := by ring
    rw [hid]
    have : (0 : ℝ) ≤ 2 * (p : ℝ) * (2 * (p : ℝ) - 1) - 3 := by nlinarith
    nlinarith
  have hle : 4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2 ≤ 4 * (p : ℝ) ^ 3 := by
    nlinarith
  rw [abs_of_nonneg (div_nonneg hnn hp5_pos.le)]
  calc (4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 5
      ≤ (4 * (p : ℝ) ^ 3) / (p : ℝ) ^ 5 := div_le_div_of_nonneg_right hle hp5_pos.le
    _ = 4 / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']

/-- Global unramified base density `∏_p D_p(0) = lim_{N → ∞} ∏_{p ≤ N} sieveBaseFactor p`. -/
def sieveBaseConst : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, sieveBaseFactor p

theorem tendsto_sieveBaseConst_and_pos :
    Tendsto
      (fun N : ℕ =>
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, sieveBaseFactor p)
      atTop (𝓝 sieveBaseConst) ∧
    0 < sieveBaseConst := by
  let g : ℕ → ℝ := fun n => if n.Prime then Real.log (sieveBaseFactor n) else 0
  have hg_summable : Summable g := by
    have hp2 : Summable fun n : ℕ => (16 : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 16
    refine Summable.of_norm_bounded hp2 fun n => ?_
    rw [Real.norm_eq_abs]
    dsimp [g]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte]
      calc |Real.log (sieveBaseFactor n)|
          ≤ 4 * |sieveBaseFactor n - 1| :=
            abs_log_le_four_mul_abs_sub_one (one_fourth_le_sieveBaseFactor hp)
        _ ≤ 4 * (4 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_sieveBaseFactor_sub_one_le hp) (by norm_num)
        _ = 16 * ((n : ℝ) ^ 2)⁻¹ := by ring
    · simp only [hp, ↓reduceIte, abs_zero]
      positivity
  have hsum_tendsto := hg_summable.hasSum.tendsto_sum_nat
  have hexp_tendsto :
      Tendsto (fun N : ℕ => Real.exp (∑ n ∈ Finset.range (N + 1), g n))
        atTop (𝓝 (Real.exp (∑' n : ℕ, g n))) :=
    (Real.continuous_exp.tendsto _).comp (hsum_tendsto.comp (tendsto_add_atTop_nat 1))
  have hprod_eq : ∀ N : ℕ,
      Real.exp (∑ n ∈ Finset.range (N + 1), g n) =
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, sieveBaseFactor p := by
    intro N
    have hsum_filter : (∑ n ∈ Finset.range (N + 1), g n) =
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (sieveBaseFactor p) := by
      dsimp [g]; rw [← Finset.sum_filter]
    rw [hsum_filter, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact Real.exp_log (lt_of_lt_of_le (by norm_num) (one_fourth_le_sieveBaseFactor hp_prime))
  simp_rw [hprod_eq] at hexp_tendsto
  have hlim_eq : sieveBaseConst = Real.exp (∑' n : ℕ, g n) := by
    unfold sieveBaseConst; exact hexp_tendsto.limUnder_eq
  rw [← hlim_eq] at hexp_tendsto
  exact ⟨hexp_tendsto, by rw [hlim_eq]; exact Real.exp_pos _⟩

/-- Prime perturbation coefficient `h(p) = -(2 p + 1) / (p (p + 2))`. -/
def sievePrimeH (p : ℕ) : ℝ :=
  -(2 * (p : ℝ) + 1) / ((p : ℝ) * ((p : ℝ) + 2))

/-- Squarefree multiplicative perturbation `h` (`w̃ = 1 * h`), supported on squarefree `n ≥ 1`
with `h(p) = -(2 p + 1) / (p (p + 2))` and `h(p^r) = 0` for `r ≥ 2`. -/
def sievePerturbH (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if Squarefree n then
    ∏ p ∈ n.primeFactors, sievePrimeH p
  else 0

/-- Multiplicative normalized GCD torsor weight `w̃ = 1 * h` satisfying
`w̃(p^r) = 1 + h(p) = (p² - 1) / (p (p + 2))` for every prime power `p^r` (`r ≥ 1`). -/
def sieveWeightTilde (e : ℕ) : ℝ :=
  ∑ d ∈ e.divisors, sievePerturbH d

@[simp] lemma sievePerturbH_zero : sievePerturbH 0 = 0 := by
  simp [sievePerturbH]

@[simp] lemma sievePerturbH_one : sievePerturbH 1 = 1 := by
  simp [sievePerturbH, Squarefree]

lemma sievePerturbH_prime {p : ℕ} (hp : p.Prime) :
    sievePerturbH p = sievePrimeH p := by
  simp [sievePerturbH, hp.ne_zero, hp.squarefree, hp.primeFactors]

lemma sieveBaseFactor_mul_one_add_prime {p : ℕ} (hp : p.Prime) :
    sieveBaseFactor p * (1 + sievePrimeH p / (p : ℝ)) = localEulerFactor p := by
  have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by linarith
  unfold sieveBaseFactor sievePrimeH localEulerFactor
  field_simp [hp_pos.ne', hp2_pos.ne']
  ring

private lemma nat_squarefree_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (hx.trans (dvd_mul_right a b)),
      fun x hx => h x (hx.trans (dvd_mul_left b a))⟩
  · rintro ⟨ha, hb⟩ x hx
    have hga : Nat.gcd x a = 1 := by
      have hd1 : Nat.gcd x a * Nat.gcd x a ∣ x * x :=
        Nat.mul_dvd_mul (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_left x a)
      have hd2 : Nat.gcd x a * Nat.gcd x a ∣ a * a :=
        Nat.mul_dvd_mul (Nat.gcd_dvd_right x a) (Nat.gcd_dvd_right x a)
      have hcop_a : Nat.Coprime (Nat.gcd x a * Nat.gcd x a) b := by
        have h1 : Nat.Coprime (Nat.gcd x a) b :=
          hcop.coprime_dvd_left (Nat.gcd_dvd_right x a)
        exact h1.mul_left h1
      have hd_a : Nat.gcd x a * Nat.gcd x a ∣ a :=
        hcop_a.dvd_of_dvd_mul_right (dvd_trans hd1 hx)
      exact Nat.isUnit_iff.mp (ha _ hd_a)
    have hgb : Nat.gcd x b = 1 := by
      have hd1 : Nat.gcd x b * Nat.gcd x b ∣ x * x :=
        Nat.mul_dvd_mul (Nat.gcd_dvd_left x b) (Nat.gcd_dvd_left x b)
      have hcop_b : Nat.Coprime (Nat.gcd x b * Nat.gcd x b) a := by
        have h1 : Nat.Coprime (Nat.gcd x b) a :=
          hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x b)
        exact h1.mul_left h1
      have hd_b : Nat.gcd x b * Nat.gcd x b ∣ b :=
        hcop_b.dvd_of_dvd_mul_left (dvd_trans hd1 hx)
      exact Nat.isUnit_iff.mp (hb _ hd_b)
    have hcop_x : Nat.Coprime x (a * b) :=
      (Nat.coprime_iff_gcd_eq_one.mpr hga).mul_right (Nat.coprime_iff_gcd_eq_one.mpr hgb)
    have hxx1 : x * x ∣ 1 := by
      have hcop_xx : Nat.Coprime (x * x) (a * b) := hcop_x.mul_left hcop_x
      exact hcop_xx.dvd_of_dvd_mul_right (by simpa using hx)
    exact Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (dvd_trans (dvd_mul_right x x) hxx1))

private lemma nat_prod_primeFactors_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    (∏ p ∈ n.primeFactors, p) = n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn0 rfl).elim
  | one => simp
  | prime_pow p k hp hk =>
    have hk1 : k = 1 := by
      by_contra hne1
      have hk2 : 2 ≤ k := by omega
      have hdv : p * p ∣ p ^ k := by
        rw [← sq]; exact pow_dvd_pow p hk2
      exact hp.not_isUnit (hsq p hdv)
    subst hk1
    simp [hp.primeFactors]
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    obtain ⟨hsa, hsb⟩ := (nat_squarefree_mul_of_coprime hcop).mp hsq
    rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors,
      iha ha0 hsa, ihb hb0 hsb]

private lemma primeFactors_and_squarefree_prod {T : Finset ℕ} (hpr : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T ∧ Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≠ 0 := by
  induction T using Finset.cons_induction with
  | empty => simp [Squarefree]
  | cons q s hq ih =>
    have hq_pr : q.Prime := hpr q (Finset.mem_cons_self q s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hpr p (Finset.mem_cons_of_mem hp)
    obtain ⟨hpf_s, hsq_s, hne_s⟩ := ih hs_pr
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
          hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr p hp)).mp hdv) ▸ hp)
    rw [Finset.prod_cons]
    refine ⟨?_, (nat_squarefree_mul_of_coprime hcop).mpr ⟨hq_pr.squarefree, hsq_s⟩,
      mul_ne_zero hq_pr.ne_zero hne_s⟩
    rw [Nat.primeFactors_mul hq_pr.ne_zero hne_s, hq_pr.primeFactors, hpf_s,
      Finset.singleton_union, Finset.cons_eq_insert]

lemma sievePerturbH_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    sievePerturbH (a * b) = sievePerturbH a * sievePerturbH b := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  unfold sievePerturbH
  simp only [ha0, hb0, hab0, ↓reduceIte]
  by_cases hsa : Squarefree a
  · by_cases hsb : Squarefree b
    · have hsab : Squarefree (a * b) := (nat_squarefree_mul_of_coprime hcop).mpr ⟨hsa, hsb⟩
      simp only [hsa, hsb, hsab, ↓reduceIte]
      rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors]
    · have hsab : ¬ Squarefree (a * b) := fun h => hsb ((nat_squarefree_mul_of_coprime hcop).mp h).2
      simp [hsa, hsb, hsab]
  · have hsab : ¬ Squarefree (a * b) := fun h => hsa ((nat_squarefree_mul_of_coprime hcop).mp h).1
    simp [hsa, hsab]

/-- Elementary divisor-count bound `#(n.divisors) ≤ 2 * √n` for all `n : ℕ`. -/
lemma card_divisors_le_two_mul_sqrt (n : ℕ) :
    n.divisors.card ≤ 2 * Nat.sqrt n := by
  rcases eq_zero_or_pos n with rfl | hn_pos
  · simp
  let S_lo : Finset ℕ := n.divisors.filter (fun d => d ≤ Nat.sqrt n)
  let S_hi : Finset ℕ := n.divisors.filter (fun d => Nat.sqrt n < d)
  have hunion : n.divisors = S_lo ∪ S_hi := by
    ext d; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd; rcases le_or_gt d (Nat.sqrt n) with h | h <;> [exact Or.inl ⟨hd, h⟩; exact Or.inr ⟨hd, h⟩]
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hlo : S_lo.card ≤ Nat.sqrt n := by
    have hsub : S_lo ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro d hd
      obtain ⟨hdv, hle⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, hle⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hhi : S_hi.card ≤ Nat.sqrt n := by
    have hinj : Set.InjOn (fun d => n / d) (S_hi : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have hdv₁ := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
      have hdv₂ := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
      have hq₁ : n / (n / d₁) = d₁ := Nat.div_div_self hdv₁ hn_pos.ne'
      have hq₂ : n / (n / d₂) = d₂ := Nat.div_div_self hdv₂ hn_pos.ne'
      rw [← hq₁, ← hq₂, heq]
    have himg_sub : S_hi.image (fun d => n / d) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
      obtain ⟨hd_div, hd_gt⟩ := Finset.mem_filter.mp hd
      have hdv : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hd_le_n : d ≤ n := Nat.le_of_dvd hn_pos hdv
      have hq_pos : 1 ≤ n / d := Nat.div_pos hd_le_n (Nat.pos_of_mem_divisors hd_div)
      have hq_le : n / d ≤ Nat.sqrt n := by
        by_contra hgt
        push Not at hgt
        have h1 : Nat.sqrt n + 1 ≤ d := hd_gt
        have h2 : Nat.sqrt n + 1 ≤ n / d := hgt
        have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ d * (n / d) := Nat.mul_le_mul h1 h2
        rw [Nat.mul_div_cancel' hdv] at hmul
        exact Nat.not_lt.mpr hmul (Nat.lt_succ_sqrt n)
      exact Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg_sub).trans (by simp)
  calc n.divisors.card ≤ S_lo.card + S_hi.card := by
        rw [hunion]; exact Finset.card_union_le _ _
    _ ≤ Nat.sqrt n + Nat.sqrt n := Nat.add_le_add hlo hhi
    _ = 2 * Nat.sqrt n := (two_mul _).symm

lemma abs_sievePerturbH_le {n : ℕ} (hn : 1 ≤ n) :
    |sievePerturbH n| ≤ 2 / Real.sqrt (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  unfold sievePerturbH
  simp only [hn0, ↓reduceIte]
  by_cases hsq : Squarefree n
  · simp only [hsq, ↓reduceIte, Finset.abs_prod]
    have hprod_n : (∏ p ∈ n.primeFactors, p) = n :=
      nat_prod_primeFactors_of_squarefree hn0 hsq
    have hfactor : ∀ p ∈ n.primeFactors, |sievePrimeH p| ≤ 2 / (p : ℝ) := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by linarith
      unfold sievePrimeH
      rw [abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2 * (p : ℝ) + 1),
        abs_of_pos (mul_pos hp_pos hp2_pos), div_le_div_iff₀ (mul_pos hp_pos hp2_pos) hp_pos]
      nlinarith
    have hprod_le : (∏ p ∈ n.primeFactors, |sievePrimeH p|) ≤
        (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) := by
      have hle_step : ∀ (S : Finset ℕ), (∀ p ∈ S, |sievePrimeH p| ≤ 2 / (p : ℝ)) →
          (∏ p ∈ S, |sievePrimeH p|) ≤ ∏ p ∈ S, (2 / (p : ℝ)) := by
        intro S hS
        induction S using Finset.cons_induction with
        | empty => simp
        | cons q s hq ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          have hq_pos : (0 : ℝ) ≤ 2 / (q : ℝ) := by positivity
          have hs_nn : (0 : ℝ) ≤ ∏ p ∈ s, |sievePrimeH p| :=
            Finset.prod_nonneg fun _ _ => abs_nonneg _
          exact mul_le_mul (hS q (Finset.mem_cons_self q s))
            (ih fun p hp => hS p (Finset.mem_cons_of_mem hp)) hs_nn hq_pos
      calc (∏ p ∈ n.primeFactors, |sievePrimeH p|)
          ≤ ∏ p ∈ n.primeFactors, (2 / (p : ℝ)) := hle_step n.primeFactors hfactor
        _ = ((∏ _p ∈ n.primeFactors, (2 : ℝ))) / (∏ p ∈ n.primeFactors, (p : ℝ)) := by
            rw [Finset.prod_div_distrib]
        _ = (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) := by
            rw [Finset.prod_const, ← Nat.cast_prod, hprod_n]
    have hpow_le_div : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
      let f : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
      have himg : n.primeFactors.powerset.image f ⊆ n.divisors := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
        have hT_sub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
        refine Nat.mem_divisors.mpr ⟨?_, hn0⟩
        rw [← hprod_n]
        exact Finset.prod_dvd_prod_of_subset T n.primeFactors id hT_sub
      have hinj : Set.InjOn f (n.primeFactors.powerset : Set (Finset ℕ)) := by
        intro T₁ hT₁ T₂ hT₂ heq
        dsimp [f] at heq
        have hpr₁ : ∀ p ∈ T₁, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hT₁) hp)
        have hpr₂ : ∀ p ∈ T₂, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hT₂) hp)
        rw [← (primeFactors_and_squarefree_prod hpr₁).1,
            ← (primeFactors_and_squarefree_prod hpr₂).1, heq]
      calc 2 ^ n.primeFactors.card = n.primeFactors.powerset.card :=
            (Finset.card_powerset _).symm
        _ = (n.primeFactors.powerset.image f).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ n.divisors.card := Finset.card_le_card himg
    have hdiv_sqrt : ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : 2 ^ n.primeFactors.card ≤ 2 * Nat.sqrt n :=
        hpow_le_div.trans (card_divisors_le_two_mul_sqrt n)
      have h2 : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le n
      calc ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ (2 * (Nat.sqrt n : ℝ)) := by exact_mod_cast h1
        _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos_r
    calc (∏ p ∈ n.primeFactors, |sievePrimeH p|)
        ≤ (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) := hprod_le
      _ ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos_r.le
          simpa using hdiv_sqrt
      _ = 2 / Real.sqrt (n : ℝ) := by
          field_simp [hn_pos_r.ne', hsqrt_pos.ne']
          exact Real.sq_sqrt hn_pos_r.le
  · simp only [hsq, ↓reduceIte, abs_zero]
    positivity

theorem summable_abs_sievePerturbH_div :
    Summable fun n : ℕ => |sievePerturbH n| / (n : ℝ) := by
  have hp : Summable fun n : ℕ => (2 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine Summable.of_norm_bounded hp fun n => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)))]
  rcases eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    calc |sievePerturbH n| / (n : ℝ)
        ≤ (2 / Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (abs_sievePerturbH_le hn_pos) hn_r.le
      _ = 2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [Real.sqrt_eq_rpow, div_div, ← Real.rpow_add_one hn_r.ne', div_eq_mul_inv]
          norm_num

theorem summable_sievePerturbH_div :
    Summable fun n : ℕ => sievePerturbH n / (n : ℝ) := by
  refine Summable.of_norm ?_
  convert summable_abs_sievePerturbH_div using 1
  ext n
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

/-- Exact global Euler-product factorization:
`sieveBaseConst * (∑' n : ℕ, sievePerturbH n / n) = eulerProductAdic`. -/
theorem sieveBaseConst_mul_tsum_sievePerturbH_eq :
    sieveBaseConst * (∑' n : ℕ, sievePerturbH n / (n : ℝ)) = eulerProductAdic := by
  let P_set (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let f : ℕ → ℝ := fun n => sievePerturbH n / (n : ℝ)
  have hprod_id : ∀ N : ℕ,
      (∏ p ∈ P_set N, (1 + sievePrimeH p / (p : ℝ))) =
        ∑ T ∈ (P_set N).powerset, f (∏ p ∈ T, p) := by
    intro N
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_sub : T ⊆ P_set N := Finset.mem_powerset.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hT_sub hp)).2
    obtain ⟨hpf, hsq, hne0⟩ := primeFactors_and_squarefree_prod hpr
    dsimp [f, sievePerturbH]
    simp only [hne0, hsq, ↓reduceIte, hpf, Nat.cast_prod]
    rw [Finset.prod_div_distrib]
  have hsmooth_tendsto :
      Tendsto (fun N : ℕ => ∏ p ∈ P_set N, (1 + sievePrimeH p / (p : ℝ)))
        atTop (𝓝 (∑' n : ℕ, f n)) := by
    simp_rw [hprod_id]
    let g_abs : ℕ → ℝ := fun n => |f n|
    have hg_abs_sum : Summable g_abs := by
      convert summable_abs_sievePerturbH_div using 1
      ext n
      dsimp [g_abs, f]
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    have htail_zero :
        Tendsto (fun N : ℕ => (∑' n : ℕ, g_abs n) - ∑ n ∈ Finset.range (N + 1), g_abs n)
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), g_abs n)
          atTop (𝓝 (∑' n : ℕ, g_abs n)) :=
        (hg_abs_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have h2 := (tendsto_const_nhds (x := ∑' n : ℕ, g_abs n)).sub h1
      rwa [sub_self] at h2
    have hf_partial :
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
      (summable_sievePerturbH_div.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev1 := (Metric.tendsto_nhds.mp hf_partial) (ε / 2) (half_pos hε)
    have hev2 := (Metric.tendsto_nhds.mp htail_zero) (ε / 2) (half_pos hε)
    filter_upwards [hev1, hev2] with N hN1 hN2
    let S_N : Finset ℕ := (P_set N).powerset.image (fun T => ∏ p ∈ T, p)
    have hinj_N : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
        ((P_set N).powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have hpr₁ : ∀ p ∈ T₁, p.Prime := fun p hp =>
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp hT₁) hp)).2
      have hpr₂ : ∀ p ∈ T₂, p.Prime := fun p hp =>
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp hT₂) hp)).2
      rw [← (primeFactors_and_squarefree_prod hpr₁).1,
          ← (primeFactors_and_squarefree_prod hpr₂).1, heq]
    have hsum_SN : (∑ T ∈ (P_set N).powerset, f (∏ p ∈ T, p)) = ∑ n ∈ S_N, f n :=
      (Finset.sum_image hinj_N).symm
    rw [hsum_SN]
    have hdiff_eq : (∑ n ∈ S_N, f n) - (∑ n ∈ Finset.range (N + 1), f n) =
        ∑ n ∈ S_N \ Finset.range (N + 1), f n := by
      have hsub_supp : ∀ n ∈ Finset.range (N + 1), n ∉ S_N → f n = 0 := by
        intro n hn_range hn_not
        by_cases hn0 : n = 0
        · simp [f, hn0]
        by_cases hsq : Squarefree n
        · exfalso; apply hn_not
          refine Finset.mem_image.mpr ⟨n.primeFactors, Finset.mem_powerset.mpr ?_,
            nat_prod_primeFactors_of_squarefree hn0 hsq⟩
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_le : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
            (Nat.dvd_of_mem_primeFactors hp)
          have hn_lt : n < N + 1 := Finset.mem_range.mp hn_range
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr⟩
        · dsimp [f, sievePerturbH]; simp [hn0, hsq]
      have hunion_eq : (∑ n ∈ S_N ∪ Finset.range (N + 1), f n) = ∑ n ∈ S_N, f n := by
        symm
        exact Finset.sum_subset Finset.subset_union_left fun n hn_u hn_not =>
          hsub_supp n ((Finset.mem_union.mp hn_u).resolve_left hn_not) hn_not
      have hsplit : (∑ n ∈ S_N ∪ Finset.range (N + 1), f n) =
          (∑ n ∈ S_N \ Finset.range (N + 1), f n) + ∑ n ∈ Finset.range (N + 1), f n := by
        have hset : S_N ∪ Finset.range (N + 1) =
            (S_N \ Finset.range (N + 1)) ∪ Finset.range (N + 1) := by
          ext x; by_cases hx : x ∈ Finset.range (N + 1) <;> simp [hx]
        rw [hset, Finset.sum_union Finset.sdiff_disjoint]
      linarith
    have habs_diff :
        |(∑ n ∈ S_N, f n) - (∑ n ∈ Finset.range (N + 1), f n)| ≤
          (∑' n : ℕ, g_abs n) - ∑ n ∈ Finset.range (N + 1), g_abs n := by
      rw [hdiff_eq]
      calc |∑ n ∈ S_N \ Finset.range (N + 1), f n|
          ≤ ∑ n ∈ S_N \ Finset.range (N + 1), g_abs n := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (∑' n : ℕ, g_abs n) - ∑ n ∈ Finset.range (N + 1), g_abs n := by
            have hdisj : Disjoint (Finset.range (N + 1)) (S_N \ Finset.range (N + 1)) :=
              Finset.disjoint_sdiff
            have hle_tsum :
                (∑ n ∈ Finset.range (N + 1) ∪ (S_N \ Finset.range (N + 1)), g_abs n) ≤
                  ∑' n : ℕ, g_abs n :=
              hg_abs_sum.sum_le_tsum _ (fun _ _ => abs_nonneg _)
            rw [Finset.sum_union hdisj] at hle_tsum
            linarith
    rw [Real.dist_eq] at hN1 hN2 ⊢
    rw [sub_zero] at hN2
    have htail_nn : 0 ≤ (∑' n : ℕ, g_abs n) - ∑ n ∈ Finset.range (N + 1), g_abs n := by
      have := hg_abs_sum.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => abs_nonneg _)
      linarith
    rw [abs_of_nonneg htail_nn] at hN2
    calc |(∑ n ∈ S_N, f n) - ∑' n : ℕ, f n|
        ≤ |(∑ n ∈ S_N, f n) - ∑ n ∈ Finset.range (N + 1), f n| +
            |(∑ n ∈ Finset.range (N + 1), f n) - ∑' n : ℕ, f n| := by
          have hid : (∑ n ∈ S_N, f n) - ∑' n : ℕ, f n =
              ((∑ n ∈ S_N, f n) - ∑ n ∈ Finset.range (N + 1), f n) +
                ((∑ n ∈ Finset.range (N + 1), f n) - ∑' n : ℕ, f n) := by ring
          rw [hid]; exact abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt habs_diff hN2) hN1
      _ = ε := add_halves ε
  have hmul_tendsto := tendsto_sieveBaseConst_and_pos.1.mul hsmooth_tendsto
  have hprod_mul : ∀ N : ℕ,
      (∏ p ∈ P_set N, sieveBaseFactor p) * (∏ p ∈ P_set N, (1 + sievePrimeH p / (p : ℝ))) =
        ∏ p ∈ P_set N, localEulerFactor p := by
    intro N
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact sieveBaseFactor_mul_one_add_prime (Finset.mem_filter.mp hp).2
  have hmul_tendsto' : Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, localEulerFactor p)
      Filter.atTop (nhds (sieveBaseConst * ∑' n : ℕ, f n)) :=
    hmul_tendsto.congr hprod_mul
  exact tendsto_nhds_unique hmul_tendsto' tendsto_eulerProductAdic_and_pos.1

/-! ### Section 3: Archimedean Tamagawa Density `0 < omegaInfty` and `0 < peyreConstant` -/

/-- Denominator of the real Tamagawa integrand on the affine chart `([u : 1], [v : 1], [w : 1])`. -/
def omegaDenom (p : ℝ × ℝ × ℝ) : ℝ :=
  max |p.1| 1 * max |p.2.1| 1 * max |p.2.2| 1 *
    max (|p.1 - p.2.1| * max |p.2.2| 1) |p.1 * p.2.1 - p.2.2|

/-- Real Tamagawa integrand `(omegaDenom p)⁻¹` whose integral over `ℝ × ℝ × ℝ` is `omegaInfty`. -/
def omegaIntegrand (p : ℝ × ℝ × ℝ) : ℝ :=
  (omegaDenom p)⁻¹

lemma omegaDenom_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ omegaDenom p := by
  unfold omegaDenom
  have h1 : 0 ≤ max |p.1| 1 := le_trans zero_le_one (le_max_right _ _)
  have h2 : 0 ≤ max |p.2.1| 1 := le_trans zero_le_one (le_max_right _ _)
  have h3 : 0 ≤ max |p.2.2| 1 := le_trans zero_le_one (le_max_right _ _)
  have h4 : 0 ≤ max (|p.1 - p.2.1| * max |p.2.2| 1) |p.1 * p.2.1 - p.2.2| :=
    le_trans (abs_nonneg _) (le_max_right _ _)
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

lemma omegaIntegrand_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ omegaIntegrand p :=
  inv_nonneg.mpr (omegaDenom_nonneg p)

/-- Dyadic `lintegral` bound for `|x - a| ^ (-θ)` on `[a - R, a + R]` (`0 < θ < 1`, `R > 0`). -/
private lemma lintegral_rpow_neg_ball_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫⁻ x : ℝ, (Set.Icc (a - R) (a + R)).indicator
        (fun x => ENNReal.ofReal (|x - a| ^ (-θ))) x) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (1 + θ) / (1 - (2 : ℝ) ^ (θ - 1))) * R ^ (1 - θ)) := by
  let B_n (n : ℕ) : Set ℝ := Set.Icc (a - R * (1 / 2 : ℝ) ^ n) (a + R * (1 / 2 : ℝ) ^ n)
  let c_n (n : ℕ) : ℝ := R ^ (-θ) * (2 : ℝ) ^ (θ * ((n : ℝ) + 1))
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ a := by
    rw [ae_iff]
    have : {x : ℝ | ¬ x ≠ a} = {a} := by ext x; simp
    rw [this, Real.volume_singleton]
  have hpt : ∀ᵐ x : ℝ ∂volume,
      (Set.Icc (a - R) (a + R)).indicator (fun x => ENNReal.ofReal (|x - a| ^ (-θ))) x ≤
        ∑' n : ℕ, ENNReal.ofReal (c_n n) * (B_n n).indicator (fun _ => (1 : ENNReal)) x := by
    filter_upwards [hae_ne] with x hxa
    by_cases hx_mem : x ∈ Set.Icc (a - R) (a + R)
    · rw [Set.indicator_of_mem hx_mem]
      have habs_pos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa)
      have habs_le : |x - a| ≤ R := abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
      have hrat_pos : 0 < |x - a| / R := div_pos habs_pos hR
      have hrat_le1 : |x - a| / R ≤ 1 := (div_le_one hR).mpr habs_le
      have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < |x - a| / R := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hrat_pos (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn⟩
      let n₀ : ℕ := Nat.find hex
      have hn₀_gt : (1 / 2 : ℝ) ^ (n₀ + 1) < |x - a| / R := Nat.find_spec hex
      have hn₀_le : |x - a| / R ≤ (1 / 2 : ℝ) ^ n₀ := by
        rcases eq_zero_or_pos n₀ with hn0 | hn0_pos
        · rw [hn0]; simpa using hrat_le1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0_pos.ne'
          have hk_lt : k < Nat.find hex := by change k < n₀; omega
          have hnot := not_lt.mp (Nat.find_min hex hk_lt)
          rwa [hk]
      have hx_Bn : x ∈ B_n n₀ := by
        have h1 : |x - a| ≤ R * (1 / 2 : ℝ) ^ n₀ := by
          have := (div_le_iff₀ hR).mp hn₀_le
          linarith
        obtain ⟨hl, hr⟩ := abs_le.mp h1
        exact ⟨by linarith, by linarith⟩
      have hval_le : |x - a| ^ (-θ) ≤ c_n n₀ := by
        have hlo : R * (1 / 2 : ℝ) ^ (n₀ + 1) < |x - a| := by
          have := (lt_div_iff₀ hR).mp hn₀_gt
          linarith
        have hlo_pos : 0 < R * (1 / 2 : ℝ) ^ (n₀ + 1) := by positivity
        have hr1 : |x - a| ^ (-θ) ≤ (R * (1 / 2 : ℝ) ^ (n₀ + 1)) ^ (-θ) := by
          rw [Real.rpow_neg habs_pos.le, Real.rpow_neg hlo_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hlo_pos θ)
            (Real.rpow_le_rpow hlo_pos.le hlo.le hθ0.le)
        have hr2 : (R * (1 / 2 : ℝ) ^ (n₀ + 1)) ^ (-θ) = c_n n₀ := by
          rw [Real.mul_rpow hR.le (by positivity)]
          dsimp [c_n]
          congr 1
          have hhalf : (1 / 2 : ℝ) ^ (n₀ + 1) = (2 : ℝ) ^ (-((n₀ : ℝ) + 1)) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
            push_cast; rfl
          rw [hhalf, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        exact hr1.trans_eq hr2
      calc ENNReal.ofReal (|x - a| ^ (-θ))
          ≤ ENNReal.ofReal (c_n n₀) := ENNReal.ofReal_le_ofReal hval_le
        _ = ENNReal.ofReal (c_n n₀) * (B_n n₀).indicator (fun _ => (1 : ENNReal)) x := by
            rw [Set.indicator_of_mem hx_Bn, mul_one]
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (c_n n) * (B_n n).indicator (fun _ => (1 : ENNReal)) x :=
            ENNReal.le_tsum (f := fun n =>
              ENNReal.ofReal (c_n n) * (B_n n).indicator (fun _ => (1 : ENNReal)) x) n₀
    · rw [Set.indicator_of_notMem hx_mem]; exact bot_le
  have hmeas_term : ∀ n : ℕ,
      AEMeasurable (fun x : ℝ => ENNReal.ofReal (c_n n) *
        (B_n n).indicator (fun _ => (1 : ENNReal)) x) volume := fun n =>
    (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).aemeasurable
  set r : ℝ := (2 : ℝ) ^ (θ - 1)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  calc (∫⁻ x : ℝ, (Set.Icc (a - R) (a + R)).indicator
          (fun x => ENNReal.ofReal (|x - a| ^ (-θ))) x)
      ≤ ∫⁻ x : ℝ, ∑' n : ℕ, ENNReal.ofReal (c_n n) *
          (B_n n).indicator (fun _ => (1 : ENNReal)) x := lintegral_mono_ae hpt
    _ = ∑' n : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (c_n n) *
          (B_n n).indicator (fun _ => (1 : ENNReal)) x := lintegral_tsum hmeas_term
    _ = ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * r ^ n) := by
        congr 1; ext n
        rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc),
          lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
        have hlen : (a + R * (1 / 2 : ℝ) ^ n) - (a - R * (1 / 2 : ℝ) ^ n) =
            2 * R * (1 / 2 : ℝ) ^ n := by ring
        rw [hlen, ← ENNReal.ofReal_mul (by dsimp [c_n]; positivity)]
        congr 1
        dsimp [c_n, r]
        have hR_pow : R ^ (-θ) * (2 * R * (1 / 2 : ℝ) ^ n) =
            2 * R ^ (1 - θ) * ((2 : ℝ) ^ (-(n : ℝ))) := by
          have h1 : R ^ (-θ) * R = R ^ (1 - θ) := by
            rw [← Real.rpow_add_one hR.ne']; congr 1; ring
          have h2 : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
          rw [h2]
          calc R ^ (-θ) * (2 * R * (2 : ℝ) ^ (-(n : ℝ)))
              = 2 * (R ^ (-θ) * R) * (2 : ℝ) ^ (-(n : ℝ)) := by ring
            _ = 2 * R ^ (1 - θ) * (2 : ℝ) ^ (-(n : ℝ)) := by rw [h1]
        have h2_pow : (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (2 * R ^ (1 - θ) * (2 : ℝ) ^ (-(n : ℝ))) =
            (2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * ((2 : ℝ) ^ (θ - 1)) ^ n := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (θ - 1)) n, ← Real.rpow_mul zero_le_two]
          calc (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (2 * R ^ (1 - θ) * (2 : ℝ) ^ (-(n : ℝ)))
              = R ^ (1 - θ) * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) *
                  (2 : ℝ) ^ (-(n : ℝ))) := by rw [Real.rpow_one]; ring
            _ = R ^ (1 - θ) * (2 : ℝ) ^ (1 + θ + (θ - 1) * (n : ℝ)) := by
                rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
                congr 2; ring
            _ = (2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * (2 : ℝ) ^ ((θ - 1) * (n : ℝ)) := by
                rw [Real.rpow_add zero_lt_two]; ring
        calc R ^ (-θ) * (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (2 * R * (1 / 2 : ℝ) ^ n)
            = (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (R ^ (-θ) * (2 * R * (1 / 2 : ℝ) ^ n)) := by ring
          _ = (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (2 * R ^ (1 - θ) * (2 : ℝ) ^ (-(n : ℝ))) := by
              rw [hR_pow]
          _ = (2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * ((2 : ℝ) ^ (θ - 1)) ^ n := h2_pow
    _ = ENNReal.ofReal (((2 : ℝ) ^ (1 + θ) / (1 - r)) * R ^ (1 - θ)) := by
        have hgeom : Summable fun n : ℕ => (2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * r ^ n :=
          (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom]
        congr 1
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
        ring

/-- Dyadic `lintegral` bound for `(max |x| 1) ^ (-s)` over `ℝ` (`1 < s`). -/
private lemma lintegral_max_abs_one_rpow_neg_le {s : ℝ} (hs : 1 < s) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((max |x| 1) ^ (-s))) ≤
      ENNReal.ofReal (2 + 4 / (1 - (2 : ℝ) ^ (1 - s))) := by
  let A₀ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let A_n (n : ℕ) : Set ℝ := Set.Icc (-(2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 1))
  let d_n (n : ℕ) : ℝ := ((2 : ℝ) ^ (-s)) ^ n
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal ((max |x| 1) ^ (-s)) ≤
        A₀.indicator (fun _ => (1 : ENNReal)) x +
          ∑' n : ℕ, ENNReal.ofReal (d_n n) * (A_n n).indicator (fun _ => (1 : ENNReal)) x := by
    intro x
    by_cases hx1 : |x| ≤ 1
    · have hmem : x ∈ A₀ := abs_le.mp hx1
      rw [max_eq_right hx1, Real.one_rpow, ENNReal.ofReal_one, Set.indicator_of_mem hmem]
      exact le_self_add
    · push Not at hx1
      have hex : ∃ n : ℕ, |x| ≤ (2 : ℝ) ^ (n + 1) := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| one_lt_two
        exact ⟨n, hn.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ n))⟩
      let n₀ : ℕ := Nat.find hex
      have hn₀_le : |x| ≤ (2 : ℝ) ^ (n₀ + 1) := Nat.find_spec hex
      have hn₀_gt : (2 : ℝ) ^ n₀ < |x| := by
        rcases eq_zero_or_pos n₀ with hn0 | hn0_pos
        · rw [hn0, pow_zero]; exact hx1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0_pos.ne'
          have hk_lt : k < Nat.find hex := by change k < n₀; omega
          have hnot := not_le.mp (Nat.find_min hex hk_lt)
          rwa [hk]
      have hx_An : x ∈ A_n n₀ := abs_le.mp hn₀_le
      have hval_le : (max |x| 1) ^ (-s) ≤ d_n n₀ := by
        rw [max_eq_left hx1.le]
        have hpos_x : 0 < |x| := lt_trans zero_lt_one hx1
        have hpos_2 : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
        have hr1 : |x| ^ (-s) ≤ ((2 : ℝ) ^ n₀) ^ (-s) := by
          rw [Real.rpow_neg hpos_x.le, Real.rpow_neg hpos_2.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos_2 s)
            (Real.rpow_le_rpow hpos_2.le hn₀_gt.le (by linarith))
        have hr2 : ((2 : ℝ) ^ n₀) ^ (-s) = d_n n₀ := by
          dsimp [d_n]
          rw [← Real.rpow_natCast (2 : ℝ) n₀, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) n₀, ← Real.rpow_mul zero_le_two, mul_comm]
        exact hr1.trans_eq hr2
      calc ENNReal.ofReal ((max |x| 1) ^ (-s))
          ≤ ENNReal.ofReal (d_n n₀) := ENNReal.ofReal_le_ofReal hval_le
        _ = ENNReal.ofReal (d_n n₀) * (A_n n₀).indicator (fun _ => (1 : ENNReal)) x := by
            rw [Set.indicator_of_mem hx_An, mul_one]
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (d_n n) * (A_n n).indicator (fun _ => (1 : ENNReal)) x :=
            ENNReal.le_tsum (f := fun n =>
              ENNReal.ofReal (d_n n) * (A_n n).indicator (fun _ => (1 : ENNReal)) x) n₀
        _ ≤ A₀.indicator (fun _ => (1 : ENNReal)) x + _ := le_add_self
  have hmeas0 : Measurable (A₀.indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator measurableSet_Icc
  have hmeas_n : ∀ n : ℕ,
      AEMeasurable (fun x : ℝ => ENNReal.ofReal (d_n n) *
        (A_n n).indicator (fun _ => (1 : ENNReal)) x) volume := fun n =>
    (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).aemeasurable
  set r : ℝ := (2 : ℝ) ^ (1 - s)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  calc (∫⁻ x : ℝ, ENNReal.ofReal ((max |x| 1) ^ (-s)))
      ≤ ∫⁻ x : ℝ, (A₀.indicator (fun _ => (1 : ENNReal)) x +
          ∑' n : ℕ, ENNReal.ofReal (d_n n) *
            (A_n n).indicator (fun _ => (1 : ENNReal)) x) := lintegral_mono hpt
    _ = (∫⁻ x : ℝ, A₀.indicator (fun _ => (1 : ENNReal)) x) +
          ∑' n : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (d_n n) *
            (A_n n).indicator (fun _ => (1 : ENNReal)) x := by
        rw [lintegral_add_left hmeas0, lintegral_tsum hmeas_n]
    _ = ENNReal.ofReal 2 + ∑' n : ℕ, ENNReal.ofReal (4 * r ^ n) := by
        congr 1
        · rw [lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
          norm_num
        · congr 1; ext n
          rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc),
            lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
          have hlen : (2 : ℝ) ^ (n + 1) - -(2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ n := by ring
          rw [hlen, ← ENNReal.ofReal_mul (by dsimp [d_n]; positivity)]
          congr 1
          dsimp [d_n, r]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) n, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) n,
            ← Real.rpow_mul zero_le_two]
          calc (2 : ℝ) ^ (-s * (n : ℝ)) * (4 * (2 : ℝ) ^ (n : ℝ))
              = 4 * ((2 : ℝ) ^ (-s * (n : ℝ)) * (2 : ℝ) ^ (n : ℝ)) := by ring
            _ = 4 * (2 : ℝ) ^ (-s * (n : ℝ) + (n : ℝ)) := by rw [← Real.rpow_add zero_lt_two]
            _ = 4 * (2 : ℝ) ^ ((1 - s) * (n : ℝ)) := by congr 2; ring
    _ = ENNReal.ofReal (2 + 4 / (1 - r)) := by
        have hgeom : Summable fun n : ℕ => 4 * r ^ n :=
          (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left 4
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom,
          ← ENNReal.ofReal_add (by norm_num) (tsum_nonneg fun n => by positivity)]
        congr 1
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
        ring

private lemma max_ge_rpow_geom {A B θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    A ^ θ * B ^ (1 - θ) ≤ max A B := by
  have h1 : A ^ θ ≤ (max A B) ^ θ := Real.rpow_le_rpow hA (le_max_left A B) hθ0
  have h2 : B ^ (1 - θ) ≤ (max A B) ^ (1 - θ) :=
    Real.rpow_le_rpow hB (le_max_right A B) (by linarith)
  have hmax_nn : 0 ≤ max A B := le_trans hA (le_max_left A B)
  rcases eq_or_lt_of_le hmax_nn with hm0 | hm_pos
  · have hA0 : A = 0 := le_antisymm (hm0 ▸ le_max_left A B) hA
    have hB0 : B = 0 := le_antisymm (hm0 ▸ le_max_right A B) hB
    subst hA0; subst hB0
    rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · simp
    · rw [Real.zero_rpow hθ_pos.ne', zero_mul]; exact le_max_left 0 0
  · calc A ^ θ * B ^ (1 - θ)
        ≤ (max A B) ^ θ * (max A B) ^ (1 - θ) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hB _) (Real.rpow_nonneg hmax_nn _)
      _ = (max A B) ^ (θ + (1 - θ)) := (Real.rpow_add hm_pos θ (1 - θ)).symm
      _ = max A B := by norm_num

/-- **Lebesgue Integrability of the Archimedean Tamagawa Density `omegaIntegrand` on `ℝ³`**. -/
theorem integrable_omegaIntegrand : Integrable omegaIntegrand volume := by
  have hmeas_denom : Measurable omegaDenom := by
    unfold omegaDenom
    fun_prop
  have hmeas : Measurable omegaIntegrand := hmeas_denom.inv
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm_eq : ∀ p : ℝ × ℝ × ℝ, ‖omegaIntegrand p‖ₑ = ENNReal.ofReal (omegaIntegrand p) :=
    fun p => Real.enorm_eq_ofReal (omegaIntegrand_nonneg p)
  simp_rw [hnorm_eq]
  have hofReal_meas : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (omegaIntegrand p) :=
    ENNReal.measurable_ofReal.comp hmeas
  rw [Measure.volume_eq_prod, lintegral_prod _ hofReal_meas.aemeasurable]
  let C_w1 : ℝ := (2 : ℝ) ^ (7 / 4 : ℝ) *
    ((2 : ℝ) ^ (1 + (1 / 4 : ℝ)) / (1 - (2 : ℝ) ^ ((1 / 4 : ℝ) - 1))) *
    ((1 / 2 : ℝ) ^ (3 / 4 : ℝ))
  let C_w2 : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) * (2 + 4 / (1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ))))
  let K_uv (u v : ℝ) : ENNReal :=
    let U := max |u| 1
    let V := max |v| 1
    let M := max |u * v| 1
    ENNReal.ofReal (C_w1 / (U * V * M * |u - v| ^ (3 / 4 : ℝ))) +
      ENNReal.ofReal (C_w2 / (U * V * M ^ (1 / 2 : ℝ) * |u - v| ^ (1 / 2 : ℝ)))
  have hinner_uv : ∀ u : ℝ,
      (∫⁻ vw : ℝ × ℝ, ENNReal.ofReal (omegaIntegrand (u, vw))) ≤
        ∫⁻ v : ℝ, K_uv u v := by
    intro u
    have hmeas_u : Measurable fun vw : ℝ × ℝ => ENNReal.ofReal (omegaIntegrand (u, vw)) :=
      hofReal_meas.comp (measurable_const.prodMk measurable_id)
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_u.aemeasurable]
    have hae_v : ∀ᵐ v : ℝ ∂volume, v ≠ u := by
      rw [ae_iff]
      have : {v : ℝ | ¬ v ≠ u} = {u} := by ext v; simp
      rw [this, Real.volume_singleton]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_v] with v hvu
    set U : ℝ := max |u| 1
    set V : ℝ := max |v| 1
    set M : ℝ := max |u * v| 1
    set δ : ℝ := |u - v|
    have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hvu.symm)
    -- For a.e. w (w ≠ u * v), split at |u * v - w| ≤ M / 2 vs > M / 2
    have hae_w : ∀ᵐ w : ℝ ∂volume, w ≠ u * v := by
      rw [ae_iff]
      have : {w : ℝ | ¬ w ≠ u * v} = {u * v} := by ext w; simp
      rw [this, Real.volume_singleton]
    let f1_w (w : ℝ) : ENNReal :=
      ENNReal.ofReal ((2 : ℝ) ^ (7 / 4 : ℝ) / (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
        (Set.Icc (u * v - M / 2) (u * v + M / 2)).indicator
          (fun w => ENNReal.ofReal (|w - u * v| ^ (-(1 / 4 : ℝ)))) w
    let f2_w (w : ℝ) : ENNReal :=
      ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
        ENNReal.ofReal ((max |w| 1) ^ (-(3 / 2 : ℝ)))
    have hpt_w : ∀ᵐ w : ℝ ∂volume,
        ENNReal.ofReal (omegaIntegrand (u, (v, w))) ≤ f1_w w + f2_w w := by
      filter_upwards [hae_w] with w hw_ne
      set W : ℝ := max |w| 1
      have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      set d2 : ℝ := |u * v - w|
      have hd2_pos : 0 < d2 := abs_pos.mpr (sub_ne_zero.mpr hw_ne.symm)
      by_cases hle_M2 : d2 ≤ M / 2
      · -- Piece 1: W ≥ M / 2 and max(δ W, d2) ≥ (δ W)^(3/4) d2^(1/4)
        have hW_ge : M / 2 ≤ W := by
          by_cases huv2 : 2 ≤ |u * v|
          · have hM_eq : M = |u * v| := max_eq_left (by linarith)
            have hw_ge : M / 2 ≤ |w| := by
              have htri : |u * v| - |u * v - w| ≤ |w| := by
                have := abs_sub_abs_le_abs_sub (u * v) w
                rw [abs_sub_comm] at *
                linarith [abs_add_le (u * v - w) w, show u * v = (u * v - w) + w by ring]
              dsimp [d2] at hle_M2
              linarith
            exact le_trans hw_ge (le_max_left _ _)
          · push Not at huv2
            have hM_lt2 : M < 2 := max_lt huv2 one_lt_two
            have : M / 2 ≤ 1 := by linarith
            exact le_trans this (le_max_right _ _)
        have hmax_ge : (δ * W) ^ (3 / 4 : ℝ) * d2 ^ (1 / 4 : ℝ) ≤ max (δ * W) d2 := by
          have := max_ge_rpow_geom (mul_nonneg hδ_pos.le hW_pos.le) hd2_pos.le
            (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
          simpa [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using this
        have hD_ge :
            (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) *
              d2 ^ (1 / 4 : ℝ) ≤ omegaDenom (u, (v, w)) := by
          unfold omegaDenom
          dsimp only
          have hWM : (M / 2) ^ (7 / 4 : ℝ) ≤ W * W ^ (3 / 4 : ℝ) := by
            have h1 : W * W ^ (3 / 4 : ℝ) = W ^ (7 / 4 : ℝ) := by
              calc W * W ^ (3 / 4 : ℝ) = W ^ (1 : ℝ) * W ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
                _ = W ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hW_pos]; norm_num
            rw [h1]
            exact Real.rpow_le_rpow (by positivity) hW_ge (by norm_num)
          have hM2_pow : (M / 2) ^ (7 / 4 : ℝ) = (2 : ℝ) ^ (-(7 / 4 : ℝ)) * M ^ (7 / 4 : ℝ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hM_pos.le (by norm_num),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
          calc (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) *
                  d2 ^ (1 / 4 : ℝ)
              = U * V * δ ^ (3 / 4 : ℝ) * ((M / 2) ^ (7 / 4 : ℝ)) * d2 ^ (1 / 4 : ℝ) := by
                rw [hM2_pow]; ring
            _ ≤ U * V * δ ^ (3 / 4 : ℝ) * (W * W ^ (3 / 4 : ℝ)) * d2 ^ (1 / 4 : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd2_pos.le _)
                exact mul_le_mul_of_nonneg_left hWM (by positivity)
            _ = U * V * W * ((δ * W) ^ (3 / 4 : ℝ) * d2 ^ (1 / 4 : ℝ)) := by
                rw [Real.mul_rpow hδ_pos.le hW_pos.le]; ring
            _ ≤ U * V * W * max (δ * W) d2 :=
                mul_le_mul_of_nonneg_left hmax_ge (by positivity)
        have hinv_le :
            omegaIntegrand (u, (v, w)) ≤
              ((2 : ℝ) ^ (7 / 4 : ℝ) / (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
                (|w - u * v| ^ (-(1 / 4 : ℝ))) := by
          unfold omegaIntegrand
          have hlo_pos : 0 < (2 : ℝ) ^ (-(7 / 4 : ℝ)) *
              (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) * d2 ^ (1 / 4 : ℝ) := by
            positivity
          calc (omegaDenom (u, (v, w)))⁻¹
              ≤ ((2 : ℝ) ^ (-(7 / 4 : ℝ)) *
                  (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) * d2 ^ (1 / 4 : ℝ))⁻¹ :=
                inv_anti₀ hlo_pos hD_ge
            _ = ((2 : ℝ) ^ (7 / 4 : ℝ) / (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
                  (|w - u * v| ^ (-(1 / 4 : ℝ))) := by
                have hd2_sym : d2 = |w - u * v| := abs_sub_comm (u * v) w
                rw [hd2_sym, mul_inv, mul_inv, Real.rpow_neg zero_le_two, inv_inv,
                  ← Real.rpow_neg (abs_nonneg _), ← div_eq_mul_inv]
        have hw_mem : w ∈ Set.Icc (u * v - M / 2) (u * v + M / 2) := by
          have : |w - u * v| ≤ M / 2 := by rwa [abs_sub_comm]
          obtain ⟨hl, hr⟩ := abs_le.mp this
          exact ⟨by linarith, by linarith⟩
        calc ENNReal.ofReal (omegaIntegrand (u, (v, w)))
            ≤ ENNReal.ofReal (((2 : ℝ) ^ (7 / 4 : ℝ) /
                (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
                (|w - u * v| ^ (-(1 / 4 : ℝ)))) := ENNReal.ofReal_le_ofReal hinv_le
          _ = f1_w w := by
              dsimp [f1_w]
              rw [Set.indicator_of_mem hw_mem, ENNReal.ofReal_mul (by positivity)]
          _ ≤ f1_w w + f2_w w := le_self_add
      · -- Piece 2: d2 > M / 2 and max(δ W, d2) ≥ (δ W)^(1/2) d2^(1/2)
        push Not at hle_M2
        have hmax_ge : (δ * W) ^ (1 / 2 : ℝ) * d2 ^ (1 / 2 : ℝ) ≤ max (δ * W) d2 := by
          have h0 := max_ge_rpow_geom (mul_nonneg hδ_pos.le hW_pos.le) hd2_pos.le
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
          rwa [hsub] at h0
        have hd2_ge : (M / 2) ^ (1 / 2 : ℝ) ≤ d2 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle_M2.le (by norm_num)
        have hD_ge :
            (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) *
              W ^ (3 / 2 : ℝ) ≤ omegaDenom (u, (v, w)) := by
          unfold omegaDenom
          dsimp only
          have hM2_pow : (M / 2) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hM_pos.le (by norm_num),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
          have hW32 : W * W ^ (1 / 2 : ℝ) = W ^ (3 / 2 : ℝ) := by
            calc W * W ^ (1 / 2 : ℝ) = W ^ (1 : ℝ) * W ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
              _ = W ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hW_pos]; norm_num
          calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) *
                  W ^ (3 / 2 : ℝ)
              = U * V * W * (δ ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * (M / 2) ^ (1 / 2 : ℝ)) := by
                rw [hM2_pow, ← hW32]; ring
            _ ≤ U * V * W * (δ ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * d2 ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hd2_ge (by positivity)) (by positivity)
            _ = U * V * W * ((δ * W) ^ (1 / 2 : ℝ) * d2 ^ (1 / 2 : ℝ)) := by
                rw [Real.mul_rpow hδ_pos.le hW_pos.le]
            _ ≤ U * V * W * max (δ * W) d2 :=
                mul_le_mul_of_nonneg_left hmax_ge (by positivity)
        have hinv_le :
            omegaIntegrand (u, (v, w)) ≤
              ((2 : ℝ) ^ (1 / 2 : ℝ) / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
                (W ^ (-(3 / 2 : ℝ))) := by
          unfold omegaIntegrand
          have hlo_pos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
              (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * W ^ (3 / 2 : ℝ) := by
            positivity
          calc (omegaDenom (u, (v, w)))⁻¹
              ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * W ^ (3 / 2 : ℝ))⁻¹ :=
                inv_anti₀ hlo_pos hD_ge
            _ = ((2 : ℝ) ^ (1 / 2 : ℝ) / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
                  (W ^ (-(3 / 2 : ℝ))) := by
                rw [mul_inv, mul_inv, Real.rpow_neg zero_le_two, inv_inv,
                  ← Real.rpow_neg hW_pos.le, ← div_eq_mul_inv]
        calc ENNReal.ofReal (omegaIntegrand (u, (v, w)))
            ≤ ENNReal.ofReal (((2 : ℝ) ^ (1 / 2 : ℝ) /
                (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
                (W ^ (-(3 / 2 : ℝ)))) := ENNReal.ofReal_le_ofReal hinv_le
          _ = f2_w w := by
              dsimp [f2_w, W]
              rw [ENNReal.ofReal_mul (by positivity)]
          _ ≤ f1_w w + f2_w w := le_add_self
    have hmeas_ind_w : Measurable fun w : ℝ =>
        (Set.Icc (u * v - M / 2) (u * v + M / 2)).indicator
          (fun w => ENNReal.ofReal (|w - u * v| ^ (-(1 / 4 : ℝ)))) w :=
      (by fun_prop : Measurable fun w : ℝ =>
        ENNReal.ofReal (|w - u * v| ^ (-(1 / 4 : ℝ)))).indicator measurableSet_Icc
    have hmeas_max_w : Measurable fun w : ℝ => ENNReal.ofReal ((max |w| 1) ^ (-(3 / 2 : ℝ))) := by
      fun_prop
    have hmeas_f1 : Measurable f1_w := measurable_const.mul hmeas_ind_w
    calc (∫⁻ w : ℝ, ENNReal.ofReal (omegaIntegrand (u, (v, w))))
        ≤ ∫⁻ w : ℝ, (f1_w w + f2_w w) := lintegral_mono_ae hpt_w
      _ = (∫⁻ w : ℝ, f1_w w) + (∫⁻ w : ℝ, f2_w w) := lintegral_add_left hmeas_f1 _
      _ ≤ K_uv u v := by
          dsimp only [f1_w, f2_w, K_uv]
          rw [lintegral_const_mul _ hmeas_ind_w, lintegral_const_mul _ hmeas_max_w]
          refine add_le_add ?_ ?_
          · have hb1 := lintegral_rpow_neg_ball_le (by norm_num : (0 : ℝ) < 1 / 4)
              (by norm_num : (1 / 4 : ℝ) < 1) (u * v) (half_pos hM_pos)
            calc ENNReal.ofReal ((2 : ℝ) ^ (7 / 4 : ℝ) /
                    (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
                  ∫⁻ w : ℝ, (Set.Icc (u * v - M / 2) (u * v + M / 2)).indicator
                    (fun w => ENNReal.ofReal (|w - u * v| ^ (-(1 / 4 : ℝ)))) w
                ≤ ENNReal.ofReal ((2 : ℝ) ^ (7 / 4 : ℝ) /
                    (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
                  ENNReal.ofReal (((2 : ℝ) ^ (1 + (1 / 4 : ℝ)) /
                    (1 - (2 : ℝ) ^ ((1 / 4 : ℝ) - 1))) * (M / 2) ^ (1 - (1 / 4 : ℝ))) := by
                  gcongr
              _ = ENNReal.ofReal (C_w1 / (U * V * M * δ ^ (3 / 4 : ℝ))) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  have hM34 : (M / 2) ^ (1 - (1 / 4 : ℝ)) = M ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := by
                    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, div_eq_mul_one_div,
                      Real.mul_rpow hM_pos.le (by norm_num)]
                  have hM74 : M ^ (7 / 4 : ℝ) = M * M ^ (3 / 4 : ℝ) := by
                    calc M ^ (7 / 4 : ℝ) = M ^ (1 + (3 / 4 : ℝ)) := by norm_num
                      _ = M ^ (1 : ℝ) * M ^ (3 / 4 : ℝ) := Real.rpow_add hM_pos 1 (3 / 4)
                      _ = M * M ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
                  have hM34_pos : 0 < M ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hM_pos _
                  rw [hM34, hM74]
                  dsimp [C_w1]
                  field_simp [hU_pos.ne', hV_pos.ne', hM_pos.ne', hM34_pos.ne',
                    (Real.rpow_pos_of_pos hδ_pos (3 / 4 : ℝ)).ne']
          · have hb2 := lintegral_max_abs_one_rpow_neg_le (by norm_num : (1 : ℝ) < 3 / 2)
            calc ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) /
                    (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
                  ∫⁻ w : ℝ, ENNReal.ofReal ((max |w| 1) ^ (-(3 / 2 : ℝ)))
                ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) /
                    (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
                  ENNReal.ofReal (2 + 4 / (1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ)))) := by
                  gcongr
              _ = ENNReal.ofReal (C_w2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1; dsimp [C_w2]; ring
  -- Step 2: Bound ∫⁻ v, K_uv u v for fixed u, and integrate over u
  have hC_w1_nn : 0 ≤ C_w1 := by
    dsimp [C_w1]
    have : (2 : ℝ) ^ ((1 / 4 : ℝ) - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith)))
      (by positivity)
  have hC_w2_nn : 0 ≤ C_w2 := by
    dsimp [C_w2]
    have : (2 : ℝ) ^ (1 - (3 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact mul_nonneg (by positivity) (add_nonneg zero_le_two (div_nonneg (by norm_num) (by linarith)))
  let C_v1A : ℝ := 8 * C_w1 *
    ((2 : ℝ) ^ (1 + (3 / 4 : ℝ)) / (1 - (2 : ℝ) ^ ((3 / 4 : ℝ) - 1))) *
    ((1 / 2 : ℝ) ^ (1 / 4 : ℝ))
  let C_v2A : ℝ := 4 * C_w2 *
    ((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ ((1 / 2 : ℝ) - 1))) *
    ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))
  let C_vB : ℝ := (3 * C_w1 + 2 * C_w2) * (2 + 4 / (1 - (2 : ℝ) ^ (1 - (5 / 4 : ℝ))))
  have hmid_u : ∀ u : ℝ,
      (∫⁻ v : ℝ, K_uv u v) ≤
        ENNReal.ofReal ((C_v1A + C_v2A + C_vB) * (max |u| 1) ^ (-(5 / 4 : ℝ))) := by
    intro u
    set U : ℝ := max |u| 1
    have hU_ge1 : 1 ≤ U := le_max_right _ _
    have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
    have hae_v : ∀ᵐ v : ℝ ∂volume, v ≠ u := by
      rw [ae_iff]
      have : {v : ℝ | ¬ v ≠ u} = {u} := by ext v; simp
      rw [this, Real.volume_singleton]
    let g1A (v : ℝ) : ENNReal :=
      ENNReal.ofReal (8 * C_w1 / U ^ 4) *
        (Set.Icc (u - U / 2) (u + U / 2)).indicator
          (fun v => ENNReal.ofReal (|v - u| ^ (-(3 / 4 : ℝ)))) v
    let g2A (v : ℝ) : ENNReal :=
      ENNReal.ofReal (4 * C_w2 / U ^ 3) *
        (Set.Icc (u - U / 2) (u + U / 2)).indicator
          (fun v => ENNReal.ofReal (|v - u| ^ (-(1 / 2 : ℝ)))) v
    let gB (v : ℝ) : ENNReal :=
      ENNReal.ofReal ((3 * C_w1 + 2 * C_w2) * U ^ (-(5 / 4 : ℝ))) *
        ENNReal.ofReal ((max |v| 1) ^ (-(5 / 4 : ℝ)))
    have hpt_v : ∀ᵐ v : ℝ ∂volume, K_uv u v ≤ g1A v + g2A v + gB v := by
      filter_upwards [hae_v] with v hvu
      set V : ℝ := max |v| 1
      set M : ℝ := max |u * v| 1
      set δ : ℝ := |u - v|
      have hV_ge1 : 1 ≤ V := le_max_right _ _
      have hM_ge1 : 1 ≤ M := le_max_right _ _
      have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hvu.symm)
      by_cases hle_U2 : δ ≤ U / 2
      · -- Near u: V ≥ U / 2 and M ≥ U^2 / 4
        have hV_ge : U / 2 ≤ V := by
          by_cases hu2 : 2 ≤ |u|
          · have hU_eq : U = |u| := max_eq_left (by linarith)
            have hv_ge : U / 2 ≤ |v| := by
              have : |u| ≤ |u - v| + |v| := by
                simpa [sub_add_cancel] using abs_add_le (u - v) v
              dsimp [δ] at hle_U2
              linarith
            exact le_trans hv_ge (le_max_left _ _)
          · push Not at hu2
            have : U < 2 := max_lt hu2 one_lt_two
            exact le_trans (by linarith) hV_ge1
        have hM_ge : U ^ 2 / 4 ≤ M := by
          by_cases hu2 : 2 ≤ |u|
          · have hU_eq : U = |u| := max_eq_left (by linarith)
            have hv_ge : U / 2 ≤ |v| := by
              have : |u| ≤ |u - v| + |v| := by
                simpa [sub_add_cancel] using abs_add_le (u - v) v
              dsimp [δ] at hle_U2; linarith
            have huv_ge : U ^ 2 / 4 ≤ |u * v| := by
              rw [abs_mul, ← hU_eq]
              have : U / 2 ≤ U := by linarith
              nlinarith
            exact le_trans huv_ge (le_max_left _ _)
          · push Not at hu2
            have : U < 2 := max_lt hu2 one_lt_two
            have : U ^ 2 / 4 ≤ 1 := by nlinarith
            exact le_trans this hM_ge1
        have hv_mem : v ∈ Set.Icc (u - U / 2) (u + U / 2) := by
          have : |v - u| ≤ U / 2 := by rwa [abs_sub_comm]
          obtain ⟨hl, hr⟩ := abs_le.mp this
          exact ⟨by linarith, by linarith⟩
        have hb1 : C_w1 / (U * V * M * δ ^ (3 / 4 : ℝ)) ≤
            (8 * C_w1 / U ^ 4) * |v - u| ^ (-(3 / 4 : ℝ)) := by
          have hden : U ^ 4 / 8 ≤ U * V * M := by
            calc U ^ 4 / 8 = U * (U / 2) * (U ^ 2 / 4) := by ring
              _ ≤ U * V * M := mul_le_mul (mul_le_mul_of_nonneg_left hV_ge hU_pos.le)
                  hM_ge (by positivity) (by positivity)
          have h1 : C_w1 / (U * V * M * δ ^ (3 / 4 : ℝ)) ≤
              C_w1 / ((U ^ 4 / 8) * δ ^ (3 / 4 : ℝ)) := by
            by_cases hc0 : C_w1 = 0
            · simp [hc0]
            · have hc_pos : 0 < C_w1 := lt_of_le_of_ne hC_w1_nn (Ne.symm hc0)
              rw [div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)]
              exact mul_le_mul_of_nonneg_right hden (by positivity)
          refine h1.trans_eq ?_
          have hsym : δ = |v - u| := abs_sub_comm u v
          have hvupos : 0 < |v - u| := hsym ▸ hδ_pos
          rw [hsym, Real.rpow_neg (abs_nonneg _)]
          field_simp [hU_pos.ne', (Real.rpow_pos_of_pos hvupos (3 / 4 : ℝ)).ne']
        have hb2 : C_w2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) ≤
            (4 * C_w2 / U ^ 3) * |v - u| ^ (-(1 / 2 : ℝ)) := by
          have hM12 : U / 2 ≤ M ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
            linarith
          have hden : U ^ 3 / 4 ≤ U * V * M ^ (1 / 2 : ℝ) := by
            calc U ^ 3 / 4 = U * (U / 2) * (U / 2) := by ring
              _ ≤ U * V * M ^ (1 / 2 : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hV_ge hU_pos.le)
                  hM12 (by positivity) (by positivity)
          have h1 : C_w2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) ≤
              C_w2 / ((U ^ 3 / 4) * δ ^ (1 / 2 : ℝ)) := by
            by_cases hc0 : C_w2 = 0
            · simp [hc0]
            · have hc_pos : 0 < C_w2 := lt_of_le_of_ne hC_w2_nn (Ne.symm hc0)
              rw [div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)]
              exact mul_le_mul_of_nonneg_right hden (by positivity)
          refine h1.trans_eq ?_
          have hsym : δ = |v - u| := abs_sub_comm u v
          have hvupos : 0 < |v - u| := hsym ▸ hδ_pos
          rw [hsym, Real.rpow_neg (abs_nonneg _)]
          field_simp [hU_pos.ne', (Real.rpow_pos_of_pos hvupos (1 / 2 : ℝ)).ne']
        calc K_uv u v
            ≤ ENNReal.ofReal ((8 * C_w1 / U ^ 4) * |v - u| ^ (-(3 / 4 : ℝ))) +
                ENNReal.ofReal ((4 * C_w2 / U ^ 3) * |v - u| ^ (-(1 / 2 : ℝ))) :=
              add_le_add (ENNReal.ofReal_le_ofReal hb1) (ENNReal.ofReal_le_ofReal hb2)
          _ = g1A v + g2A v := by
              dsimp [g1A, g2A]
              rw [Set.indicator_of_mem hv_mem, Set.indicator_of_mem hv_mem,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          _ ≤ g1A v + g2A v + gB v := le_self_add
      · -- Far from u: δ > U / 2 and 3 * δ ≥ V
        push Not at hle_U2
        have hδ_gt_half : (1 / 2 : ℝ) < δ := lt_of_le_of_lt (by linarith) hle_U2
        have hV_le_3δ : V ≤ 3 * δ := by
          have hv_le : |v| ≤ 3 * δ := by
            have : |v| ≤ |u| + |u - v| := by
              have h1 := abs_add_le u (v - u)
              rw [add_sub_cancel, abs_sub_comm] at h1
              exact h1
            have hu_le : |u| ≤ U := le_max_left _ _
            dsimp [δ] at this hle_U2 ⊢
            linarith
          exact max_le hv_le (by linarith)
        -- Uniform lower bounds on U * V * M^(1/2) * δ^(1/2) and U * V * M * δ^(3/4)
        have hden2 : (1 / 2 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ) ≤
            U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
          by_cases hu1 : 1 ≤ |u|
          · by_cases hv1 : 1 ≤ |v|
            · have hM_uv : M = U * V := by
                dsimp [M, U, V]
                rw [abs_mul, max_eq_left hu1, max_eq_left hv1,
                  max_eq_left (one_le_mul_of_one_le_of_one_le hu1 hv1)]
              rw [hM_uv, Real.mul_rpow hU_pos.le (by positivity)]
              have hU_p : U ^ (5 / 4 : ℝ) ≤ U * U ^ (1 / 2 : ℝ) := by
                have : U * U ^ (1 / 2 : ℝ) = U ^ (3 / 2 : ℝ) := by
                  calc U * U ^ (1 / 2 : ℝ) = U ^ (1 : ℝ) * U ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                    _ = U ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hU_pos]; norm_num
                rw [this]
                exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
              have hV_p : V ^ (5 / 4 : ℝ) ≤ V * V ^ (1 / 2 : ℝ) := by
                have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV_ge1
                have : V * V ^ (1 / 2 : ℝ) = V ^ (3 / 2 : ℝ) := by
                  calc V * V ^ (1 / 2 : ℝ) = V ^ (1 : ℝ) * V ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                    _ = V ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hV_pos]; norm_num
                rw [this]
                exact Real.rpow_le_rpow_of_exponent_le hV_ge1 (by norm_num)
              have hδ12 : (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
                rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hδ_pos.le]
                linarith
              calc (1 / 2 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)
                  ≤ δ ^ (1 / 2 : ℝ) * (U * U ^ (1 / 2 : ℝ)) * (V * V ^ (1 / 2 : ℝ)) := by
                    refine mul_le_mul (mul_le_mul hδ12 hU_p (by positivity) (by positivity))
                      hV_p (by positivity) (by positivity)
                _ = U * V * (U ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ) := by ring
            · push Not at hv1
              have hV1 : V = 1 := max_eq_right hv1.le
              rw [hV1, Real.one_rpow, mul_one, mul_one]
              have hM1 : (1 : ℝ) ≤ M ^ (1 / 2 : ℝ) := Real.one_le_rpow hM_ge1 (by norm_num)
              have hδ_u : (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
                rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
                have h1 : (1 / 2 : ℝ) * Real.sqrt U = Real.sqrt (U / 4) := by
                  rw [Real.sqrt_div hU_pos.le, show Real.sqrt 4 = 2 by
                    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
                  ring
                rw [h1]
                exact Real.sqrt_le_sqrt (by linarith)
              have hU_p : U ^ (5 / 4 : ℝ) ≤ U ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
              have hU32 : U ^ (3 / 2 : ℝ) = U * U ^ (1 / 2 : ℝ) := by
                symm
                calc U * U ^ (1 / 2 : ℝ) = U ^ (1 : ℝ) * U ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                  _ = U ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hU_pos]; norm_num
              calc (1 / 2 : ℝ) * U ^ (5 / 4 : ℝ)
                  ≤ (1 / 2 : ℝ) * (U * U ^ (1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (hU_p.trans_eq hU32) (by norm_num)
                _ = U * 1 * ((1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) := by ring
                _ ≤ U * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hM1 hU_pos.le) hδ_u
                      (by positivity) (by positivity)
          · push Not at hu1
            have hU1 : U = 1 := max_eq_right hu1.le
            rw [hU1, Real.one_rpow, mul_one, one_mul]
            have hM1 : (1 : ℝ) ≤ M ^ (1 / 2 : ℝ) := Real.one_le_rpow hM_ge1 (by norm_num)
            have hδ_v : (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
              have h1 : (1 / 2 : ℝ) * Real.sqrt V = Real.sqrt (V / 4) := by
                rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
                ring
              rw [h1]
              exact Real.sqrt_le_sqrt (by linarith)
            have hV_p : V ^ (5 / 4 : ℝ) ≤ V * V ^ (1 / 2 : ℝ) := by
              have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV_ge1
              have : V * V ^ (1 / 2 : ℝ) = V ^ (3 / 2 : ℝ) := by
                calc V * V ^ (1 / 2 : ℝ) = V ^ (1 : ℝ) * V ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                  _ = V ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hV_pos]; norm_num
              rw [this]
              exact Real.rpow_le_rpow_of_exponent_le hV_ge1 (by norm_num)
            calc (1 / 2 : ℝ) * V ^ (5 / 4 : ℝ)
                ≤ (1 / 2 : ℝ) * (V * V ^ (1 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hV_p (by norm_num)
              _ = V * 1 * ((1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) := by ring
              _ ≤ V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by positivity)) hδ_v
                    (by positivity) (by positivity)
        have hden1 : (1 / 3 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ) ≤
            U * V * M * δ ^ (3 / 4 : ℝ) := by
          have hM_cmp : M ^ (1 / 2 : ℝ) ≤ M := by
            calc M ^ (1 / 2 : ℝ) ≤ M ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)
              _ = M := Real.rpow_one M
          have hδ_cmp : (2 / 3 : ℝ) * δ ^ (1 / 2 : ℝ) ≤ δ ^ (3 / 4 : ℝ) := by
            have h1 : (2 / 3 : ℝ) ≤ δ ^ (1 / 4 : ℝ) := by
              have h4 : (2 / 3 : ℝ) ^ (4 : ℕ) ≤ (1 / 2 : ℝ) := by norm_num
              have h4' : ((2 / 3 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (h4.trans hδ_gt_half.le) (by norm_num)
              rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h4'
            calc (2 / 3 : ℝ) * δ ^ (1 / 2 : ℝ)
                ≤ δ ^ (1 / 4 : ℝ) * δ ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = δ ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hδ_pos]; norm_num
          calc (1 / 3 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)
              = (2 / 3 : ℝ) * ((1 / 2 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)) := by ring
            _ ≤ (2 / 3 : ℝ) * (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hden2 (by norm_num)
            _ = (U * V) * M ^ (1 / 2 : ℝ) * ((2 / 3 : ℝ) * δ ^ (1 / 2 : ℝ)) := by ring
            _ ≤ (U * V) * M * δ ^ (3 / 4 : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hM_cmp (by positivity)) hδ_cmp
                  (by positivity) (by positivity)
        have hb1 : C_w1 / (U * V * M * δ ^ (3 / 4 : ℝ)) ≤
            3 * C_w1 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ)) := by
          by_cases hc0 : C_w1 = 0
          · simp [hc0]
          · have hc_pos : 0 < C_w1 := lt_of_le_of_ne hC_w1_nn (Ne.symm hc0)
            calc C_w1 / (U * V * M * δ ^ (3 / 4 : ℝ))
                ≤ C_w1 / ((1 / 3 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)) :=
                  (div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)).mpr hden1
              _ = 3 * C_w1 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ)) := by
                  rw [Real.rpow_neg hU_pos.le, Real.rpow_neg (by positivity)]
                  field_simp [(Real.rpow_pos_of_pos hU_pos (5 / 4 : ℝ)).ne',
                    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hV_ge1) (5 / 4 : ℝ)).ne']
        have hb2 : C_w2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) ≤
            2 * C_w2 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ)) := by
          by_cases hc0 : C_w2 = 0
          · simp [hc0]
          · have hc_pos : 0 < C_w2 := lt_of_le_of_ne hC_w2_nn (Ne.symm hc0)
            calc C_w2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))
                ≤ C_w2 / ((1 / 2 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)) :=
                  (div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)).mpr hden2
              _ = 2 * C_w2 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ)) := by
                  rw [Real.rpow_neg hU_pos.le, Real.rpow_neg (by positivity)]
                  field_simp [(Real.rpow_pos_of_pos hU_pos (5 / 4 : ℝ)).ne',
                    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hV_ge1) (5 / 4 : ℝ)).ne']
        calc K_uv u v
            ≤ ENNReal.ofReal (3 * C_w1 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ))) +
                ENNReal.ofReal (2 * C_w2 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ))) :=
              add_le_add (ENNReal.ofReal_le_ofReal hb1) (ENNReal.ofReal_le_ofReal hb2)
          _ = gB v := by
              dsimp [gB, V]
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
          _ ≤ g1A v + g2A v + gB v := le_add_self
    have hmeas_ind1 : Measurable (Set.indicator (Set.Icc (u - U / 2) (u + U / 2))
        (fun v : ℝ => ENNReal.ofReal (|v - u| ^ (-(3 / 4 : ℝ))))) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.pow_const _)).indicator
        measurableSet_Icc
    have hmeas_ind2 : Measurable (Set.indicator (Set.Icc (u - U / 2) (u + U / 2))
        (fun v : ℝ => ENNReal.ofReal (|v - u| ^ (-(1 / 2 : ℝ))))) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.pow_const _)).indicator
        measurableSet_Icc
    have hmeas_max_v : Measurable (fun v : ℝ => ENNReal.ofReal ((max |v| 1) ^ (-(5 / 4 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_abs.max continuous_const).measurable.pow_const _)
    have hmeas_g1 : Measurable g1A := measurable_const.mul hmeas_ind1
    have hmeas_g2 : Measurable g2A := measurable_const.mul hmeas_ind2
    have hmeas_g12 : Measurable (fun v : ℝ => g1A v + g2A v) := hmeas_g1.add hmeas_g2
    calc (∫⁻ v : ℝ, K_uv u v)
        ≤ ∫⁻ v : ℝ, ((g1A v + g2A v) + gB v) := lintegral_mono_ae hpt_v
      _ = (∫⁻ v : ℝ, g1A v) + (∫⁻ v : ℝ, g2A v) + (∫⁻ v : ℝ, gB v) := by
          rw [lintegral_add_left hmeas_g12, lintegral_add_left hmeas_g1]
      _ ≤ ENNReal.ofReal (C_v1A * U ^ (-(5 / 4 : ℝ))) +
            ENNReal.ofReal (C_v2A * U ^ (-(5 / 4 : ℝ))) +
            ENNReal.ofReal (C_vB * U ^ (-(5 / 4 : ℝ))) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · dsimp [g1A]
            rw [lintegral_const_mul _ hmeas_ind1]
            have hb := lintegral_rpow_neg_ball_le (by norm_num : (0 : ℝ) < 3 / 4)
              (by norm_num : (3 / 4 : ℝ) < 1) u (half_pos hU_pos)
            have hmul : ENNReal.ofReal (8 * C_w1 / U ^ 4) *
                (∫⁻ v : ℝ, Set.indicator (Set.Icc (u - U / 2) (u + U / 2))
                  (fun v : ℝ => ENNReal.ofReal (|v - u| ^ (-(3 / 4 : ℝ)))) v) ≤
                ENNReal.ofReal (8 * C_w1 / U ^ 4) *
                  ENNReal.ofReal (((2 : ℝ) ^ (1 + (3 / 4 : ℝ)) /
                    (1 - (2 : ℝ) ^ ((3 / 4 : ℝ) - 1))) * (U / 2) ^ (1 - (3 / 4 : ℝ))) := by
              gcongr
            refine hmul.trans ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hU14 : (U / 2) ^ (1 - (3 / 4 : ℝ)) = U ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, div_eq_mul_one_div,
                Real.mul_rpow hU_pos.le (by norm_num)]
            rw [hU14]
            have hUpow : U ^ (1 / 4 : ℝ) / U ^ 4 ≤ U ^ (-(5 / 4 : ℝ)) := by
              have h1 : U ^ (1 / 4 : ℝ) / U ^ 4 = U ^ (-(15 / 4 : ℝ)) := by
                rw [← Real.rpow_natCast U 4, ← Real.rpow_sub hU_pos]
                norm_num
              rw [h1]
              exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
            have hC_nn : 0 ≤ C_v1A := by
              dsimp [C_v1A]
              have : (2 : ℝ) ^ ((3 / 4 : ℝ) - 1) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
              exact mul_nonneg (mul_nonneg (by positivity)
                (div_nonneg (by positivity) (by linarith))) (by positivity)
            have hid : (8 * C_w1 / U ^ 4) *
                (((2 : ℝ) ^ (1 + (3 / 4 : ℝ)) / (1 - (2 : ℝ) ^ ((3 / 4 : ℝ) - 1))) *
                  (U ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ))) =
                C_v1A * (U ^ (1 / 4 : ℝ) / U ^ 4) := by dsimp [C_v1A]; ring
            rw [hid]
            exact mul_le_mul_of_nonneg_left hUpow hC_nn
          · dsimp [g2A]
            rw [lintegral_const_mul _ hmeas_ind2]
            have hb := lintegral_rpow_neg_ball_le (by norm_num : (0 : ℝ) < 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1) u (half_pos hU_pos)
            have hmul : ENNReal.ofReal (4 * C_w2 / U ^ 3) *
                (∫⁻ v : ℝ, Set.indicator (Set.Icc (u - U / 2) (u + U / 2))
                  (fun v : ℝ => ENNReal.ofReal (|v - u| ^ (-(1 / 2 : ℝ)))) v) ≤
                ENNReal.ofReal (4 * C_w2 / U ^ 3) *
                  ENNReal.ofReal (((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) /
                    (1 - (2 : ℝ) ^ ((1 / 2 : ℝ) - 1))) * (U / 2) ^ (1 - (1 / 2 : ℝ))) := by
              gcongr
            refine hmul.trans ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hU12 : (U / 2) ^ (1 - (1 / 2 : ℝ)) = U ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_eq_mul_one_div,
                Real.mul_rpow hU_pos.le (by norm_num)]
            rw [hU12]
            have hUpow : U ^ (1 / 2 : ℝ) / U ^ 3 ≤ U ^ (-(5 / 4 : ℝ)) := by
              have h1 : U ^ (1 / 2 : ℝ) / U ^ 3 = U ^ (-(5 / 2 : ℝ)) := by
                rw [← Real.rpow_natCast U 3, ← Real.rpow_sub hU_pos]
                norm_num
              rw [h1]
              exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
            have hC_nn : 0 ≤ C_v2A := by
              dsimp [C_v2A]
              have : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
              exact mul_nonneg (mul_nonneg (by positivity)
                (div_nonneg (by positivity) (by linarith))) (by positivity)
            have hid : (4 * C_w2 / U ^ 3) *
                (((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ ((1 / 2 : ℝ) - 1))) *
                  (U ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ))) =
                C_v2A * (U ^ (1 / 2 : ℝ) / U ^ 3) := by dsimp [C_v2A]; ring
            rw [hid]
            exact mul_le_mul_of_nonneg_left hUpow hC_nn
          · dsimp [gB]
            rw [lintegral_const_mul _ hmeas_max_v]
            have hb := lintegral_max_abs_one_rpow_neg_le (by norm_num : (1 : ℝ) < 5 / 4)
            have hmul : ENNReal.ofReal ((3 * C_w1 + 2 * C_w2) * U ^ (-(5 / 4 : ℝ))) *
                (∫⁻ v : ℝ, ENNReal.ofReal ((max |v| 1) ^ (-(5 / 4 : ℝ)))) ≤
                ENNReal.ofReal ((3 * C_w1 + 2 * C_w2) * U ^ (-(5 / 4 : ℝ))) *
                  ENNReal.ofReal (2 + 4 / (1 - (2 : ℝ) ^ (1 - (5 / 4 : ℝ)))) := by
              gcongr
            refine hmul.trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [C_vB]; ring
      _ = ENNReal.ofReal ((C_v1A + C_v2A + C_vB) * U ^ (-(5 / 4 : ℝ))) := by
          have h1_nn : 0 ≤ C_v1A := by
            dsimp [C_v1A]
            have : (2 : ℝ) ^ ((3 / 4 : ℝ) - 1) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
            exact mul_nonneg (mul_nonneg (by positivity)
              (div_nonneg (by positivity) (by linarith))) (by positivity)
          have h2_nn : 0 ≤ C_v2A := by
            dsimp [C_v2A]
            have : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
            exact mul_nonneg (mul_nonneg (by positivity)
              (div_nonneg (by positivity) (by linarith))) (by positivity)
          have h3_nn : 0 ≤ C_vB := by
            dsimp [C_vB]
            have : (2 : ℝ) ^ (1 - (5 / 4 : ℝ)) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
            exact mul_nonneg (by positivity) (add_nonneg zero_le_two (div_nonneg (by norm_num) (by linarith)))
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hC_tot_nn : 0 ≤ C_v1A + C_v2A + C_vB := by
    have h1 : (2 : ℝ) ^ ((3 / 4 : ℝ) - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have h3 : (2 : ℝ) ^ (1 - (5 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    dsimp [C_v1A, C_v2A, C_vB]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))) (by positivity)))
      (mul_nonneg (by positivity) (add_nonneg zero_le_two (div_nonneg (by norm_num) (by linarith))))
  calc (∫⁻ u : ℝ, ∫⁻ vw : ℝ × ℝ, ENNReal.ofReal (omegaIntegrand (u, vw)))
      ≤ ∫⁻ u : ℝ, ENNReal.ofReal ((C_v1A + C_v2A + C_vB) * (max |u| 1) ^ (-(5 / 4 : ℝ))) :=
        lintegral_mono fun u => (hinner_uv u).trans (hmid_u u)
    _ = ENNReal.ofReal (C_v1A + C_v2A + C_vB) *
          ∫⁻ u : ℝ, ENNReal.ofReal ((max |u| 1) ^ (-(5 / 4 : ℝ))) := by
        simp_rw [ENNReal.ofReal_mul hC_tot_nn]
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          ((continuous_abs.max continuous_const).measurable.pow_const _))
    _ ≤ ENNReal.ofReal (C_v1A + C_v2A + C_vB) *
          ENNReal.ofReal (2 + 4 / (1 - (2 : ℝ) ^ (1 - (5 / 4 : ℝ)))) := by
        have hb := lintegral_max_abs_one_rpow_neg_le (by norm_num : (1 : ℝ) < 5 / 4)
        gcongr
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Strict Positivity of the Archimedean Tamagawa Density `0 < omegaInfty`**. -/
theorem omegaInfty_pos : 0 < omegaInfty := by
  change 0 < ∫ p : ℝ × ℝ × ℝ, omegaIntegrand p
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (1 : ℝ) 2 ×ˢ (Set.Icc (3 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_meas : MeasurableSet K :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hvol_K : volume K = 1 := by
    dsimp [K]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hfin_K : volume K ≠ ⊤ := by rw [hvol_K]; exact ENNReal.one_ne_top
  have hlb_K : ∀ p ∈ K, (1 / 64 : ℝ) ≤ omegaIntegrand p := by
    rintro ⟨u, v, w⟩ ⟨hu, hv, hw⟩
    obtain ⟨hu1, hu2⟩ := Set.mem_Icc.mp hu
    obtain ⟨hv1, hv2⟩ := Set.mem_Icc.mp hv
    obtain ⟨hw1, hw2⟩ := Set.mem_Icc.mp hw
    have habs_u : |u| ≤ 2 := abs_le.mpr ⟨by linarith, hu2⟩
    have habs_v : |v| ≤ 4 := abs_le.mpr ⟨by linarith, hv2⟩
    have habs_w : |w| ≤ 1 := abs_le.mpr ⟨by linarith, hw2⟩
    have hmax_w : max |w| 1 = 1 := max_eq_right habs_w
    have hd1 : |u - v| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd2 : |u * v - w| ≤ 8 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hD_pos : 0 < omegaDenom (u, v, w) := by
      unfold omegaDenom
      dsimp only
      rw [hmax_w, mul_one]
      have h1 : 0 < max |u| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h2 : 0 < max |v| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h3 : (1 : ℝ) ≤ |u - v| := by
        rw [abs_of_neg (by linarith)]
        linarith
      have h4 : 0 < max |u - v| |u * v - w| := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      positivity
    have hD_le : omegaDenom (u, v, w) ≤ 64 := by
      unfold omegaDenom
      dsimp only
      rw [hmax_w, mul_one, mul_one]
      have h1 : max |u| 1 ≤ 2 := max_le habs_u (by norm_num)
      have h2 : max |v| 1 ≤ 4 := max_le habs_v (by norm_num)
      have h3 : max |u - v| |u * v - w| ≤ 8 := max_le (by linarith) hd2
      calc max |u| 1 * max |v| 1 * max |u - v| |u * v - w|
          ≤ 2 * 4 * 8 :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) h3
              (by positivity) (by norm_num)
        _ = 64 := by norm_num
    unfold omegaIntegrand
    calc (1 / 64 : ℝ) = (64 : ℝ)⁻¹ := one_div 64
      _ ≤ (omegaDenom (u, v, w))⁻¹ := inv_anti₀ hD_pos hD_le
  have hconst_int : (∫ _p in K, (1 / 64 : ℝ)) = 1 / 64 := by
    rw [setIntegral_const, Measure.real_def, hvol_K, ENNReal.toReal_one, one_smul]
  calc (0 : ℝ) < 1 / 64 := by norm_num
    _ = ∫ _p in K, (1 / 64 : ℝ) := hconst_int.symm
    _ ≤ ∫ p in K, omegaIntegrand p :=
        setIntegral_mono_on (integrableOn_const hfin_K) integrable_omegaIntegrand.integrableOn
          hK_meas hlb_K
    _ ≤ ∫ p : ℝ × ℝ × ℝ, omegaIntegrand p :=
        setIntegral_le_integral integrable_omegaIntegrand
          (Eventually.of_forall omegaIntegrand_nonneg)

/-- **Strict Positivity of Peyre's Tamagawa Constant `c_Peyre(X) > 0`**. -/
theorem peyreConstant_pos_impl : 0 < peyreConstant := by
  unfold peyreConstant alphaPeyre
  exact mul_pos (mul_pos (by norm_num) omegaInfty_pos) tendsto_eulerProductAdic_and_pos.2

/-! ### Section 4: Symmetry-Folded `3D` Effective-Cone Polytope Integral `5 / 144` -/

/-- Logarithmic torsor scale thickness `min(a + b, 1 + 2 a - 2 b) - max(0, 2 a + 2 b - 1)` on the
symmetry-folded scale triangle `0 ≤ a ≤ b ≤ 1 / 2`. -/
def foldedConeThickness (a b : ℝ) : ℝ :=
  if a ≤ b ∧ b ≤ (1 / 2 : ℝ) then
    min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1)
  else 0

lemma foldedConeThickness_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    0 ≤ foldedConeThickness a b := by
  unfold foldedConeThickness
  split_ifs with h
  · obtain ⟨hab, hb⟩ := h
    have h1 : max 0 (2 * a + 2 * b - 1) ≤ min (a + b) (1 + 2 * a - 2 * b) := by
      rw [le_min_iff, max_le_iff, max_le_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    linarith
  · exact le_rfl

private lemma integral_linear_Icc {A B : ℝ} (u v : ℝ) :
    (∫ x in u..v, (A + B * x)) = A * (v - u) + (B / 2) * (v ^ 2 - u ^ 2) := by
  have hd : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ => A * t + (B / 2) * t ^ 2) (A + B * x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => A * t) (A * 1) x := (hasDerivAt_id x).const_mul A
    have h2 : HasDerivAt (fun t : ℝ => (B / 2) * t ^ 2) ((B / 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul (B / 2)
    have hsum := h1.add h2
    have hval : A * 1 + (B / 2) * ((2 : ℕ) * x ^ (2 - 1)) = A + B * x := by
      push_cast; ring
    rw [hval] at hsum
    exact hsum
  have hii : IntervalIntegrable (fun x : ℝ => A + B * x) volume u v :=
    (by fun_prop : Continuous fun x : ℝ => A + B * x).intervalIntegrable (μ := volume) u v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii]
  ring

private lemma integral_quad_Icc {A B C : ℝ} (u v : ℝ) :
    (∫ x in u..v, (A + B * x + C * x ^ 2)) =
      A * (v - u) + (B / 2) * (v ^ 2 - u ^ 2) + (C / 3) * (v ^ 3 - u ^ 3) := by
  have hd : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ => A * t + (B / 2) * t ^ 2 + (C / 3) * t ^ 3)
        (A + B * x + C * x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => A * t) (A * 1) x := (hasDerivAt_id x).const_mul A
    have h2 : HasDerivAt (fun t : ℝ => (B / 2) * t ^ 2) ((B / 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul (B / 2)
    have h3 : HasDerivAt (fun t : ℝ => (C / 3) * t ^ 3) ((C / 3) * ((3 : ℕ) * x ^ (3 - 1))) x :=
      (hasDerivAt_pow 3 x).const_mul (C / 3)
    have hsum := (h1.add h2).add h3
    have hval : A * 1 + (B / 2) * ((2 : ℕ) * x ^ (2 - 1)) +
        (C / 3) * ((3 : ℕ) * x ^ (3 - 1)) = A + B * x + C * x ^ 2 := by
      push_cast; ring
    rw [hval] at hsum
    exact hsum
  have hii : IntervalIntegrable (fun x : ℝ => A + B * x + C * x ^ 2) volume u v :=
    (by fun_prop : Continuous fun x : ℝ => A + B * x + C * x ^ 2).intervalIntegrable
      (μ := volume) u v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii]
  ring

/-- **Exact `3D` Effective-Cone Polytope Volume Identity**:
`∫_{a ∈ [0, 1/2]} ∫_{b ∈ [a, 1/2]} (min(a + b, 1 + 2a - 2b) - max(0, 2a + 2b - 1)) db da = 5 / 144 = alphaPeyre / 6`. -/
theorem foldedConeIntegral_eq_five_div_144 :
    (∫ a in (0 : ℝ)..(1 / 2 : ℝ),
      ∫ b in a..(1 / 2 : ℝ),
        (min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))) = 5 / 144 := by
  let F (a : ℝ) : ℝ :=
    ∫ b in a..(1 / 2 : ℝ), (min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
  have hcont_inner : ∀ a : ℝ,
      Continuous (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1)) :=
    fun a => by fun_prop
  have hF_0_18 : ∀ a ∈ Set.Icc (0 : ℝ) (1 / 8 : ℝ),
      F a = 1 / 12 + (2 / 3) * a + (-8 / 3) * a ^ 2 := by
    intro a ⟨ha0, ha18⟩
    dsimp [F]
    have hb1 : a ≤ (1 + a) / 3 := by linarith
    have hb2 : (1 + a) / 3 ≤ 1 / 2 - a := by linarith
    have hb3 : 1 / 2 - a ≤ (1 / 2 : ℝ) := by linarith
    have hint : ∀ u v : ℝ, IntervalIntegrable
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1)) volume u v :=
      fun u v => (hcont_inner a).intervalIntegrable (μ := volume) u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a ((1 + a) / 3))
          (hint ((1 + a) / 3) (1 / 2)),
        ← intervalIntegral.integral_add_adjacent_intervals (hint ((1 + a) / 3) (1 / 2 - a))
          (hint (1 / 2 - a) (1 / 2))]
    have hc1 : Set.EqOn
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
        (fun b : ℝ => a + 1 * b) (Set.uIcc a ((1 + a) / 3)) := by
      intro b hb; rw [Set.uIcc_of_le hb1] at hb; obtain ⟨h1, h2⟩ := hb
      dsimp only
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    have hc2 : Set.EqOn
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
        (fun b : ℝ => (1 + 2 * a) + (-2) * b) (Set.uIcc ((1 + a) / 3) (1 / 2 - a)) := by
      intro b hb; rw [Set.uIcc_of_le hb2] at hb; obtain ⟨h1, h2⟩ := hb
      dsimp only
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hc3 : Set.EqOn
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
        (fun b : ℝ => 2 + (-4) * b) (Set.uIcc (1 / 2 - a) (1 / 2)) := by
      intro b hb; rw [Set.uIcc_of_le hb3] at hb; obtain ⟨h1, h2⟩ := hb
      dsimp only
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
      intervalIntegral.integral_congr hc3,
      integral_linear_Icc a ((1 + a) / 3),
      integral_linear_Icc ((1 + a) / 3) (1 / 2 - a),
      integral_linear_Icc (1 / 2 - a) (1 / 2)]
    ring
  have hF_18_14 : ∀ a ∈ Set.Icc (1 / 8 : ℝ) (1 / 4 : ℝ),
      F a = 1 / 12 + (2 / 3) * a + (-8 / 3) * a ^ 2 := by
    intro a ⟨ha18, ha14⟩
    dsimp [F]
    have hb1 : a ≤ 1 / 2 - a := by linarith
    have hb2 : 1 / 2 - a ≤ (1 + a) / 3 := by linarith
    have hb3 : (1 + a) / 3 ≤ (1 / 2 : ℝ) := by linarith
    have hint : ∀ u v : ℝ, IntervalIntegrable
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1)) volume u v :=
      fun u v => (hcont_inner a).intervalIntegrable (μ := volume) u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (1 / 2 - a))
          (hint (1 / 2 - a) (1 / 2)),
        ← intervalIntegral.integral_add_adjacent_intervals (hint (1 / 2 - a) ((1 + a) / 3))
          (hint ((1 + a) / 3) (1 / 2))]
    have hc1 : Set.EqOn
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
        (fun b : ℝ => a + 1 * b) (Set.uIcc a (1 / 2 - a)) := by
      intro b hb; rw [Set.uIcc_of_le hb1] at hb; obtain ⟨h1, h2⟩ := hb
      dsimp only
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    have hc2 : Set.EqOn
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
        (fun b : ℝ => (1 - a) + (-1) * b) (Set.uIcc (1 / 2 - a) ((1 + a) / 3)) := by
      intro b hb; rw [Set.uIcc_of_le hb2] at hb; obtain ⟨h1, h2⟩ := hb
      dsimp only
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hc3 : Set.EqOn
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
        (fun b : ℝ => 2 + (-4) * b) (Set.uIcc ((1 + a) / 3) (1 / 2)) := by
      intro b hb; rw [Set.uIcc_of_le hb3] at hb; obtain ⟨h1, h2⟩ := hb
      dsimp only
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
      intervalIntegral.integral_congr hc3,
      integral_linear_Icc a (1 / 2 - a),
      integral_linear_Icc (1 / 2 - a) ((1 + a) / 3),
      integral_linear_Icc ((1 + a) / 3) (1 / 2)]
    ring
  have hF_14_12 : ∀ a ∈ Set.Icc (1 / 4 : ℝ) (1 / 2 : ℝ),
      F a = 1 / 3 + (-4 / 3) * a + (4 / 3) * a ^ 2 := by
    intro a ⟨ha14, ha12⟩
    dsimp [F]
    have hb1 : a ≤ (1 + a) / 3 := by linarith
    have hb2 : (1 + a) / 3 ≤ (1 / 2 : ℝ) := by linarith
    have hint : ∀ u v : ℝ, IntervalIntegrable
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1)) volume u v :=
      fun u v => (hcont_inner a).intervalIntegrable (μ := volume) u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a ((1 + a) / 3))
          (hint ((1 + a) / 3) (1 / 2))]
    have hc1 : Set.EqOn
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
        (fun b : ℝ => (1 - a) + (-1) * b) (Set.uIcc a ((1 + a) / 3)) := by
      intro b hb; rw [Set.uIcc_of_le hb1] at hb; obtain ⟨h1, h2⟩ := hb
      dsimp only
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hc2 : Set.EqOn
        (fun b : ℝ => min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))
        (fun b : ℝ => 2 + (-4) * b) (Set.uIcc ((1 + a) / 3) (1 / 2)) := by
      intro b hb; rw [Set.uIcc_of_le hb2] at hb; obtain ⟨h1, h2⟩ := hb
      dsimp only
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
      integral_linear_Icc a ((1 + a) / 3),
      integral_linear_Icc ((1 + a) / 3) (1 / 2)]
    ring
  have hF_ii1 : IntervalIntegrable F volume 0 (1 / 8 : ℝ) :=
    ((by fun_prop : Continuous fun a : ℝ => 1 / 12 + (2 / 3) * a + (-8 / 3) * a ^ 2).intervalIntegrable
      (μ := volume) 0 (1 / 8)).congr (fun a ha => by
        rw [Set.uIoc_of_le (by norm_num)] at ha
        exact (hF_0_18 a ⟨ha.1.le, ha.2⟩).symm)
  have hF_ii2 : IntervalIntegrable F volume (1 / 8 : ℝ) (1 / 4 : ℝ) :=
    ((by fun_prop : Continuous fun a : ℝ => 1 / 12 + (2 / 3) * a + (-8 / 3) * a ^ 2).intervalIntegrable
      (μ := volume) (1 / 8) (1 / 4)).congr (fun a ha => by
        rw [Set.uIoc_of_le (by norm_num)] at ha
        exact (hF_18_14 a ⟨ha.1.le, ha.2⟩).symm)
  have hF_ii3 : IntervalIntegrable F volume (1 / 4 : ℝ) (1 / 2 : ℝ) :=
    ((by fun_prop : Continuous fun a : ℝ => 1 / 3 + (-4 / 3) * a + (4 / 3) * a ^ 2).intervalIntegrable
      (μ := volume) (1 / 4) (1 / 2)).congr (fun a ha => by
        rw [Set.uIoc_of_le (by norm_num)] at ha
        exact (hF_14_12 a ⟨ha.1.le, ha.2⟩).symm)
  change (∫ a in (0 : ℝ)..(1 / 2 : ℝ), F a) = 5 / 144
  rw [← intervalIntegral.integral_add_adjacent_intervals hF_ii1 (hF_ii2.trans hF_ii3),
      ← intervalIntegral.integral_add_adjacent_intervals hF_ii2 hF_ii3]
  have hq1 : Set.EqOn F (fun a : ℝ => 1 / 12 + (2 / 3) * a + (-8 / 3) * a ^ 2)
      (Set.uIcc 0 (1 / 8)) := by
    intro a ha; rw [Set.uIcc_of_le (by norm_num)] at ha
    exact hF_0_18 a ha
  have hq2 : Set.EqOn F (fun a : ℝ => 1 / 12 + (2 / 3) * a + (-8 / 3) * a ^ 2)
      (Set.uIcc (1 / 8) (1 / 4)) := by
    intro a ha; rw [Set.uIcc_of_le (by norm_num)] at ha
    exact hF_18_14 a ha
  have hq3 : Set.EqOn F (fun a : ℝ => 1 / 3 + (-4 / 3) * a + (4 / 3) * a ^ 2)
      (Set.uIcc (1 / 4) (1 / 2)) := by
    intro a ha; rw [Set.uIcc_of_le (by norm_num)] at ha
    exact hF_14_12 a ha
  rw [intervalIntegral.integral_congr hq1, intervalIntegral.integral_congr hq2,
    intervalIntegral.integral_congr hq3,
    integral_quad_Icc 0 (1 / 8),
    integral_quad_Icc (1 / 8) (1 / 4),
    integral_quad_Icc (1 / 4) (1 / 2)]
  norm_num

lemma foldedConeIntegral_eq_alphaPeyre_div_six :
    (∫ a in (0 : ℝ)..(1 / 2 : ℝ),
      ∫ b in a..(1 / 2 : ℝ),
        (min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))) = alphaPeyre / 6 := by
  rw [foldedConeIntegral_eq_five_div_144]
  unfold alphaPeyre
  norm_num

end TruthMines.FanoThreefold43Manin

end
