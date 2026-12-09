import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.RealGrothendieckConstant.MixtureBudgetTransfer
import TruthMines.RealGrothendieckConstant.SheppardHyperplane

/-!
# Odd Power-Series Expansion of `Real.arcsin`, Nonemptiness of Grothendieck Bounds,
# and Polynomial-Composed Hyperplane Channel Budgets

This module proves:

1. **Exact Odd Taylor Series of `Real.arcsin` on `[-1, 1]`** (`hasSum_arcsinOddCoeff_mul_pow`,
   `tsum_arcsinCoeff_eq_arcsin`):
   For every `t ∈ [-1, 1]` (including the boundary points `t = ±1`),
   `Real.arcsin t = ∑' k : ℕ, arcsinCoeff k * t ^ k`,
   where `arcsinCoeff (2 * m + 1) = (2 * m)! / (4 ^ m * (m!) ^ 2 * (2 * m + 1)) > 0` and
   `arcsinCoeff (2 * m) = 0`, with `Summable arcsinCoeff` and `∑' k, arcsinCoeff k = π / 2`.

2. **Unconditional Nonemptiness of Real Grothendieck Bounds**
   (`realGrothendieckBounds_nonempty`, `div_le_realGrothendieckConstant'`):
   Evaluating Sheppard's sign-realizable hyperplane kernel `(2 / π) * Real.arcsin ((√2 / 2) * t)`
   at attenuation `a = √2 / 2` yields the classical Littlewood–Rietz–Grothendieck bound
   `IsRealGrothendieckBound (π / (2 * (√2 - π / 4)))`, discharging the nonemptiness hypothesis in
   universal finite-matrix witness lower bounds.

3. **Exact Polynomial-Composed Hyperplane Channel Enclosures**
   (`hyperplanePolynomialChannel_budgets`):
   For any odd polynomial preprocessor `P(t)` with `ℓ¹` coefficient norm `≤ ρ ≤ 1` and any
   truncation order `M`, `(2 / π) * Real.arcsin (P t)` is sign-realizable and its full power-series
   coefficients differ in `ℓ¹(ℕ)` from the finite rational polynomial
   `∑_{m < M} arcsinOddCoeff m * P(t)^{2m + 1}` by at most
   `ρ ^ (2 * M + 1) * (π / 2 - ∑_{m < M} arcsinOddCoeff m)`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Real Nat

namespace TruthMines.RealGrothendieckConstant

noncomputable section

/-! ## Top-Level Series Shift & Odd-Index Helpers (Avoiding Heavy Context Unification) -/

private lemma summable_shift_nat_real {f : ℕ → ℝ} (hf : Summable f) (M : ℕ) :
    Summable (fun m : ℕ => f (m + M)) :=
  (summable_nat_add_iff M).mpr hf

private lemma hasSum_shift_nat_real {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (M : ℕ) :
    HasSum (fun m : ℕ => f (m + M)) (S - ∑ m ∈ Finset.range M, f m) :=
  (hasSum_nat_add_iff M).mpr (by simpa [sub_add_cancel] using hf)

private lemma tsum_comm_nat_real (f : ℕ → ℕ → ℝ)
    (hprod : Summable (Function.uncurry f))
    (hrow : ∀ m, Summable (fun k => f m k))
    (hcol : ∀ k, Summable (fun m => f m k)) :
    (∑' k : ℕ, ∑' m : ℕ, f m k) = ∑' m : ℕ, ∑' k : ℕ, f m k :=
  hprod.tsum_comm' hrow hcol

private lemma tsum_eq_sum_add_shift_nat_real {f : ℕ → ℝ} (hf : Summable f) (M : ℕ) :
    (∑' m : ℕ, f m) = (∑ m ∈ Finset.range M, f m) + ∑' m : ℕ, f (m + M) :=
  (hf.sum_add_tsum_nat_add M).symm

private lemma hasSum_odd_embed {g : ℕ → ℝ} {S : ℝ} (hg : HasSum g S) :
    HasSum (fun k : ℕ => if k % 2 = 1 then g (k / 2) else 0) S := by
  let oddEmb : ℕ → ℕ := fun m => 2 * m + 1
  have hinj : Function.Injective oddEmb := fun a b h => by dsimp [oddEmb] at h; omega
  have hcomp : (fun k : ℕ => if k % 2 = 1 then g (k / 2) else 0) ∘ oddEmb = g := by
    ext m
    dsimp [oddEmb]
    have hm1 : (2 * m + 1) % 2 = 1 := by omega
    have hm2 : (2 * m + 1) / 2 = m := by omega
    simp [hm1, hm2]
  have hsupp : ∀ k ∉ Set.range oddEmb,
      (if k % 2 = 1 then g (k / 2) else 0) = 0 := by
    intro k hk
    have h0 : k % 2 ≠ 1 := by
      intro h1
      apply hk
      refine ⟨k / 2, ?_⟩
      dsimp [oddEmb]
      omega
    simp [h0]
  exact (Function.Injective.hasSum_iff hinj hsupp).mp (hcomp.symm ▸ hg)

private lemma tendsto_one_sub_inv_add_two :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    h1.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    refine h2.congr fun n => ?_
    push_cast
    ring
  have h4 := tendsto_const_nhds (x := (1 : ℝ)).sub h3
  simpa using h4

/-! ## Central Binomial Coefficients Divided by `4 ^ m` and `arcsin` Coefficients -/

/-- Rational central binomial factor `(2m)! / (4^m (m!)^2)`. -/
def centralBinomDivFourPowRat (m : ℕ) : ℚ :=
  ((2 * m)! : ℚ) / ((4 : ℚ) ^ m * ((m ! : ℚ) ^ 2))

/-- Real central binomial factor `(2m)! / (4^m (m!)^2)`. -/
def centralBinomDivFourPow (m : ℕ) : ℝ :=
  (centralBinomDivFourPowRat m : ℝ)

/-- Rational odd Taylor coefficient `(2m)! / (4^m (m!)^2 (2m + 1))` of `arcsin`. -/
def arcsinOddCoeffRat (m : ℕ) : ℚ :=
  centralBinomDivFourPowRat m / (2 * m + 1 : ℚ)

/-- Real odd Taylor coefficient `(2m)! / (4^m (m!)^2 (2m + 1))` of `arcsin`. -/
def arcsinOddCoeff (m : ℕ) : ℝ :=
  (arcsinOddCoeffRat m : ℝ)

/-- Full power-series coefficient sequence of `Real.arcsin` (`0` at even degrees). -/
def arcsinCoeff (k : ℕ) : ℝ :=
  if k % 2 = 1 then arcsinOddCoeff (k / 2) else 0

@[simp]
lemma centralBinomDivFourPow_zero : centralBinomDivFourPow 0 = 1 := by
  simp [centralBinomDivFourPow, centralBinomDivFourPowRat]

@[simp]
lemma arcsinOddCoeff_zero : arcsinOddCoeff 0 = 1 := by
  simp [arcsinOddCoeff, arcsinOddCoeffRat, centralBinomDivFourPowRat]

@[simp]
lemma arcsinCoeff_zero : arcsinCoeff 0 = 0 := by
  simp [arcsinCoeff]

@[simp]
lemma arcsinCoeff_one : arcsinCoeff 1 = 1 := by
  simp [arcsinCoeff]

@[simp]
lemma arcsinCoeff_two_mul (m : ℕ) : arcsinCoeff (2 * m) = 0 := by
  simp [arcsinCoeff]

@[simp]
lemma arcsinCoeff_two_mul_add_one (m : ℕ) :
    arcsinCoeff (2 * m + 1) = arcsinOddCoeff m := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [arcsinCoeff, hmod, hdiv]

lemma centralBinomDivFourPow_pos (m : ℕ) : 0 < centralBinomDivFourPow m := by
  unfold centralBinomDivFourPow centralBinomDivFourPowRat
  push_cast
  have h1 : (0 : ℝ) < ((2 * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma centralBinomDivFourPow_nonneg (m : ℕ) : 0 ≤ centralBinomDivFourPow m :=
  le_of_lt (centralBinomDivFourPow_pos m)

lemma arcsinOddCoeff_eq (m : ℕ) :
    arcsinOddCoeff m = centralBinomDivFourPow m / (2 * m + 1 : ℝ) := by
  unfold arcsinOddCoeff arcsinOddCoeffRat centralBinomDivFourPow
  push_cast
  rfl

lemma arcsinOddCoeff_pos (m : ℕ) : 0 < arcsinOddCoeff m := by
  rw [arcsinOddCoeff_eq]
  have h1 : 0 < centralBinomDivFourPow m := centralBinomDivFourPow_pos m
  positivity

lemma arcsinOddCoeff_nonneg (m : ℕ) : 0 ≤ arcsinOddCoeff m :=
  le_of_lt (arcsinOddCoeff_pos m)

lemma arcsinCoeff_nonneg (k : ℕ) : 0 ≤ arcsinCoeff k := by
  unfold arcsinCoeff
  split_ifs
  · exact arcsinOddCoeff_nonneg _
  · exact le_rfl

lemma centralBinomDivFourPow_succ (m : ℕ) :
    centralBinomDivFourPow (m + 1) =
      centralBinomDivFourPow m * ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) := by
  unfold centralBinomDivFourPow centralBinomDivFourPowRat
  push_cast
  have h2m : (2 * (m + 1))! = (2 * m + 2) * ((2 * m + 1) * (2 * m)!) := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
  rw [h2m, Nat.factorial_succ, pow_succ]
  push_cast
  have hm_ne : ((m ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h4_ne : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h2m2_ne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hm_ne, h4_ne, h2m2_ne, hm1_ne]
  norm_num

private lemma ringChoose_half_eq_centralBinomDivFourPow (m : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (m : ℝ) - 1) m = centralBinomDivFourPow m := by
  rw [← Ring.multichoose_eq (1 / 2 : ℝ) m]
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev : (m ! : ℝ) * centralBinomDivFourPow m =
        (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by
      rw [← ih, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
        Polynomial.ascPochhammer_smeval_eq_eval]
    have hcurr : ((m + 1)! : ℝ) * Ring.multichoose (1 / 2 : ℝ) (m + 1) =
        ((m ! : ℝ) * centralBinomDivFourPow m) * (1 / 2 + (m : ℝ)) := by
      rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
        Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval, ← hprev]
    rw [Nat.factorial_succ] at hcurr
    push_cast at hcurr
    rw [centralBinomDivFourPow_succ]
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2m2_ne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hkey : ((m : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) (m + 1) =
        centralBinomDivFourPow m * (1 / 2 + (m : ℝ)) := by
      apply mul_left_cancel₀ hm_ne
      linarith
    apply mul_left_cancel₀ hm1_ne
    rw [hkey]
    field_simp [hm1_ne, h2m2_ne]
    ring

/-! ## Odd Power Series of `Real.arcsin` on All of `[-1, 1]` -/

lemma hasSum_centralBinomDivFourPow_inv_sqrt {u : ℝ} (hu : |u| < 1) :
    HasSum (fun m : ℕ => centralBinomDivFourPow m * u ^ m) (1 / √(1 - u)) := by
  have hmem : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr hu
  have hfp := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum hmem
  rw [zero_add, ← Real.sqrt_eq_rpow (1 - u)] at hfp
  refine hfp.congr_fun fun m => ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, ringChoose_half_eq_centralBinomDivFourPow]

private lemma sum_le_hasSum_of_nonneg {f : ℕ → ℝ} {S : ℝ}
    (hf : ∀ m, 0 ≤ f m) (hS : HasSum f S) (M : ℕ) :
    ∑ m ∈ Finset.range M, f m ≤ S :=
  sum_le_hasSum (Finset.range M) (fun m _ => hf m) hS

private lemma hasSum_arcsinOddCoeff_nonneg_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun m : ℕ => arcsinOddCoeff m * t ^ (2 * m + 1)) (Real.arcsin t) := by
  have ht2 : |t ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg t)]
    nlinarith
  have hbin_t := hasSum_centralBinomDivFourPow_inv_sqrt ht2
  have hterm_nn : ∀ m : ℕ, 0 ≤ arcsinOddCoeff m * t ^ (2 * m + 1) :=
    fun m => mul_nonneg (arcsinOddCoeff_nonneg m) (pow_nonneg ht0 _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nn]
  have hcont_inv : ContinuousOn (fun s : ℝ => 1 / √(1 - s ^ 2)) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht0]
    refine ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_pow 2))) ?_
    intro s ⟨hs0, hst⟩
    exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
  have hint1 : IntervalIntegrable (fun s : ℝ => 1 / √(1 - s ^ 2)) volume 0 t :=
    hcont_inv.intervalIntegrable
  have hint_arcsin : (∫ s in (0 : ℝ)..t, (1 / √(1 - s ^ 2))) = Real.arcsin t := by
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt Real.arcsin (1 / √(1 - s ^ 2)) s := by
      rw [Set.uIcc_of_le ht0]
      intro s ⟨hs0, hst⟩
      exact Real.hasDerivAt_arcsin (by linarith) (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1,
      Real.arcsin_zero, sub_zero]
  have hint_poly : ∀ M : ℕ,
      (∫ s in (0 : ℝ)..t, ∑ m ∈ Finset.range M, centralBinomDivFourPow m * s ^ (2 * m)) =
        ∑ m ∈ Finset.range M, arcsinOddCoeff m * t ^ (2 * m + 1) := by
    intro M
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have h0 : (0 : ℝ) ^ (2 * m + 1) = 0 := zero_pow (by omega)
      rw [h0, sub_zero, arcsinOddCoeff_eq]
      push_cast
      ring
    · intro m _
      exact ((continuous_pow (2 * m)).const_mul _).intervalIntegrable 0 t
  have hle_upper : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, arcsinOddCoeff m * t ^ (2 * m + 1)) ≤ Real.arcsin t := by
    intro M
    rw [← hint_poly M, ← hint_arcsin]
    refine intervalIntegral.integral_mono_on ht0
      (Continuous.intervalIntegrable (by continuity) 0 t) hint1 ?_
    intro s ⟨hs0, hst⟩
    have hs2 : |s ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg s)]
      nlinarith
    have hbin_s := hasSum_centralBinomDivFourPow_inv_sqrt hs2
    have hrew : (∑ m ∈ Finset.range M, centralBinomDivFourPow m * s ^ (2 * m)) =
        ∑ m ∈ Finset.range M, centralBinomDivFourPow m * (s ^ 2) ^ m :=
      Finset.sum_congr rfl fun m _ => by ring
    rw [hrew]
    exact sum_le_hasSum_of_nonneg
      (fun m => mul_nonneg (centralBinomDivFourPow_nonneg m) (pow_nonneg (sq_nonneg s) m))
      hbin_s M
  have hrem_bound : ∀ M : ℕ,
      Real.arcsin t - (∑ m ∈ Finset.range M, arcsinOddCoeff m * t ^ (2 * m + 1)) ≤
        t * (1 / √(1 - t ^ 2) - ∑ m ∈ Finset.range M, centralBinomDivFourPow m * (t ^ 2) ^ m) := by
    intro M
    rw [← hint_arcsin, ← hint_poly M]
    have hint2 : IntervalIntegrable
        (fun s : ℝ => ∑ m ∈ Finset.range M, centralBinomDivFourPow m * s ^ (2 * m)) volume 0 t :=
      Continuous.intervalIntegrable (by continuity) 0 t
    rw [← intervalIntegral.integral_sub hint1 hint2]
    set C : ℝ := 1 / √(1 - t ^ 2) - ∑ m ∈ Finset.range M, centralBinomDivFourPow m * (t ^ 2) ^ m
    have hconst_int : t * C = ∫ _ in (0 : ℝ)..t, C := by
      simp [intervalIntegral.integral_const]
    rw [hconst_int]
    refine intervalIntegral.integral_mono_on ht0 (hint1.sub hint2)
      intervalIntegrable_const fun s ⟨hs0, hst⟩ => ?_
    have hs2 : |s ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg s)]; nlinarith
    have hbin_s := hasSum_centralBinomDivFourPow_inv_sqrt hs2
    have htail_s := hasSum_shift_nat_real hbin_s M
    have htail_t : HasSum (fun m : ℕ => centralBinomDivFourPow (m + M) * (t ^ 2) ^ (m + M)) C :=
      hasSum_shift_nat_real hbin_t M
    have hle_tail :
        1 / √(1 - s ^ 2) - (∑ m ∈ Finset.range M, centralBinomDivFourPow m * (s ^ 2) ^ m) ≤ C := by
      refine hasSum_le (fun m => ?_) htail_s htail_t
      refine mul_le_mul_of_nonneg_left ?_ (centralBinomDivFourPow_nonneg _)
      exact pow_le_pow_left₀ (sq_nonneg s) (pow_le_pow_left₀ hs0 hst 2) _
    have hsum_eq : (∑ m ∈ Finset.range M, centralBinomDivFourPow m * s ^ (2 * m)) =
        ∑ m ∈ Finset.range M, centralBinomDivFourPow m * (s ^ 2) ^ m :=
      Finset.sum_congr rfl fun m _ => by ring
    change 1 / √(1 - s ^ 2) -
      (∑ m ∈ Finset.range M, centralBinomDivFourPow m * s ^ (2 * m)) ≤ C
    rwa [hsum_eq]
  have htend_bin : Filter.Tendsto
      (fun M : ℕ => ∑ m ∈ Finset.range M, centralBinomDivFourPow m * (t ^ 2) ^ m)
      Filter.atTop (nhds (1 / √(1 - t ^ 2))) :=
    hbin_t.tendsto_sum_nat
  have htend_lower : Filter.Tendsto
      (fun M : ℕ => Real.arcsin t -
        t * (1 / √(1 - t ^ 2) - ∑ m ∈ Finset.range M, centralBinomDivFourPow m * (t ^ 2) ^ m))
      Filter.atTop (nhds (Real.arcsin t)) := by
    have h0 : Filter.Tendsto
        (fun M : ℕ => t * (1 / √(1 - t ^ 2) -
          ∑ m ∈ Finset.range M, centralBinomDivFourPow m * (t ^ 2) ^ m))
        Filter.atTop (nhds (t * (1 / √(1 - t ^ 2) - 1 / √(1 - t ^ 2)))) :=
      (tendsto_const_nhds.sub htend_bin).const_mul t
    simp only [sub_self, mul_zero] at h0
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lower tendsto_const_nhds ?_ hle_upper
  intro M
  linarith [hrem_bound M]

lemma summable_arcsinOddCoeff : Summable arcsinOddCoeff := by
  refine summable_of_sum_range_le arcsinOddCoeff_nonneg (c := π / 2) fun M => ?_
  let tSeq : ℕ → ℝ := fun n => (1 : ℝ) - 1 / ((n : ℝ) + 2)
  have ht_tend : Filter.Tendsto tSeq Filter.atTop (nhds 1) := tendsto_one_sub_inv_add_two
  have hpoly_tend : Filter.Tendsto
      (fun n : ℕ => ∑ m ∈ Finset.range M, arcsinOddCoeff m * (tSeq n) ^ (2 * m + 1))
      Filter.atTop (nhds (∑ m ∈ Finset.range M, arcsinOddCoeff m * (1 : ℝ) ^ (2 * m + 1))) :=
    tendsto_finsetSum (Finset.range M) fun m _ =>
      ((ht_tend.pow (2 * m + 1)).const_mul (arcsinOddCoeff m))
  simp only [one_pow, mul_one] at hpoly_tend
  refine le_of_tendsto_of_tendsto' hpoly_tend tendsto_const_nhds fun n => ?_
  have ht0 : 0 ≤ tSeq n := by
    dsimp [tSeq]
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have ht1 : tSeq n < 1 := by
    dsimp [tSeq]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hhas := hasSum_arcsinOddCoeff_nonneg_lt_one ht0 ht1
  exact (sum_le_hasSum_of_nonneg
    (fun m => mul_nonneg (arcsinOddCoeff_nonneg m) (pow_nonneg ht0 _)) hhas M).trans
    (Real.arcsin_le_pi_div_two _)

lemma hasSum_arcsinOddCoeff_one : HasSum arcsinOddCoeff (π / 2) := by
  have hsum := summable_arcsinOddCoeff.hasSum
  suffices hval : (∑' m : ℕ, arcsinOddCoeff m) = π / 2 by rwa [← hval]
  let tSeq : ℕ → ℝ := fun n => (1 : ℝ) - 1 / ((n : ℝ) + 2)
  have ht_tend : Filter.Tendsto tSeq Filter.atTop (nhds 1) := tendsto_one_sub_inv_add_two
  apply le_antisymm
  · refine summable_arcsinOddCoeff.tsum_le_of_sum_range_le fun M => ?_
    have hpoly_tend : Filter.Tendsto
        (fun n : ℕ => ∑ m ∈ Finset.range M, arcsinOddCoeff m * (tSeq n) ^ (2 * m + 1))
        Filter.atTop (nhds (∑ m ∈ Finset.range M, arcsinOddCoeff m * (1 : ℝ) ^ (2 * m + 1))) :=
      tendsto_finsetSum (Finset.range M) fun m _ =>
        ((ht_tend.pow (2 * m + 1)).const_mul (arcsinOddCoeff m))
    simp only [one_pow, mul_one] at hpoly_tend
    refine le_of_tendsto_of_tendsto' hpoly_tend tendsto_const_nhds fun n => ?_
    have ht0 : 0 ≤ tSeq n := by
      dsimp [tSeq]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have ht1 : tSeq n < 1 := by
      dsimp [tSeq]; have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    exact (sum_le_hasSum_of_nonneg
      (fun m => mul_nonneg (arcsinOddCoeff_nonneg m) (pow_nonneg ht0 _))
      (hasSum_arcsinOddCoeff_nonneg_lt_one ht0 ht1) M).trans (Real.arcsin_le_pi_div_two _)
  · have harcsin_tend : Filter.Tendsto (fun n => Real.arcsin (tSeq n))
        Filter.atTop (nhds (π / 2)) := by
      rw [← Real.arcsin_one]
      exact (Real.continuous_arcsin.tendsto 1).comp ht_tend
    refine le_of_tendsto_of_tendsto' harcsin_tend tendsto_const_nhds fun n => ?_
    have ht0 : 0 ≤ tSeq n := by
      dsimp [tSeq]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have ht1 : tSeq n < 1 := by
      dsimp [tSeq]; have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hhas := hasSum_arcsinOddCoeff_nonneg_lt_one ht0 ht1
    rw [← hhas.tsum_eq]
    refine hhas.summable.tsum_le_tsum (fun m => ?_) summable_arcsinOddCoeff
    exact mul_le_of_le_one_right (arcsinOddCoeff_nonneg m) (pow_le_one₀ ht0 (le_of_lt ht1))

/-- **Exact Odd Taylor Series of `Real.arcsin` on All of `[-1, 1]`**. -/
theorem hasSum_arcsinOddCoeff_mul_pow (t : ℝ) (ht : |t| ≤ 1) :
    HasSum (fun m : ℕ => arcsinOddCoeff m * t ^ (2 * m + 1)) (Real.arcsin t) := by
  have hb := abs_le.mp ht
  rcases le_or_gt 0 t with ht0 | htneg
  · rcases lt_or_eq_of_le hb.2 with ht1 | rfl
    · exact hasSum_arcsinOddCoeff_nonneg_lt_one ht0 ht1
    · rw [Real.arcsin_one]
      simpa using hasSum_arcsinOddCoeff_one
  · have hpos0 : 0 ≤ -t := by linarith
    have hpos_le : -t ≤ 1 := by linarith
    have hpos : HasSum (fun m : ℕ => arcsinOddCoeff m * (-t) ^ (2 * m + 1)) (Real.arcsin (-t)) := by
      rcases lt_or_eq_of_le hpos_le with hlt | heq
      · exact hasSum_arcsinOddCoeff_nonneg_lt_one hpos0 hlt
      · rw [heq, Real.arcsin_one]; simpa using hasSum_arcsinOddCoeff_one
    have hneg_has := hpos.neg
    rw [Real.arcsin_neg, neg_neg] at hneg_has
    refine hneg_has.congr_fun fun m => ?_
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [hodd.neg_pow]
    ring

lemma hasSum_arcsinCoeff_mul_pow (t : ℝ) (ht : |t| ≤ 1) :
    HasSum (fun k : ℕ => arcsinCoeff k * t ^ k) (Real.arcsin t) := by
  have hodd := hasSum_odd_embed (hasSum_arcsinOddCoeff_mul_pow t ht)
  refine hodd.congr_fun fun k => ?_
  dsimp [arcsinCoeff]
  split_ifs with hk
  · have hk_eq : 2 * (k / 2) + 1 = k := by omega
    rw [hk_eq]
  · simp

lemma summable_arcsinCoeff : Summable arcsinCoeff := by
  simpa using (hasSum_arcsinCoeff_mul_pow 1 (by norm_num)).summable

lemma tsum_arcsinCoeff_eq_pi_div_two : (∑' k : ℕ, arcsinCoeff k) = π / 2 := by
  have h1 := (hasSum_arcsinCoeff_mul_pow 1 (by norm_num)).tsum_eq
  simpa [Real.arcsin_one] using h1

/-- Full power-series evaluation `∑'_{k : ℕ} arcsinCoeff k * t ^ k = Real.arcsin t` on `[-1, 1]`. -/
theorem tsum_arcsinCoeff_eq_arcsin (t : ℝ) (ht : |t| ≤ 1) :
    (∑' k : ℕ, arcsinCoeff k * t ^ k) = Real.arcsin t :=
  (hasSum_arcsinCoeff_mul_pow t ht).tsum_eq

/-! ## Classical Littlewood–Rietz–Grothendieck Bound & Unconditional Nonemptiness -/

/-- Evaluating Sheppard's hyperplane kernel at attenuation `a = √2 / 2` yields the classical
upper bound `IsRealGrothendieckBound (π / (2 * (√2 - π / 4)))`. -/
theorem isRealGrothendieckBound_littlewoodRietz :
    IsRealGrothendieckBound (π / (2 * (√2 - π / 4))) := by
  let a : ℝ := √2 / 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 := by
    dsimp [a]
    have hsq : √2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    linarith
  have ha_abs : |a| ≤ 1 := by rw [abs_of_pos ha_pos]; exact ha_le
  let H : ℝ → ℝ := fun t => Real.arcsin (a * t)
  let c : ℕ → ℝ := fun k => arcsinCoeff k * a ^ k
  have hc_nn : ∀ k : ℕ, 0 ≤ c k :=
    fun k => mul_nonneg (arcsinCoeff_nonneg k) (pow_nonneg (le_of_lt ha_pos) k)
  have hreal : IsSignRealizableKernel (fun t => (2 / π) * H t) := by
    have hcomp := isSignRealizableKernel_comp_preprocessor
      isSignRealizableKernel_two_div_pi_mul_arcsin
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => a) (by simpa using ha_abs)
    simpa [H] using hcomp
  have hsum_c : Summable c := by
    refine Summable.of_nonneg_of_le hc_nn (fun k => ?_) summable_arcsinCoeff
    exact mul_le_of_le_one_right (arcsinCoeff_nonneg k) (pow_le_one₀ (le_of_lt ha_pos) ha_le)
  have hsum : Summable (fun k : ℕ => |c k|) := by
    have heq : (fun k : ℕ => |c k|) = c := by ext k; exact abs_of_nonneg (hc_nn k)
    rwa [heq]
  have hc0 : c 0 = 0 := by simp [c]
  have hseries : ∀ t : ℝ, |t| ≤ 1 → (∑' k : ℕ, c k * t ^ k) = H t := by
    intro t ht
    have hat : |a * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos ha_pos]
      nlinarith [abs_nonneg t]
    have hrew : (fun k : ℕ => c k * t ^ k) = fun k : ℕ => arcsinCoeff k * (a * t) ^ k := by
      ext k; dsimp [c]; ring
    rw [hrew, tsum_arcsinCoeff_eq_arcsin (a * t) hat]
  have harcsin_a : Real.arcsin a = π / 4 := by
    dsimp [a]
    rw [← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have htail_eq : (∑' k : ℕ, |c (k + 2)|) = π / 4 - a := by
    have hnn : (fun k : ℕ => |c (k + 2)|) = fun k : ℕ => c (k + 2) := by
      ext k; exact abs_of_nonneg (hc_nn (k + 2))
    rw [hnn]
    have h0 := tsum_eq_sum_add_shift_nat_real hsum_c 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h0
    have htot : (∑' k : ℕ, c k) = π / 4 := by
      have hs1 := hseries 1 (by norm_num)
      simp only [one_pow, mul_one, H, harcsin_a] at hs1
      exact hs1
    have hc1 : c 1 = a := by simp [c]
    rw [htot, hc0, hc1, zero_add] at h0
    exact eq_sub_of_add_eq' h0.symm
  have hΓ_eq : c 1 - (∑' k : ℕ, |c (k + 2)|) = √2 - π / 4 := by
    have hc1 : c 1 = a := by simp [c]
    rw [hc1, htail_eq]; dsimp [a]; ring
  have hΓ_pos : 0 < c 1 - (∑' k : ℕ, |c (k + 2)|) := by
    rw [hΓ_eq]
    have h2 : (1.41 : ℝ) < √2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpi : π < 3.15 := Real.pi_lt_d2
    linarith
  have hres := isRealGrothendieckBound_pi_div_two_of_scaledMajorant H c hreal hsum hc0 hseries hΓ_pos
  rwa [hΓ_eq] at hres

/-- The set `{K : ℝ | IsRealGrothendieckBound K}` of real Grothendieck bounds is nonempty. -/
theorem realGrothendieckBounds_nonempty :
    {K : ℝ | IsRealGrothendieckBound K}.Nonempty :=
  ⟨π / (2 * (√2 - π / 4)), isRealGrothendieckBound_littlewoodRietz⟩

/-- Unconditional finite-matrix witness lower bound on `realGrothendieckConstant`. -/
theorem div_le_realGrothendieckConstant' {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (hS : 0 < signOpt M) :
    vectorOpt M / signOpt M ≤ realGrothendieckConstant :=
  div_le_realGrothendieckConstant M hS le_rfl le_rfl realGrothendieckBounds_nonempty

/-! ## Polynomial-Composed Sheppard Hyperplane Channels and Exact `ℓ¹` Remainder Enclosures -/

/-- Coefficient `ℓ¹` norm of a real polynomial `Q`. -/
def polyL1Norm (Q : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Q.support, |Q.coeff k|

lemma polyL1Norm_nonneg (Q : Polynomial ℝ) : 0 ≤ polyL1Norm Q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma polyL1Norm_eq_sum_range {Q : Polynomial ℝ} {B : ℕ} (hB : Q.natDegree < B) :
    polyL1Norm Q = ∑ k ∈ Finset.range B, |Q.coeff k| := by
  unfold polyL1Norm
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range]
    exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hB
  · rw [Polynomial.mem_support_iff, not_not] at hk
    simp [hk]

lemma summable_abs_poly_coeff (Q : Polynomial ℝ) :
    Summable (fun k : ℕ => |Q.coeff k|) := by
  refine summable_of_ne_finset_zero (s := Q.support) fun k hk => ?_
  rw [Polynomial.mem_support_iff, not_not] at hk
  simp [hk]

lemma tsum_abs_poly_coeff_eq_polyL1Norm (Q : Polynomial ℝ) :
    (∑' k : ℕ, |Q.coeff k|) = polyL1Norm Q := by
  unfold polyL1Norm
  refine tsum_eq_sum fun k hk => ?_
  rw [Polynomial.mem_support_iff, not_not] at hk
  simp [hk]

lemma polyL1Norm_monomial (d : ℕ) (a : ℝ) :
    polyL1Norm (Polynomial.monomial d a) ≤ |a| := by
  by_cases ha : a = 0
  · subst ha; simp [polyL1Norm]
  · unfold polyL1Norm
    rw [Polynomial.support_monomial d ha]
    simp

lemma polyL1Norm_add_le (Q₁ Q₂ : Polynomial ℝ) :
    polyL1Norm (Q₁ + Q₂) ≤ polyL1Norm Q₁ + polyL1Norm Q₂ := by
  let B := max Q₁.natDegree Q₂.natDegree + 1
  have h1 : Q₁.natDegree < B := Nat.lt_succ_of_le (le_max_left _ _)
  have h2 : Q₂.natDegree < B := Nat.lt_succ_of_le (le_max_right _ _)
  have h12 : (Q₁ + Q₂).natDegree < B :=
    Nat.lt_succ_of_le (Polynomial.natDegree_add_le Q₁ Q₂)
  rw [polyL1Norm_eq_sum_range h12, polyL1Norm_eq_sum_range h1, polyL1Norm_eq_sum_range h2,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

lemma polyL1Norm_finset_sum_le {α : Type*} (S : Finset α) (f : α → Polynomial ℝ) :
    polyL1Norm (∑ a ∈ S, f a) ≤ ∑ a ∈ S, polyL1Norm (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [polyL1Norm]
  | @insert a₀ S ha₀ ih =>
    rw [Finset.sum_insert ha₀, Finset.sum_insert ha₀]
    exact (polyL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

lemma polyL1Norm_mul_monomial_left (n : ℕ) (a : ℝ) (Q : Polynomial ℝ) :
    polyL1Norm (Polynomial.monomial n a * Q) ≤ |a| * polyL1Norm Q := by
  let B := Q.natDegree + 1
  have hQ : Q.natDegree < B := Nat.lt_succ_self _
  have hmQ : (Polynomial.monomial n a * Q).natDegree < n + B := by
    by_cases ha : a = 0
    · subst ha; simp; omega
    · have hle := Polynomial.natDegree_mul_le (p := Polynomial.monomial n a) (q := Q)
      have hdeg_m : (Polynomial.monomial n a).natDegree ≤ n := Polynomial.natDegree_monomial_le a
      omega
  rw [polyL1Norm_eq_sum_range hmQ, polyL1Norm_eq_sum_range hQ, Finset.sum_range_add]
  have hrewrite : Polynomial.monomial n a * Q = Polynomial.C a * (Polynomial.X ^ n * Q) := by
    rw [← mul_assoc, Polynomial.C_mul_X_pow_eq_monomial]
  have hlow : ∑ k ∈ Finset.range n, |(Polynomial.monomial n a * Q).coeff k| = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hrewrite, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have hnk : ¬(n ≤ k) := by omega
    simp [hnk]
  rw [hlow, zero_add, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [hrewrite, Polynomial.coeff_C_mul, add_comm n k, Polynomial.coeff_X_pow_mul, abs_mul]

lemma polyL1Norm_mul_le (Q₁ Q₂ : Polynomial ℝ) :
    polyL1Norm (Q₁ * Q₂) ≤ polyL1Norm Q₁ * polyL1Norm Q₂ := by
  let B₁ := Q₁.natDegree + 1
  have hQ₁_eq : Q₁ = ∑ i ∈ Finset.range B₁, Polynomial.monomial i (Q₁.coeff i) :=
    Polynomial.as_sum_range' Q₁ B₁ (Nat.lt_succ_self _)
  have hnorm₁ : polyL1Norm Q₁ = ∑ i ∈ Finset.range B₁, |Q₁.coeff i| :=
    polyL1Norm_eq_sum_range (Nat.lt_succ_self _)
  calc
    polyL1Norm (Q₁ * Q₂)
        = polyL1Norm ((∑ i ∈ Finset.range B₁, Polynomial.monomial i (Q₁.coeff i)) * Q₂) := by
          rw [← hQ₁_eq]
    _ = polyL1Norm (∑ i ∈ Finset.range B₁, Polynomial.monomial i (Q₁.coeff i) * Q₂) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ Finset.range B₁, polyL1Norm (Polynomial.monomial i (Q₁.coeff i) * Q₂) :=
          polyL1Norm_finset_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range B₁, |Q₁.coeff i| * polyL1Norm Q₂ :=
          Finset.sum_le_sum fun i _ => polyL1Norm_mul_monomial_left i (Q₁.coeff i) Q₂
    _ = (∑ i ∈ Finset.range B₁, |Q₁.coeff i|) * polyL1Norm Q₂ := by
          rw [← Finset.sum_mul]
    _ = polyL1Norm Q₁ * polyL1Norm Q₂ := by rw [hnorm₁]

lemma polyL1Norm_pow_le (P : Polynomial ℝ) : ∀ n : ℕ, polyL1Norm (P ^ n) ≤ (polyL1Norm P) ^ n
  | 0 => by
    rw [pow_zero, pow_zero, polyL1Norm_eq_sum_range (B := 1) (by simp)]
    simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (polyL1Norm_mul_le (P ^ n) P).trans
      (mul_le_mul_of_nonneg_right (polyL1Norm_pow_le P n) (polyL1Norm_nonneg P))

lemma polyL1Norm_sum_monomial_le {D : ℕ} (deg : Fin D → ℕ) (p : Fin D → ℝ) :
    polyL1Norm (∑ d : Fin D, Polynomial.monomial (deg d) (p d)) ≤ ∑ d : Fin D, |p d| :=
  (polyL1Norm_finset_sum_le Finset.univ _).trans
    (Finset.sum_le_sum fun d _ => polyL1Norm_monomial (deg d) (p d))

lemma tsum_poly_coeff_mul_pow (Q : Polynomial ℝ) (t : ℝ) :
    (∑' k : ℕ, Q.coeff k * t ^ k) = Q.eval t := by
  have htsum : (∑' k : ℕ, Q.coeff k * t ^ k) =
      ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * t ^ k := by
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_mul]
  rw [htsum, Polynomial.eval_eq_sum_range]

/-- Exact power-series coefficient of `t ↦ Real.arcsin (P.eval t)` for `P : Polynomial ℝ`. -/
def hyperplanePolyCoeff (P : Polynomial ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, arcsinOddCoeff m * (P ^ (2 * m + 1)).coeff k

/-- Finite `M`-term `arcsin` Taylor polynomial approximation to `hyperplanePolyCoeff P`. -/
def hyperplanePolyApprox (P : Polynomial ℝ) (M : ℕ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, arcsinOddCoeff m * (P ^ (2 * m + 1)).coeff k

lemma hyperplanePolyApprox_eq_coeff (P : Polynomial ℝ) (M k : ℕ) :
    hyperplanePolyApprox P M k =
      (∑ m ∈ Finset.range M, Polynomial.C (arcsinOddCoeff m) * P ^ (2 * m + 1)).coeff k := by
  unfold hyperplanePolyApprox
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul]

/-- **Universal Polynomial-Composed Sheppard Hyperplane Channel Theorem**:
For any zero-constant preprocessor `P(t) = ∑_d p_d t^{deg d}` (`deg d ≥ 1`) with
`∑_d |p_d| ≤ ρ ≤ 1` and `0 ≤ ρ`:
1. `t ↦ (2 / π) * Real.arcsin (P.eval t)` is sign-realizable,
2. `hyperplanePolyCoeff P 0 = 0` and `Summable (fun k => |hyperplanePolyCoeff P k|)`,
3. `∑' k, hyperplanePolyCoeff P k * t ^ k = Real.arcsin (P.eval t)` on `[-1, 1]`,
4. The total `ℓ¹(ℕ)` coefficient discrepancy from the `M`-term finite polynomial
   `hyperplanePolyApprox P M` is bounded by
   `ρ ^ (2 * M + 1) * (π / 2 - ∑ m ∈ Finset.range M, arcsinOddCoeff m)`. -/
theorem hyperplanePolynomialChannel_budgets
    {D : ℕ} (deg : Fin D → ℕ) (p : Fin D → ℝ) {ρ : ℝ}
    (hdeg : ∀ d, 1 ≤ deg d) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∑ d : Fin D, |p d| ≤ ρ) (M : ℕ) :
    let P : Polynomial ℝ := ∑ d : Fin D, Polynomial.monomial (deg d) (p d)
    IsSignRealizableKernel (fun t => (2 / π) * Real.arcsin (P.eval t)) ∧
    hyperplanePolyCoeff P 0 = 0 ∧
    Summable (fun k : ℕ => |hyperplanePolyCoeff P k|) ∧
    (∀ t : ℝ, |t| ≤ 1 → (∑' k : ℕ, hyperplanePolyCoeff P k * t ^ k) = Real.arcsin (P.eval t)) ∧
    Summable (fun k : ℕ => |hyperplanePolyCoeff P k - hyperplanePolyApprox P M k|) ∧
    (∑' k : ℕ, |hyperplanePolyCoeff P k - hyperplanePolyApprox P M k|) ≤
      ρ ^ (2 * M + 1) * (π / 2 - ∑ m ∈ Finset.range M, arcsinOddCoeff m) := by
  intro P
  have hP_eval : ∀ t : ℝ, P.eval t = ∑ d : Fin D, p d * t ^ deg d := by
    intro t
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.eval_monomial]
  have hP_l1 : polyL1Norm P ≤ ρ := (polyL1Norm_sum_monomial_le deg p).trans hp
  have hp1 : ∑ d : Fin D, |p d| ≤ 1 := hp.trans hρ1
  have hreal : IsSignRealizableKernel (fun t => (2 / π) * Real.arcsin (P.eval t)) := by
    have hcomp := isSignRealizableKernel_comp_preprocessor
      isSignRealizableKernel_two_div_pi_mul_arcsin deg p hp1
    convert hcomp using 1
    ext t; rw [hP_eval t]
  have hP_eval0 : P.eval 0 = 0 := by
    rw [hP_eval 0]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hd : deg d ≠ 0 := by have := hdeg d; omega
    rw [zero_pow hd, mul_zero]
  have hc0 : hyperplanePolyCoeff P 0 = 0 := by
    unfold hyperplanePolyCoeff
    have hz : ∀ m : ℕ, (P ^ (2 * m + 1)).coeff 0 = 0 := by
      intro m
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, hP_eval0, zero_pow (by omega)]
    simp [hz]
  let g : ℕ × ℕ → ℝ := fun mk => arcsinOddCoeff mk.1 * |(P ^ (2 * mk.1 + 1)).coeff mk.2|
  have hg_nn : 0 ≤ g := fun mk => mul_nonneg (arcsinOddCoeff_nonneg mk.1) (abs_nonneg _)
  have hg_row : ∀ m : ℕ, Summable (fun k : ℕ => g (m, k)) :=
    fun m => (summable_abs_poly_coeff (P ^ (2 * m + 1))).mul_left (arcsinOddCoeff m)
  have hg_row_sum : ∀ m : ℕ, (∑' k : ℕ, g (m, k)) ≤ arcsinOddCoeff m * ρ ^ (2 * m + 1) := by
    intro m
    dsimp [g]
    rw [(summable_abs_poly_coeff (P ^ (2 * m + 1))).tsum_mul_left,
      tsum_abs_poly_coeff_eq_polyL1Norm]
    refine mul_le_mul_of_nonneg_left ?_ (arcsinOddCoeff_nonneg m)
    exact (polyL1Norm_pow_le P (2 * m + 1)).trans
      (pow_le_pow_left₀ (polyL1Norm_nonneg P) hP_l1 (2 * m + 1))
  have hg_tot_sum : Summable (fun m : ℕ => ∑' k : ℕ, g (m, k)) := by
    refine Summable.of_nonneg_of_le
      (fun m => tsum_nonneg fun k => hg_nn (m, k))
      (fun m => (hg_row_sum m).trans
        (mul_le_of_le_one_right (arcsinOddCoeff_nonneg m) (pow_le_one₀ hρ0 hρ1)))
      summable_arcsinOddCoeff
  have hg_prod : Summable g := (summable_prod_of_nonneg hg_nn).mpr ⟨hg_row, hg_tot_sum⟩
  have hg_swap : Summable (fun km : ℕ × ℕ => g (km.2, km.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_prod
  have hg_col : ∀ k : ℕ, Summable (fun m : ℕ => g (m, k)) :=
    fun k => ((summable_prod_of_nonneg fun km => hg_nn (km.2, km.1)).mp hg_swap).1 k
  have hg_col_tot : Summable (fun k : ℕ => ∑' m : ℕ, g (m, k)) :=
    ((summable_prod_of_nonneg fun km => hg_nn (km.2, km.1)).mp hg_swap).2
  have hcol_signed : ∀ k : ℕ,
      Summable (fun m : ℕ => arcsinOddCoeff m * (P ^ (2 * m + 1)).coeff k) := by
    intro k
    refine Summable.of_norm_bounded (g := fun m => g (m, k)) (hg_col k) fun m => ?_
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (arcsinOddCoeff_nonneg m)]
  have hsum_coeff : Summable (fun k : ℕ => |hyperplanePolyCoeff P k|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hg_col_tot
    unfold hyperplanePolyCoeff
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hcol_signed k).norm).trans (le_of_eq ?_)
    refine tsum_congr fun m => ?_
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (arcsinOddCoeff_nonneg m)]
  have hseries : ∀ t : ℝ, |t| ≤ 1 →
      (∑' k : ℕ, hyperplanePolyCoeff P k * t ^ k) = Real.arcsin (P.eval t) := by
    intro t ht
    have hPt_abs : |P.eval t| ≤ 1 := by
      rw [hP_eval t]
      calc
        |∑ d : Fin D, p d * t ^ deg d|
            ≤ ∑ d : Fin D, |p d * t ^ deg d| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ d : Fin D, |p d| * |t| ^ deg d := by
              refine Finset.sum_congr rfl fun d _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ d : Fin D, |p d| * 1 :=
              Finset.sum_le_sum fun d _ =>
                mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht) (abs_nonneg _)
        _ ≤ 1 := by simpa using hp1
    let ft : ℕ × ℕ → ℝ :=
      fun mk => (arcsinOddCoeff mk.1 * (P ^ (2 * mk.1 + 1)).coeff mk.2) * t ^ mk.2
    have hft_prod : Summable ft := by
      refine Summable.of_norm_bounded (g := g) hg_prod fun mk => ?_
      dsimp [ft, g]
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (arcsinOddCoeff_nonneg mk.1)]
      exact mul_le_of_le_one_right
        (mul_nonneg (arcsinOddCoeff_nonneg mk.1) (abs_nonneg _))
        (pow_le_one₀ (abs_nonneg t) ht)
    have hft_row : ∀ m : ℕ, Summable (fun k : ℕ => ft (m, k)) := by
      intro m
      refine Summable.of_norm_bounded (g := fun k => g (m, k)) (hg_row m) fun k => ?_
      dsimp [ft, g]
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (arcsinOddCoeff_nonneg m)]
      exact mul_le_of_le_one_right
        (mul_nonneg (arcsinOddCoeff_nonneg m) (abs_nonneg _))
        (pow_le_one₀ (abs_nonneg t) ht)
    have hft_col : ∀ k : ℕ, Summable (fun m : ℕ => ft (m, k)) :=
      fun k => (hcol_signed k).mul_right (t ^ k)
    have hcomm : (∑' k : ℕ, ∑' m : ℕ, ft (m, k)) = ∑' m : ℕ, ∑' k : ℕ, ft (m, k) :=
      tsum_comm_nat_real (fun m k => ft (m, k)) hft_prod hft_row hft_col
    calc
      (∑' k : ℕ, hyperplanePolyCoeff P k * t ^ k)
          = ∑' k : ℕ, ∑' m : ℕ, ft (m, k) := by
            refine tsum_congr fun k => ?_
            unfold hyperplanePolyCoeff
            exact ((hcol_signed k).tsum_mul_right (t ^ k)).symm
      _ = ∑' m : ℕ, ∑' k : ℕ, ft (m, k) := hcomm
      _ = ∑' m : ℕ, arcsinOddCoeff m * (P.eval t) ^ (2 * m + 1) := by
            refine tsum_congr fun m => ?_
            have hpoly_m : Summable (fun k : ℕ => (P ^ (2 * m + 1)).coeff k * t ^ k) := by
              refine Summable.of_norm_bounded (g := fun k => |(P ^ (2 * m + 1)).coeff k|)
                (summable_abs_poly_coeff _) fun k => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_pow]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
            have hcongr_m : (fun k : ℕ => ft (m, k)) =
                fun k : ℕ => arcsinOddCoeff m * ((P ^ (2 * m + 1)).coeff k * t ^ k) := by
              ext k; dsimp [ft]; ring
            rw [hcongr_m, hpoly_m.tsum_mul_left, tsum_poly_coeff_mul_pow, Polynomial.eval_pow]
      _ = Real.arcsin (P.eval t) := (hasSum_arcsinOddCoeff_mul_pow (P.eval t) hPt_abs).tsum_eq
  let gTail : ℕ × ℕ → ℝ := fun mk => g (mk.1 + M, mk.2)
  have hgTail_nn : 0 ≤ gTail := fun mk => hg_nn (mk.1 + M, mk.2)
  have hgTail_row : ∀ m : ℕ, Summable (fun k : ℕ => gTail (m, k)) :=
    fun m => hg_row (m + M)
  have hgTail_tot_sum : Summable (fun m : ℕ => ∑' k : ℕ, gTail (m, k)) :=
    summable_shift_nat_real hg_tot_sum M
  have hgTail_prod : Summable gTail :=
    (summable_prod_of_nonneg hgTail_nn).mpr ⟨hgTail_row, hgTail_tot_sum⟩
  have hgTail_swap : Summable (fun km : ℕ × ℕ => gTail (km.2, km.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hgTail_prod
  have hgTail_col : ∀ k : ℕ, Summable (fun m : ℕ => gTail (m, k)) :=
    fun k => ((summable_prod_of_nonneg fun km => hgTail_nn (km.2, km.1)).mp hgTail_swap).1 k
  have hgTail_col_tot : Summable (fun k : ℕ => ∑' m : ℕ, gTail (m, k)) :=
    ((summable_prod_of_nonneg fun km => hgTail_nn (km.2, km.1)).mp hgTail_swap).2
  have hdiff_le_col : ∀ k : ℕ,
      |hyperplanePolyCoeff P k - hyperplanePolyApprox P M k| ≤ ∑' m : ℕ, gTail (m, k) := by
    intro k
    have hsplit : hyperplanePolyCoeff P k =
        hyperplanePolyApprox P M k +
          ∑' m : ℕ, arcsinOddCoeff (m + M) * (P ^ (2 * (m + M) + 1)).coeff k :=
      tsum_eq_sum_add_shift_nat_real (hcol_signed k) M
    have hsub_eq : hyperplanePolyCoeff P k - hyperplanePolyApprox P M k =
        ∑' m : ℕ, arcsinOddCoeff (m + M) * (P ^ (2 * (m + M) + 1)).coeff k :=
      sub_eq_of_eq_add' hsplit
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hshift_k : Summable (fun m : ℕ =>
        arcsinOddCoeff (m + M) * (P ^ (2 * (m + M) + 1)).coeff k) :=
      summable_shift_nat_real (hcol_signed k) M
    refine (norm_tsum_le_tsum_norm hshift_k.norm).trans (le_of_eq ?_)
    refine tsum_congr fun m => ?_
    dsimp [gTail, g]
    rw [abs_mul, abs_of_nonneg (arcsinOddCoeff_nonneg _)]
  have hsum_diff : Summable (fun k : ℕ =>
      |hyperplanePolyCoeff P k - hyperplanePolyApprox P M k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdiff_le_col hgTail_col_tot
  have hdiff_tot :
      (∑' k : ℕ, |hyperplanePolyCoeff P k - hyperplanePolyApprox P M k|) ≤
        ρ ^ (2 * M + 1) * (π / 2 - ∑ m ∈ Finset.range M, arcsinOddCoeff m) := by
    have hshift_arc : Summable (fun m : ℕ => arcsinOddCoeff (m + M)) :=
      summable_shift_nat_real summable_arcsinOddCoeff M
    have hrem_arc : (∑' m : ℕ, arcsinOddCoeff (m + M)) =
        π / 2 - ∑ m ∈ Finset.range M, arcsinOddCoeff m := by
      have hsp := tsum_eq_sum_add_shift_nat_real summable_arcsinOddCoeff M
      rw [hasSum_arcsinOddCoeff_one.tsum_eq] at hsp
      exact sub_eq_of_eq_add' hsp |>.symm
    calc
      (∑' k : ℕ, |hyperplanePolyCoeff P k - hyperplanePolyApprox P M k|)
          ≤ ∑' k : ℕ, ∑' m : ℕ, gTail (m, k) :=
            hsum_diff.tsum_le_tsum hdiff_le_col hgTail_col_tot
      _ = ∑' m : ℕ, ∑' k : ℕ, gTail (m, k) :=
            tsum_comm_nat_real (fun m k => gTail (m, k)) hgTail_prod hgTail_row hgTail_col
      _ ≤ ∑' m : ℕ, ρ ^ (2 * M + 1) * arcsinOddCoeff (m + M) := by
            refine hgTail_tot_sum.tsum_le_tsum (fun m => ?_)
              (hshift_arc.mul_left (ρ ^ (2 * M + 1)))
            have h1 := hg_row_sum (m + M)
            have hpow_le : ρ ^ (2 * (m + M) + 1) ≤ ρ ^ (2 * M + 1) :=
              pow_le_pow_of_le_one hρ0 hρ1 (by omega)
            calc
              (∑' k : ℕ, gTail (m, k))
                  ≤ arcsinOddCoeff (m + M) * ρ ^ (2 * (m + M) + 1) := h1
              _ ≤ arcsinOddCoeff (m + M) * ρ ^ (2 * M + 1) :=
                  mul_le_mul_of_nonneg_left hpow_le (arcsinOddCoeff_nonneg _)
              _ = ρ ^ (2 * M + 1) * arcsinOddCoeff (m + M) := mul_comm _ _
      _ = ρ ^ (2 * M + 1) * ∑' m : ℕ, arcsinOddCoeff (m + M) :=
            hshift_arc.tsum_mul_left (ρ ^ (2 * M + 1))
      _ = ρ ^ (2 * M + 1) * (π / 2 - ∑ m ∈ Finset.range M, arcsinOddCoeff m) := by
            rw [hrem_arc]
  exact ⟨hreal, hc0, hsum_coeff, hseries, hsum_diff, hdiff_tot⟩

end

end TruthMines.RealGrothendieckConstant
