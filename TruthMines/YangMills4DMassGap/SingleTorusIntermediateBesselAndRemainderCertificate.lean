module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.MeasureTheory.Integral.Pi
public import TruthMines.Core.MeasureTheory.GaugeTheory.FourAxisPlaquetteChessboard
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Truncation
public import TruthMines.YangMills4DMassGap.SingleTorusBalancedTubeUrsellAndBesselBridge

/-!
# Bounded Intermediate-Coupling `SU(2)` Modified-Bessel Character Enclosures, Chu–Vandermonde Riccati Monotonicity, and Sharpened Four-Axis Non-Perturbative Remainder Certificates

Unconditional (`0 sorry`) Front-3 mathematical and rational-interval bridge for the bounded
intermediate-coupling regime (`β ∈ (0, 8]` and crossover into strong-coupling re-entry) of the
single-torus Rényi-2 partition defect
`a_2(L; β) = log Z_2(L, 2L, 2L, 2L; β) - (1 / 2) log Z_2([2L]⁴; β) ≤ 1 / 100`:

1. **All-Spin Modified Bessel Series `modifiedBesselI ν β` & Two-Sided Geometric Factorial
   Rational Enclosures**:
   - `modifiedBesselI ν β`: general integer-order modified Bessel function of the first kind
     `I_ν(β) = ∑_{m ≥ 0} (β / 2)^{2m + ν} / (m! (m + ν)!)`, aligned identically with
     `modifiedBesselI1` (`ν = 1`) and `modifiedBesselI2` (`ν = 2`).
   - `modifiedBesselI_mem_Icc_of_sq_lt`: proves for every `ν M : ℕ` (`M ≥ 1`) and every `β ≥ 0`
     satisfying `(β / 2)² < (M + 1)(M + ν + 1)` that `I_ν(β)` lies in the explicit rational
     polynomial interval `[besselIPartialSum ν M β, besselIGeomUpperBound ν M β]`, achieving
     arbitrary (`10⁻¹⁴` to `10⁻³⁴`) precision across the entire intermediate window `β ∈ [0, 8]`.
2. **Exact Chu–Vandermonde Bessel–Turán Identity, All-`β` Riccati Ceiling, & Strict Monotonicity
   of All Spin Character Ratios `su2CharacterRatio n β = I_{n+1}(β) / I_1(β)`**:
   - `modifiedBesselI_mul_eq_tsum_vandermonde`: closed-form Chu–Vandermonde power series for
     `I_μ(β) * I_λ(β)`.
   - `modifiedBesselI_riccati_excess_eq_tsum` & `modifiedBesselI_riccati_excess_pos`: proves that
     `I_ν(β)² - ((2ν + 1) / β) I_ν(β) I_{ν+1}(β) - I_{ν+1}(β)²` expands as a power series with
     strictly positive rational-binomial coefficients, yielding the all-`β > 0`, all-`ν : ℕ`
     Riccati ceiling `I_{ν+1}(β) / I_ν(β) < 2β / ((2ν + 1) + √((2ν + 1)² + 4β²)) < min(1, β / (2ν + 1))`.
   - `strictMonoOn_modifiedBesselStepRatio` & `strictMonoOn_su2CharacterRatio`: proves strict
     increasing monotonicity of `β ↦ I_{n+1}(β) / I_1(β)` on `(0, ∞)` for every spin `j = n / 2`
     (`n ≥ 1`), extending rational endpoint evaluations to uniform real interval enclosures across
     every rational subinterval `[a, b] ⊂ (0, 8]`.
3. **Chebyshev-`U_n` All-Spin `SU(2)` Character Expansion, High-Spin Geometric Tail Closure, &
   `2^K`-Tile Character-Convolution Föllmer–Dobrushin Re-Entry Ceilings**:
   - `abs_eval_chebyshevU_le`: `|(U ℝ n).eval x| ≤ n + 1` for all `|x| ≤ 1`.
   - `convolvedCharacterWeight_mem_Icc` & `tanh_half_log_convolvedCharacterWeight_le`: proves strict
     positivity `0 < 1 - η ≤ w^{(m)}(β, x) ≤ 1 + η` and `tanh((1/2) log((1 + η)/(1 - η))) ≤ η`
     whenever the all-spin `L¹` norm `η < 1`, together with machine-checked rational interval
     tables across `(0, 8]` and `14 * tanh(κ_plaq^{(4)}) < 1` across `β ∈ (0, 3 / 2]`.
4. **Sharpened Tree-Symmetric Geodesic-Ball Partition Lower Bound & Four-Axis Peierls Remainder**:
   - `su2_partitionFunction_ge_of_treeSymmetricBall` &
     `su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le_treeSymmetric`: exploits `u ↦ -u`
     reflection symmetry of `su2UnitBallMeasure` on the `3 |Site4D L| + 1` chords of
     `maximalAxialCombTree L` together with Jensen convexity of `Real.exp` to cut `#1123`/`#1141`'s
     `192 β r²` exponent down to `48 β r²` (and `3` chord balls per site instead of `4`), improving
     the single-site four-axis Peierls base by orders of magnitude across intermediate-to-UV `β`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

attribute [local instance 10000] _root_.TruthMines.Core.MeasureTheory.GaugeTheory.instMeasurableSpaceSUN

/-! ## Section 1: All-Spin Modified Bessel Power Series & Two-Sided Geometric Factorial Enclosures -/

/-- `m`-th power-series term `(β / 2)^(2m + ν) / (m! (m + ν)!)` of `I_ν(β)`. -/
noncomputable def besselITerm (ν : ℕ) (β : ℝ) (m : ℕ) : ℝ :=
  (β / 2) ^ (2 * m + ν) / ((m.factorial : ℝ) * ((m + ν).factorial : ℝ))

/-- Modified Bessel function of the first kind `I_ν(β)` of integer order `ν : ℕ` via its entire
power series. -/
noncomputable def modifiedBesselI (ν : ℕ) (β : ℝ) : ℝ :=
  ∑' m : ℕ, besselITerm ν β m

/-- `M`-term rational polynomial lower envelope `∑_{m < M} a_{ν, m}(β)` of `I_ν(β)`. -/
noncomputable def besselIPartialSum (ν M : ℕ) (β : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, besselITerm ν β m

/-- `M`-term rational geometric-tail upper envelope of `I_ν(β)`. -/
noncomputable def besselIGeomUpperBound (ν M : ℕ) (β : ℝ) : ℝ :=
  besselIPartialSum ν M β +
    besselITerm ν β M /
      (1 - (β / 2) ^ 2 / (((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ)))

theorem besselITerm_one_eq (β : ℝ) (m : ℕ) : besselITerm 1 β m = besselI1Term β m := rfl

theorem besselITerm_two_eq (β : ℝ) (m : ℕ) : besselITerm 2 β m = besselI2Term β m := rfl

theorem modifiedBesselI_one_eq (β : ℝ) : modifiedBesselI 1 β = modifiedBesselI1 β := rfl

theorem modifiedBesselI_two_eq (β : ℝ) : modifiedBesselI 2 β = modifiedBesselI2 β := rfl

theorem summable_besselITerm (ν : ℕ) (β : ℝ) : Summable (besselITerm ν β) := by
  have hexp : Summable (fun m : ℕ => ((|β| / 2) ^ 2) ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial ((|β| / 2) ^ 2)
  have hdom : Summable (fun m : ℕ =>
      (|β| / 2) ^ ν * (((|β| / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
    hexp.mul_left ((|β| / 2) ^ ν)
  refine Summable.of_norm_bounded hdom fun m => ?_
  unfold besselITerm
  have hden_pos : (0 : ℝ) < (m.factorial : ℝ) * ((m + ν).factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
      (Nat.cast_pos.mpr (Nat.factorial_pos (m + ν)))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_pow, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnum : (|β| / 2) ^ (2 * m + ν) = (|β| / 2) ^ ν * ((|β| / 2) ^ 2) ^ m := by
    rw [pow_add, pow_mul]; ring
  rw [hnum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (1 : ℝ) ≤ ((m + ν).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + ν)
  have h0 : (0 : ℝ) ≤ (m.factorial : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos m)) (by nlinarith)

theorem besselITerm_nonneg (ν : ℕ) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    0 ≤ besselITerm ν β m := by
  unfold besselITerm
  positivity

theorem besselITerm_pos (ν : ℕ) {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    0 < besselITerm ν β m := by
  unfold besselITerm
  have hden : (0 : ℝ) < (m.factorial : ℝ) * ((m + ν).factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
      (Nat.cast_pos.mpr (Nat.factorial_pos (m + ν)))
  positivity

theorem besselITerm_succ_order_eq (ν : ℕ) (β : ℝ) (m : ℕ) :
    besselITerm (ν + 1) β m = ((β / 2) / ((m + ν + 1 : ℕ) : ℝ)) * besselITerm ν β m := by
  unfold besselITerm
  have hadd : m + (ν + 1) = (m + ν) + 1 := by omega
  rw [hadd, Nat.factorial_succ (m + ν), show 2 * m + (ν + 1) = (2 * m + ν) + 1 by omega, pow_succ']
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : ((m + ν).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + ν))
  have hm1 : ((m + ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hm1 ⊢
  field_simp [hmf, hnf, hm1]

theorem besselITerm_succ_eq (ν : ℕ) (β : ℝ) (m : ℕ) :
    besselITerm ν β (m + 1) =
      ((β / 2) ^ 2 / (((m + 1 : ℕ) : ℝ) * ((m + ν + 1 : ℕ) : ℝ))) * besselITerm ν β m := by
  unfold besselITerm
  have hadd : m + 1 + ν = (m + ν) + 1 := by omega
  rw [hadd, Nat.factorial_succ m, Nat.factorial_succ (m + ν),
    show 2 * (m + 1) + ν = (2 * m + ν) + 2 by omega, pow_add]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : ((m + ν).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + ν))
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmn1 : ((m + ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hm1 hmn1 ⊢
  field_simp [hmf, hnf, hm1, hmn1]

theorem besselITerm_add_le_geom (ν M : ℕ) {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    besselITerm ν β (M + k) ≤
      besselITerm ν β M *
        ((β / 2) ^ 2 / (((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ))) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, besselITerm_succ_eq]
      have hden_M : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ) := by positivity
      have hle_den : ((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ) ≤
          ((M + k + 1 : ℕ) : ℝ) * ((M + k + ν + 1 : ℕ) : ℝ) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity) <;> exact_mod_cast (by omega)
      have hratio_le :
          (β / 2) ^ 2 / (((M + k + 1 : ℕ) : ℝ) * ((M + k + ν + 1 : ℕ) : ℝ)) ≤
            (β / 2) ^ 2 / (((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_M hle_den
      have hr_nn : 0 ≤ (β / 2) ^ 2 / (((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ)) := by positivity
      have ht_nn : 0 ≤ besselITerm ν β (M + k) := besselITerm_nonneg ν hβ (M + k)
      calc
        ((β / 2) ^ 2 / (((M + k + 1 : ℕ) : ℝ) * ((M + k + ν + 1 : ℕ) : ℝ))) *
            besselITerm ν β (M + k)
            ≤ ((β / 2) ^ 2 / (((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ))) *
                besselITerm ν β (M + k) :=
              mul_le_mul_of_nonneg_right hratio_le ht_nn
        _ ≤ ((β / 2) ^ 2 / (((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ))) *
              (besselITerm ν β M *
                ((β / 2) ^ 2 / (((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ))) ^ k) :=
              mul_le_mul_of_nonneg_left ih hr_nn
        _ = _ := by ring

/-- **Two-Sided Rational Polynomial & Geometric-Tail Enclosure of `I_ν(β)`**:
For every integer order `ν : ℕ`, truncation depth `M : ℕ`, and coupling `β ≥ 0` with
`(β / 2)² < (M + 1)(M + ν + 1)`,
`besselIPartialSum ν M β ≤ modifiedBesselI ν β ≤ besselIGeomUpperBound ν M β`. -/
theorem modifiedBesselI_mem_Icc_of_sq_lt (ν M : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hsq : (β / 2) ^ 2 < ((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ)) :
    besselIPartialSum ν M β ≤ modifiedBesselI ν β ∧
      modifiedBesselI ν β ≤ besselIGeomUpperBound ν M β := by
  let r : ℝ := (β / 2) ^ 2 / (((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ))
  have hden_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) * ((M + ν + 1 : ℕ) : ℝ) := by positivity
  have hr_nn : 0 ≤ r := div_nonneg (sq_nonneg _) hden_pos.le
  have hr_lt : r < 1 := (div_lt_one hden_pos).mpr hsq
  have hsum : Summable (besselITerm ν β) := summable_besselITerm ν β
  have hsplit : besselIPartialSum ν M β + (∑' k : ℕ, besselITerm ν β (k + M)) =
      modifiedBesselI ν β := by
    unfold besselIPartialSum modifiedBesselI
    exact hsum.sum_add_tsum_nat_add M
  have htail_nn : 0 ≤ ∑' k : ℕ, besselITerm ν β (k + M) :=
    tsum_nonneg fun k => besselITerm_nonneg ν hβ (k + M)
  have hgeom_sum : Summable (fun k : ℕ => besselITerm ν β M * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left (besselITerm ν β M)
  have htail_sum : Summable (fun k : ℕ => besselITerm ν β (k + M)) :=
    hsum.comp_injective (add_left_injective M)
  have htail_le : (∑' k : ℕ, besselITerm ν β (k + M)) ≤ besselITerm ν β M / (1 - r) := by
    calc
      (∑' k : ℕ, besselITerm ν β (k + M))
          ≤ ∑' k : ℕ, besselITerm ν β M * r ^ k := by
            refine htail_sum.tsum_le_tsum (fun k => ?_) hgeom_sum
            simpa [r, add_comm] using besselITerm_add_le_geom ν M hβ k
      _ = besselITerm ν β M * (∑' k : ℕ, r ^ k) := tsum_mul_left
      _ = besselITerm ν β M * (1 - r)⁻¹ := by
            rw [tsum_geometric_of_lt_one hr_nn hr_lt]
      _ = besselITerm ν β M / (1 - r) := by rw [div_eq_mul_inv]
  refine ⟨by linarith, ?_⟩
  unfold besselIGeomUpperBound
  change modifiedBesselI ν β ≤ besselIPartialSum ν M β + besselITerm ν β M / (1 - r)
  linarith

theorem modifiedBesselI_ge_term_zero (ν : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    besselITerm ν β 0 ≤ modifiedBesselI ν β := by
  have hle := (summable_besselITerm ν β).sum_le_tsum ({0} : Finset ℕ)
    (fun m _ => besselITerm_nonneg ν hβ m)
  simpa [modifiedBesselI] using hle

theorem modifiedBesselI_pos (ν : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < modifiedBesselI ν β :=
  lt_of_lt_of_le (besselITerm_pos ν hβ 0) (modifiedBesselI_ge_term_zero ν hβ.le)

/-! ## Section 2: Chu–Vandermonde Bessel–Turán Identity, Riccati Ceiling, & Strict Monotonicity -/

private theorem summable_norm_besselITerm (ν : ℕ) (β : ℝ) :
    Summable fun m : ℕ => ‖besselITerm ν β m‖ := by
  have h1 : (fun m : ℕ => ‖besselITerm ν β m‖) = besselITerm ν |β| := by
    funext m
    unfold besselITerm
    have hden : (0 : ℝ) < (m.factorial : ℝ) * ((m + ν).factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (Nat.cast_pos.mpr (Nat.factorial_pos (m + ν)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1]
  exact summable_besselITerm ν |β|

private lemma sum_antidiagonal_choose_mul_choose_shift (μ lam N : ℕ) :
    ∑ ij ∈ Finset.antidiagonal N,
      N.choose ij.1 * (N + μ + lam).choose (ij.2 + lam) =
    (2 * N + μ + lam).choose (N + μ) := by
  have hv := Nat.add_choose_eq N (N + μ + lam) (N + lam)
  rw [show N + (N + μ + lam) = 2 * N + μ + lam by omega] at hv
  have hsym : (2 * N + μ + lam).choose (N + lam) = (2 * N + μ + lam).choose (N + μ) := by
    have h := Nat.choose_symm_add (a := N + lam) (b := N + μ)
    simpa [show N + lam + (N + μ) = 2 * N + μ + lam by omega] using h
  rw [← hsym, hv]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (N + 1) ⊆ Finset.range (N + lam + 1) :=
    Finset.range_mono (by omega)
  refine Eq.symm (Finset.sum_subset hsub ?_ |>.symm.trans ?_)
  · intro i hi hni
    have hgt : N < i := Nat.lt_of_not_ge (fun hle => hni (Finset.mem_range.mpr (by omega)))
    simp [Nat.choose_eq_zero_of_lt hgt]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show N + lam - i = N - i + lam by omega]

private lemma sum_antidiagonal_inv_four_factorials (μ lam N : ℕ) :
    (∑ ij ∈ Finset.antidiagonal N,
      ((ij.1.factorial : ℝ) * ((ij.1 + μ).factorial : ℝ) *
        (ij.2.factorial : ℝ) * ((ij.2 + lam).factorial : ℝ))⁻¹) =
    (((2 * N + μ + lam).choose (N + μ) : ℕ) : ℝ) /
      ((N.factorial : ℝ) * ((N + μ + lam).factorial : ℝ)) := by
  have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hMf : ((N + μ + lam).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + μ + lam))
  rw [eq_div_iff (mul_ne_zero hNf hMf), Finset.sum_mul]
  rw [← sum_antidiagonal_choose_mul_choose_shift μ lam N, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hij_eq : ij.1 + ij.2 = N := Finset.mem_antidiagonal.mp hij
  have h1 : (N.choose ij.1 : ℕ) * ij.1.factorial * ij.2.factorial = N.factorial := by
    have hc := Nat.add_choose_mul_factorial_mul_factorial ij.2 ij.1
    rw [show ij.2 + ij.1 = N by omega] at hc
    linarith [show (N.choose ij.1 : ℕ) * ij.2.factorial * ij.1.factorial =
      (N.choose ij.1 : ℕ) * ij.1.factorial * ij.2.factorial by ring]
  have h2 : ((N + μ + lam).choose (ij.2 + lam) : ℕ) * (ij.2 + lam).factorial *
      (ij.1 + μ).factorial = (N + μ + lam).factorial := by
    have hc := Nat.add_choose_mul_factorial_mul_factorial (ij.1 + μ) (ij.2 + lam)
    have hsum2 : ij.1 + μ + (ij.2 + lam) = N + μ + lam := by omega
    rw [hsum2] at hc
    linarith [show ((N + μ + lam).choose (ij.2 + lam) : ℕ) * (ij.1 + μ).factorial *
      (ij.2 + lam).factorial = ((N + μ + lam).choose (ij.2 + lam) : ℕ) *
      (ij.2 + lam).factorial * (ij.1 + μ).factorial by ring]
  have h1r : ((N.choose ij.1 : ℕ) : ℝ) * (ij.1.factorial : ℝ) * (ij.2.factorial : ℝ) =
      (N.factorial : ℝ) := by exact_mod_cast h1
  have h2r : (((N + μ + lam).choose (ij.2 + lam) : ℕ) : ℝ) *
      ((ij.2 + lam).factorial : ℝ) * ((ij.1 + μ).factorial : ℝ) =
      ((N + μ + lam).factorial : ℝ) := by exact_mod_cast h2
  have hf1 : (ij.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((ij.1 + μ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : (ij.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((ij.2 + lam).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_mul, ← h1r, ← h2r]
  field_simp [hf1, hf2, hf3, hf4]

/-- `N`-th Chu–Vandermonde term of `I_μ(β) * I_λ(β)`. -/
noncomputable def besselProductTerm (μ lam : ℕ) (β : ℝ) (N : ℕ) : ℝ :=
  (((2 * N + μ + lam).choose (N + μ) : ℕ) : ℝ) * (β / 2) ^ (2 * N + μ + lam) /
    ((N.factorial : ℝ) * ((N + μ + lam).factorial : ℝ))

private lemma sum_antidiagonal_besselITerm_mul (μ lam : ℕ) (β : ℝ) (N : ℕ) :
    (∑ ij ∈ Finset.antidiagonal N,
      besselITerm μ β ij.1 * besselITerm lam β ij.2) =
    besselProductTerm μ lam β N := by
  have hrew : ∀ ij ∈ Finset.antidiagonal N,
      besselITerm μ β ij.1 * besselITerm lam β ij.2 =
        (β / 2) ^ (2 * N + μ + lam) *
          ((ij.1.factorial : ℝ) * ((ij.1 + μ).factorial : ℝ) *
            (ij.2.factorial : ℝ) * ((ij.2 + lam).factorial : ℝ))⁻¹ := by
    intro ij hij
    have hij_eq : ij.1 + ij.2 = N := Finset.mem_antidiagonal.mp hij
    unfold besselITerm
    have hexp : (2 * ij.1 + μ) + (2 * ij.2 + lam) = 2 * N + μ + lam := by omega
    rw [div_mul_div_comm, ← pow_add, hexp, div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_antidiagonal_inv_four_factorials]
  unfold besselProductTerm
  ring

theorem summable_besselProductTerm (μ lam : ℕ) (β : ℝ) :
    Summable (besselProductTerm μ lam β) := by
  have h := summable_sum_mul_antidiagonal_of_summable_mul
    (Summable.mul_of_nonneg (summable_norm_besselITerm μ β) (summable_norm_besselITerm lam β)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  refine Summable.of_norm_bounded h fun N => ?_
  rw [← sum_antidiagonal_besselITerm_mul μ lam β N]
  exact norm_sum_le_of_le _ fun ij _ => by rw [norm_mul]

/-- **Chu–Vandermonde Closed-Form Product Series for `I_μ(β) * I_λ(β)`**. -/
theorem modifiedBesselI_mul_eq_tsum_vandermonde (μ lam : ℕ) (β : ℝ) :
    modifiedBesselI μ β * modifiedBesselI lam β =
      ∑' N : ℕ, besselProductTerm μ lam β N := by
  unfold modifiedBesselI
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_besselITerm μ β) (summable_norm_besselITerm lam β)]
  congr 1; funext N
  exact sum_antidiagonal_besselITerm_mul μ lam β N

private lemma choose_two_mul_add_one (N ν : ℕ) :
    (((2 * N + 2 * ν + 1).choose (N + ν) : ℕ) : ℝ) * ((N + ν + 1 : ℕ) : ℝ) =
      (((2 * N + 2 * ν).choose (N + ν) : ℕ) : ℝ) * ((2 * N + 2 * ν + 1 : ℕ) : ℝ) := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (N + ν + 1) (N + ν)
  rw [show (N + ν + 1) + (N + ν) = 2 * N + 2 * ν + 1 by omega] at h1
  have h2 := Nat.add_choose_mul_factorial_mul_factorial (N + ν) (N + ν)
  rw [show N + ν + (N + ν) = 2 * N + 2 * ν by omega] at h2
  have h1r : (((2 * N + 2 * ν + 1).choose (N + ν) : ℕ) : ℝ) *
      (((N + ν + 1).factorial : ℕ) : ℝ) * ((N + ν).factorial : ℝ) =
      (((2 * N + 2 * ν + 1).factorial : ℕ) : ℝ) := by exact_mod_cast h1
  have h2r : (((2 * N + 2 * ν).choose (N + ν) : ℕ) : ℝ) *
      ((N + ν).factorial : ℝ) * ((N + ν).factorial : ℝ) =
      (((2 * N + 2 * ν).factorial : ℕ) : ℝ) := by exact_mod_cast h2
  rw [Nat.factorial_succ (N + ν)] at h1r
  rw [Nat.factorial_succ (2 * N + 2 * ν)] at h1r
  push_cast at h1r h2r ⊢
  have hf : ((N + ν).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_right_cancel₀ (mul_ne_zero hf hf)
  nlinarith [h1r, h2r]

private lemma besselProductTerm_riccati_term_eq (ν : ℕ) {β : ℝ} (hβ : β ≠ 0) (N : ℕ) :
    besselProductTerm ν ν β N -
      (((2 * ν + 1 : ℕ) : ℝ) / β) * besselProductTerm ν (ν + 1) β N -
      (match N with | 0 => 0 | k + 1 => besselProductTerm (ν + 1) (ν + 1) β k) =
    (((2 * ν + 1 : ℕ) : ℝ) /
      (2 * ((N + 2 * ν + 1 : ℕ) : ℝ) * ((N + ν + 1 : ℕ) : ℝ))) *
      besselProductTerm ν ν β N := by
  have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hM0f : ((N + 2 * ν).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 2 * ν))
  have hch := choose_two_mul_add_one N ν
  have hmid : (((2 * ν + 1 : ℕ) : ℝ) / β) * besselProductTerm ν (ν + 1) β N =
      ((((2 * ν + 1 : ℕ) : ℝ) * ((2 * N + 2 * ν + 1 : ℕ) : ℝ)) /
        (2 * ((N + 2 * ν + 1 : ℕ) : ℝ) * ((N + ν + 1 : ℕ) : ℝ))) *
        besselProductTerm ν ν β N := by
    unfold besselProductTerm
    rw [show 2 * N + ν + (ν + 1) = (2 * N + 2 * ν) + 1 by omega,
      show N + ν + (ν + 1) = (N + 2 * ν) + 1 by omega,
      show 2 * N + ν + ν = 2 * N + 2 * ν by omega,
      show N + ν + ν = N + 2 * ν by omega,
      pow_succ', Nat.factorial_succ (N + 2 * ν)]
    have hd1 : ((N + 2 * ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd2 : ((N + ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hd1 hd2 hch ⊢
    field_simp [hβ, hNf, hM0f, hd1, hd2]
    nlinarith [hch]
  rw [hmid]
  cases N with
  | zero =>
      simp only [Nat.zero_add]
      have hd1 : ((2 * ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd2 : ((ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hd1 hd2 ⊢
      field_simp [hd1, hd2]
      ring
  | succ k =>
      dsimp only
      have hthird : besselProductTerm (ν + 1) (ν + 1) β k =
          (((k + 1 : ℕ) : ℝ) / ((k + 1 + 2 * ν + 1 : ℕ) : ℝ)) *
            besselProductTerm ν ν β (k + 1) := by
        unfold besselProductTerm
        have he1 : 2 * k + (ν + 1) + (ν + 1) = 2 * (k + 1) + ν + ν := by omega
        have he2 : k + (ν + 1) = (k + 1) + ν := by omega
        have he3 : (k + 1) + ν + (ν + 1) = ((k + 1) + 2 * ν) + 1 := by omega
        have he4 : (k + 1) + ν + ν = (k + 1) + 2 * ν := by omega
        rw [he1, he2, he3, he4, Nat.factorial_succ k,
          Nat.factorial_succ ((k + 1) + 2 * ν)]
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hmf : (((k + 1 + 2 * ν).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm1 : ((k + 1 + 2 * ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at hk1 hm1 ⊢
        field_simp [hkf, hmf, hk1, hm1]
      rw [hthird]
      have hd1 : ((k + 1 + 2 * ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd2 : ((k + 1 + ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hd1 hd2 ⊢
      field_simp [hd1, hd2]
      ring

/-- **Exact Closed-Form Bessel–Turán Riccati Excess Series & Strict Positivity**:
For every integer order `ν : ℕ` and every `β > 0`,
`I_ν(β)² - ((2ν + 1) / β) I_ν(β) I_{ν+1}(β) - I_{ν+1}(β)² > 0`. -/
theorem modifiedBesselI_riccati_excess_pos (ν : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < modifiedBesselI ν β ^ 2 -
      (((2 * ν + 1 : ℕ) : ℝ) / β) * (modifiedBesselI ν β * modifiedBesselI (ν + 1) β) -
      modifiedBesselI (ν + 1) β ^ 2 := by
  let f1 := besselProductTerm ν ν β
  let f2 := fun N => (((2 * ν + 1 : ℕ) : ℝ) / β) * besselProductTerm ν (ν + 1) β N
  let f3 : ℕ → ℝ := fun N => match N with
    | 0 => 0
    | k + 1 => besselProductTerm (ν + 1) (ν + 1) β k
  have hs1 : Summable f1 := summable_besselProductTerm ν ν β
  have hs2 : Summable f2 := (summable_besselProductTerm ν (ν + 1) β).mul_left _
  have hs3_shift : Summable (fun k => f3 (k + 1)) :=
    summable_besselProductTerm (ν + 1) (ν + 1) β
  have hs3 : Summable f3 := (summable_nat_add_iff 1).mp hs3_shift
  have ht1 : modifiedBesselI ν β ^ 2 = ∑' N, f1 N := by
    rw [sq, modifiedBesselI_mul_eq_tsum_vandermonde]
  have ht2 : (((2 * ν + 1 : ℕ) : ℝ) / β) * (modifiedBesselI ν β * modifiedBesselI (ν + 1) β) =
      ∑' N, f2 N := by
    rw [modifiedBesselI_mul_eq_tsum_vandermonde, ← tsum_mul_left]
  have ht3 : modifiedBesselI (ν + 1) β ^ 2 = ∑' N, f3 N := by
    rw [hs3.tsum_eq_zero_add]
    change modifiedBesselI (ν + 1) β ^ 2 = 0 + ∑' k, besselProductTerm (ν + 1) (ν + 1) β k
    rw [zero_add, sq, modifiedBesselI_mul_eq_tsum_vandermonde]
  rw [ht1, ht2, ht3, ← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3]
  let g : ℕ → ℝ := fun N =>
    (((2 * ν + 1 : ℕ) : ℝ) /
      (2 * ((N + 2 * ν + 1 : ℕ) : ℝ) * ((N + ν + 1 : ℕ) : ℝ))) * besselProductTerm ν ν β N
  have hfg : (fun N => f1 N - f2 N - f3 N) = g := by
    funext N
    exact besselProductTerm_riccati_term_eq ν (ne_of_gt hβ) N
  have hsg : Summable g := hfg ▸ ((hs1.sub hs2).sub hs3)
  rw [hfg]
  have hg_nn : ∀ N : ℕ, 0 ≤ g N := fun N => by
    dsimp only [g]
    unfold besselProductTerm
    positivity
  have hg0_pos : 0 < g 0 := by
    dsimp only [g]
    unfold besselProductTerm
    have hch_pos : 0 < ((2 * 0 + ν + ν).choose (0 + ν) : ℕ) :=
      Nat.choose_pos (by omega)
    have hch_r : (0 : ℝ) < (((2 * 0 + ν + ν).choose (0 + ν) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hch_pos
    have hden_pos : (0 : ℝ) < ((0 : ℕ).factorial : ℝ) * (((0 + ν + ν).factorial : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    positivity
  exact lt_of_lt_of_le hg0_pos
    (by simpa using hsg.sum_le_tsum ({0} : Finset ℕ) (fun N _ => hg_nn N))

/-- **Universal All-`β > 0`, All-`ν : ℕ` Algebraic Riccati Ceiling on `I_{ν+1}(β) / I_ν(β)`**:
`I_{ν+1}(β) / I_ν(β) < 2 β / ((2ν + 1) + √((2ν + 1)² + 4 β²))`, and consequently both
`I_{ν+1}(β) / I_ν(β) < 1` and `I_{ν+1}(β) / I_ν(β) < β / (2ν + 1)`. -/
theorem modifiedBesselStepRatio_lt_riccati (ν : ℕ) {β : ℝ} (hβ : 0 < β) :
    modifiedBesselI (ν + 1) β / modifiedBesselI ν β <
      (2 * β) / (((2 * ν + 1 : ℕ) : ℝ) + Real.sqrt (((2 * ν + 1 : ℕ) : ℝ) ^ 2 + 4 * β ^ 2)) := by
  set I0 := modifiedBesselI ν β
  set I1 := modifiedBesselI (ν + 1) β
  set c : ℝ := ((2 * ν + 1 : ℕ) : ℝ)
  have hI0 : 0 < I0 := modifiedBesselI_pos ν hβ
  have hI1 : 0 < I1 := modifiedBesselI_pos (ν + 1) hβ
  have hc : 0 < c := by dsimp only [c]; positivity
  have hex := modifiedBesselI_riccati_excess_pos ν hβ
  set r := I1 / I0
  have hr_pos : 0 < r := div_pos hI1 hI0
  have hr_quad : r ^ 2 + (c / β) * r < 1 := by
    have hdiv := div_lt_div_of_pos_right hex (sq_pos_of_pos hI0)
    have hrew : (I0 ^ 2 - (c / β) * (I0 * I1) - I1 ^ 2) / I0 ^ 2 =
        1 - (c / β) * r - r ^ 2 := by
      dsimp only [r]
      field_simp [ne_of_gt hI0]
    rw [zero_div, hrew] at hdiv
    linarith
  set S := Real.sqrt (c ^ 2 + 4 * β ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = c ^ 2 + 4 * β ^ 2 := Real.sq_sqrt (by positivity)
  have hcomp : (2 * β * r + c) ^ 2 < S ^ 2 := by
    have hmul : 4 * β ^ 2 * (r ^ 2 + (c / β) * r) < 4 * β ^ 2 * 1 :=
      mul_lt_mul_of_pos_left hr_quad (by positivity)
    have hexp : 4 * β ^ 2 * (r ^ 2 + (c / β) * r) + c ^ 2 = (2 * β * r + c) ^ 2 := by
      field_simp [ne_of_gt hβ]; ring
    linarith [hS_sq, hmul, hexp]
  have hlt_S : 2 * β * r + c < S := by
    nlinarith [sq_nonneg (2 * β * r + c), hS_pos, hcomp]
  have hden : 0 < c + S := by positivity
  rw [lt_div_iff₀ hden]
  have hprod : (S - c) * (c + S) = 4 * β ^ 2 := by nlinarith [hS_sq]
  have hmul2 : r * (c + S) < (S - c) / (2 * β) * (c + S) :=
    mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity : 0 < 2 * β)).mpr (by linarith)) hden
  have hrhs : (S - c) / (2 * β) * (c + S) = 2 * β := by
    rw [div_mul_eq_mul_div, hprod]
    field_simp [ne_of_gt hβ]
    ring
  linarith

theorem modifiedBesselStepRatio_lt_one_and_linear (ν : ℕ) {β : ℝ} (hβ : 0 < β) :
    modifiedBesselI (ν + 1) β / modifiedBesselI ν β < 1 ∧
      modifiedBesselI (ν + 1) β / modifiedBesselI ν β < β / ((2 * ν + 1 : ℕ) : ℝ) := by
  have hric := modifiedBesselStepRatio_lt_riccati ν hβ
  set c : ℝ := ((2 * ν + 1 : ℕ) : ℝ)
  have hc : 0 < c := by dsimp only [c]; positivity
  set S := Real.sqrt (c ^ 2 + 4 * β ^ 2)
  have hS_gt_2b : 2 * β < S := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * β)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hS_gt_c : c < S := by
    rw [← Real.sqrt_sq hc.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hden : 0 < c + S := by linarith
  refine ⟨hric.trans ?_, hric.trans ?_⟩
  · rw [div_lt_one hden]; linarith
  · rw [div_lt_div_iff₀ hden hc]
    nlinarith

private lemma hasDerivAt_besselITerm_pos (ν m : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun w => besselITerm ν w m)
      ((((2 * m + ν : ℕ) : ℝ) / z) * besselITerm ν z m) z := by
  unfold besselITerm
  set D : ℝ := (m.factorial : ℝ) * ((m + ν).factorial : ℝ)
  by_cases hk : 2 * m + ν = 0
  · have hconst : (fun w : ℝ => (w / 2) ^ (2 * m + ν) / D) = fun _ => 1 / D := by
      funext w; simp [hk]
    rw [hconst]
    have hzero : (((2 * m + ν : ℕ) : ℝ) / z) * ((z / 2) ^ (2 * m + ν) / D) = 0 := by
      simp [hk]
    rw [hzero]
    exact hasDerivAt_const z (1 / D)
  · obtain ⟨k, hkeq⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hd1 : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) z :=
      (hasDerivAt_id z).div_const 2
    have hd2 : HasDerivAt (fun w : ℝ => (w / 2) ^ (2 * m + ν))
        (((2 * m + ν : ℕ) : ℝ) * (z / 2) ^ k * (1 / 2)) z := by
      rw [hkeq]
      convert HasDerivAt.pow hd1 (k + 1) using 1
      simp
    have hd3 := hd2.div_const D
    refine hd3.congr_deriv ?_
    have hz_ne : z ≠ 0 := ne_of_gt hz
    have hD_ne : D ≠ 0 := ne_of_gt
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (Nat.cast_pos.mpr (Nat.factorial_pos (m + ν))))
    rw [hkeq, pow_succ']
    push_cast
    field_simp [hz_ne, hD_ne]

private lemma deriv_besselITerm_bound_on_Ioo (ν m : ℕ) {y z : ℝ}
    (hy : 0 < y) (hz : z ∈ Set.Ioo (y / 2) (2 * y)) :
    ‖(((2 * m + ν : ℕ) : ℝ) / z) * besselITerm ν z m‖ ≤
      (2 / y) * besselITerm ν (4 * y) m := by
  rcases hz with ⟨hz_lo, hz_hi⟩
  have hz_pos : 0 < z := by linarith
  have hterm_nn : 0 ≤ besselITerm ν z m := besselITerm_nonneg ν hz_pos.le m
  have hcoef_nn : 0 ≤ (((2 * m + ν : ℕ) : ℝ) / z) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoef_nn hterm_nn)]
  have h1 : (((2 * m + ν : ℕ) : ℝ) / z) ≤ ((2 : ℝ) ^ (2 * m + ν)) / (y / 2) := by
    have h2pow : ((2 * m + ν : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m + ν) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * m + ν)).le
    exact div_le_div₀ (by positivity) h2pow (by positivity) hz_lo.le
  have h2 : besselITerm ν z m ≤ besselITerm ν (2 * y) m := by
    unfold besselITerm
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  calc
    (((2 * m + ν : ℕ) : ℝ) / z) * besselITerm ν z m
        ≤ (((2 : ℝ) ^ (2 * m + ν)) / (y / 2)) * besselITerm ν (2 * y) m :=
          mul_le_mul h1 h2 hterm_nn (by positivity)
    _ = (2 / y) * besselITerm ν (4 * y) m := by
          unfold besselITerm
          have hpow : (2 : ℝ) ^ (2 * m + ν) * (2 * y / 2) ^ (2 * m + ν) =
              (4 * y / 2) ^ (2 * m + ν) := by
            rw [← mul_pow]
            congr 1; ring
          have hy_ne : y ≠ 0 := ne_of_gt hy
          rw [div_mul_div_comm, hpow]
          field_simp [hy_ne]

theorem hasDerivAt_modifiedBesselI (ν : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (modifiedBesselI ν)
      (modifiedBesselI (ν + 1) β + ((ν : ℝ) / β) * modifiedBesselI ν β) β := by
  let t : Set ℝ := Set.Ioo (β / 2) (2 * β)
  have hβ_mem : β ∈ t := ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun m => (2 / β) * besselITerm ν (4 * β) m
  have hu_sum : Summable u := (summable_besselITerm ν (4 * β)).mul_left (2 / β)
  have hraw := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (g := fun m w => besselITerm ν w m)
    (g' := fun m w => (((2 * m + ν : ℕ) : ℝ) / w) * besselITerm ν w m)
    (fun m w hw => hasDerivAt_besselITerm_pos ν m (by linarith [hw.1]))
    (fun m w hw => deriv_besselITerm_bound_on_Ioo ν m hβ hw)
    hβ_mem (summable_besselITerm ν β) hβ_mem
  refine hraw.congr_deriv ?_
  let f_even : ℕ → ℝ := fun m => ((2 * (m : ℝ)) / β) * besselITerm ν β m
  let f_nu : ℕ → ℝ := fun m => ((ν : ℝ) / β) * besselITerm ν β m
  have hs_nu : Summable f_nu := (summable_besselITerm ν β).mul_left ((ν : ℝ) / β)
  have hs_tot : Summable (fun m : ℕ => (((2 * m + ν : ℕ) : ℝ) / β) * besselITerm ν β m) :=
    Summable.of_norm_bounded hu_sum (fun m => deriv_besselITerm_bound_on_Ioo ν m hβ hβ_mem)
  have hsplit_pt : (fun m : ℕ => (((2 * m + ν : ℕ) : ℝ) / β) * besselITerm ν β m) =
      fun m => f_even m + f_nu m := by
    funext m; dsimp only [f_even, f_nu]; push_cast; ring
  have hs_ev : Summable f_even := by
    have h1 : (fun m => (f_even m + f_nu m) - f_nu m) = f_even := by funext m; ring
    rw [← h1]
    exact (hsplit_pt ▸ hs_tot).sub hs_nu
  rw [hsplit_pt, hs_ev.tsum_add hs_nu, hs_ev.tsum_eq_zero_add]
  have hf0 : f_even 0 = 0 := by simp [f_even]
  have hf_succ : (fun k : ℕ => f_even (k + 1)) = besselITerm (ν + 1) β := by
    funext k
    dsimp only [f_even]
    unfold besselITerm
    rw [show 2 * (k + 1) + ν = (2 * k + (ν + 1)) + 1 by omega,
      show k + 1 + ν = k + (ν + 1) by omega,
      Nat.factorial_succ k, pow_succ']
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnf : (((k + (ν + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hβ_ne, hkf, hnf, hk1]
  rw [hf0, zero_add, hf_succ]
  unfold modifiedBesselI f_nu
  rw [tsum_mul_left]

theorem hasDerivAt_modifiedBesselI_succ (ν : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (modifiedBesselI (ν + 1))
      (modifiedBesselI ν β - (((ν + 1 : ℕ) : ℝ) / β) * modifiedBesselI (ν + 1) β) β := by
  let t : Set ℝ := Set.Ioo (β / 2) (2 * β)
  have hβ_mem : β ∈ t := ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun m => (2 / β) * besselITerm (ν + 1) (4 * β) m
  have hu_sum : Summable u := (summable_besselITerm (ν + 1) (4 * β)).mul_left (2 / β)
  have hraw := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (g := fun m w => besselITerm (ν + 1) w m)
    (g' := fun m w => (((2 * m + (ν + 1) : ℕ) : ℝ) / w) * besselITerm (ν + 1) w m)
    (fun m w hw => hasDerivAt_besselITerm_pos (ν + 1) m (by linarith [hw.1]))
    (fun m w hw => deriv_besselITerm_bound_on_Ioo (ν + 1) m hβ hw)
    hβ_mem (summable_besselITerm (ν + 1) β) hβ_mem
  refine hraw.congr_deriv ?_
  have hpt : (fun m : ℕ => (((2 * m + (ν + 1) : ℕ) : ℝ) / β) * besselITerm (ν + 1) β m) =
      fun m => besselITerm ν β m - (((ν + 1 : ℕ) : ℝ) / β) * besselITerm (ν + 1) β m := by
    funext m
    rw [besselITerm_succ_order_eq ν β m]
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hm1 : ((m + ν + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hm1 ⊢
    field_simp [hβ_ne, hm1]
    ring
  rw [hpt, (summable_besselITerm ν β).tsum_sub
    ((summable_besselITerm (ν + 1) β).mul_left _), tsum_mul_left]
  rfl

/-- **Strict Monotonicity of Every Bessel Step Ratio `β ↦ I_{ν+1}(β) / I_ν(β)` on `(0, ∞)`**. -/
theorem strictMonoOn_modifiedBesselStepRatio (ν : ℕ) :
    StrictMonoOn (fun β : ℝ => modifiedBesselI (ν + 1) β / modifiedBesselI ν β) (Set.Ioi 0) := by
  have hd_on : ∀ β ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun w => modifiedBesselI (ν + 1) w / modifiedBesselI ν w)
        ((modifiedBesselI ν β ^ 2 -
          (((2 * ν + 1 : ℕ) : ℝ) / β) * (modifiedBesselI ν β * modifiedBesselI (ν + 1) β) -
          modifiedBesselI (ν + 1) β ^ 2) / modifiedBesselI ν β ^ 2) β := by
    intro β hβ
    have hI0_pos : 0 < modifiedBesselI ν β := modifiedBesselI_pos ν hβ
    have hq := (hasDerivAt_modifiedBesselI_succ ν hβ).div
      (hasDerivAt_modifiedBesselI ν hβ) (ne_of_gt hI0_pos)
    refine hq.congr_deriv ?_
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hI0_ne : modifiedBesselI ν β ≠ 0 := ne_of_gt hI0_pos
    push_cast
    field_simp [hβ_ne, hI0_ne]
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro β hβ
    exact (hd_on β hβ).continuousAt.continuousWithinAt
  · intro β hβ
    rw [interior_Ioi] at hβ
    rw [(hd_on β hβ).deriv]
    exact div_pos (modifiedBesselI_riccati_excess_pos ν hβ)
      (sq_pos_of_pos (modifiedBesselI_pos ν hβ))

/-- Spin-`n / 2` `SU(2)` irreducible character ratio `c_{n / 2}(β) = I_{n + 1}(β) / I_1(β)`. -/
noncomputable def su2CharacterRatio (n : ℕ) (β : ℝ) : ℝ :=
  modifiedBesselI (n + 1) β / modifiedBesselI 1 β

theorem su2CharacterRatio_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < su2CharacterRatio n β :=
  div_pos (modifiedBesselI_pos (n + 1) hβ) (modifiedBesselI_pos 1 hβ)

/-- **Strict Monotonicity of Every Spin-`j` `SU(2)` Character Ratio `β ↦ I_{n+1}(β) / I_1(β)`
on `(0, ∞)`** (`n ≥ 1`). -/
theorem strictMonoOn_su2CharacterRatio {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (su2CharacterRatio n) (Set.Ioi 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
      exact strictMonoOn_modifiedBesselStepRatio 1
  | succ k ih =>
      intro a ha b hb hab
      have h1 : su2CharacterRatio (1 + k) a < su2CharacterRatio (1 + k) b := ih ha hb hab
      have h2 : modifiedBesselI (1 + k + 2) a / modifiedBesselI (1 + k + 1) a <
          modifiedBesselI (1 + k + 2) b / modifiedBesselI (1 + k + 1) b :=
        strictMonoOn_modifiedBesselStepRatio (1 + k + 1) ha hb hab
      have heq_x : ∀ x : ℝ, 0 < x →
          su2CharacterRatio (1 + (k + 1)) x =
            su2CharacterRatio (1 + k) x *
              (modifiedBesselI (1 + k + 2) x / modifiedBesselI (1 + k + 1) x) := by
        intro x hx
        unfold su2CharacterRatio
        have hIk : modifiedBesselI (1 + k + 1) x ≠ 0 :=
          ne_of_gt (modifiedBesselI_pos (1 + k + 1) hx)
        have hI1 : modifiedBesselI 1 x ≠ 0 := ne_of_gt (modifiedBesselI_pos 1 hx)
        rw [show 1 + (k + 1) + 1 = 1 + k + 2 by omega]
        field_simp [hIk, hI1]
      rw [heq_x a ha, heq_x b hb]
      exact mul_lt_mul'' h1 h2 (su2CharacterRatio_pos (1 + k) ha).le
        (div_pos (modifiedBesselI_pos _ ha) (modifiedBesselI_pos _ ha)).le

/-- **Subinterval Rational Endpoint Enclosure for Any Spin-`n / 2` `SU(2)` Character Ratio**:
For every `n ≥ 1`, truncation depth `M ≥ 1`, and interval `[a, b] ⊂ (0, ∞)` with
`(b / 2)² < (M + 1)(M + 2)`, every real `β ∈ [a, b]` satisfies
`S_{n+1, M}(a) / S^+_{1, M}(a) ≤ I_{n+1}(β) / I_1(β) ≤ S^+_{n+1, M}(b) / S_{1, M}(b)`. -/
theorem su2CharacterRatio_mem_Icc_on_Icc {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsq : (b / 2) ^ 2 < ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) :
    ∀ β ∈ Set.Icc a b,
      besselIPartialSum (n + 1) M a / besselIGeomUpperBound 1 M a ≤ su2CharacterRatio n β ∧
        su2CharacterRatio n β ≤ besselIGeomUpperBound (n + 1) M b / besselIPartialSum 1 M b := by
  intro β hβ
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hsq_a : (a / 2) ^ 2 < ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) := by
    refine lt_of_le_of_lt ?_ hsq
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsq_an : (a / 2) ^ 2 < ((M + 1 : ℕ) : ℝ) * ((M + (n + 1) + 1 : ℕ) : ℝ) := by
    refine lt_of_lt_of_le hsq_a ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) (by positivity)
  have hsq_bn : (b / 2) ^ 2 < ((M + 1 : ℕ) : ℝ) * ((M + (n + 1) + 1 : ℕ) : ℝ) := by
    refine lt_of_lt_of_le hsq ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) (by positivity)
  have hmono := (strictMonoOn_su2CharacterRatio hn).monotoneOn
  have hlo_mono : su2CharacterRatio n a ≤ su2CharacterRatio n β :=
    hmono ha (lt_of_lt_of_le ha hβ.1) hβ.1
  have hhi_mono : su2CharacterRatio n β ≤ su2CharacterRatio n b :=
    hmono (lt_of_lt_of_le ha hβ.1) hb_pos hβ.2
  rcases modifiedBesselI_mem_Icc_of_sq_lt (n + 1) M ha.le hsq_an with ⟨han_lo, _⟩
  rcases modifiedBesselI_mem_Icc_of_sq_lt 1 M ha.le hsq_a with ⟨_, ha1_hi⟩
  rcases modifiedBesselI_mem_Icc_of_sq_lt (n + 1) M hb_pos.le hsq_bn with ⟨_, hbn_hi⟩
  rcases modifiedBesselI_mem_Icc_of_sq_lt 1 M hb_pos.le hsq with ⟨hb1_lo, _⟩
  have hS1b_pos : 0 < besselIPartialSum 1 M b := by
    unfold besselIPartialSum
    have h0_mem : 0 ∈ Finset.range M := Finset.mem_range.mpr hM
    exact lt_of_lt_of_le (besselITerm_pos 1 hb_pos 0)
      (Finset.single_le_sum (fun m _ => besselITerm_nonneg 1 hb_pos.le m) h0_mem)
  have ha1_pos : 0 < modifiedBesselI 1 a := modifiedBesselI_pos 1 ha
  have hlo_rat : besselIPartialSum (n + 1) M a / besselIGeomUpperBound 1 M a ≤
      su2CharacterRatio n a := by
    unfold su2CharacterRatio
    calc
      besselIPartialSum (n + 1) M a / besselIGeomUpperBound 1 M a
          ≤ modifiedBesselI (n + 1) a / besselIGeomUpperBound 1 M a :=
            div_le_div_of_nonneg_right han_lo (lt_of_lt_of_le ha1_pos ha1_hi).le
      _ ≤ modifiedBesselI (n + 1) a / modifiedBesselI 1 a :=
            div_le_div_of_nonneg_left (modifiedBesselI_pos (n + 1) ha).le ha1_pos ha1_hi
  have hhi_rat : su2CharacterRatio n b ≤
      besselIGeomUpperBound (n + 1) M b / besselIPartialSum 1 M b := by
    unfold su2CharacterRatio
    calc
      modifiedBesselI (n + 1) b / modifiedBesselI 1 b
          ≤ besselIGeomUpperBound (n + 1) M b / modifiedBesselI 1 b :=
            div_le_div_of_nonneg_right hbn_hi (modifiedBesselI_pos 1 hb_pos).le
      _ ≤ besselIGeomUpperBound (n + 1) M b / besselIPartialSum 1 M b :=
            div_le_div_of_nonneg_left
              (le_trans (modifiedBesselI_pos (n + 1) hb_pos).le hbn_hi) hS1b_pos hb1_lo
  exact ⟨le_trans hlo_rat hlo_mono, le_trans hhi_mono hhi_rat⟩

/-! ## Section 3: Chebyshev-`U_n` Character Series, High-Spin Tail Closure, & Certified `(0, 8]` Rational Table -/

/-- **Uniform `L^∞` Bound on Chebyshev Polynomials of the Second Kind (`SU(2)` Characters)**:
For every `n : ℕ` and every `x ∈ [-1, 1]` (`x = Re Tr(U) / 2`),
`|(Polynomial.Chebyshev.U ℝ n).eval x| ≤ n + 1`. -/
theorem abs_eval_chebyshevU_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ (n : ℝ) + 1 := by
  have h1 := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le ((n : ℤ) + 1) 1 hx
  rw [Function.iterate_one, Polynomial.Chebyshev.T_derivative_eq_U,
    add_sub_cancel_right] at h1
  simp only [Polynomial.eval_mul, Polynomial.eval_intCast,
    Polynomial.Chebyshev.U_eval_one, abs_mul] at h1
  push_cast at h1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hn1_pos] at h1
  exact le_of_mul_le_mul_left h1 hn1_pos

/-- High-spin geometric decay of `su2CharacterRatio`: for every cutoff `N_star : ℕ`, shift `k : ℕ`,
and `β > 0`, `c_{(N_star + k) / 2}(β) ≤ c_{N_star / 2}(β) * (β / (2 N_star + 3))^k`. -/
theorem su2CharacterRatio_add_le_pow (N_star : ℕ) {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    su2CharacterRatio (N_star + k) β ≤
      su2CharacterRatio N_star β * (β / ((2 * N_star + 3 : ℕ) : ℝ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep_eq : su2CharacterRatio (N_star + (k + 1)) β =
          su2CharacterRatio (N_star + k) β *
            (modifiedBesselI (N_star + k + 2) β / modifiedBesselI (N_star + k + 1) β) := by
        unfold su2CharacterRatio
        have hIk : modifiedBesselI (N_star + k + 1) β ≠ 0 :=
          ne_of_gt (modifiedBesselI_pos (N_star + k + 1) hβ)
        have hI1 : modifiedBesselI 1 β ≠ 0 := ne_of_gt (modifiedBesselI_pos 1 hβ)
        rw [show N_star + (k + 1) + 1 = N_star + k + 2 by omega]
        field_simp [hIk, hI1]
      have hlin := (modifiedBesselStepRatio_lt_one_and_linear (N_star + k + 1) hβ).2.le
      have hden_le : ((2 * N_star + 3 : ℕ) : ℝ) ≤ ((2 * (N_star + k + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      have hstep_le : modifiedBesselI (N_star + k + 2) β / modifiedBesselI (N_star + k + 1) β ≤
          β / ((2 * N_star + 3 : ℕ) : ℝ) :=
        hlin.trans (div_le_div_of_nonneg_left hβ.le (by positivity) hden_le)
      rw [hstep_eq, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hstep_le
        (div_pos (modifiedBesselI_pos _ hβ) (modifiedBesselI_pos _ hβ)).le
        (mul_nonneg (su2CharacterRatio_pos N_star hβ).le (pow_nonneg (by positivity) k))

private lemma hasSum_shifted_sq_mul_geometric (A : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => ((A + 1 + (k : ℝ)) ^ 2) * q ^ (k + 1))
      (q * ((A + 1) ^ 2 / (1 - q) + 2 * (A + 1) * (q / (1 - q) ^ 2) +
        q * (1 + q) / (1 - q) ^ 3)) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hs0 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((A + 1) ^ 2)
  have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (2 * (A + 1))
  have hs2 := hasSum_sq_mul_geometric_of_norm_lt_one hnorm
  have hcomb := ((hs0.add hs1).add hs2).mul_left q
  have hfun : (fun k : ℕ => q * ((A + 1) ^ 2 * q ^ k + 2 * (A + 1) * ((k : ℝ) * q ^ k) +
      (k : ℝ) ^ 2 * q ^ k)) =
      fun k : ℕ => ((A + 1 + (k : ℝ)) ^ 2) * q ^ (k + 1) := by
    funext k; rw [pow_succ']; ring
  have hval : q * ((A + 1) ^ 2 * (1 - q)⁻¹ + 2 * (A + 1) * (q / (1 - q) ^ 2) +
      q * (1 + q) / (1 - q) ^ 3) =
      q * ((A + 1) ^ 2 / (1 - q) + 2 * (A + 1) * (q / (1 - q) ^ 2) +
        q * (1 + q) / (1 - q) ^ 3) := by
    rw [div_eq_mul_inv ((A + 1) ^ 2)]
  rwa [hfun, hval] at hcomb

/-- All-spin `L¹` character-series oscillation bound `η_m(β) = ∑_{n ≥ 1} (n + 1)² c_{n/2}(β)^m`
(indexed by `k = n - 1 ≥ 0`, so `n = k + 1` and `n + 1 = k + 2`). -/
noncomputable def convolvedCharacterL1Norm (m : ℕ) (β : ℝ) : ℝ :=
  ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 2) * (su2CharacterRatio (k + 1) β) ^ m

/-- Normalized `m`-fold character-convolved `SU(2)` plaquette weight
`w^{(m)}(β, x) = 1 + ∑_{n ≥ 1} (n + 1) c_{n/2}(β)^m U_n(x)` (`x = Re Tr(U) / 2 ∈ [-1, 1]`). -/
noncomputable def convolvedCharacterWeight (m : ℕ) (β x : ℝ) : ℝ :=
  1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (su2CharacterRatio (k + 1) β) ^ m *
    (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval x

/-- Explicit finite-sum + rational-tail upper envelope on `convolvedCharacterL1Norm m β` with spin
cutoff `N_star ≥ 1` and Bessel series truncation depth `M ≥ 1`. -/
noncomputable def convolvedCharacterL1UpperEnvelope (m N_star M : ℕ) (b : ℝ) : ℝ :=
  (∑ k ∈ Finset.range N_star,
    (((k + 2 : ℕ) : ℝ) ^ 2) *
      (besselIGeomUpperBound (k + 2) M b / besselIPartialSum 1 M b) ^ m) +
  (besselIGeomUpperBound (N_star + 1) M b / besselIPartialSum 1 M b) ^ m *
    (let q := (b / ((2 * N_star + 3 : ℕ) : ℝ)) ^ m
     let A := ((N_star + 1 : ℕ) : ℝ)
     q * ((A + 1) ^ 2 / (1 - q) + 2 * (A + 1) * (q / (1 - q) ^ 2) +
       q * (1 + q) / (1 - q) ^ 3))

theorem summable_convolvedCharacterL1Term {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℕ => (((k + 2 : ℕ) : ℝ) ^ 2) * (su2CharacterRatio (k + 1) β) ^ m) := by
  let N_star : ℕ := Nat.ceil β + 1
  have h2N : β < ((2 * N_star + 3 : ℕ) : ℝ) := by
    have hle : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have hcast : ((Nat.ceil β : ℝ)) < ((2 * N_star + 3 : ℕ) : ℝ) := by
      dsimp only [N_star]; push_cast; linarith
    exact lt_of_le_of_lt hle hcast
  let q : ℝ := (β / ((2 * N_star + 3 : ℕ) : ℝ)) ^ m
  have hq0 : 0 ≤ q := pow_nonneg (by positivity) m
  have hq1 : q < 1 := pow_lt_one₀ (by positivity)
    ((div_lt_one (by positivity)).mpr h2N) (by omega)
  have hdom_shift := (hasSum_shifted_sq_mul_geometric ((N_star + 1 : ℕ) : ℝ) hq0 hq1).summable.mul_left
    ((su2CharacterRatio N_star β) ^ m)
  rw [← summable_nat_add_iff N_star]
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (pow_nonneg (su2CharacterRatio_pos _ hβ).le m))
    (fun k => ?_) hdom_shift
  have hk_eq : k + N_star + 1 = N_star + (k + 1) := by omega
  rw [hk_eq]
  have hpow := pow_le_pow_left₀ (su2CharacterRatio_pos _ hβ).le
    (su2CharacterRatio_add_le_pow N_star hβ (k + 1)) m
  rw [mul_pow, ← pow_mul, mul_comm (k + 1) m, pow_mul] at hpow
  have hA : (((k + N_star + 2 : ℕ) : ℝ) ^ 2) =
      ((((N_star + 1 : ℕ) : ℝ) + 1 + (k : ℝ)) ^ 2) := by push_cast; ring
  rw [hA]
  nlinarith [hpow, sq_nonneg (((N_star + 1 : ℕ) : ℝ) + 1 + (k : ℝ))]

/-- **All-Spin Non-Perturbative Tail & Rational Interval Ceiling on `convolvedCharacterL1Norm`**:
For every `m ≥ 1`, `N_star ≥ 1`, `M ≥ 1`, and `b > 0` with `b < 2 N_star + 3` and
`(b / 2)² < (M + 1)(M + 2)`, every `β ∈ (0, b]` satisfies
`convolvedCharacterL1Norm m β ≤ convolvedCharacterL1UpperEnvelope m N_star M b`. -/
theorem convolvedCharacterL1Norm_le_upperEnvelope {m N_star M : ℕ}
    (hm : 1 ≤ m) (hNs : 1 ≤ N_star) (hM : 1 ≤ M)
    {β b : ℝ} (hβ0 : 0 < β) (hβb : β ≤ b)
    (hb_Ns : b < ((2 * N_star + 3 : ℕ) : ℝ))
    (hsq : (b / 2) ^ 2 < ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) :
    convolvedCharacterL1Norm m β ≤ convolvedCharacterL1UpperEnvelope m N_star M b := by
  have hb0 : 0 < b := lt_of_lt_of_le hβ0 hβb
  have hsum := summable_convolvedCharacterL1Term hm hβ0
  unfold convolvedCharacterL1Norm
  rw [← hsum.sum_add_tsum_nat_add N_star]
  have hfin_le :
      (∑ k ∈ Finset.range N_star, (((k + 2 : ℕ) : ℝ) ^ 2) * (su2CharacterRatio (k + 1) β) ^ m) ≤
      ∑ k ∈ Finset.range N_star, (((k + 2 : ℕ) : ℝ) ^ 2) *
        (besselIGeomUpperBound (k + 2) M b / besselIPartialSum 1 M b) ^ m := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hc_le := (su2CharacterRatio_mem_Icc_on_Icc (by omega : 1 ≤ k + 1) hM hβ0 hβb hsq
      β ⟨le_refl β, hβb⟩).2
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (su2CharacterRatio_pos _ hβ0).le hc_le m) (by positivity)
  let q : ℝ := (b / ((2 * N_star + 3 : ℕ) : ℝ)) ^ m
  have hq0 : 0 ≤ q := pow_nonneg (by positivity) m
  have hq1 : q < 1 := pow_lt_one₀ (by positivity)
    ((div_lt_one (by positivity)).mpr hb_Ns) (by omega)
  let A : ℝ := ((N_star + 1 : ℕ) : ℝ)
  have hNs_le : su2CharacterRatio N_star β ≤
      besselIGeomUpperBound (N_star + 1) M b / besselIPartialSum 1 M b :=
    (su2CharacterRatio_mem_Icc_on_Icc hNs hM hβ0 hβb hsq β ⟨le_refl β, hβb⟩).2
  have hdom_has := (hasSum_shifted_sq_mul_geometric A hq0 hq1).mul_left
    ((besselIGeomUpperBound (N_star + 1) M b / besselIPartialSum 1 M b) ^ m)
  have htail_sum : Summable (fun k : ℕ =>
      (((k + N_star + 2 : ℕ) : ℝ) ^ 2) * (su2CharacterRatio (k + N_star + 1) β) ^ m) :=
    hsum.comp_injective (add_left_injective N_star)
  have htail_le :
      (∑' k : ℕ, (((k + N_star + 2 : ℕ) : ℝ) ^ 2) * (su2CharacterRatio (k + N_star + 1) β) ^ m) ≤
      (besselIGeomUpperBound (N_star + 1) M b / besselIPartialSum 1 M b) ^ m *
        (q * ((A + 1) ^ 2 / (1 - q) + 2 * (A + 1) * (q / (1 - q) ^ 2) +
          q * (1 + q) / (1 - q) ^ 3)) := by
    rw [← hdom_has.tsum_eq]
    refine htail_sum.tsum_le_tsum (fun k => ?_) hdom_has.summable
    have hk1 : k + N_star + 1 = N_star + (k + 1) := by omega
    rw [hk1]
    have hstep1 := su2CharacterRatio_add_le_pow N_star hβ0 (k + 1)
    have hstep2 : su2CharacterRatio N_star β * (β / ((2 * N_star + 3 : ℕ) : ℝ)) ^ (k + 1) ≤
        (besselIGeomUpperBound (N_star + 1) M b / besselIPartialSum 1 M b) *
          (b / ((2 * N_star + 3 : ℕ) : ℝ)) ^ (k + 1) :=
      mul_le_mul hNs_le
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hβb (by positivity)) (k + 1))
        (by positivity) (le_trans (su2CharacterRatio_pos _ hβ0).le hNs_le)
    have hpow := pow_le_pow_left₀ (su2CharacterRatio_pos _ hβ0).le (hstep1.trans hstep2) m
    rw [mul_pow, ← pow_mul, mul_comm (k + 1) m, pow_mul] at hpow
    have hcoef : (((k + N_star + 2 : ℕ) : ℝ) ^ 2) = ((A + 1 + (k : ℝ)) ^ 2) := by
      dsimp only [A]; push_cast; ring
    rw [hcoef]
    nlinarith [hpow, sq_nonneg (A + 1 + (k : ℝ))]
  unfold convolvedCharacterL1UpperEnvelope
  dsimp only
  linarith

/-- **Strict Positivity & Two-Sided Oscillation Sandwich on `convolvedCharacterWeight`**:
For every `m ≥ 1`, `β > 0`, and `x ∈ [-1, 1]`,
`1 - convolvedCharacterL1Norm m β ≤ convolvedCharacterWeight m β x ≤ 1 + convolvedCharacterL1Norm m β`. -/
theorem convolvedCharacterWeight_mem_Icc {m : ℕ} (hm : 1 ≤ m) {β x : ℝ}
    (hβ : 0 < β) (hx : |x| ≤ 1) :
    1 - convolvedCharacterL1Norm m β ≤ convolvedCharacterWeight m β x ∧
      convolvedCharacterWeight m β x ≤ 1 + convolvedCharacterL1Norm m β := by
  have hdom := summable_convolvedCharacterL1Term hm hβ
  let term : ℕ → ℝ := fun k =>
    ((k + 2 : ℕ) : ℝ) * (su2CharacterRatio (k + 1) β) ^ m *
      (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval x
  have hpt : ∀ k : ℕ, ‖term k‖ ≤ (((k + 2 : ℕ) : ℝ) ^ 2) * (su2CharacterRatio (k + 1) β) ^ m := by
    intro k
    dsimp only [term]
    have hc_pos : 0 ≤ ((k + 2 : ℕ) : ℝ) * (su2CharacterRatio (k + 1) β) ^ m :=
      mul_nonneg (by positivity) (pow_nonneg (su2CharacterRatio_pos _ hβ).le m)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_pos]
    have hU := abs_eval_chebyshevU_le (k + 1) hx
    have hk2 : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hk2] at hU
    nlinarith
  have htsum_abs : |∑' k : ℕ, term k| ≤ convolvedCharacterL1Norm m β := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (hdom.of_norm_bounded hpt |> fun _ =>
      Summable.of_norm_bounded hdom fun k => by rw [norm_norm]; exact hpt k)
      |>.trans (Summable.tsum_le_tsum hpt
        (Summable.of_norm_bounded hdom fun k => by rw [norm_norm]; exact hpt k) hdom)
  rcases abs_le.mp htsum_abs with ⟨hlo, hhi⟩
  unfold convolvedCharacterWeight
  change 1 - convolvedCharacterL1Norm m β ≤ 1 + (∑' k, term k) ∧
    1 + (∑' k, term k) ≤ 1 + convolvedCharacterL1Norm m β
  exact ⟨by linarith, by linarith⟩

/-- Exact Föllmer–Dobrushin oscillation identity: for every `η ∈ (-1, 1)`,
`tanh ((1 / 2) * log ((1 + η) / (1 - η))) = η`. -/
theorem tanh_half_log_one_add_div_one_sub_eq {η : ℝ} (h0 : -1 < η) (h1 : η < 1) :
    Real.tanh ((1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η))) = η := by
  set t := (1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η))
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hexp_2t : Real.exp (2 * t) = (1 + η) / (1 - η) := by
    dsimp only [t]
    rw [show 2 * ((1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η))) =
      Real.log ((1 + η) / (1 - η)) by ring]
    exact Real.exp_log (div_pos h1p h1m)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hcosh_ne : ((Real.exp t + Real.exp (-t)) / 2) ≠ 0 :=
    ne_of_gt (by have := Real.exp_pos t; have := Real.exp_pos (-t); linarith)
  rw [div_eq_iff hcosh_ne]
  have hmul_et : ((Real.exp t - Real.exp (-t)) / 2 - η * ((Real.exp t + Real.exp (-t)) / 2)) *
      (2 * Real.exp t) = (1 - η) * Real.exp (2 * t) - (1 + η) := by
    have hprod1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod2 : Real.exp t * Real.exp t = Real.exp (2 * t) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [hprod1, hprod2]
  have hident : (1 - η) * Real.exp (2 * t) = 1 + η := by
    rw [hexp_2t, mul_div_cancel₀ _ (ne_of_gt h1m)]
  have hzero : ((Real.exp t - Real.exp (-t)) / 2 - η * ((Real.exp t + Real.exp (-t)) / 2)) *
      (2 * Real.exp t) = 0 := by linarith [hmul_et, hident]
  rcases mul_eq_zero.mp hzero with hdiff | h2et
  · linarith
  · exfalso; linarith [Real.exp_pos t, h2et]

private lemma su2CharacterRatio_one_subinterval_helper {M : ℕ} (hM : 1 ≤ M)
    {a b lo hi : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsq : (b / 2) ^ 2 < ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ))
    (hlo : lo ≤ besselIPartialSum 2 M a / besselIGeomUpperBound 1 M a)
    (hhi : besselIGeomUpperBound 2 M b / besselIPartialSum 1 M b ≤ hi) :
    ∀ β ∈ Set.Icc a b, lo ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ hi := by
  intro β hβ
  rcases su2CharacterRatio_mem_Icc_on_Icc le_rfl hM ha hab hsq β hβ with ⟨h1, h2⟩
  exact ⟨hlo.trans h1, h2.trans hhi⟩

/-- **Certified Two-Sided Rational Enclosures of `c_{1/2}(β) = I_2(β) / I_1(β)` Across the Entire
Bounded Intermediate-Coupling Regime `β ∈ (0, 8]`** (partitioned into 9 subintervals). -/
theorem su2CharacterRatio_one_rational_table_up_to_eight :
    (∀ β ∈ Set.Ioc (0 : ℝ) (1 / 2), su2CharacterRatio 1 β ≤ 124 / 1000) ∧
    (∀ β ∈ Set.Icc (1 / 2 : ℝ) (4 / 5),
      123 / 1000 ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ 195 / 1000) ∧
    (∀ β ∈ Set.Icc (4 / 5 : ℝ) 1,
      194 / 1000 ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ 241 / 1000) ∧
    (∀ β ∈ Set.Icc (1 : ℝ) (3 / 2),
      240 / 1000 ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ 345 / 1000) ∧
    (∀ β ∈ Set.Icc (3 / 2 : ℝ) 2,
      344 / 1000 ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ 434 / 1000) ∧
    (∀ β ∈ Set.Icc (2 : ℝ) 3,
      433 / 1000 ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ 568 / 1000) ∧
    (∀ β ∈ Set.Icc (3 : ℝ) 4,
      567 / 1000 ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ 659 / 1000) ∧
    (∀ β ∈ Set.Icc (4 : ℝ) 6,
      658 / 1000 ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ 763 / 1000) ∧
    (∀ β ∈ Set.Icc (6 : ℝ) 8,
      762 / 1000 ≤ su2CharacterRatio 1 β ∧ su2CharacterRatio 1 β ≤ 820 / 1000) := by
  refine ⟨?_,
    su2CharacterRatio_one_subinterval_helper (M := 3) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial]),
    su2CharacterRatio_one_subinterval_helper (M := 4) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial]),
    su2CharacterRatio_one_subinterval_helper (M := 4) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial]),
    su2CharacterRatio_one_subinterval_helper (M := 5) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial]),
    su2CharacterRatio_one_subinterval_helper (M := 6) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial]),
    su2CharacterRatio_one_subinterval_helper (M := 7) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial]),
    su2CharacterRatio_one_subinterval_helper (M := 9) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial]),
    su2CharacterRatio_one_subinterval_helper (M := 11) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm, Finset.sum_range_succ, Nat.factorial])⟩
  intro β hβ
  have h := (su2CharacterRatio_mem_Icc_on_Icc (n := 1) (M := 3) le_rfl (by decide)
    hβ.1 hβ.2 (by norm_num) β ⟨le_rfl, hβ.2⟩).2
  exact h.trans (by norm_num [besselIGeomUpperBound, besselIPartialSum, besselITerm,
    Finset.sum_range_succ, Nat.factorial])

/-- **Certified `2 × 2` (`m = 4`) Character-Convolution Oscillation Ceilings & Föllmer–Dobrushin
`14 * tanh < 1` Crossover Re-Entry Window Across `β ∈ (0, 3 / 2]`**. -/
theorem convolvedCharacter_four_reentry_bounds :
    (∀ β ∈ Set.Ioc (0 : ℝ) (4 / 5),
      convolvedCharacterL1Norm 4 β ≤ 3 / 500 ∧
      14 * Real.tanh (6 * ((1 / 2 : ℝ) *
        Real.log ((1 + convolvedCharacterL1Norm 4 β) /
          (1 - convolvedCharacterL1Norm 4 β)))) < 1) ∧
    (∀ β ∈ Set.Ioc (0 : ℝ) (3 / 2),
      convolvedCharacterL1Norm 4 β ≤ 57 / 1000 ∧
      14 * Real.tanh ((1 / 2 : ℝ) *
        Real.log ((1 + convolvedCharacterL1Norm 4 β) /
          (1 - convolvedCharacterL1Norm 4 β))) < 1) := by
  have hη_nn : ∀ β : ℝ, 0 < β → 0 ≤ convolvedCharacterL1Norm 4 β := fun β hβ =>
    tsum_nonneg fun k => mul_nonneg (by positivity)
      (pow_nonneg (su2CharacterRatio_pos _ hβ).le 4)
  refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
  · have hle : convolvedCharacterL1Norm 4 β ≤ 3 / 500 := by
      refine (convolvedCharacterL1Norm_le_upperEnvelope (N_star := 2) (M := 3)
        (by decide) (by decide) (by decide) hβ.1 hβ.2 (by norm_num) (by norm_num)).trans ?_
      norm_num [convolvedCharacterL1UpperEnvelope, besselIGeomUpperBound, besselIPartialSum,
        besselITerm, Finset.sum_range_succ, Nat.factorial]
    refine ⟨hle, ?_⟩
    set η := convolvedCharacterL1Norm 4 β
    have h0 : 0 ≤ η := hη_nn β hβ.1
    have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η)) := by
      refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
      exact (one_le_div (by linarith)).mpr (by linarith)
    have ht1 : Real.tanh (6 * ((1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η)))) ≤
        6 * Real.tanh ((1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η))) := by
      simpa using tanh_natMul_le 6 hlog_nn
    have ht2 := tanh_half_log_one_add_div_one_sub_eq (by linarith : -1 < η) (by linarith : η < 1)
    linarith
  · have hle : convolvedCharacterL1Norm 4 β ≤ 57 / 1000 := by
      refine (convolvedCharacterL1Norm_le_upperEnvelope (N_star := 3) (M := 4)
        (by decide) (by decide) (by decide) hβ.1 hβ.2 (by norm_num) (by norm_num)).trans ?_
      norm_num [convolvedCharacterL1UpperEnvelope, besselIGeomUpperBound, besselIPartialSum,
        besselITerm, Finset.sum_range_succ, Nat.factorial]
    refine ⟨hle, ?_⟩
    have ht := tanh_half_log_one_add_div_one_sub_eq
      (by linarith [hη_nn β hβ.1] : -1 < convolvedCharacterL1Norm 4 β)
      (by linarith : convolvedCharacterL1Norm 4 β < 1)
    linarith

/-! ## Section 4: Tree-Symmetric Geodesic-Ball Partition Lower Bound, Sharpened 4-Axis Peierls Tail, & Stepwise Intermediate Budget -/

private lemma continuous_re_trace_fin_two :
    Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M.trace).re) := by
  have heq : (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M.trace).re) =
      fun M => (M 0 0).re + (M 1 1).re := by
    funext M; simp [Matrix.trace_fin_two]
  rw [heq]
  have h0 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) :=
    Complex.continuous_re.comp (continuous_apply_apply 0 0)
  have h1 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) :=
    Complex.continuous_re.comp (continuous_apply_apply 1 1)
  exact h0.add h1

private lemma continuous_su2_re_trace :
    Continuous (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 => g.1.trace.re) :=
  continuous_re_trace_fin_two.comp
    (continuous_subtype_val : Continuous
      (Subtype.val : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 →
        Matrix (Fin 2) (Fin 2) ℂ))

private lemma measurableSet_su2DefectBall_local (r : ℝ) :
    MeasurableSet { Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 |
      1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 } :=
  (isClosed_le (continuous_const.sub (continuous_su2_re_trace.div_const 2))
    continuous_const).measurableSet

/-- **Cayley–Hamilton Inversion Identity on `SU(2)`**:
For every `g ∈ SU(2)`, `g + g⁻¹ = (Re Tr g) · I₂`. -/
theorem su2_matrix_add_inv_eq_re_trace_smul_one
    (g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    g.1 + (g⁻¹).1 = ((g.1.trace.re : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdet : g.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  rw [Matrix.det_fin_two] at hdet
  let adj : Matrix (Fin 2) (Fin 2) ℂ := !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0]
  have hmul_adj : g.1 * adj = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hdet | ring
  have hinv_mul : (g⁻¹).1 * g.1 = 1 := by
    change (g⁻¹ * g).1 = 1
    rw [inv_mul_cancel]; rfl
  have hinv_eq_adj : (g⁻¹).1 = adj := by
    calc
      (g⁻¹).1 = (g⁻¹).1 * (g.1 * adj) := by rw [hmul_adj, Matrix.mul_one]
      _ = ((g⁻¹).1 * g.1) * adj := (Matrix.mul_assoc _ _ _).symm
      _ = adj := by rw [hinv_mul, Matrix.one_mul]
  have hinv_eq_star : (g⁻¹).1 = star g.1 := rfl
  have hd_eq : g.1 1 1 = star (g.1 0 0) := by
    have h00 := congrFun (congrFun (hinv_eq_adj.symm.trans hinv_eq_star) 0) 0
    simpa [adj, Matrix.star_apply] using h00
  have htr_re : ((g.1.trace.re : ℂ)) = g.1 0 0 + g.1 1 1 := by
    rw [Matrix.trace_fin_two, hd_eq]
    apply Complex.ext <;> simp
  rw [hinv_eq_adj, htr_re]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [adj]; try ring)

private lemma integral_re_trace_mul_invInvariant
    (ν : Measure (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2))
    [IsFiniteMeasure ν] [Measure.IsInvInvariant ν]
    (L_mat R_mat : Matrix (Fin 2) (Fin 2) ℂ) (inv : Bool) :
    (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      ((L_mat * (if inv then (g⁻¹).1 else g.1) * R_mat).trace).re ∂ν) =
    (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      g.1.trace.re / 2 ∂ν) * ((L_mat * R_mat).trace).re := by
  let φ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 → ℝ :=
    fun g => ((L_mat * g.1 * R_mat).trace).re
  have hφ_cont : Continuous φ :=
    continuous_re_trace_fin_two.comp
      ((continuous_const.mul (continuous_subtype_val : Continuous
        (Subtype.val : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 →
          Matrix (Fin 2) (Fin 2) ℂ))).mul continuous_const)
  have hφ_int : Integrable φ ν :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ_inv_int : Integrable (fun g => φ g⁻¹) ν :=
    (hφ_cont.comp continuous_inv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinv_eq : (∫ g, φ g⁻¹ ∂ν) = ∫ g, φ g ∂ν := integral_inv_eq_self φ ν
  have hsum_pt : ∀ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      φ g + φ g⁻¹ = (g.1.trace.re) * ((L_mat * R_mat).trace).re := fun g => by
    have h1 : L_mat * g.1 * R_mat + L_mat * (g⁻¹).1 * R_mat =
        ((g.1.trace.re : ℂ)) • (L_mat * R_mat) := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, su2_matrix_add_inv_eq_re_trace_smul_one g,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M.trace).re) h1
    simpa [φ, Matrix.trace_add, Matrix.trace_smul] using h2
  have h2int : 2 * (∫ g, φ g ∂ν) = (∫ g, g.1.trace.re ∂ν) * ((L_mat * R_mat).trace).re := by
    calc
      2 * (∫ g, φ g ∂ν) = (∫ g, φ g ∂ν) + (∫ g, φ g⁻¹ ∂ν) := by linarith [hinv_eq]
      _ = ∫ g, (φ g + φ g⁻¹) ∂ν := (integral_add hφ_int hφ_inv_int).symm
      _ = ∫ g, (g.1.trace.re) * ((L_mat * R_mat).trace).re ∂ν := by simp_rw [hsum_pt]
      _ = (∫ g, g.1.trace.re ∂ν) * ((L_mat * R_mat).trace).re := integral_mul_const _ _
  have hφ_res : (∫ g, φ g ∂ν) = (∫ g, g.1.trace.re / 2 ∂ν) * ((L_mat * R_mat).trace).re := by
    rw [integral_div]; linarith [h2int]
  cases inv with
  | false => exact hφ_res
  | true => change (∫ g, φ g⁻¹ ∂ν) = _; rw [hinv_eq, hφ_res]

/-- Elementary Jensen inequality `exp (∫ f dμ) ≤ ∫ exp (f) dμ` on any probability space,
proved directly from `1 + y ≤ exp y` without external convexity imports. -/
theorem exp_integral_le_integral_exp_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hexp : Integrable (fun ω => Real.exp (f ω)) μ) :
    Real.exp (∫ ω, f ω ∂μ) ≤ ∫ ω, Real.exp (f ω) ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have hsub : Integrable (fun ω => f ω - m) μ := hf.sub (integrable_const m)
  have hpt : ∀ ω : Ω, 1 + (f ω - m) ≤ Real.exp (-m) * Real.exp (f ω) := fun ω => by
    have h1 := Real.add_one_le_exp (f ω - m)
    have h2 : Real.exp (f ω - m) = Real.exp (-m) * Real.exp (f ω) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have h1sub : Integrable (fun ω => 1 + (f ω - m)) μ := (integrable_const 1).add hsub
  have hint := integral_mono h1sub (hexp.const_mul (Real.exp (-m))) hpt
  have hlhs_val : (∫ ω, (1 + (f ω - m)) ∂μ) = 1 := by
    rw [integral_add (integrable_const 1) hsub,
      integral_sub hf (integrable_const m), integral_const, integral_const]
    simp [m, Measure.real, measure_univ]
  rw [hlhs_val, integral_const_mul] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (Real.exp_pos m).le
  have hcancel : Real.exp m * (Real.exp (-m) * ∫ ω, Real.exp (f ω) ∂μ) =
      ∫ ω, Real.exp (f ω) ∂μ := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  simpa [m, hcancel] using hmul

private lemma isInvInvariant_restrict_su2DefectBall (r : ℝ) :
    Measure.IsInvInvariant
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).restrict
        { Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 |
          1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 }) := by
  let S : Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    { Ξ | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 }
  have hS_meas : MeasurableSet S := measurableSet_su2DefectBall_local r
  have hS_pre : Inv.inv ⁻¹' S = S := by
    ext Ξ
    change (1 - ((Ξ⁻¹).1.trace.re) / 2 ≤ 2 * r ^ 2) ↔ (1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2)
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.re_trace_sun_inv]
  refine ⟨?_⟩
  ext A hA
  change Measure.map Inv.inv ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).restrict S) A =
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).restrict S A
  rw [Measure.map_apply measurable_inv hA, Measure.restrict_apply (measurable_inv hA),
    Measure.restrict_apply hA]
  have hpre : Inv.inv ⁻¹' A ∩ S = Inv.inv ⁻¹' (A ∩ S) := by rw [Set.preimage_inter, hS_pre]
  rw [hpre, ← Measure.map_apply measurable_inv (hA.inter hS_meas)]
  change (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).inv (A ∩ S) = _
  rw [Measure.inv_eq_self]

private def eqCoord {ι : Type*} (i₀ i : ι) : Prop := i = i₀

private instance instDecidablePredEqCoord {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    DecidablePred (eqCoord i₀) :=
  fun i => inferInstanceAs (Decidable (i = i₀))

private instance instUniqueSubtypeEqCoord {ι : Type*} (i₀ : ι) :
    Unique (Subtype (eqCoord i₀)) where
  default := ⟨i₀, rfl⟩
  uniq := fun ⟨_, hi⟩ => Subtype.ext hi

private lemma integral_pi_split_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)) [IsFiniteMeasure ν]
    (i₀ : ι)
    {F : (ι → _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ} (hF : Continuous F) :
    (∫ u, F u ∂(Measure.pi fun _ : ι => ν)) =
      ∫ u_rest : { i : ι // ¬eqCoord i₀ i } → _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
        (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
          F (fun i => if h : eqCoord i₀ i then g else u_rest ⟨i, h⟩) ∂ν)
        ∂(Measure.pi fun _ : { i : ι // ¬eqCoord i₀ i } => ν) := by
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : ι => ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)) (eqCoord i₀)
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : ι => ν)
      ((Measure.pi fun _ : Subtype (eqCoord i₀) => ν).prod
        (Measure.pi fun _ : { i : ι // ¬eqCoord i₀ i } => ν)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) (eqCoord i₀)
  let eU : (Subtype (eqCoord i₀) → ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)) ≃ᵐ
      ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    MeasurableEquiv.piUnique
      (fun _ : Subtype (eqCoord i₀) => ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2))
  have hmpU : MeasurePreserving eU (Measure.pi fun _ : Subtype (eqCoord i₀) => ν) ν :=
    measurePreserving_piUnique (fun _ : Subtype (eqCoord i₀) => ν)
  let eTot := e1.trans (eU.prodCongr (MeasurableEquiv.refl _))
  have hmpTot : MeasurePreserving eTot (Measure.pi fun _ : ι => ν)
      (ν.prod (Measure.pi fun _ : { i : ι // ¬eqCoord i₀ i } => ν)) :=
    (hmpU.prod (MeasurePreserving.id _)).comp hmp1
  have hsymm_eq : (fun p : ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
      ({ i : ι // ¬eqCoord i₀ i } → ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)) =>
        eTot.symm p) =
      fun p i => if h : eqCoord i₀ i then p.1 else p.2 ⟨i, h⟩ := by
    funext ⟨g, u_rest⟩ i
    change e1.symm (eU.symm g, u_rest) i = _
    by_cases hi : eqCoord i₀ i
    · simp only [hi, ↓reduceDIte]
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
        (fun _ : ι => ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2))
        (eqCoord i₀) (eU.symm g, u_rest) hi]
      rfl
    · simp only [hi, ↓reduceDIte]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
        (fun _ : ι => ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2))
        (eqCoord i₀) (eU.symm g, u_rest) hi
  have hcont_symm : Continuous (fun p : ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
      ({ i : ι // ¬eqCoord i₀ i } → ↥(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)) =>
        eTot.symm p) := by
    rw [hsymm_eq]
    refine continuous_pi fun i => ?_
    by_cases hi : eqCoord i₀ i
    · simp only [hi, ↓reduceDIte]; exact continuous_fst
    · simp only [hi, ↓reduceDIte]
      exact (continuous_apply (⟨i, hi⟩ : { j : ι // ¬eqCoord i₀ j })).comp continuous_snd
  have hint_prod : Integrable (fun p => F (eTot.symm p))
      (ν.prod (Measure.pi fun _ : { i : ι // ¬eqCoord i₀ i } => ν)) :=
    (hF.comp hcont_symm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hmpTot.symm.integral_comp' F, MeasureTheory.integral_prod _ hint_prod,
    MeasureTheory.integral_integral_swap hint_prod]
  simp_rw [hsymm_eq]

private lemma prod_four_ge_one_sub_eight_sq {r c₁ c₂ c₃ c₄ : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (h1 : 1 - 2 * r ^ 2 ≤ c₁ ∧ c₁ ≤ 1) (h2 : 1 - 2 * r ^ 2 ≤ c₂ ∧ c₂ ≤ 1)
    (h3 : 1 - 2 * r ^ 2 ≤ c₃ ∧ c₃ ≤ 1) (h4 : 1 - 2 * r ^ 2 ≤ c₄ ∧ c₄ ≤ 1) :
    1 - 8 * r ^ 2 ≤ c₁ * c₂ * c₃ * c₄ := by
  by_cases hhalf : 2 * r ^ 2 ≤ 1
  · have hlo : 0 ≤ 1 - 2 * r ^ 2 := by linarith
    have hp12 : (1 - 2 * r ^ 2) ^ 2 ≤ c₁ * c₂ := by
      rw [sq]; exact mul_le_mul h1.1 h2.1 hlo (hlo.trans h1.1)
    have hp34 : (1 - 2 * r ^ 2) ^ 2 ≤ c₃ * c₄ := by
      rw [sq]; exact mul_le_mul h3.1 h4.1 hlo (hlo.trans h3.1)
    have hp1234 : (1 - 2 * r ^ 2) ^ 4 ≤ (c₁ * c₂) * (c₃ * c₄) := by
      rw [show (1 - 2 * r ^ 2) ^ 4 = ((1 - 2 * r ^ 2) ^ 2) * ((1 - 2 * r ^ 2) ^ 2) by ring]
      exact mul_le_mul hp12 hp34 (sq_nonneg _) ((sq_nonneg _).trans hp12)
    have hpoly : 1 - 8 * r ^ 2 ≤ (1 - 2 * r ^ 2) ^ 4 := by
      have hdiff : (1 - 2 * r ^ 2) ^ 4 - (1 - 8 * r ^ 2) =
          4 * r ^ 4 * (4 * (1 - r ^ 2) ^ 2 + 2) := by ring
      nlinarith [hdiff, sq_nonneg (r ^ 2), sq_nonneg (1 - r ^ 2)]
    linarith
  · have hr_gt : 1 < 2 * r ^ 2 := lt_of_not_ge hhalf
    have h1m_ge : -1 ≤ 1 - 2 * r ^ 2 := by nlinarith [hr₀, hr₁]
    have ha1 : |c₁| ≤ 1 := abs_le.mpr ⟨h1m_ge.trans h1.1, h1.2⟩
    have ha2 : |c₂| ≤ 1 := abs_le.mpr ⟨h1m_ge.trans h2.1, h2.2⟩
    have ha3 : |c₃| ≤ 1 := abs_le.mpr ⟨h1m_ge.trans h3.1, h3.2⟩
    have ha4 : |c₄| ≤ 1 := abs_le.mpr ⟨h1m_ge.trans h4.1, h4.2⟩
    have habs_prod : |c₁ * c₂ * c₃ * c₄| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul]
      have h12 : |c₁| * |c₂| ≤ 1 := by nlinarith [abs_nonneg c₁, abs_nonneg c₂]
      have h123 : |c₁| * |c₂| * |c₃| ≤ 1 := by
        nlinarith [abs_nonneg c₃, mul_nonneg (abs_nonneg c₁) (abs_nonneg c₂)]
      nlinarith [abs_nonneg c₄,
        mul_nonneg (mul_nonneg (abs_nonneg c₁) (abs_nonneg c₂)) (abs_nonneg c₃)]
    linarith [(abs_le.mp habs_prod).1]

private noncomputable def forestLinkMat {L : Fin 4 → ℕ}
    (T : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L))
    (uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
    (e : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L) (inv : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (if inv then (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC e)⁻¹
   else _root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC e).1

private lemma continuous_forestLinkMat {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (T : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L))
    (e : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L) (inv : Bool) :
    Continuous (fun uC => forestLinkMat T uC e inv) := by
  have hemb : Continuous (fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC e) :=
    (continuous_apply e).comp
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_forestChordEmbed (N := 2) T)
  unfold forestLinkMat
  cases inv with
  | false =>
      exact (continuous_subtype_val : Continuous
        (Subtype.val : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 →
          Matrix (Fin 2) (Fin 2) ℂ)).comp hemb
  | true =>
      exact (continuous_subtype_val : Continuous
        (Subtype.val : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 →
          Matrix (Fin 2) (Fin 2) ℂ)).comp (continuous_inv.comp hemb)

private lemma forestLinkMat_indep_of_ne {L : Fin 4 → ℕ}
    (T : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L))
    {e e₀ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L} (hne : e ≠ e₀)
    (inv : Bool) (he₀ : e₀ ∉ T)
    (uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
    (g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    forestLinkMat T (Function.update uC ⟨e₀, he₀⟩ g) e inv = forestLinkMat T uC e inv := by
  unfold forestLinkMat
  have hfe : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T
      (Function.update uC ⟨e₀, he₀⟩ g) e =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC e := by
    by_cases he : e ∈ T
    · rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_mem _ _ he,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_mem _ _ he]
    · rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_notMem _ _ he,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_notMem _ _ he]
      have hne_sub : (⟨e, he⟩ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T) ≠
          ⟨e₀, he₀⟩ := fun h => hne (congrArg Subtype.val h)
      exact Function.update_of_ne hne_sub g uC
  rw [hfe]

private lemma integral_pi_re_trace_forestLink_factor {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (T : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L))
    (ν : Measure (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2))
    [IsFiniteMeasure ν] [Measure.IsInvInvariant ν]
    (hV : ν.real Set.univ ≠ 0)
    (e₀ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L) (inv : Bool)
    (L_fn R_fn : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hL_cont : Continuous L_fn) (hR_cont : Continuous R_fn)
    (hL_ind : ∀ (he₀ : e₀ ∉ T) uC g, L_fn (Function.update uC ⟨e₀, he₀⟩ g) = L_fn uC)
    (hR_ind : ∀ (he₀ : e₀ ∉ T) uC g, R_fn (Function.update uC ⟨e₀, he₀⟩ g) = R_fn uC) :
    (∫ uC, ((L_fn uC * forestLinkMat T uC e₀ inv * R_fn uC).trace).re
      ∂(Measure.pi fun _ => ν)) =
    (if e₀ ∈ T then 1 else (∫ g, g.1.trace.re / 2 ∂ν) / (ν.real Set.univ)) *
      (∫ uC, ((L_fn uC * R_fn uC).trace).re ∂(Measure.pi fun _ => ν)) := by
  by_cases he₀ : e₀ ∈ T
  · simp only [he₀, ↓reduceIte, one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun uC => ?_)
    dsimp only
    have h1 : forestLinkMat T uC e₀ inv = 1 := by
      unfold forestLinkMat
      rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_mem _ _ he₀]
      cases inv <;> simp
    rw [h1, Matrix.mul_one]
  · simp only [he₀, ↓reduceIte]
    let i₀ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T := ⟨e₀, he₀⟩
    have hΦ_cont : Continuous (fun uC =>
        ((L_fn uC * forestLinkMat T uC e₀ inv * R_fn uC).trace).re) :=
      continuous_re_trace_fin_two.comp
        ((hL_cont.mul (continuous_forestLinkMat T e₀ inv)).mul hR_cont)
    have hΨ_cont : Continuous (fun uC => ((L_fn uC * R_fn uC).trace).re) :=
      continuous_re_trace_fin_two.comp (hL_cont.mul hR_cont)
    rw [integral_pi_split_coord ν i₀ hΦ_cont, integral_pi_split_coord ν i₀ hΨ_cont,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_rest => ?_)
    dsimp only
    let u₀ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 :=
      fun ec => if h : eqCoord i₀ ec then 1 else u_rest ⟨ec, h⟩
    have hupd : ∀ g, (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩) =
        Function.update u₀ i₀ g := fun g => by
      funext ec; by_cases h : ec = i₀
      · have he : eqCoord i₀ ec := h; subst h; simp [Function.update, he]
      · have hne : ¬eqCoord i₀ ec := h; simp [Function.update, u₀, h, hne]
    have hlhs : (∫ g, ((L_fn (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩) *
        forestLinkMat T (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩) e₀ inv *
        R_fn (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩)).trace).re ∂ν) =
        (∫ g, g.1.trace.re / 2 ∂ν) * ((L_fn u₀ * R_fn u₀).trace).re := by
      have hc : (fun g => ((L_fn (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩) *
          forestLinkMat T (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩) e₀ inv *
          R_fn (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩)).trace).re) =
          fun g => ((L_fn u₀ * (if inv then (g⁻¹).1 else g.1) * R_fn u₀).trace).re := by
        funext g; rw [hupd g, hL_ind he₀ u₀ g, hR_ind he₀ u₀ g]
        unfold forestLinkMat
        rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_notMem _ _ he₀]
        change ((L_fn u₀ * (if inv then (Function.update u₀ i₀ g i₀)⁻¹ else
          Function.update u₀ i₀ g i₀).1 * R_fn u₀).trace).re = _
        rw [Function.update_self]; cases inv <;> rfl
      rw [hc]; exact integral_re_trace_mul_invInvariant ν (L_fn u₀) (R_fn u₀) inv
    have hrhs : (∫ g, ((L_fn (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩) *
        R_fn (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩)).trace).re ∂ν) =
        (ν.real Set.univ) * ((L_fn u₀ * R_fn u₀).trace).re := by
      have hc : (fun g => ((L_fn (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩) *
          R_fn (fun ec => if h : eqCoord i₀ ec then g else u_rest ⟨ec, h⟩)).trace).re) =
          fun _ => ((L_fn u₀ * R_fn u₀).trace).re := by
        funext g; rw [hupd g, hL_ind he₀ u₀ g, hR_ind he₀ u₀ g]
      rw [hc, integral_const, smul_eq_mul]
    rw [hlhs, hrhs]; field_simp [hV]

private lemma shiftSite_ne_self_of_two_le {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL2 : ∀ α : Fin 4, 2 ≤ L α) (x : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)
    (α : Fin 4) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x α ≠ x := by
  intro heq
  have h1 : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x α) α = x α :=
    congrFun heq α
  simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite,
    Function.update_self] at h1
  have hone_zero : (1 : ZMod (L α)) = 0 := by
    have := congrArg (fun z => z - x α) h1
    simpa using this
  have : Fact (1 < L α) := ⟨by have := hL2 α; omega⟩
  exact one_ne_zero hone_zero

private lemma integral_pi_four_forestLinks_factor {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (T : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L))
    (ν : Measure (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2))
    [IsFiniteMeasure ν] [Measure.IsInvInvariant ν] (hV : ν.real Set.univ ≠ 0)
    (e₁ e₂ e₃ e₄ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L)
    (h21 : e₂ ≠ e₁) (h31 : e₃ ≠ e₁) (h41 : e₄ ≠ e₁)
    (h32 : e₃ ≠ e₂) (h42 : e₄ ≠ e₂) (h43 : e₄ ≠ e₃) :
    let cf := fun e : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L =>
      if e ∈ T then (1 : ℝ) else (∫ g, g.1.trace.re / 2 ∂ν) / (ν.real Set.univ)
    (∫ uC, ((forestLinkMat T uC e₁ false * (forestLinkMat T uC e₂ false *
        (forestLinkMat T uC e₃ true * forestLinkMat T uC e₄ true))).trace).re
      ∂(Measure.pi fun _ => ν)) =
      2 * (cf e₁ * cf e₂ * cf e₃ * cf e₄) *
        (Measure.pi fun _ :
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν).real Set.univ := by
  intro cf
  have hs1 := integral_pi_re_trace_forestLink_factor T ν hV e₁ false (fun _ => 1)
    (fun uC => forestLinkMat T uC e₂ false *
      (forestLinkMat T uC e₃ true * forestLinkMat T uC e₄ true))
    continuous_const ((continuous_forestLinkMat T e₂ false).mul
      ((continuous_forestLinkMat T e₃ true).mul (continuous_forestLinkMat T e₄ true)))
    (fun _ _ _ => rfl) (fun he₁ uC g => by
      rw [forestLinkMat_indep_of_ne T h21 false he₁,
        forestLinkMat_indep_of_ne T h31 true he₁, forestLinkMat_indep_of_ne T h41 true he₁])
  have hs2 := integral_pi_re_trace_forestLink_factor T ν hV e₂ false (fun _ => 1)
    (fun uC => forestLinkMat T uC e₃ true * forestLinkMat T uC e₄ true)
    continuous_const
    ((continuous_forestLinkMat T e₃ true).mul (continuous_forestLinkMat T e₄ true))
    (fun _ _ _ => rfl) (fun he₂ uC g => by
      rw [forestLinkMat_indep_of_ne T h32 true he₂, forestLinkMat_indep_of_ne T h42 true he₂])
  have hs3 := integral_pi_re_trace_forestLink_factor T ν hV e₃ true (fun _ => 1)
    (fun uC => forestLinkMat T uC e₄ true)
    continuous_const (continuous_forestLinkMat T e₄ true)
    (fun _ _ _ => rfl) (fun he₃ uC g => forestLinkMat_indep_of_ne T h43 true he₃ uC g)
  have hs4 := integral_pi_re_trace_forestLink_factor T ν hV e₄ true (fun _ => 1)
    (fun _ => 1) continuous_const continuous_const (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  simp only [Matrix.one_mul, Matrix.mul_one] at hs1 hs2 hs3 hs4
  have hconst_tr : (∫ _uC, ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re
      ∂(Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν)) =
      2 * (Measure.pi fun _ :
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν).real Set.univ := by
    have htr2 : ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 2 := by simp
    rw [htr2, integral_const, smul_eq_mul, mul_comm]
  dsimp only [cf]
  rw [hs1, hs2, hs3, hs4, hconst_tr]
  ring

private lemma integral_pi_plaquetteTrace_forestChordEmbed {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    (T : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L))
    (ν : Measure (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2))
    [IsFiniteMeasure ν] [Measure.IsInvInvariant ν]
    (hV : ν.real Set.univ ≠ 0)
    (p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) :
    ∃ c₁ c₂ c₃ c₄ : ℝ,
      (∀ c ∈ ([c₁, c₂, c₃, c₄] : List ℝ),
        c = 1 ∨ c = (∫ g, g.1.trace.re / 2 ∂ν) / (ν.real Set.univ)) ∧
      (∫ uC, ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) p).1.trace).re
        ∂(Measure.pi fun _ => ν)) =
        2 * (c₁ * c₂ * c₃ * c₄) * (Measure.pi fun _ :
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν).real Set.univ := by
  rcases p with ⟨⟨x, ⟨μ, ν_ax⟩⟩, hμν⟩
  have hne_ax : μ ≠ ν_ax := ne_of_lt hμν
  let e₁ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L := (x, μ)
  let e₂ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L :=
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ, ν_ax)
  let e₃ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L :=
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x ν_ax, μ)
  let e₄ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L := (x, ν_ax)
  have h21 : e₂ ≠ e₁ := fun h => hne_ax.symm (congrArg Prod.snd h)
  have h31 : e₃ ≠ e₁ := fun h => shiftSite_ne_self_of_two_le hL2 x ν_ax (congrArg Prod.fst h)
  have h41 : e₄ ≠ e₁ := fun h => hne_ax.symm (congrArg Prod.snd h)
  have h32 : e₃ ≠ e₂ := fun h => hne_ax (congrArg Prod.snd h)
  have h42 : e₄ ≠ e₂ := fun h => shiftSite_ne_self_of_two_le hL2 x μ (congrArg Prod.fst h.symm)
  have h43 : e₄ ≠ e₃ := fun h => hne_ax.symm (congrArg Prod.snd h)
  let cf := fun e : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L =>
    if e ∈ T then (1 : ℝ) else (∫ g, g.1.trace.re / 2 ∂ν) / (ν.real Set.univ)
  refine ⟨cf e₁, cf e₂, cf e₃, cf e₄, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      { dsimp only [cf]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl] }
  · have hhol_eq : ∀ uC,
        ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)
          ⟨(x, (μ, ν_ax)), hμν⟩).1.trace).re =
        ((forestLinkMat T uC e₁ false * (forestLinkMat T uC e₂ false *
          (forestLinkMat T uC e₃ true * forestLinkMat T uC e₄ true))).trace).re := fun uC => by
      unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy forestLinkMat
      dsimp only [e₁, e₂, e₃, e₄]
      simp [Matrix.mul_assoc]
    simp_rw [hhol_eq]
    exact integral_pi_four_forestLinks_factor T ν hV e₁ e₂ e₃ e₄ h21 h31 h41 h32 h42 h43

private lemma card_plaquette4D_local (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) =
      6 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) := by
  let e : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L ≃
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L ×
        { μν : Fin 4 × Fin 4 // μν.1 < μν.2 } :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have h6 : Fintype.card { μν : Fin 4 × Fin 4 // μν.1 < μν.2 } = 6 := by decide
  rw [Fintype.card_congr e, Fintype.card_prod, h6, mul_comm]

private lemma card_chordLinkSub_maximalAxialCombTree_local
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L)) =
      3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1 := by
  let T := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L
  have hsite_pos : 0 < Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  have hlink : Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L) =
      4 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hcompl : Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T) =
      Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L) -
        Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.ForestLinkSub T) :=
    Fintype.card_subtype_compl (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.InForest T)
  have heq : Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.ForestLinkSub T) =
      T.card := by
    convert Fintype.card_coe T; rfl
  rw [hcompl, hlink, heq,
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.card_maximalAxialCombTree L]
  omega

private lemma defectBall_mean_trace_mem {r : ℝ} (hr₀ : 0 < r) (hr_lt1 : r < 1) :
    let B : Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
      { Ξ | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 }
    let ν := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).restrict B
    (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3 ≤ ν.real Set.univ ∧
    0 < ν.real Set.univ ∧
    1 - 2 * r ^ 2 ≤ (∫ g, g.1.trace.re / 2 ∂ν) / (ν.real Set.univ) ∧
    (∫ g, g.1.trace.re / 2 ∂ν) / (ν.real Set.univ) ≤ 1 := by
  intro B ν
  have hB_meas : MeasurableSet B := measurableSet_su2DefectBall_local r
  have hV_lo : (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3 ≤ ν.real Set.univ := by
    have hV_eq : ν.real Set.univ =
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).real B := by
      simp [ν, Measure.real]
    rw [hV_eq]
    exact (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar_two_defectBall_bounds
      hr₀.le hr_lt1.le).1
  have hV_pos : 0 < ν.real Set.univ := by
    have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    exact lt_of_lt_of_le (by positivity) hV_lo
  have hf_int : Integrable (fun g => g.1.trace.re / 2) ν :=
    (continuous_su2_re_trace.div_const 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlo_int : (1 - 2 * r ^ 2) * ν.real Set.univ ≤ ∫ g, g.1.trace.re / 2 ∂ν := by
    have h1 : (1 - 2 * r ^ 2) * ν.real Set.univ = ∫ _g, (1 - 2 * r ^ 2) ∂ν := by
      rw [integral_const, smul_eq_mul, mul_comm]
    rw [h1]
    exact integral_mono_ae (integrable_const _) hf_int ((ae_restrict_mem hB_meas).mono fun g hg => by
      change 1 - g.1.trace.re / 2 ≤ 2 * r ^ 2 at hg; linarith)
  have hhi_int : (∫ g, g.1.trace.re / 2 ∂ν) ≤ 1 * ν.real Set.univ := by
    have h1 : 1 * ν.real Set.univ = ∫ _g, (1 : ℝ) ∂ν := by
      rw [integral_const, smul_eq_mul, mul_comm]
    rw [h1]
    refine integral_mono hf_int (integrable_const 1) fun g => ?_
    have hd_nn := _root_.TruthMines.Core.unitary_hsNormSq_sub_one_eq_two_mul_defect
      (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
    have hhs_nn : 0 ≤ _root_.TruthMines.Core.hsNormSq (g.1 - 1) :=
      _root_.TruthMines.Core.hsNormSq_nonneg _
    push_cast at hd_nn; linarith
  exact ⟨hV_lo, hV_pos, (le_div_iff₀ hV_pos).mpr hlo_int, (div_le_iff₀ hV_pos).mpr hhi_int⟩

private lemma continuous_plaquetteTrace_forestChord {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (T : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L))
    (p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) :
    Continuous (fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) p).1.trace.re) /
          (2 : ℝ)) := by
  rcases p with ⟨⟨x, ⟨μ, ν_ax⟩⟩, hμν⟩
  have hhol_eq : (fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)
        ⟨(x, (μ, ν_ax)), hμν⟩).1) =
      fun uC => forestLinkMat T uC (x, μ) false *
        (forestLinkMat T uC (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ, ν_ax) false *
          (forestLinkMat T uC (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x ν_ax, μ) true *
            forestLinkMat T uC (x, ν_ax) true)) := by
    funext uC
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy forestLinkMat
    simp [Matrix.mul_assoc]
  have hhol_c : Continuous (fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)
        ⟨(x, (μ, ν_ax)), hμν⟩).1) := by
    rw [hhol_eq]
    exact (continuous_forestLinkMat T _ false).mul
      ((continuous_forestLinkMat T _ false).mul
        ((continuous_forestLinkMat T _ true).mul (continuous_forestLinkMat T _ true)))
  exact (continuous_re_trace_fin_two.comp hhol_c).div_const 2

private lemma wilsonAction_integral_treeSymmetricBall_le
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr_lt1 : r < 1) :
    let T := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L
    let B : Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
      { Ξ | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 }
    let ν := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).restrict B
    let μ_pi := Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν
    (∫ uC, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) ∂μ_pi) ≤
      (48 * β * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) *
        r ^ 2) * μ_pi.real Set.univ := by
  intro T B ν μ_pi
  have : Measure.IsInvInvariant ν := isInvInvariant_restrict_su2DefectBall r
  obtain ⟨_, hV_pos, hratio_lo, hratio_hi⟩ := defectBall_mean_trace_mem hr₀ hr_lt1
  have hW_pos : 0 < μ_pi.real Set.univ := by
    unfold Measure.real; dsimp only [μ_pi]
    rw [Measure.pi_univ, Finset.prod_const, ENNReal.toReal_pow]
    exact pow_pos hV_pos _
  have hplaq_le : ∀ p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L,
      (∫ uC, (1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) p).1.trace.re) /
          (2 : ℝ)) ∂μ_pi) ≤ (8 * r ^ 2) * μ_pi.real Set.univ := fun p => by
    obtain ⟨c₁, c₂, c₃, c₄, hcmem, hceq⟩ :=
      integral_pi_plaquetteTrace_forestChordEmbed hL2 T ν (ne_of_gt hV_pos) p
    have hbd : ∀ c ∈ ([c₁, c₂, c₃, c₄] : List ℝ), 1 - 2 * r ^ 2 ≤ c ∧ c ≤ 1 := fun c hc => by
      rcases hcmem c hc with rfl | rfl
      · exact ⟨by nlinarith, le_rfl⟩
      · exact ⟨hratio_lo, hratio_hi⟩
    have hc_prod := prod_four_ge_one_sub_eight_sq hr₀.le hr_lt1.le
      (hbd c₁ (List.mem_cons_self ..))
      (hbd c₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (hbd c₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (hbd c₄ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    have htr_int : Integrable _ μ_pi :=
      (continuous_plaquetteTrace_forestChord T p).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 1) htr_int, integral_const, smul_eq_mul, mul_one,
      integral_div, hceq]
    nlinarith [hc_prod, hW_pos]
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction
  rw [integral_const_mul]
  have hsum : (∫ uC, (∑ p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L,
      (1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) p).1.trace.re) /
        ((2 : ℕ) : ℝ))) ∂μ_pi) ≤
      ∑ _p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L,
        ((8 * r ^ 2) * μ_pi.real Set.univ) := by
    rw [integral_finsetSum]
    · exact Finset.sum_le_sum fun p _ => by simpa using hplaq_le p
    · intro p _
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      simp only [h2]
      exact (continuous_const.sub (continuous_plaquetteTrace_forestChord T p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hcard : (∑ _p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L,
      ((8 * r ^ 2) * μ_pi.real Set.univ)) =
      48 * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) *
        r ^ 2 * μ_pi.real Set.univ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_plaquette4D_local L]
    push_cast; ring
  have hm := mul_le_mul_of_nonneg_left (hsum.trans (le_of_eq hcard)) hβ
  linarith

private lemma continuous_neg_wilsonAction_forestChord {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (T : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Link4D L)) (β : ℝ) :
    Continuous (fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)) := by
  have hB_c := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_boltzmannWeight 1).comp
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_forestChordEmbed (N := 2) T)
  have heq : (fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)) =
      fun uC => β * Real.log
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight 1
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)) := by
    funext uC
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction
    rw [Real.log_exp]; ring
  rw [heq]
  exact continuous_const.mul (Continuous.log hB_c fun _ =>
    ne_of_gt (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight_pos 1 _))

private lemma boltzmannIntegral_pi_restrict_le_partitionFunction {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (B : Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)) (β : ℝ) :
    let T := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L
    let ν := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).restrict B
    (∫ uC, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)
      ∂(Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν)) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
  intro T ν
  rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_eq_chordHaar_integral 2 L
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.isRankedForest_maximalAxialCombTree L) β]
  have hpi_eq : (Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν) =
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.chordHaar 2 T).restrict
        (Set.univ.pi fun _ => B) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.restrict_apply (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
    have hinter : (Set.univ.pi s) ∩ (Set.univ.pi fun _ => B) =
        Set.univ.pi (fun i => s i ∩ B) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_univ_pi]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.chordHaar
    rw [hinter, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ => (Measure.restrict_apply (hs i)).symm
  rw [hpi_eq]
  exact setIntegral_le_integral
    (((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_boltzmannWeight β).comp
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_forestChordEmbed (N := 2) T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun _ =>
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight_pos β _).le)

/-- **Sharpened Tree-Symmetric Geodesic-Ball Partition Function Lower Bound (`48 β r²` vs `192 β r²`)**:
On any 4D periodic torus `L` with side lengths `L α ≥ 2`, fixing the `|Site4D L| - 1` links of
`maximalAxialCombTree L` to `1` and averaging independently over the inversion-symmetric geodesic
defect ball `{ Ξ ∈ SU(2) | 1 - Re Tr(Ξ) / 2 ≤ 2 r² }` (`0 < r ≤ 1`) on the `3 |Site4D L| + 1`
surviving chords via Cayley–Hamilton cancellation `Ξ + Ξ⁻¹ = (Re Tr Ξ) I₂` and Jensen convexity of
`exp` cuts `#1123`/`#1141`'s `192 β |Site4D L| r²` exponent by `4×` down to `48 β |Site4D L| r²`:
`exp (- 48 β |Site4D L| r²) * ((16 / (3 π)) * √(1 - r²) * r³) ^ (3 |Site4D L| + 1) ≤
  partitionFunction 2 L β`. -/
theorem su2_partitionFunction_ge_of_treeSymmetricBall
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    Real.exp (- (48 * β * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) * r ^ 2)) *
        ((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3) ^
          (3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    rw [one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_mul, zero_pow (Nat.succ_ne_zero _),
      mul_zero]
    exact (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_pos 2 L β).le
  have hr_lt1 : r < 1 := lt_of_le_of_ne hr₁ hr_eq1
  let T := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L
  let B : Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    { Ξ | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 }
  let ν := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).restrict B
  let μ_pi := Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν
  obtain ⟨hV_lo, hV_pos, _, _⟩ := defectBall_mean_trace_mem hr₀ hr_lt1
  have hW_pi : μ_pi.real Set.univ = (ν.real Set.univ) ^
      (3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1) := by
    unfold Measure.real; dsimp only [μ_pi]
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ,
      card_chordLinkSub_maximalAxialCombTree_local L, ENNReal.toReal_pow]
  have hW_pos : 0 < μ_pi.real Set.univ := by rw [hW_pi]; exact pow_pos hV_pos _
  let P_Ω := ((μ_pi Set.univ)⁻¹) • μ_pi
  have hμ_ne0 : μ_pi Set.univ ≠ 0 := fun h0 => (ne_of_gt hW_pos) (by simp [Measure.real, h0])
  have : IsProbabilityMeasure P_Ω := ⟨by
    dsimp only [P_Ω]
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_ne0 (measure_ne_top μ_pi _)]⟩
  have hact_cont := continuous_neg_wilsonAction_forestChord T β
  have hjensen := exp_integral_le_integral_exp_prob P_Ω
    (hact_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hact_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hact_le := wilsonAction_integral_treeSymmetricBall_le hL2 hβ hr₀ hr_lt1
  have hmean_ge : - (48 * β * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) * r ^ 2) ≤
      ∫ uC, (- _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)) ∂P_Ω := by
    dsimp only [P_Ω]; rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, integral_neg]
    change _ ≤ (μ_pi.real Set.univ)⁻¹ * (- ∫ uC, _ ∂μ_pi)
    rw [le_inv_mul_iff₀ hW_pos]; linarith
  have hexp_le : Real.exp (- (48 * β *
      (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) * r ^ 2)) *
      μ_pi.real Set.univ ≤ ∫ uC,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) ∂μ_pi := by
    have h1 := (Real.exp_le_exp.mpr hmean_ge).trans hjensen
    dsimp only [P_Ω] at h1; rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h1
    have hm := (le_inv_mul_iff₀ hW_pos).mp h1
    rwa [mul_comm (μ_pi.real Set.univ)] at hm
  refine le_trans ?_ (hexp_le.trans (boltzmannIntegral_pi_restrict_le_partitionFunction B β))
  rw [hW_pi]
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV_lo _) (Real.exp_pos _).le

private lemma su2_partitionFunction_inv_pow_le_treeSymmetric
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {k : ℕ} (hk : k ≤ Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)) :
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ^ k ≤
      ((((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) *
        (Real.exp (48 * β * r ^ 2) *
          (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^ 3) ^ k) ^
        (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)) := by
  let V := Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)
  let c : ℝ := (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le_one : c ≤ 1 := by
    have hlow := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar_two_defectBall_bounds
      hr₀.le hr₁.le).1
    have huniv : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).real
        { Ξ | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 } ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans (by simp [Measure.real, measure_univ])
    exact hlow.trans huniv
  have h1_le_cinv : 1 ≤ c⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le_one
  have hZ_ge := su2_partitionFunction_ge_of_treeSymmetricBall L hL2 hβ hr₀ hr₁.le
  have hlow_pos : 0 < Real.exp (- (48 * β * (V : ℝ) * r ^ 2)) * c ^ (3 * V + 1) :=
    mul_pos (Real.exp_pos _) (pow_pos hc_pos _)
  have hinv_le : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ≤
      Real.exp (48 * β * (V : ℝ) * r ^ 2) * (c⁻¹) ^ (3 * V + 1) := by
    refine (inv_anti₀ hlow_pos hZ_ge).trans (le_of_eq ?_)
    rw [mul_inv, Real.exp_neg, inv_inv, inv_pow]
  have hk_pow : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ^ k ≤
      (Real.exp (48 * β * (V : ℝ) * r ^ 2)) ^ k * (c⁻¹) ^ ((3 * V + 1) * k) := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_pos 2 L β).le)
      hinv_le k).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]
  refine hk_pow.trans ?_
  have hexp_eq : (Real.exp (48 * β * (V : ℝ) * r ^ 2)) ^ k =
      ((Real.exp (48 * β * r ^ 2)) ^ k) ^ V := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; ring
  have hcinv_le : (c⁻¹) ^ ((3 * V + 1) * k) ≤ ((c⁻¹) * ((c⁻¹) ^ 3) ^ k) ^ V := by
    have hpow_eq : ((c⁻¹) * ((c⁻¹) ^ 3) ^ k) ^ V = (c⁻¹) ^ ((1 + 3 * k) * V) := by
      rw [← pow_mul, ← pow_succ', ← pow_mul]; congr 1; ring
    rw [hpow_eq]
    exact pow_le_pow_right₀ h1_le_cinv (by nlinarith [hk])
  refine (mul_le_mul_of_nonneg_left hcinv_le (by positivity)).trans (le_of_eq ?_)
  rw [hexp_eq, ← mul_pow]
  congr 1
  rw [mul_pow]; ring

/-- **Sharpened Volume-Independent 4D `SU(2)` Oriented-Plaquette Peierls Tail Bound
(`48 r²` + `(c⁻¹)³` Per-Site Decay Rate)**:
On any even periodic 4D torus `L` (`∀ α, Even (L α)` and `∀ ρ, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ`), for every
`β ≥ 0`, `r ∈ (0, 1)`, `δ : ℝ`, and site subset `S : Finset (Site4D L)`, combining
`wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le` with
`su2_partitionFunction_ge_of_treeSymmetricBall` improves `#1141` simultaneously from `192 r²` to
`48 r²` AND from `((c⁻¹)⁴)^|S|` to `(c⁻¹) * ((c⁻¹)³)^|S|`:
`(wilsonMeasure 2 L β).real { U | ∀ x ∈ S, δ ≤ 1 - Re Tr U_{x,(μ,ν)} / 2 } ≤
  (c⁻¹) * (exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3) ^ S.card`. -/
theorem su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le_treeSymmetric
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (μ ν : Fin 4) (hμν : μ < ν)
    (heven : ∀ α : Fin 4, Even (L α))
    (hperp : ∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (δ : ℝ) (S : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)) :
    let c : ℝ := (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U
            ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } ≤
      c⁻¹ * (Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3) ^ S.card := by
  intro c
  let V := Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)
  have hV_ne : V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by
    rcases heven α with ⟨m, hm⟩
    have hne : L α ≠ 0 := NeZero.ne (L α)
    omega
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hRHS_nn : 0 ≤ c⁻¹ * (Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3) ^ S.card := by
    dsimp only [c]; positivity
  refine le_of_pow_le_pow_left₀ hV_ne hRHS_nn ?_
  have hchess :
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U
            ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 }) ^ V ≤
        (Real.exp (- (β * δ))) ^ (V * S.card) *
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ^ S.card := by
    have hraw :=
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le
        (by decide : 1 ≤ 2) L μ ν hμν heven hperp hβ δ S
    simpa only [Nat.cast_ofNat] using hraw
  have hZ := su2_partitionFunction_inv_pow_le_treeSymmetric L hL2 hβ hr₀ hr₁
    (Finset.card_le_univ S)
  refine hchess.trans ((mul_le_mul_of_nonneg_left hZ (by positivity)).trans (le_of_eq ?_))
  have hf1 : (Real.exp (- (β * δ))) ^ (V * S.card) = ((Real.exp (- (β * δ))) ^ S.card) ^ V := by
    rw [mul_comm V S.card, pow_mul]
  rw [hf1, ← mul_pow]
  congr 1
  have hbase : Real.exp (- (β * δ)) * (Real.exp (48 * β * r ^ 2) * (c⁻¹) ^ 3) =
      Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3 := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  calc
    (Real.exp (- (β * δ))) ^ S.card * (c⁻¹ * (Real.exp (48 * β * r ^ 2) * (c⁻¹) ^ 3) ^ S.card) =
        c⁻¹ * ((Real.exp (- (β * δ)) * (Real.exp (48 * β * r ^ 2) * (c⁻¹) ^ 3)) ^ S.card) := by
      rw [mul_pow]; ring
    _ = c⁻¹ * (Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3) ^ S.card := by rw [hbase]

/-- **Sharpened Volume-Independent 4D `SU(2)` Multi-Orientation Contour Peierls Tail Bound**:
On any periodic 4D torus `L` whose four side lengths are all even and at least `4`, for every
`β ≥ 0`, `r ∈ (0, 1)`, `δ : ℝ`, arbitrary plaquette contour `P : Finset (Plaquette4D L)`, and
`k : ℕ` with `6 * k ≤ P.card + 5` (so automatically `k ≤ |Site4D L|`),
`(wilsonMeasure 2 L β).real { U | ∀ p ∈ P, δ ≤ 1 - Re Tr U_p / 2 } ≤
  c⁻¹ * (exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3) ^ k`. -/
theorem su2_wilsonMeasure_forall_plaquetteDefect_ge_le_treeSymmetric
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, Even (L α))
    (hL4 : ∀ α : Fin 4, 4 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (δ : ℝ) (P : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L))
    {k : ℕ} (hk : 6 * k ≤ P.card + 5) :
    let c : ℝ := (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L | ∀ p ∈ P,
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 } ≤
      c⁻¹ * (Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3) ^ k := by
  intro c
  let V := Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)
  have hV_ne : V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => le_trans (by decide) (hL4 α)
  have hk_le_V : k ≤ V := by
    have hP_le : P.card ≤ 6 * V := by
      calc P.card ≤ Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) :=
            Finset.card_le_univ P
        _ = 6 * V := card_plaquette4D_local L
    omega
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hRHS_nn : 0 ≤ c⁻¹ * (Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3) ^ k := by
    dsimp only [c]; positivity
  refine le_of_pow_le_pow_left₀ hV_ne hRHS_nn ?_
  have hchess :
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L | ∀ p ∈ P,
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 }) ^ V ≤
        (Real.exp (- (β * δ))) ^ (V * k) *
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ^ k := by
    have hraw :=
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure_forall_plaquetteDefect_ge_pow_le
        (by decide : 1 ≤ 2) L heven hL4 hβ δ P hk
    simpa only [Nat.cast_ofNat] using hraw
  have hZ := su2_partitionFunction_inv_pow_le_treeSymmetric L hL2 hβ hr₀ hr₁ hk_le_V
  refine hchess.trans ((mul_le_mul_of_nonneg_left hZ (by positivity)).trans (le_of_eq ?_))
  have hf1 : (Real.exp (- (β * δ))) ^ (V * k) = ((Real.exp (- (β * δ))) ^ k) ^ V := by
    rw [mul_comm V k, pow_mul]
  rw [hf1, ← mul_pow]
  congr 1
  have hbase : Real.exp (- (β * δ)) * (Real.exp (48 * β * r ^ 2) * (c⁻¹) ^ 3) =
      Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3 := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  calc
    (Real.exp (- (β * δ))) ^ k * (c⁻¹ * (Real.exp (48 * β * r ^ 2) * (c⁻¹) ^ 3) ^ k) =
        c⁻¹ * ((Real.exp (- (β * δ)) * (Real.exp (48 * β * r ^ 2) * (c⁻¹) ^ 3)) ^ k) := by
      rw [mul_pow]; ring
    _ = c⁻¹ * (Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ 3) ^ k := by rw [hbase]

/-- **Exact `(3 + 1 / |Site4D L|)`-Exponent Single-Plaquette 4D `SU(2)` Peierls Tail Bound**:
Retaining the exact `3 |Site4D L| + 1` chord count via `Real.rpow` eliminates `#1141`'s artificial
extra `c⁻¹` factor on single plaquettes (saving an extra `> 4000×` at `L = [14]⁴`), proving
`(wilsonMeasure 2 L β).real { U | δ ≤ 1 - Re Tr U_p / 2 } ≤
  exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ (3 + 1 / |Site4D L|)`
(already `< 1` for `δ = 2` at `β = 13.5` on `L = [14]⁴`, vs `β > 22.8` in `#1141`). -/
theorem su2_wilsonMeasure_singlePlaquetteDefect_ge_rpow_le_treeSymmetric
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L)
    (heven : ∀ α : Fin 4, Even (L α))
    (hperp : ∀ ρ : Fin 4, ρ ≠ p.1.2.1 → ρ ≠ p.1.2.2 → 4 ≤ L ρ)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (δ : ℝ) :
    let c : ℝ := (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3
    let V : ℕ := Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 } ≤
      Real.exp (- (β * (δ - 48 * r ^ 2))) * (c⁻¹) ^ ((3 : ℝ) + 1 / (V : ℝ)) := by
  intro c V; rcases p with ⟨⟨x₀, ⟨μ, ν⟩⟩, hμν⟩
  have hV_pos_nat : 0 < V := Fintype.card_pos_iff.mpr ⟨0⟩
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV_pos_nat
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by
    rcases heven α with ⟨m, hm⟩; have := NeZero.ne (L α); omega
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  refine le_of_pow_le_pow_left₀ hV_pos_nat.ne'
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hcinv_pos.le _)) ?_
  have hset : { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
      δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U
        ⟨(x₀, (μ, ν)), hμν⟩).1.trace.re) / 2 } =
      { U | ∀ x ∈ ({x₀} : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)),
        δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U
          ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } := by ext U; simp
  rw [hset]
  have hchess : ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
      { U | ∀ x ∈ ({x₀} : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)),
        δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U
          ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 }) ^ V ≤
      (Real.exp (- (β * δ))) ^ V *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ := by
    simpa only [Nat.cast_ofNat, Finset.card_singleton, mul_one, pow_one] using
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le
        (by decide : 1 ≤ 2) L μ ν hμν heven hperp hβ δ {x₀}
  have hZ_ge := su2_partitionFunction_ge_of_treeSymmetricBall L hL2 hβ hr₀ hr₁.le
  have hinv_le : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ≤
      Real.exp (48 * β * (V : ℝ) * r ^ 2) * (c⁻¹) ^ (3 * V + 1) :=
    (inv_anti₀ (mul_pos (Real.exp_pos _) (pow_pos hc_pos _)) hZ_ge).trans
      (le_of_eq (by rw [mul_inv, Real.exp_neg, inv_inv, inv_pow]))
  refine hchess.trans ((mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans (le_of_eq ?_))
  rw [mul_pow, ← Real.rpow_natCast (c⁻¹ ^ ((3 : ℝ) + 1 / (V : ℝ))) V, ← Real.rpow_mul hcinv_pos.le]
  have hexp_mul : ((3 : ℝ) + 1 / (V : ℝ)) * (V : ℝ) = ((3 * V + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hV_pos.ne']
  rw [hexp_mul, Real.rpow_natCast, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← mul_assoc,
    ← Real.exp_add]
  congr 2; ring

/-- **Certified Base-`14` Stepwise Intermediate-to-IR Total Rényi-2 Defect Budget (`≤ 1 / 100`)**:
At base scale `b₀ = 14 = 2 * 7`, for **every** IR re-entry coupling `β_IR ∈ (0, 1 / 2]` and
**every** number of balanced-tube UV-to-IR octaves `K : ℕ`:
1. The strong-coupling Bessel IR defect budget `16 * 14⁴ * (5 * I₂(β_IR) / I₁(β_IR))^(4 * 14)` is
   at most `1 / 100000` (`modifiedBesselRatio_su2_le_on_one_half_base14`),
2. The all-octave circumference-`2^m * 14` wrapping sum with per-link decay `q_wrap ≤ 1 / 4` is at
   most `23 / 10000` (`sum_stepwiseWrapping_base14_quarter_le`), and
3. Whenever the total non-perturbative large-field Peierls excision remainder across all `K`
   octaves satisfies
   `∑_{m < K} (- log(1 - η_half m) - (1 / 2) log(1 - η_iso m)) ≤ 19 / 2500` (`= 0.0076`),
   the total `K`-octave stepwise Rényi-2 defect ceiling is **at most `1 / 100` (`= 0.01`)**
   uniformly across all `K : ℕ`. -/
theorem stepwiseTelescoping_base14_total_budget_le_one_hundredth
    {β_IR : ℝ} (hβ₀ : 0 < β_IR) (hβ₁ : β_IR ≤ 1 / 2) (K : ℕ)
    {a_IR : ℝ}
    (ha_IR : a_IR ≤ 16 * (14 : ℝ) ^ 4 * (5 * (modifiedBesselI2 β_IR / modifiedBesselI1 β_IR)) ^ (4 * 14))
    (ε_wrap η_half η_iso : ℕ → ℝ)
    (hwrap : ∀ m < K, ε_wrap m ≤ (1 / 4 : ℝ) ^ (2 ^ m * 14))
    (hpeierls :
      (∑ m ∈ Finset.range K, (- Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) ≤
        19 / 2500) :
    a_IR + ∑ m ∈ Finset.range K,
      (16 * ((2 ^ m * (2 * 7) : ℕ) : ℝ) ^ 4 * ε_wrap m -
        Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m)) ≤ 1 / 100 := by
  have hIR_wrap := (modifiedBesselRatio_su2_le_on_one_half_base14 hβ₀ hβ₁ K).2.2
  have hwrap_sum :
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * (2 * 7) : ℕ) : ℝ) ^ 4 * ε_wrap m) ≤
        ∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hmK : m < K := Finset.mem_range.mp hm
    have h14 : (2 ^ m * (2 * 7) : ℕ) = 2 ^ m * 14 := by ring
    rw [h14]
    exact mul_le_mul_of_nonneg_left (hwrap m hmK) (by positivity)
  have hsplit :
      (∑ m ∈ Finset.range K,
        (16 * ((2 ^ m * (2 * 7) : ℕ) : ℝ) ^ 4 * ε_wrap m -
          Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) =
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * (2 * 7) : ℕ) : ℝ) ^ 4 * ε_wrap m) +
        (∑ m ∈ Finset.range K, (- Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsplit]
  linarith


/-! ## Section 5: Gibbs–Bogoliubov–Feynman Single-Link Bessel-Variational `SU(2)` Partition Lower Bound & `2×` UV-Threshold Sharpening -/

/-- All-`α > 0`, all-`n : ℕ` Riccati upper bound on `SU2WilsonBessel.adjacentRatio n α`,
derived directly from `#1148`'s `angularMoment_variance_identity`,
`angularMoment_sq_add_succ`, and `angularMoment_first_recurrence`. -/
theorem su2Wilson_adjacentRatio_lt_riccati (n : ℕ) {α : ℝ} (hα : 0 < α) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio n α <
      (Real.sqrt ((2 * (n : ℝ) + 1) ^ 2 + 4 * α ^ 2) - (2 * (n : ℝ) + 1)) / (2 * α) := by
  let AW := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularWeight
  let AM := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment
  let s := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio n α
  have hs_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio_pos n hα
  have hm0 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment_zero_pos n α
  have hp : 0 < ∫ θ in (0 : ℝ)..Real.pi, AW n α θ * (Real.cos θ - s) ^ 2 := by
    have hc : Continuous (fun θ => AW n α θ * (Real.cos θ - s) ^ 2) :=
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.continuous_angularWeight n α).mul
        ((Real.continuous_cos.sub continuous_const).pow 2)
    refine intervalIntegral.integral_pos Real.pi_pos hc.continuousOn
      (fun θ _ => mul_nonneg
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularWeight_nonneg n α θ)
        (sq_nonneg _))
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simpa [AW, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularWeight,
      Real.sin_pi_div_two, Real.cos_pi_div_two] using sq_pos_of_pos hs_pos
  rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment_variance_identity] at hp
  have hsq := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment_sq_add_succ n α
  have hrec := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment_first_recurrence n α
  have hm1 : AM n 1 α = s * AM n 0 α := by
    dsimp only [s, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio]
    exact (div_mul_cancel₀ _ hm0.ne').symm
  have hm1_next : AM (n + 1) 0 α = ((2 * (n : ℝ) + 1) / α) * (s * AM n 0 α) := by
    have h1 : α * AM (n + 1) 0 α = (2 * (n : ℝ) + 1) * (s * AM n 0 α) := by
      rw [← hm1]; exact hrec.symm
    field_simp [hα.ne']; linarith [h1]
  have hquad : s ^ 2 + ((2 * (n : ℝ) + 1) / α) * s < 1 := by
    have heq : AM n 2 α - 2 * s * AM n 1 α + s ^ 2 * AM n 0 α =
        AM n 0 α * (1 - ((2 * (n : ℝ) + 1) / α) * s - s ^ 2) := by
      have h2 : AM n 2 α = AM n 0 α - AM (n + 1) 0 α := by linarith [hsq]
      rw [h2, hm1_next, hm1]; ring
    rw [heq] at hp
    linarith [(mul_pos_iff_of_pos_left hm0).mp hp]
  let D := Real.sqrt ((2 * (n : ℝ) + 1) ^ 2 + 4 * α ^ 2)
  have hcomp : (2 * α * s + (2 * (n : ℝ) + 1)) ^ 2 < D ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hm := mul_lt_mul_of_pos_left hquad (show 0 < 4 * α ^ 2 by positivity)
    have hc : 4 * α ^ 2 * (s ^ 2 + (2 * (n : ℝ) + 1) / α * s) =
        4 * α ^ 2 * s ^ 2 + 4 * α * (2 * (n : ℝ) + 1) * s := by field_simp [hα.ne']
    nlinarith [hm, hc]
  have habs := sq_lt_sq.mp hcomp
  rw [abs_of_pos (by positivity), abs_of_pos (Real.sqrt_pos.mpr (by positivity))] at habs
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith)

/-- **Closed-Form Two-Sided Riccati Sandwich on `c₁(α) = SU2WilsonBessel.wilsonNormalizedCoeff 1 α`**:
For every `α > 0`,
`1 - 3 / (2 α) < (√(1 + 4 α²) - 3) / (2 α) < c₁(α) < (√(9 + 4 α²) - 3) / (2 α)`. -/
theorem wilsonNormalizedCoeff_one_riccati_sandwich {α : ℝ} (hα : 0 < α) :
    1 - 3 / (2 * α) < (Real.sqrt (1 + 4 * α ^ 2) - 3) / (2 * α) ∧
    (Real.sqrt (1 + 4 * α ^ 2) - 3) / (2 * α) <
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α ∧
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α <
      (Real.sqrt (9 + 4 * α ^ 2) - 3) / (2 * α) := by
  have hc_eq :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio 1 α := by
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff_eq_normalizedRatio 1 hα.le]
    simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.normalizedRatio]
  have h1 : 1 - 3 / (2 * α) < (Real.sqrt (1 + 4 * α ^ 2) - 3) / (2 * α) := by
    have hgt : 2 * α < Real.sqrt (1 + 4 * α ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * α)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    rw [show 1 - 3 / (2 * α) = (2 * α - 3) / (2 * α) by field_simp [hα.ne']]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hhi : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio 1 α <
      (Real.sqrt (9 + 4 * α ^ 2) - 3) / (2 * α) := by
    have h1' := su2Wilson_adjacentRatio_lt_riccati 1 hα
    norm_num at h1'
    exact h1'
  have hr0_lt : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio 0 α <
      2 * α / (1 + Real.sqrt (1 + 4 * α ^ 2)) := by
    have h0 := su2Wilson_adjacentRatio_lt_riccati 0 hα
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow] at h0
    have hrat : (Real.sqrt (1 + 4 * α ^ 2) - 1) / (2 * α) =
        2 * α / (1 + Real.sqrt (1 + 4 * α ^ 2)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * α ^ 2 by positivity)]
    rwa [← hrat]
  have hcf := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio_eq_cf 0 (β := α)
  simp only [zero_add, Nat.cast_one, mul_one] at hcf
  rw [hcf] at hr0_lt
  have hr1_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio_pos 1 hα
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hr0_lt
  have hlo : (Real.sqrt (1 + 4 * α ^ 2) - 3) / (2 * α) <
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio 1 α :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hr0_lt, hα])
  rw [hc_eq]; exact ⟨h1, hlo, hhi⟩

private lemma wilsonCharacterCoeff_zero_eq_angularMoment (α : ℝ) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α =
      (2 / Real.pi) * Real.exp (-α) *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment 1 0 α := by
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff
  have hf : Continuous (fun x : ℝ => Real.exp (-α * (1 - x))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have heq : (fun U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α U *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 0 U) =
      fun U => Real.exp (-α * (1 -
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace U)) := by
    funext U
    simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel]
  rw [heq, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.integral_halfTrace_sunHaar _ hf]
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularWeight
  rw [mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [show -α * (1 - Real.cos θ) = -α + α * Real.cos θ by ring, Real.exp_add]
  simp; ring

/-- Strict monotonicity of `α ↦ α³ * (SU2WilsonBessel.wilsonCharacterCoeff 0 α)²` across `(0, ∞)`. -/
theorem strictMonoOn_cubed_mul_wilsonCharacterCoeff_zero_sq :
    StrictMonoOn (fun α : ℝ =>
      α ^ 3 * (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α) ^ 2)
      (Set.Ioi 0) := by
  let Z₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0
  let AM := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment
  have hZ_deriv : ∀ α : ℝ, HasDerivAt Z₁
      ((2 / Real.pi) * Real.exp (-α) * (AM 1 1 α - AM 1 0 α)) α := fun α => by
    have heq : Z₁ = fun t => ((2 / Real.pi) * Real.exp (-t)) * AM 1 0 t :=
      funext wilsonCharacterCoeff_zero_eq_angularMoment
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => (2 / Real.pi) * Real.exp (-t))
        ((2 / Real.pi) * (- Real.exp (-α))) α := by
      simpa using ((hasDerivAt_id' α).neg.exp).const_mul (2 / Real.pi)
    have h2 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.hasDerivAt_angularMoment 1 0 α
    convert h1.mul h2 using 1; ring
  have hG_deriv : ∀ α : ℝ, HasDerivAt (fun t => t ^ 3 * (Z₁ t) ^ 2)
      (3 * α ^ 2 * (Z₁ α) ^ 2 +
        α ^ 3 * (2 * Z₁ α * ((2 / Real.pi) * Real.exp (-α) * (AM 1 1 α - AM 1 0 α)))) α := fun α => by
    have hp3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * α ^ 2) α := by
      simpa using hasDerivAt_pow 3 α
    have hsq : HasDerivAt (fun t : ℝ => (Z₁ t) ^ 2)
        (2 * Z₁ α * ((2 / Real.pi) * Real.exp (-α) * (AM 1 1 α - AM 1 0 α))) α := by
      convert (hZ_deriv α).pow 2 using 1; ring
    convert hp3.mul hsq using 1
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    ((continuous_iff_continuousAt.mpr fun α => (hG_deriv α).continuousAt).continuousOn) ?_
  intro α hα_int
  have hα : 0 < α := Set.mem_Ioi.mp (interior_subset hα_int)
  rw [(hG_deriv α).deriv]
  have hZ_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0 hα
  have hc_eq : AM 1 1 α - AM 1 0 α =
      - (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α) *
        AM 1 0 α := by
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff_eq_normalizedRatio 1 hα.le]
    simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.normalizedRatio,
      Finset.range_one, Finset.prod_singleton, zero_add,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio]
    have hm0 := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment_zero_pos 1 α).ne'
    field_simp [hm0]; ring
  have hrew : (2 / Real.pi) * Real.exp (-α) * (AM 1 1 α - AM 1 0 α) =
      - (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α) * Z₁ α := by
    dsimp only [Z₁]
    rw [hc_eq, wilsonCharacterCoeff_zero_eq_angularMoment α]; ring
  rw [hrew]
  have hsand := (wilsonNormalizedCoeff_one_riccati_sandwich hα).1.trans
    (wilsonNormalizedCoeff_one_riccati_sandwich hα).2.1
  have h2a : 2 * α * (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α) < 3 :=
    (lt_div_iff₀' (by positivity)).mp (by linarith)
  have hfac : 3 * α ^ 2 * (Z₁ α) ^ 2 +
      α ^ 3 * (2 * Z₁ α * (- (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α) * Z₁ α)) =
      α ^ 2 * (Z₁ α) ^ 2 *
        (3 - 2 * α * (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α)) := by
    ring
  rw [hfac]
  exact mul_pos (mul_pos (sq_pos_of_pos hα) (sq_pos_of_pos hZ_pos)) (by linarith)

private lemma one_sub_add_sq_sub_cube_le_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_refl 0
  have hg2 : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) := fun t ht => by
    let g₂ := fun s : ℝ => (1 - s + s ^ 2 / 2) - Real.exp (-s)
    have hd₂ : ∀ s : ℝ, HasDerivAt g₂ (-1 + s + Real.exp (-s)) s := fun s => by
      have hp1 : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
      have hp2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * s ^ 1 / 2) s :=
        (hasDerivAt_pow 2 s).div_const 2
      have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (- Real.exp (-s)) s := by
        simpa using (hasDerivAt_id' s).neg.exp
      convert (hp1.add hp2).sub he using 1; ring
    have hmono : MonotoneOn g₂ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuous_iff_continuousAt.mpr fun s => (hd₂ s).continuousAt).continuousOn)
        (fun s _ => (hd₂ s).differentiableAt.differentiableWithinAt)
        (fun s _ => by rw [(hd₂ s).deriv]; linarith [Real.add_one_le_exp (-s)])
    have hle := hmono h0_mem ht ht
    dsimp only [g₂] at hle; norm_num at hle; linarith
  let g₃ := fun s : ℝ => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hd₃ : ∀ s : ℝ, HasDerivAt g₃ ((1 - s + s ^ 2 / 2) - Real.exp (-s)) s := fun s => by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (- Real.exp (-s)) s := by
      simpa using (hasDerivAt_id' s).neg.exp
    have hp1 : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
    have hp2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * s ^ 1 / 2) s :=
      (hasDerivAt_pow 2 s).div_const 2
    have hp3 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * s ^ 2 / 6) s :=
      (hasDerivAt_pow 3 s).div_const 6
    convert he.sub ((hp1.add hp2).sub hp3) using 1; ring
  have hmono₃ : MonotoneOn g₃ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_iff_continuousAt.mpr fun s => (hd₃ s).continuousAt).continuousOn)
      (fun s _ => (hd₃ s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd₃ s).deriv]; exact hg2 s (interior_subset hs))
  have hle := hmono₃ h0_mem hy hy
  dsimp only [g₃] at hle; norm_num at hle; linarith

private lemma spinCharacter_poly3_identity
    (U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    (1 / 3 : ℝ) *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 0 U *
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 0 U) +
      (7 / 24 : ℝ) *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 1 U *
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 0 U) +
      (1 / 48 : ℝ) *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 3 U *
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 0 U) =
    1 - (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace U) +
      (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace U) ^ 2 / 2 -
      (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace U) ^ 3 / 6 := by
  let χ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter
  let htr := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace
  have h0 : χ 0 U = 1 :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_zero U
  have h1 : χ 1 U = 2 * htr U := by
    dsimp only [χ, htr]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_one]
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace; ring
  have h3 : χ 3 U = 8 * (htr U) ^ 3 - 4 * htr U := by
    dsimp only [χ]; unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter
    have hp : Polynomial.Chebyshev.U ℝ (3 : ℤ) = 8 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
      rw [show (3 : ℤ) = 1 + 2 by norm_num, Polynomial.Chebyshev.U_add_two,
        show (1 + 1 : ℤ) = 0 + 2 by norm_num, Polynomial.Chebyshev.U_add_two]
      simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one]; ring
    change (Polynomial.Chebyshev.U ℝ (3 : ℤ)).eval (htr U) = _
    rw [hp]; simp
  change (1 / 3 : ℝ) * (χ 0 U * χ 0 U) + (7 / 24 : ℝ) * (χ 1 U * χ 0 U) +
    (1 / 48 : ℝ) * (χ 3 U * χ 0 U) =
    1 - (1 - htr U) + (1 - htr U) ^ 2 / 2 - (1 - htr U) ^ 3 / 6
  rw [h0, h1, h3]; ring

private lemma wilsonCharacterCoeff_zero_one_ge_one_third :
    (1 / 3 : ℝ) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 1 := by
  let χ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter
  let htr := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace
  have hc (m : ℕ) : Continuous (fun U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      χ m U * χ 0 U) :=
    (((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.continuous_halfTrace).mul
      ((Polynomial.Chebyshev.U ℝ (0 : ℤ)).continuous.comp
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.continuous_halfTrace))
  have hi (m : ℕ) : Integrable (fun U => χ m U * χ 0 U)
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2) :=
    (hc m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h01 : Integrable
      (fun U => (1 / 3 : ℝ) * (χ 0 U * χ 0 U) + (7 / 24 : ℝ) * (χ 1 U * χ 0 U))
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2) :=
    (hi 0 |>.const_mul _).add (hi 1 |>.const_mul _)
  have hint_poly : (∫ U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      (1 - (1 - htr U) + (1 - htr U) ^ 2 / 2 - (1 - htr U) ^ 3 / 6)
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) = 1 / 3 := by
    dsimp only [htr]
    simp_rw [← spinCharacter_poly3_identity]
    dsimp only [χ] at h01 hi
    rw [integral_add h01 (hi 3 |>.const_mul _),
      integral_add (hi 0 |>.const_mul _) (hi 1 |>.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.integral_spinCharacter_mul 0 0,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.integral_spinCharacter_mul 1 0,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.integral_spinCharacter_mul 3 0]
    norm_num
  rw [← hint_poly]
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff
  have hp_cont : Continuous (fun U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      1 - (1 - htr U) + (1 - htr U) ^ 2 / 2 - (1 - htr U) ^ 3 / 6) := by
    dsimp only [htr]
    simp_rw [← spinCharacter_poly3_identity]
    dsimp only [χ] at hc
    exact (((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))).add
      (continuous_const.mul (hc 3)))
  have hw_cont : Continuous (fun U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel 1 U *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 0 U) := by
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.continuous_halfTrace))).mul
      ((Polynomial.Chebyshev.U ℝ (0 : ℤ)).continuous.comp
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.continuous_halfTrace)
  refine integral_mono
    (hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun U => ?_
  have hd_nn := _root_.TruthMines.Core.unitary_hsNormSq_sub_one_eq_two_mul_defect
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  have hhs_nn := _root_.TruthMines.Core.hsNormSq_nonneg (U.1 - 1)
  push_cast at hd_nn
  have hy_nn : 0 ≤ 1 - htr U := by
    dsimp only [htr]
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace; linarith
  simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel,
    htr, neg_mul, one_mul] using one_sub_add_sq_sub_cube_le_exp_neg hy_nn

/-- Elementary rational lower bound `1 / 3 ≤ wilsonCharacterCoeff 0 1` and global Weyl scaling
`1 / (9 * α³) ≤ (wilsonCharacterCoeff 0 α)²` for all `α ≥ 1`. -/
theorem wilsonCharacterCoeff_zero_sq_ge_inv_nine_cubed {α : ℝ} (hα : 1 ≤ α) :
    (1 / 3 : ℝ) ≤ _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 1 ∧
    1 / (9 * α ^ 3) ≤
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α) ^ 2 := by
  have hZ1_ge := wilsonCharacterCoeff_zero_one_ge_one_third
  refine ⟨hZ1_ge, ?_⟩
  have hmono :
      (1 : ℝ) ^ 3 *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 1) ^ 2 ≤
      α ^ 3 *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α) ^ 2 :=
    strictMonoOn_cubed_mul_wilsonCharacterCoeff_zero_sq.monotoneOn
      (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) hα
  have h1_ge : (1 / 9 : ℝ) ≤ (1 : ℝ) ^ 3 *
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 1) ^ 2 := by
    rw [one_pow, one_mul]; nlinarith [hZ1_ge]
  have hle := h1_ge.trans hmono
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hle]

/-- Normalized single-link Bessel-tilted probability measure on `SUN 2` with tilt parameter `α`. -/
noncomputable def besselTiltLinkProb (α : ℝ) :
    Measure (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
  (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).withDensity fun g =>
    ENNReal.ofReal
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)

/-- Single-link Gibbs–Bogoliubov–Feynman Bessel entropy factor
`Z₁(α) * exp(α * (1 - c₁(α))) = exp(- D_KL(besselTiltLinkProb α ‖ sunHaar 2))`. -/
noncomputable def besselTiltEntropyFactor (α : ℝ) : ℝ :=
  _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α *
    Real.exp (α * (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α))

private lemma continuous_besselTiltDensity (α : ℝ) :
    Continuous (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α) := by
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel
  exact (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.continuous_halfTrace))).div_const _

private lemma besselTiltDensity_pos {α : ℝ} (hα : 0 < α)
    (g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    0 < _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α := by
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel
  exact div_pos (Real.exp_pos _)
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0 hα)

private lemma isProbabilityMeasure_besselTiltLinkProb {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (besselTiltLinkProb α) := by
  refine ⟨?_⟩
  unfold besselTiltLinkProb
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hd_int : Integrable (fun g =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2) :=
    (continuous_besselTiltDensity α).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hd_int
    (Filter.Eventually.of_forall fun g => (besselTiltDensity_pos hα g).le)]
  have hZ_ne := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0 hα).ne'
  have hint : (∫ g,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) = 1 := by
    rw [integral_div]
    have hnum : (∫ g, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α := by
      unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff
      simp
    rw [hnum, div_self hZ_ne]
  rw [hint, ENNReal.ofReal_one]

private lemma isInvInvariant_besselTiltLinkProb (α : ℝ) :
    Measure.IsInvInvariant (besselTiltLinkProb α) := by
  refine ⟨?_⟩
  ext A hA
  change Measure.map Inv.inv (besselTiltLinkProb α) A = besselTiltLinkProb α A
  rw [Measure.map_apply measurable_inv hA]
  unfold besselTiltLinkProb
  rw [withDensity_apply _ (measurable_inv hA), withDensity_apply _ hA]
  let f : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 → ENNReal := fun g =>
    ENNReal.ofReal
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (continuous_besselTiltDensity α).measurable
  have hf_inv : ∀ g, f g⁻¹ = f g := fun g => by
    dsimp only [f, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.re_trace_sun_inv]
  rw [← lintegral_indicator (measurable_inv hA), ← lintegral_indicator hA]
  have hind : (Inv.inv ⁻¹' A).indicator f = fun g => (A.indicator f) g⁻¹ := by
    funext g; by_cases hg : g⁻¹ ∈ A <;> simp [Set.indicator, hg, hf_inv g]
  rw [hind]
  have hmp : MeasurePreserving Inv.inv (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2) :=
    ⟨measurable_inv, by rw [← Measure.inv_def, Measure.inv_eq_self]⟩
  exact hmp.lintegral_comp (hf_meas.indicator hA)

private lemma integral_halfTrace_besselTiltLinkProb {α : ℝ} (hα : 0 < α) :
    (∫ g, g.1.trace.re / 2 ∂(besselTiltLinkProb α)) =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α := by
  unfold besselTiltLinkProb
  have hd_meas : Measurable (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      ENNReal.ofReal
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)) :=
    ENNReal.measurable_ofReal.comp (continuous_besselTiltDensity α).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      (ENNReal.ofReal
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)).toReal •
        (g.1.trace.re / 2)) =
      fun g => (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 1 g) /
        (2 * _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α) := by
    funext g
    rw [ENNReal.toReal_ofReal (besselTiltDensity_pos hα g).le, smul_eq_mul,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_one]
    ring
  rw [hcongr, integral_div]
  rfl

/-- Non-negativity of KL divergence `D_KL(besselTiltLinkProb α ‖ sunHaar 2) ≥ 0`:
`0 < besselTiltEntropyFactor α ∧ besselTiltEntropyFactor α ≤ 1` for all `α > 0`. -/
theorem besselTiltEntropyFactor_mem_Ioc {α : ℝ} (hα : 0 < α) :
    0 < besselTiltEntropyFactor α ∧ besselTiltEntropyFactor α ≤ 1 := by
  have : IsProbabilityMeasure (besselTiltLinkProb α) := isProbabilityMeasure_besselTiltLinkProb hα
  have hZ_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0 hα
  refine ⟨mul_pos hZ_pos (Real.exp_pos _), ?_⟩
  let f : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 → ℝ :=
    fun g => α * (1 - g.1.trace.re / 2)
  have hf_cont : Continuous f := continuous_const.mul (continuous_const.sub (continuous_su2_re_trace.div_const 2))
  have hj := exp_integral_le_integral_exp_prob (besselTiltLinkProb α)
    (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hf_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hmean : (∫ g, f g ∂(besselTiltLinkProb α)) =
      α * (1 - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α) := by
    dsimp only [f]
    have htr_int : Integrable (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
        g.1.trace.re / 2) (besselTiltLinkProb α) :=
      (continuous_su2_re_trace.div_const 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_const_mul, integral_sub (integrable_const 1) htr_int, integral_const,
      integral_halfTrace_besselTiltLinkProb hα]
    simp [Measure.real, measure_univ]
  have hrhs : (∫ g, Real.exp (f g) ∂(besselTiltLinkProb α)) =
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)⁻¹ := by
    unfold besselTiltLinkProb
    have hd_meas : Measurable (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
        ENNReal.ofReal
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)) :=
      ENNReal.measurable_ofReal.comp (continuous_besselTiltDensity α).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hc : (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
        (ENNReal.ofReal
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)).toReal •
          Real.exp (f g)) =
        fun _ => (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)⁻¹ := by
      funext g
      rw [ENNReal.toReal_ofReal (besselTiltDensity_pos hα g).le, smul_eq_mul]
      dsimp only [f, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace]
      rw [div_mul_eq_mul_div, mul_comm (Real.exp _) (Real.exp _), ← Real.exp_add]
      have h0 : α * (1 - g.1.trace.re / 2) + (-α * (1 - g.1.trace.re / 2)) = 0 := by ring
      rw [h0, Real.exp_zero, one_div]
    rw [hc, integral_const]; simp [Measure.real, measure_univ]
  rw [hmean, hrhs] at hj
  unfold besselTiltEntropyFactor
  have hm := mul_le_mul_of_nonneg_left hj hZ_pos.le
  rwa [mul_inv_cancel₀ hZ_pos.ne'] at hm

private lemma pi_besselTiltLinkProb_eq_withDensity {ι : Type*} [Fintype ι]
    {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : ι => besselTiltLinkProb α) =
      (Measure.pi fun _ : ι => _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).withDensity
        fun u => ENNReal.ofReal (∏ i : ι,
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α (u i) /
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α)) := by
  let w := fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α g /
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α
  have hw_cont : Continuous w := continuous_besselTiltDensity α
  have hw_nn : ∀ g, 0 ≤ w g := fun g => (besselTiltDensity_pos hα g).le
  have : IsProbabilityMeasure (besselTiltLinkProb α) := isProbabilityMeasure_besselTiltLinkProb hα
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi Set.countable_univ fun i _ => hs i
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have hind : (Set.univ.pi s).indicator (fun u : ι → _ => ENNReal.ofReal (∏ i, w (u i))) =
      fun u => ENNReal.ofReal (∏ i, (s i).indicator w (u i)) := by
    funext u
    by_cases hu : u ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hu]
      congr 1; refine Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hu i (Set.mem_univ _)) _).symm
    · rw [Set.indicator_of_notMem hu]; symm
      rw [ENNReal.ofReal_eq_zero]
      simp only [Set.mem_univ_pi, not_forall] at hu
      rcases hu with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ w)]
  rw [hind]
  have hprod_int : Integrable (fun u : ι → _ => ∏ i, (s i).indicator w (u i))
      (Measure.pi fun _ : ι => _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2) :=
    Integrable.fintype_prod fun i =>
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator (hs i)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
      (Filter.Eventually.of_forall fun u => Finset.prod_nonneg fun i _ =>
        Set.indicator_nonneg (fun g _ => hw_nn g) (u i)),
    MeasureTheory.integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg fun g => Set.indicator_nonneg (fun x _ => hw_nn x) g)]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold besselTiltLinkProb
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  have h1 : (s i).indicator (fun g => ENNReal.ofReal (w g)) =
      fun g => ENNReal.ofReal ((s i).indicator w g) := by
    funext g; by_cases hg : g ∈ s i <;> simp [Set.indicator, hg]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal
    ((hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator (hs i))
    (Filter.Eventually.of_forall fun g => Set.indicator_nonneg (fun x _ => hw_nn x) g)]

private lemma wilsonAction_integral_besselTilt_le
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL2 : ∀ μ : Fin 4, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) {α : ℝ} (hα : 0 < α) :
    let T := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L
    let P_pi := Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T =>
      besselTiltLinkProb α
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α
    (∫ uC, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) ∂P_pi) ≤
      6 * β * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) *
        (1 - c₁ ^ 4) := by
  intro T P_pi c₁
  have : IsProbabilityMeasure (besselTiltLinkProb α) := isProbabilityMeasure_besselTiltLinkProb hα
  have : Measure.IsInvInvariant (besselTiltLinkProb α) := isInvInvariant_besselTiltLinkProb α
  have hc₁_pos : 0 < c₁ :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff_pos 1 hα
  have hc₁_le1 : c₁ ≤ 1 := by
    dsimp only [c₁]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff_eq_normalizedRatio 1 hα.le]
    exact _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.normalizedRatio_le_one 1 hα.le
  have hV1 : (besselTiltLinkProb α).real Set.univ = 1 := by simp [Measure.real, measure_univ]
  have hP1 : P_pi.real Set.univ = 1 := by simp [P_pi, Measure.real, measure_univ]
  have hplaq : ∀ p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L,
      (∫ uC, (1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) p).1.trace.re) /
          (2 : ℝ)) ∂P_pi) ≤ 1 - c₁ ^ 4 := fun p => by
    obtain ⟨d₁, d₂, d₃, d₄, hdmem, hdeq⟩ :=
      integral_pi_plaquetteTrace_forestChordEmbed hL2 T (besselTiltLinkProb α) (by rw [hV1]; norm_num) p
    rw [hV1, div_one, integral_halfTrace_besselTiltLinkProb hα] at hdmem
    rw [hP1, mul_one] at hdeq
    have hbd : ∀ d ∈ ([d₁, d₂, d₃, d₄] : List ℝ), c₁ ≤ d := fun d hd => by
      rcases hdmem d hd with rfl | rfl <;> [exact hc₁_le1; exact le_rfl]
    have hd1 := hbd d₁ (List.mem_cons_self ..)
    have hd2 := hbd d₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd3 := hbd d₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hd4 := hbd d₄ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hp12 : c₁ ^ 2 ≤ d₁ * d₂ := by
      rw [sq]; exact mul_le_mul hd1 hd2 hc₁_pos.le (hc₁_pos.le.trans hd1)
    have hp34 : c₁ ^ 2 ≤ d₃ * d₄ := by
      rw [sq]; exact mul_le_mul hd3 hd4 hc₁_pos.le (hc₁_pos.le.trans hd3)
    have hp4 : c₁ ^ 4 ≤ d₁ * d₂ * d₃ * d₄ := by
      rw [show c₁ ^ 4 = c₁ ^ 2 * c₁ ^ 2 by ring, mul_assoc (d₁ * d₂)]
      exact mul_le_mul hp12 hp34 (sq_nonneg _) ((sq_nonneg _).trans hp12)
    have htr_int : Integrable _ P_pi :=
      (continuous_plaquetteTrace_forestChord T p).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 1) htr_int, integral_const, smul_eq_mul, mul_one,
      integral_div, hdeq, hP1]
    linarith
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction
  rw [integral_const_mul, integral_finsetSum]
  · have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => (by simpa using hplaq p)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_plaquette4D_local L] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum hβ
    push_cast at hm ⊢; linarith
  · intro p _
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    simp only [h2]
    exact (continuous_const.sub (continuous_plaquetteTrace_forestChord T p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma partitionFunction_eq_besselTilt_integral
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) {α : ℝ} (hα : 0 < α) :
    let T := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L
    let Z₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α
    let P_pi := Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T =>
      besselTiltLinkProb α
    Z₁ ^ (3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1) *
      (∫ uC, Real.exp (- _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) +
        ∑ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
          α * (1 - (uC ec).1.trace.re / 2)) ∂P_pi) =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
  intro T Z₁ P_pi
  have hZ₁_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0 hα
  rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_eq_chordHaar_integral 2 L
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.isRankedForest_maximalAxialCombTree L) β]
  dsimp only [P_pi]
  rw [pi_besselTiltLinkProb_eq_withDensity hα]
  have hd_meas : Measurable (fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      ENNReal.ofReal (∏ ec,
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α (uC ec) / Z₁))) :=
    ENNReal.measurable_ofReal.comp
      (continuous_finsetProd Finset.univ fun ec _ =>
        (continuous_besselTiltDensity α).comp (continuous_apply ec)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun uC => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun ec _ => (besselTiltDensity_pos hα (uC ec)).le),
    smul_eq_mul, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    card_chordLinkSub_maximalAxialCombTree_local L]
  have hZpow_ne : Z₁ ^ (3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1) ≠ 0 :=
    pow_ne_zero _ hZ₁_pos.ne'
  dsimp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel,
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace,
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight]
  rw [Real.exp_add]
  have hprod_cancel : (∏ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
      Real.exp (-α * (1 - (uC ec).1.trace.re / 2))) *
      Real.exp (∑ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
        α * (1 - (uC ec).1.trace.re / 2)) = 1 := by
    rw [← Real.exp_sum, ← Real.exp_add]
    have h0 : (∑ x : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
        -α * (1 - (uC x).1.trace.re / 2)) +
        (∑ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
        α * (1 - (uC ec).1.trace.re / 2)) = 0 := by
      rw [← Finset.sum_add_distrib]; simp [neg_mul]
    rw [h0, Real.exp_zero]
  rw [div_eq_mul_inv]
  linear_combination (Real.exp (- _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC))) *
    (∏ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
      Real.exp (-α * (1 - (uC ec).1.trace.re / 2))) *
    (Real.exp (∑ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
      α * (1 - (uC ec).1.trace.re / 2))) * (mul_inv_cancel₀ hZpow_ne) +
    (Real.exp (- _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC))) * hprod_cancel

private lemma besselTilt_chordSum_integral_eq
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {α : ℝ} (hα : 0 < α) :
    let T := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L
    let P_pi := Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T =>
      besselTiltLinkProb α
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α
    (∫ uC, (∑ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
        α * (1 - (uC ec).1.trace.re / 2)) ∂P_pi) =
      ((3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1 : ℕ) : ℝ) *
        (α * (1 - c₁)) := by
  intro T P_pi c₁
  have : IsProbabilityMeasure (besselTiltLinkProb α) := isProbabilityMeasure_besselTiltLinkProb hα
  let tiltTerm := fun (ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T)
      (uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) =>
    α * (1 - (uC ec).1.trace.re / 2)
  have ht_cont : ∀ ec, Continuous (tiltTerm ec) := fun ec =>
    continuous_const.mul (continuous_const.sub
      ((continuous_su2_re_trace.comp (continuous_apply ec)).div_const 2))
  change (∫ uC, (∑ ec, tiltTerm ec uC) ∂P_pi) = _
  rw [integral_finsetSum Finset.univ fun ec _ =>
    (ht_cont ec).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hec : ∀ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
      (∫ uC, tiltTerm ec uC ∂P_pi) = α * (1 - c₁) := fun ec => by
    dsimp only [tiltTerm]
    have heval := MeasureTheory.integral_comp_eval
      (μ := fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => besselTiltLinkProb α)
      (i := ec)
      (f := fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 => α * (1 - g.1.trace.re / 2))
      ((continuous_const.mul (continuous_const.sub
        (continuous_su2_re_trace.div_const 2))).aestronglyMeasurable)
    rw [heval, integral_const_mul,
      integral_sub (integrable_const 1) ((continuous_su2_re_trace.div_const 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
      integral_const, integral_halfTrace_besselTiltLinkProb hα]
    simp [Measure.real, measure_univ, c₁]
  simp_rw [hec, Finset.sum_const, Finset.card_univ]
  dsimp only [T]
  rw [card_chordLinkSub_maximalAxialCombTree_local L, nsmul_eq_mul]

/-- **Gibbs–Bogoliubov–Feynman Single-Link Bessel-Variational `SU(2)` Partition Function Lower Bound**:
On any 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), for every `β ≥ 0` and every variational Bessel tilt
parameter `α > 0`, tilting the `3 |Site4D L| + 1` chord links of `maximalAxialCombTree L` by
`besselTiltLinkProb α` proves
`(besselTiltEntropyFactor α) ^ (3 * |Site4D L| + 1) * exp (- 6 * β * |Site4D L| * (1 - c₁(α)⁴)) ≤
  partitionFunction 2 L β`,
improving `#1123`/`#1141`'s partition lower bound by `> 10⁸×` per site at intermediate couplings. -/
theorem su2_partitionFunction_ge_of_besselTilt
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (hL2 : ∀ μ : Fin 4, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) {α : ℝ} (hα : 0 < α) :
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α
    (besselTiltEntropyFactor α) ^
        (3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1) *
      Real.exp (- (6 * β * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) *
        (1 - c₁ ^ 4))) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
  intro c₁
  let T := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.maximalAxialCombTree L
  let Z₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 α
  have hZ₁_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0 hα
  have : IsProbabilityMeasure (besselTiltLinkProb α) := isProbabilityMeasure_besselTiltLinkProb hα
  let P_pi := Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T =>
    besselTiltLinkProb α
  let tiltSum := fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
    ∑ ec : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T,
      α * (1 - (uC ec).1.trace.re / 2)
  have htilt_cont : Continuous tiltSum := continuous_finsetSum Finset.univ fun ec _ =>
    continuous_const.mul (continuous_const.sub
      ((continuous_su2_re_trace.comp (continuous_apply ec)).div_const 2))
  let F := fun uC => - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) + tiltSum uC
  have hF_cont : Continuous F := (continuous_neg_wilsonAction_forestChord T β).add htilt_cont
  have hjensen := exp_integral_le_integral_exp_prob P_pi
    (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hF_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hF_mean : - (6 * β * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) *
      (1 - c₁ ^ 4)) +
      ((3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1 : ℕ) : ℝ) *
        (α * (1 - c₁)) ≤ ∫ uC, F uC ∂P_pi := by
    dsimp only [F]
    rw [integral_add ((continuous_neg_wilsonAction_forestChord T β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (htilt_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_neg, besselTilt_chordSum_integral_eq L hα]
    linarith [wilsonAction_integral_besselTilt_le hL2 hβ hα]
  rw [← partitionFunction_eq_besselTilt_integral L β hα]
  have hexp_le := (Real.exp_le_exp.mpr hF_mean).trans hjensen
  have hmul := mul_le_mul_of_nonneg_left hexp_le
    (pow_nonneg hZ₁_pos.le
      (3 * Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) + 1))
  refine le_trans (le_of_eq ?_) hmul
  unfold besselTiltEntropyFactor
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2; push_cast; ring

private lemma su2_partitionFunction_inv_pow_le_besselTilt
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (hL2 : ∀ μ : Fin 4, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) {α : ℝ} (hα : 0 < α)
    {k : ℕ} (hk : k ≤ Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)) :
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α
    let d := (besselTiltEntropyFactor α)⁻¹
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ^ k ≤
      (d * (Real.exp (6 * β * (1 - c₁ ^ 4)) * d ^ 3) ^ k) ^
        (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)) := by
  intro c₁ d
  let V := Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)
  obtain ⟨hent_pos, hent_le1⟩ := besselTiltEntropyFactor_mem_Ioc hα
  have h1_le_d : 1 ≤ d := (one_le_inv₀ hent_pos).mpr hent_le1
  have hZ_ge := su2_partitionFunction_ge_of_besselTilt L hL2 hβ hα
  have hinv_le : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ≤
      d ^ (3 * V + 1) * Real.exp (6 * β * (V : ℝ) * (1 - c₁ ^ 4)) := by
    refine (inv_anti₀ (mul_pos (pow_pos hent_pos _) (Real.exp_pos _)) hZ_ge).trans (le_of_eq ?_)
    rw [mul_inv, inv_pow, Real.exp_neg, inv_inv]
  have hk_pow : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ^ k ≤
      d ^ ((3 * V + 1) * k) * (Real.exp (6 * β * (V : ℝ) * (1 - c₁ ^ 4))) ^ k := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_pos 2 L β).le)
      hinv_le k).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]
  refine hk_pow.trans ?_
  have hd_le : d ^ ((3 * V + 1) * k) ≤ (d * (d ^ 3) ^ k) ^ V := by
    have heq : (d * (d ^ 3) ^ k) ^ V = d ^ ((1 + 3 * k) * V) := by
      rw [← pow_mul, ← pow_succ', ← pow_mul]; congr 1; ring
    rw [heq]; exact pow_le_pow_right₀ h1_le_d (by nlinarith [hk])
  have hexp_eq : (Real.exp (6 * β * (V : ℝ) * (1 - c₁ ^ 4))) ^ k =
      ((Real.exp (6 * β * (1 - c₁ ^ 4))) ^ k) ^ V := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
  refine (mul_le_mul_of_nonneg_right hd_le (by positivity)).trans (le_of_eq ?_)
  rw [hexp_eq, ← mul_pow]; congr 1; rw [mul_pow]; ring

/-- **Volume-Independent 4D `SU(2)` Multi-Orientation Contour Bessel-Peierls Tail Bound**:
On any periodic 4D torus `L` whose four side lengths are even and at least `4`, for every `β ≥ 0`,
`α > 0`, `δ : ℝ`, arbitrary plaquette contour `P : Finset (Plaquette4D L)`, and `k : ℕ` with
`6 * k ≤ P.card + 5`:
`(wilsonMeasure 2 L β).real { U | ∀ p ∈ P, δ ≤ 1 - Re Tr U_p / 2 } ≤
  d(α) * (exp (- β (δ - 6 (1 - c₁(α)⁴))) * d(α)³) ^ k`,
where `d(α) = (besselTiltEntropyFactor α)⁻¹`. -/
theorem su2_wilsonMeasure_forall_plaquetteDefect_ge_le_besselTilt
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (heven : ∀ μ : Fin 4, Even (L μ))
    (hL4 : ∀ μ : Fin 4, 4 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) {α : ℝ} (hα : 0 < α)
    (δ : ℝ) (P : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L))
    {k : ℕ} (hk : 6 * k ≤ P.card + 5) :
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 α
    let d := (besselTiltEntropyFactor α)⁻¹
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L | ∀ p ∈ P,
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 } ≤
      d * (Real.exp (- (β * (δ - 6 * (1 - c₁ ^ 4)))) * d ^ 3) ^ k := by
  intro c₁ d
  let V := Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)
  have hV_ne : V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => le_trans (by decide) (hL4 μ)
  have hk_le_V : k ≤ V := by
    have hP_le : P.card ≤ 6 * V := (Finset.card_le_univ P).trans (le_of_eq (card_plaquette4D_local L))
    omega
  have hd_pos : 0 < d := inv_pos.mpr (besselTiltEntropyFactor_mem_Ioc hα).1
  refine le_of_pow_le_pow_left₀ hV_ne (by positivity) ?_
  have hchess :
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L | ∀ p ∈ P,
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 }) ^ V ≤
        (Real.exp (- (β * δ))) ^ (V * k) *
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ^ k := by
    simpa only [Nat.cast_ofNat] using
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure_forall_plaquetteDefect_ge_pow_le
        (by decide : 1 ≤ 2) L heven hL4 hβ δ P hk
  have hZ := su2_partitionFunction_inv_pow_le_besselTilt L hL2 hβ hα hk_le_V
  refine hchess.trans ((mul_le_mul_of_nonneg_left hZ (by positivity)).trans (le_of_eq ?_))
  have hf1 : (Real.exp (- (β * δ))) ^ (V * k) = ((Real.exp (- (β * δ))) ^ k) ^ V := by
    rw [mul_comm V k, pow_mul]
  rw [hf1, ← mul_pow]; congr 1
  have hbase : Real.exp (- (β * δ)) * (Real.exp (6 * β * (1 - c₁ ^ 4)) * d ^ 3) =
      Real.exp (- (β * (δ - 6 * (1 - c₁ ^ 4)))) * d ^ 3 := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  calc
    (Real.exp (- (β * δ))) ^ k * (d * (Real.exp (6 * β * (1 - c₁ ^ 4)) * d ^ 3) ^ k) =
        d * ((Real.exp (- (β * δ)) * (Real.exp (6 * β * (1 - c₁ ^ 4)) * d ^ 3)) ^ k) := by
      rw [mul_pow]; ring
    _ = d * (Real.exp (- (β * (δ - 6 * (1 - c₁ ^ 4)))) * d ^ 3) ^ k := by rw [hbase]

private lemma exp_ge_poly4_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have hsum := (Real.summable_pow_div_factorial x).sum_le_tsum (Finset.range 5)
    (fun k _ => by positivity)
  have hexp_eq : (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp_eq] at hsum
  have hp : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 =
      ∑ k ∈ Finset.range 5, x ^ k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rwa [← hp] at hsum

private lemma two_le_exp_694_div_1000 : (2 : ℝ) ≤ Real.exp (694 / 1000) := by
  refine le_trans ?_ (exp_ge_poly4_of_nonneg (by norm_num : (0 : ℝ) ≤ 694 / 1000))
  norm_num

/-- **Certified `2×` UV-Threshold Reduction for Wrapping-Contour Peierls (`β ≥ 44` vs `β ≥ 91`)**:
Evaluating the Bessel-tilted per-step contour factor at fixed `α = 330` and `δ = 37 / 20` proves
`exp (- β (37 / 20 - 6 (1 - c₁(330)⁴))) * (besselTiltEntropyFactor 330)⁻¹ ^ 3 ≤ (1 / 64) ^ 12`
for **every `β ≥ 44`** (cutting `#1141`'s `β ≥ 91` threshold by more than half). -/
theorem su2PeierlsBesselFactor_le_inv_64_pow_12_of_fortyFour_le
    {β : ℝ} (hβ : 44 ≤ β) :
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 330
    let d := (besselTiltEntropyFactor 330)⁻¹
    Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) * d ^ 3 ≤ (1 / 64 : ℝ) ^ 12 := by
  intro c₁ d
  have hsand := wilsonNormalizedCoeff_one_riccati_sandwich (by norm_num : (0 : ℝ) < 330)
  have hc_lo : (219 / 220 : ℝ) < c₁ := by
    have h1 : (219 / 220 : ℝ) = 1 - 3 / (2 * (330 : ℝ)) := by norm_num
    rw [h1]; exact hsand.1.trans hsand.2.1
  have hc4_ge : (219 / 220 : ℝ) ^ 4 ≤ c₁ ^ 4 := pow_le_pow_left₀ (by norm_num) hc_lo.le 4
  have hhi_lt : c₁ < (1 - 1317 / 880 / 330 : ℝ) := by
    refine hsand.2.2.trans ?_
    have hsq : Real.sqrt (9 + 4 * (330 : ℝ) ^ 2) < 660 + 9 / 1320 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 660 + 9 / 1320)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hexp_arg : (1317 / 880 : ℝ) ≤ 330 * (1 - c₁) := by linarith
  have hexp_lo : (438 / 100 : ℝ) ≤ Real.exp (330 * (1 - c₁)) := by
    refine le_trans ?_ ((exp_ge_poly4_of_nonneg (by norm_num : (0 : ℝ) ≤ 1317 / 880)).trans
      (Real.exp_le_exp.mpr hexp_arg))
    norm_num
  have hZ_sq := (wilsonCharacterCoeff_zero_sq_ge_inv_nine_cubed (by norm_num : (1 : ℝ) ≤ 330)).2
  have hZ_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0
    (by norm_num : (0 : ℝ) < 330)
  have hZ_ge : (1 / 17985 : ℝ) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 330 := by
    have hsq : (1 / 17985 : ℝ) ^ 2 ≤ 1 / (9 * (330 : ℝ) ^ 3) := by norm_num
    exact le_of_sq_le_sq (hsq.trans hZ_sq) hZ_pos.le
  have hent_ge : (438 / 1798500 : ℝ) ≤ besselTiltEntropyFactor 330 := by
    unfold besselTiltEntropyFactor
    have hm := mul_le_mul hZ_ge hexp_lo (by norm_num) hZ_pos.le
    linarith
  have hd_le : d ≤ 1798500 / 438 :=
    (inv_anti₀ (by norm_num) hent_ge).trans (le_of_eq (by norm_num))
  have hd_pos : 0 < d := inv_pos.mpr (besselTiltEntropyFactor_mem_Ioc (by norm_num)).1
  have hbeta_arg : 109 * (694 / 1000 : ℝ) ≤ β * (37 / 20 - 6 * (1 - c₁ ^ 4)) := by
    have hsl : 37 / 20 - 6 * (1 - (219 / 220 : ℝ) ^ 4) ≤ 37 / 20 - 6 * (1 - c₁ ^ 4) := by linarith
    have h44 : 109 * (694 / 1000 : ℝ) ≤ 44 * (37 / 20 - 6 * (1 - (219 / 220 : ℝ) ^ 4)) := by norm_num
    have hpos_sl : 0 ≤ 37 / 20 - 6 * (1 - (219 / 220 : ℝ) ^ 4) := by norm_num
    exact h44.trans ((mul_le_mul_of_nonneg_right hβ hpos_sl).trans
      (mul_le_mul_of_nonneg_left hsl (by linarith)))
  have hexp_decay : Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) ≤ (1 / 2 : ℝ) ^ 109 := by
    have hpow2 : (2 : ℝ) ^ 109 ≤ Real.exp (β * (37 / 20 - 6 * (1 - c₁ ^ 4))) := by
      calc (2 : ℝ) ^ 109 ≤ (Real.exp (694 / 1000)) ^ 109 :=
            pow_le_pow_left₀ (by norm_num) two_le_exp_694_div_1000 109
        _ = Real.exp (109 * (694 / 1000 : ℝ)) := (Real.exp_nat_mul _ 109).symm
        _ ≤ Real.exp (β * (37 / 20 - 6 * (1 - c₁ ^ 4))) := Real.exp_le_exp.mpr hbeta_arg
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) hpow2
  calc Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) * d ^ 3
      ≤ ((1 / 2 : ℝ) ^ 109) * ((1798500 / 438 : ℝ) ^ 3) :=
        mul_le_mul hexp_decay (pow_le_pow_left₀ hd_pos.le hd_le 3) (by positivity) (by norm_num)
    _ ≤ (1 / 64 : ℝ) ^ 12 := by norm_num

/-- **Certified Intermediate-Coupling Single-Plaquette Bessel-Peierls Decay (`β ≥ 13`, `δ = 2`)**:
At `α = 100`, `exp (- β (2 - 6 (1 - c₁(100)⁴))) * (besselTiltEntropyFactor 100)⁻¹ ^ 3 ≤ 1 / 2`
for **every `β ≥ 13`** (compared to `#1141`, where single-plaquette decay `< 1` required `β > 22.8`). -/
theorem su2SinglePlaquetteBesselFactor_le_half_of_thirteen_le
    {β : ℝ} (hβ : 13 ≤ β) :
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 100
    let d := (besselTiltEntropyFactor 100)⁻¹
    Real.exp (- (β * (2 - 6 * (1 - c₁ ^ 4)))) * d ^ 3 ≤ 1 / 2 := by
  intro c₁ d
  have hsand := wilsonNormalizedCoeff_one_riccati_sandwich (by norm_num : (0 : ℝ) < 100)
  have hc_lo : (197 / 200 : ℝ) < c₁ := by
    have h1 : (197 / 200 : ℝ) = 1 - 3 / (2 * (100 : ℝ)) := by norm_num
    rw [h1]; exact hsand.1.trans hsand.2.1
  have hc4_ge : (197 / 200 : ℝ) ^ 4 ≤ c₁ ^ 4 := pow_le_pow_left₀ (by norm_num) hc_lo.le 4
  have hhi_lt : c₁ < (1 - 1191 / 800 / 100 : ℝ) := by
    refine hsand.2.2.trans ?_
    have hsq : Real.sqrt (9 + 4 * (100 : ℝ) ^ 2) < 200 + 9 / 400 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200 + 9 / 400)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hexp_arg : (1191 / 800 : ℝ) ≤ 100 * (1 - c₁) := by linarith
  have hexp_lo : (435 / 100 : ℝ) ≤ Real.exp (100 * (1 - c₁)) := by
    refine le_trans ?_ ((exp_ge_poly4_of_nonneg (by norm_num : (0 : ℝ) ≤ 1191 / 800)).trans
      (Real.exp_le_exp.mpr hexp_arg))
    norm_num
  have hZ_sq := (wilsonCharacterCoeff_zero_sq_ge_inv_nine_cubed (by norm_num : (1 : ℝ) ≤ 100)).2
  have hZ_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0
    (by norm_num : (0 : ℝ) < 100)
  have hZ_ge : (1 / 3000 : ℝ) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 100 := by
    have hsq : (1 / 3000 : ℝ) ^ 2 ≤ 1 / (9 * (100 : ℝ) ^ 3) := by norm_num
    exact le_of_sq_le_sq (hsq.trans hZ_sq) hZ_pos.le
  have hent_ge : (435 / 300000 : ℝ) ≤ besselTiltEntropyFactor 100 := by
    unfold besselTiltEntropyFactor
    have hm := mul_le_mul hZ_ge hexp_lo (by norm_num) hZ_pos.le
    linarith
  have hd_le : d ≤ 300000 / 435 :=
    (inv_anti₀ (by norm_num) hent_ge).trans (le_of_eq (by norm_num))
  have hd_pos : 0 < d := inv_pos.mpr (besselTiltEntropyFactor_mem_Ioc (by norm_num)).1
  have hbeta_arg : 30 * (694 / 1000 : ℝ) ≤ β * (2 - 6 * (1 - c₁ ^ 4)) := by
    have hsl : 2 - 6 * (1 - (197 / 200 : ℝ) ^ 4) ≤ 2 - 6 * (1 - c₁ ^ 4) := by linarith
    have h13 : 30 * (694 / 1000 : ℝ) ≤ 13 * (2 - 6 * (1 - (197 / 200 : ℝ) ^ 4)) := by norm_num
    have hpos_sl : 0 ≤ 2 - 6 * (1 - (197 / 200 : ℝ) ^ 4) := by norm_num
    exact h13.trans ((mul_le_mul_of_nonneg_right hβ hpos_sl).trans
      (mul_le_mul_of_nonneg_left hsl (by linarith)))
  have hexp_decay : Real.exp (- (β * (2 - 6 * (1 - c₁ ^ 4)))) ≤ (1 / 2 : ℝ) ^ 30 := by
    have hpow2 : (2 : ℝ) ^ 30 ≤ Real.exp (β * (2 - 6 * (1 - c₁ ^ 4))) := by
      calc (2 : ℝ) ^ 30 ≤ (Real.exp (694 / 1000)) ^ 30 :=
            pow_le_pow_left₀ (by norm_num) two_le_exp_694_div_1000 30
        _ = Real.exp (30 * (694 / 1000 : ℝ)) := (Real.exp_nat_mul _ 30).symm
        _ ≤ Real.exp (β * (2 - 6 * (1 - c₁ ^ 4))) := Real.exp_le_exp.mpr hbeta_arg
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) hpow2
  calc Real.exp (- (β * (2 - 6 * (1 - c₁ ^ 4)))) * d ^ 3
      ≤ ((1 / 2 : ℝ) ^ 30) * ((300000 / 435 : ℝ) ^ 3) :=
        mul_le_mul hexp_decay (pow_le_pow_left₀ hd_pos.le hd_le 3) (by positivity) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

/-! ## Section 6: Exact `su2GeodesicMidpoint` & `su2UnitBallMeasure` First-Cumulant Matrix Expectation `(32 / (15 π)) I₂` and Radial Variance -/

/-- Global inversion equivariance `su2GeodesicMidpoint (Ξ⁻¹) = (su2GeodesicMidpoint Ξ)⁻¹` on all of
`SUN 2` (including `su2NegOne = -I₂`). -/
theorem su2GeodesicMidpoint_inv_all
    (Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint (Ξ⁻¹) =
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint Ξ)⁻¹ := by
  apply Subtype.ext
  have htr_inv := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.re_trace_sun_inv Ξ
  by_cases h : 2 + Ξ.1.trace.re ≤ 0
  · have h' : 2 + (Ξ⁻¹).1.trace.re ≤ 0 := by rwa [htr_inv]
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
    simp only [h, h', ↓reduceDIte]
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) = ((1 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)⁻¹).1
    rw [inv_one]; rfl
  · unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
    simp only [h, ↓reduceDIte, htr_inv]
    change (((Real.sqrt (2 + Ξ.1.trace.re))⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (Ξ⁻¹).1) =
      star ((((Real.sqrt (2 + Ξ.1.trace.re))⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Ξ.1))
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_add, star_one]
    rfl

private lemma sunHaar_two_neg_one_trace_zero :
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
      { Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 | 2 + Ξ.1.trace.re ≤ 0 } = 0 := by
  let S : Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    { Ξ | 2 + Ξ.1.trace.re ≤ 0 }
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_const.add continuous_su2_re_trace) continuous_const).measurableSet
  have hint_zero : (∫ Ξ, S.indicator (fun _ => (1 : ℝ)) Ξ
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) = 0 := by
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.integral_sunHaar_two_eq_unitBall_integral
      ((integrable_const (1 : ℝ)).indicator hS_meas).aestronglyMeasurable]
    have h0 : (∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Real.sqrt (1 - ‖u‖ ^ 2) • S.indicator (fun _ => (1 : ℝ))
          ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2OfUnitBall u) ^ 2) ∂volume) = 0 := by
      refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) Metric.isOpen_ball.measurableSet
        fun u hu => ?_).trans (by simp)
      have he := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint_sq_su2OfUnitBall hu).2
      have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hnot : ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2OfUnitBall u) ^ 2) ∉ S := by
        change ¬(2 + (((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2OfUnitBall u) ^ 2).1.trace.re) ≤ 0)
        nlinarith [he, norm_nonneg u, hlt]
      simp [Set.indicator_of_notMem hnot]
    rw [h0, smul_zero]
  rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_one] at hint_zero
  have hfin : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2) S ≠ ⊤ := measure_ne_top _ S
  exact (ENNReal.toReal_eq_zero_iff _).mp hint_zero |>.resolve_right hfin

/-- **Exact `SU(2)` Haar Mean Half-Trace of `su2GeodesicMidpoint` (`= 32 / (15 π)`)**:
`∫ Ξ : SUN 2, ((su2GeodesicMidpoint Ξ).1.trace.re / 2) ∂(sunHaar 2) = 32 / (15 * π)`. -/
theorem integral_halfTrace_su2GeodesicMidpoint :
    (∫ Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint Ξ).1.trace.re / 2)
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) =
    32 / (15 * Real.pi) := by
  let f : ℝ → ℝ := fun x => Real.sqrt ((1 + x) / 2)
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp ((continuous_const.add continuous_id).div_const 2)
  have hae : (fun Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint Ξ).1.trace.re / 2) =ᵐ[_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2]
      fun Ξ => f (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace Ξ) := by
    have hnull : ∀ᵐ Ξ ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2),
        ¬(2 + Ξ.1.trace.re ≤ 0) := by
      rw [ae_iff]; simp only [Classical.not_not]; exact sunHaar_two_neg_one_trace_zero
    refine hnull.mono fun Ξ hnot => ?_
    have hpos : 0 < 2 + Ξ.1.trace.re := lt_of_not_ge hnot
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
    simp only [hnot, ↓reduceDIte]
    change ((((Real.sqrt (2 + Ξ.1.trace.re))⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Ξ.1)).trace.re / 2 =
      Real.sqrt ((1 + Ξ.1.trace.re / 2) / 2)
    rw [Matrix.trace_smul, Matrix.trace_add]
    have htr1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 2 := by simp
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, htr1]
    have hs_eq : (Real.sqrt (2 + Ξ.1.trace.re))⁻¹ * (2 + Ξ.1.trace.re) / 2 =
        Real.sqrt (2 + Ξ.1.trace.re) / 2 := by
      have hs_ne : Real.sqrt (2 + Ξ.1.trace.re) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq : 2 + Ξ.1.trace.re = (Real.sqrt (2 + Ξ.1.trace.re)) ^ 2 := (Real.sq_sqrt hpos.le).symm
      nth_rw 2 [hsq]; field_simp [hs_ne]
    rw [hs_eq, show (1 + Ξ.1.trace.re / 2) / 2 = (2 + Ξ.1.trace.re) / 4 by ring,
      Real.sqrt_div hpos.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [integral_congr_ae hae,
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.integral_halfTrace_sunHaar f hf_cont]
  have htrig : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos (θ / 2) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hc_nn : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hcos_half : (1 + Real.cos θ) / 2 = (Real.cos (θ / 2)) ^ 2 := by
      nth_rw 1 [show θ = 2 * (θ / 2) by ring]; rw [Real.cos_two_mul]; ring
    dsimp only [f]; rw [hcos_half, Real.sqrt_sq hc_nn]
  rw [htrig]
  let F : ℝ → ℝ := fun θ => (8 / 3 : ℝ) * (Real.sin (θ / 2)) ^ 3 - (8 / 5 : ℝ) * (Real.sin (θ / 2)) ^ 5
  have hF_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.sin θ ^ 2 * Real.cos (θ / 2)) θ := fun θ _ => by
    have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
      convert ((hasDerivAt_id' θ).div_const 2).sin using 1
    have hd := ((hs.pow 3).const_mul (8 / 3 : ℝ)).sub ((hs.pow 5).const_mul (8 / 5 : ℝ))
    convert hd using 1
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      nth_rw 1 [show θ = 2 * (θ / 2) by ring]; rw [Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hsin2]
    linear_combination 4 * (Real.sin (θ / 2)) ^ 2 * Real.cos (θ / 2) * hsc
  have hcont_i : Continuous (fun θ : ℝ => Real.sin θ ^ 2 * Real.cos (θ / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_i.intervalIntegrable _ _)]
  dsimp only [F]
  rw [show (0 : ℝ) / 2 = 0 by norm_num, Real.sin_zero, Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]; ring

/-- **Exact First-Cumulant Matrix Contraction Identity for `su2GeodesicMidpoint` (`32 / (15 π)`)**:
For any `2 × 2` complex matrices `L_mat, R_mat` and `inv : Bool`,
`∫ Ξ : SUN 2, Re Tr(L_mat * (su2GeodesicMidpoint Ξ)^±1 * R_mat) ∂(sunHaar 2) =
  (32 / (15 * π)) * Re Tr(L_mat * R_mat)`. -/
theorem integral_re_trace_mul_su2GeodesicMidpoint
    (L_mat R_mat : Matrix (Fin 2) (Fin 2) ℂ) (inv : Bool) :
    (∫ Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      ((L_mat * (if inv then ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint Ξ)⁻¹).1
                 else (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint Ξ).1) *
        R_mat).trace).re
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) =
    (32 / (15 * Real.pi)) * ((L_mat * R_mat).trace).re := by
  let μ_mid : Measure (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).map
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
  have hmeas := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.measurable_su2GeodesicMidpoint
  have : IsFiniteMeasure μ_mid :=
    ⟨by dsimp only [μ_mid]; rw [Measure.map_apply hmeas MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have : Measure.IsInvInvariant μ_mid := ⟨by
    ext A hA
    change Measure.map Inv.inv μ_mid A = μ_mid A
    dsimp only [μ_mid]
    rw [Measure.map_map measurable_inv hmeas, Measure.map_apply (measurable_inv.comp hmeas) hA,
      Measure.map_apply hmeas hA]
    have hpre : (Inv.inv ∘ _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint) ⁻¹' A =
        Inv.inv ⁻¹' (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint ⁻¹' A) := by
      ext Ξ; simp [Function.comp_apply, ← su2GeodesicMidpoint_inv_all]
    rw [hpre, ← Measure.map_apply measurable_inv (hmeas hA)]
    change (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).inv _ = _
    rw [Measure.inv_eq_self]⟩
  let Φ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 → ℝ := fun g =>
    ((L_mat * (if inv then (g⁻¹).1 else g.1) * R_mat).trace).re
  have hΦ_cont : Continuous Φ := by
    cases inv with
    | false =>
        exact continuous_re_trace_fin_two.comp
          ((continuous_const.mul (continuous_subtype_val : Continuous
            (Subtype.val : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 →
              Matrix (Fin 2) (Fin 2) ℂ))).mul continuous_const)
    | true =>
        exact continuous_re_trace_fin_two.comp
          ((continuous_const.mul ((continuous_subtype_val : Continuous
            (Subtype.val : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 →
              Matrix (Fin 2) (Fin 2) ℂ)).comp continuous_inv)).mul continuous_const)
  have hmap := integral_map (μ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
    hmeas.aemeasurable hΦ_cont.aestronglyMeasurable
  have htr_map := integral_map (μ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
    hmeas.aemeasurable (continuous_su2_re_trace.div_const 2).aestronglyMeasurable
  change (∫ Ξ, Φ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint Ξ) ∂_) = _
  rw [← hmap, integral_re_trace_mul_invInvariant μ_mid L_mat R_mat inv, htr_map,
    integral_halfTrace_su2GeodesicMidpoint]

/-- Exact radial second moment `∫ u, ‖u‖² ∂su2UnitBallMeasure = 1 / 2` on `B³(0, 1)`. -/
theorem integral_norm_sq_su2UnitBallMeasure :
    (∫ u : EuclideanSpace ℝ (Fin 3), ‖u‖ ^ 2
      ∂_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2UnitBallMeasure) = 1 / 2 := by
  have h0 : (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      (1 - g.1.trace.re / 2) ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) = 1 := by
    have htr0 : (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
        g.1.trace.re ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) = 0 := by
      have hsp := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.integral_spinCharacter_mul 1 0
      simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_one,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_zero] using hsp
    rw [integral_sub (integrable_const 1)
      ((continuous_su2_re_trace.div_const 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
      integral_const, integral_div, htr0]
    simp [Measure.real, measure_univ]
  rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.integral_sunHaar_two_eq_unitBall_integral
    (F := fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 => 1 - g.1.trace.re / 2)
    (continuous_const.sub (continuous_su2_re_trace.div_const 2)).aestronglyMeasurable] at h0
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2UnitBallMeasure
  have hd_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2))).toReal • ‖u‖ ^ 2 ∂volume) =
      (1 / 2 : ℝ) * ((4 / Real.pi ^ 2) •
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Real.sqrt (1 - ‖u‖ ^ 2) •
            (1 - (((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2OfUnitBall u) ^ 2).1.trace.re) / 2)
          ∂volume) := by
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
    have he := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint_sq_su2OfUnitBall hu).2
    have hd_nn : 0 ≤ (4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2) := by positivity
    rw [ENNReal.toReal_ofReal hd_nn, he]; ring
  rw [hcongr, h0]; norm_num

/-! ## Section 7: Drop-In Bessel-Variational Wrapping-Contour Union Peierls Bounds (`β ≥ 46` for `ℓ ≥ 13` and `β ≥ 49` for `ℓ ≥ 1`) -/

/-- Certified quadratic-step Bessel-Peierls factor bound at `α = 240, δ = 37 / 20` for `β ≥ 46`
(absorbing the leading `d` factor across `k ≥ 2`, i.e. `ℓ ≥ 13`, covering every `ℓ = 2^m * 14`):
`(exp (- β (37 / 20 - 6 (1 - c₁(240)⁴))))² * (besselTiltEntropyFactor 240)⁻¹ ^ 7 ≤ (1 / 64)^24`. -/
theorem su2PeierlsBesselFactor_d7_q2_le_inv_64_pow_24_of_fortySix_le
    {β : ℝ} (hβ : 46 ≤ β) :
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 240
    let d := (besselTiltEntropyFactor 240)⁻¹
    (Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4))))) ^ 2 * d ^ 7 ≤ (1 / 64 : ℝ) ^ 24 := by
  intro c₁ d
  have hsand := wilsonNormalizedCoeff_one_riccati_sandwich (by norm_num : (0 : ℝ) < 240)
  have hc_lo : (159 / 160 : ℝ) < c₁ := by
    have h1 : (159 / 160 : ℝ) = 1 - 3 / (2 * (240 : ℝ)) := by norm_num
    rw [h1]; exact hsand.1.trans hsand.2.1
  have hc4_ge : (159 / 160 : ℝ) ^ 4 ≤ c₁ ^ 4 := pow_le_pow_left₀ (by norm_num) hc_lo.le 4
  have hhi_lt : c₁ < (1 - 957 / 640 / 240 : ℝ) := by
    refine hsand.2.2.trans ?_
    have hsq : Real.sqrt (9 + 4 * (240 : ℝ) ^ 2) < 480 + 9 / 960 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 480 + 9 / 960)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hexp_arg : (957 / 640 : ℝ) ≤ 240 * (1 - c₁) := by linarith
  have hexp_lo : (2189 / 500 : ℝ) ≤ Real.exp (240 * (1 - c₁)) := by
    refine le_trans ?_ ((exp_ge_poly4_of_nonneg (by norm_num : (0 : ℝ) ≤ 957 / 640)).trans
      (Real.exp_le_exp.mpr hexp_arg))
    norm_num
  have hZ_sq := (wilsonCharacterCoeff_zero_sq_ge_inv_nine_cubed (by norm_num : (1 : ℝ) ≤ 240)).2
  have hZ_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0
    (by norm_num : (0 : ℝ) < 240)
  have hZ_ge : (1 / 11155 : ℝ) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 240 := by
    have hsq : (1 / 11155 : ℝ) ^ 2 ≤ 1 / (9 * (240 : ℝ) ^ 3) := by norm_num
    exact le_of_sq_le_sq (hsq.trans hZ_sq) hZ_pos.le
  have hent_ge : (2189 / 5577500 : ℝ) ≤ besselTiltEntropyFactor 240 := by
    unfold besselTiltEntropyFactor
    have hm := mul_le_mul hZ_ge hexp_lo (by norm_num) hZ_pos.le
    linarith
  have hd_le : d ≤ 5577500 / 2189 :=
    (inv_anti₀ (by norm_num) hent_ge).trans (le_of_eq (by norm_num))
  have hd_pos : 0 < d := inv_pos.mpr (besselTiltEntropyFactor_mem_Ioc (by norm_num)).1
  have hbeta_arg : 225 * (694 / 1000 : ℝ) ≤ 2 * (β * (37 / 20 - 6 * (1 - c₁ ^ 4))) := by
    have hsl : 37 / 20 - 6 * (1 - (159 / 160 : ℝ) ^ 4) ≤ 37 / 20 - 6 * (1 - c₁ ^ 4) := by linarith
    have h46 : 225 * (694 / 1000 : ℝ) ≤ 2 * (46 * (37 / 20 - 6 * (1 - (159 / 160 : ℝ) ^ 4))) := by
      norm_num
    have hpos_sl : 0 ≤ 37 / 20 - 6 * (1 - (159 / 160 : ℝ) ^ 4) := by norm_num
    have hm1 := mul_le_mul_of_nonneg_right hβ hpos_sl
    have hm2 := mul_le_mul_of_nonneg_left hsl (by linarith : (0 : ℝ) ≤ β)
    linarith
  have hexp_decay : (Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4))))) ^ 2 ≤ (1 / 2 : ℝ) ^ 225 := by
    rw [← Real.exp_nat_mul]
    have hpow2 : (2 : ℝ) ^ 225 ≤ Real.exp (2 * (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) := by
      calc (2 : ℝ) ^ 225 ≤ (Real.exp (694 / 1000)) ^ 225 :=
            pow_le_pow_left₀ (by norm_num) two_le_exp_694_div_1000 225
        _ = Real.exp (225 * (694 / 1000 : ℝ)) := (Real.exp_nat_mul _ 225).symm
        _ ≤ Real.exp (2 * (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) := Real.exp_le_exp.mpr hbeta_arg
    have hneg : ((2 : ℕ) : ℝ) * (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) =
        - (2 * (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) := by push_cast; ring
    rw [hneg, Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) hpow2
  calc (Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4))))) ^ 2 * d ^ 7
      ≤ ((1 / 2 : ℝ) ^ 225) * ((5577500 / 2189 : ℝ) ^ 7) :=
        mul_le_mul hexp_decay (pow_le_pow_left₀ hd_pos.le hd_le 7) (by positivity) (by norm_num)
    _ ≤ (1 / 64 : ℝ) ^ 24 := by norm_num

/-- **Volume-Entropy-Free Wrapping-Contour Bessel-Peierls Union Bound for `β ≥ 46` and `ℓ ≥ 13`**
(covering **every** dyadic base-`14` circumference `ℓ = 2^m * 14` across all `m : ℕ`, cutting the
wrapping-contour union threshold from `β ≥ 91` down to `β ≥ 46` at `δ = 37 / 20`):
`wilsonMeasure 2 L β (⋃ P ∈ ℱ, {U | ∀ p ∈ P, 37 / 20 ≤ 1 - Re Tr U_p / 2}) ≤ 16 * ℓ⁴ * (1 / 4)^ℓ`. -/
theorem su2_wilsonMeasure_biUnion_wrappingContours_le_quarter_pow_of_fortySix_le
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (heven : ∀ μ : Fin 4, Even (L μ))
    (hL4 : ∀ μ : Fin 4, 4 ≤ L μ)
    {β : ℝ} (hβ : 46 ≤ β)
    {ℓ : ℕ} (hℓ : 13 ≤ ℓ)
    (ℱ : Finset (Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L)))
    (hcard_F : (ℱ.card : ℝ) ≤ 16 * (ℓ : ℝ) ^ 4 * (16 : ℝ) ^ ℓ)
    (hsize_P : ∀ P ∈ ℱ, ℓ ≤ 2 * P.card) :
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        (⋃ P ∈ ℱ,
          { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
            ∀ p ∈ P,
              (37 / 20 : ℝ) ≤
                1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 }) ≤
      16 * (ℓ : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ ℓ) := by
  let E : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) →
      Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) := fun P =>
    { U | ∀ p ∈ P, (37 / 20 : ℝ) ≤
      1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 }
  let k : ℕ := (ℓ + 11) / 12
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hℓ_le_12k : ℓ ≤ 12 * k := by dsimp only [k]; omega
  let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 240
  let d := (besselTiltEntropyFactor 240)⁻¹
  let q := Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4))))
  obtain ⟨hent_pos, hent_le1⟩ := besselTiltEntropyFactor_mem_Ioc (by norm_num : (0 : ℝ) < 240)
  have h1_le_d : 1 ≤ d := (one_le_inv₀ hent_pos).mpr hent_le1
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one h1_le_d
  have hfac := su2PeierlsBesselFactor_d7_q2_le_inv_64_pow_24_of_fortySix_le hβ
  have hterm : ∀ P ∈ ℱ,
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) ≤
        (1 / 64 : ℝ) ^ ℓ := fun P hP => by
    have hk : 6 * k ≤ P.card + 5 := by have := hsize_P P hP; dsimp only [k]; omega
    have hpeierls := su2_wilsonMeasure_forall_plaquetteDefect_ge_le_besselTilt
      L heven hL4 (by linarith : (0 : ℝ) ≤ β) (by norm_num : (0 : ℝ) < 240) (37 / 20) P hk
    change (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) ≤
      d * (q * d ^ 3) ^ k at hpeierls
    have hsq_le : ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P)) ^ 2 ≤
        (((1 / 64 : ℝ) ^ 12) ^ k) ^ 2 := by
      have hp_nn : 0 ≤ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) :=
        MeasureTheory.measureReal_nonneg
      calc ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P)) ^ 2
          ≤ (d * (q * d ^ 3) ^ k) ^ 2 := pow_le_pow_left₀ hp_nn hpeierls 2
        _ = d ^ 2 * (q ^ 2 * d ^ 6) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; congr 2; ring
        _ ≤ d ^ k * (q ^ 2 * d ^ 6) ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_d hk2) (by positivity)
        _ = (q ^ 2 * d ^ 7) ^ k := by rw [← mul_pow]; congr 1; ring
        _ ≤ (((1 / 64 : ℝ) ^ 24) ^ k) := pow_le_pow_left₀ (by positivity) hfac k
        _ = (((1 / 64 : ℝ) ^ 12) ^ k) ^ 2 := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hbase_le := le_of_sq_le_sq hsq_le (by positivity)
    exact hbase_le.trans (by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ_le_12k)
  calc (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (⋃ P ∈ ℱ, E P)
      ≤ ∑ P ∈ ℱ, (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) :=
        measureReal_biUnion_finset_le ℱ E
    _ ≤ ∑ _P ∈ ℱ, ((1 / 64 : ℝ) ^ ℓ) := Finset.sum_le_sum hterm
    _ = (ℱ.card : ℝ) * ((1 / 64 : ℝ) ^ ℓ) := by simp
    _ ≤ (16 * (ℓ : ℝ) ^ 4 * (16 : ℝ) ^ ℓ) * ((1 / 64 : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_right hcard_F (by positivity)
    _ = 16 * (ℓ : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ ℓ) := by
        rw [mul_assoc (16 * (ℓ : ℝ) ^ 4), ← mul_pow]; norm_num

/-- Certified single-step `d⁴` Bessel-Peierls factor bound at `α = 190, δ = 37 / 20` for `β ≥ 49`
(valid for every `k ≥ 1`, i.e. all `ℓ ≥ 1`):
`exp (- β (37 / 20 - 6 (1 - c₁(190)⁴))) * (besselTiltEntropyFactor 190)⁻¹ ^ 4 ≤ (1 / 64)^12`. -/
theorem su2PeierlsBesselFactor_d4_le_inv_64_pow_12_of_fortyNine_le
    {β : ℝ} (hβ : 49 ≤ β) :
    let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 190
    let d := (besselTiltEntropyFactor 190)⁻¹
    Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) * d ^ 4 ≤ (1 / 64 : ℝ) ^ 12 := by
  intro c₁ d
  have hsand := wilsonNormalizedCoeff_one_riccati_sandwich (by norm_num : (0 : ℝ) < 190)
  have hc_lo : (377 / 380 : ℝ) < c₁ := by
    have h1 : (377 / 380 : ℝ) = 1 - 3 / (2 * (190 : ℝ)) := by norm_num
    rw [h1]; exact hsand.1.trans hsand.2.1
  have hc4_ge : (377 / 380 : ℝ) ^ 4 ≤ c₁ ^ 4 := pow_le_pow_left₀ (by norm_num) hc_lo.le 4
  have hhi_lt : c₁ < (1 - 2271 / 1520 / 190 : ℝ) := by
    refine hsand.2.2.trans ?_
    have hsq : Real.sqrt (9 + 4 * (190 : ℝ) ^ 2) < 380 + 9 / 760 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 380 + 9 / 760)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hexp_arg : (2271 / 1520 : ℝ) ≤ 190 * (1 - c₁) := by linarith
  have hexp_lo : (4373 / 1000 : ℝ) ≤ Real.exp (190 * (1 - c₁)) := by
    refine le_trans ?_ ((exp_ge_poly4_of_nonneg (by norm_num : (0 : ℝ) ≤ 2271 / 1520)).trans
      (Real.exp_le_exp.mpr hexp_arg))
    norm_num
  have hZ_sq := (wilsonCharacterCoeff_zero_sq_ge_inv_nine_cubed (by norm_num : (1 : ℝ) ≤ 190)).2
  have hZ_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0
    (by norm_num : (0 : ℝ) < 190)
  have hZ_ge : (1 / 7857 : ℝ) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 190 := by
    have hsq : (1 / 7857 : ℝ) ^ 2 ≤ 1 / (9 * (190 : ℝ) ^ 3) := by norm_num
    exact le_of_sq_le_sq (hsq.trans hZ_sq) hZ_pos.le
  have hent_ge : (4373 / 7857000 : ℝ) ≤ besselTiltEntropyFactor 190 := by
    unfold besselTiltEntropyFactor
    have hm := mul_le_mul hZ_ge hexp_lo (by norm_num) hZ_pos.le
    linarith
  have hd_le : d ≤ 7857000 / 4373 :=
    (inv_anti₀ (by norm_num) hent_ge).trans (le_of_eq (by norm_num))
  have hd_pos : 0 < d := inv_pos.mpr (besselTiltEntropyFactor_mem_Ioc (by norm_num)).1
  have hbeta_arg : 117 * (694 / 1000 : ℝ) ≤ β * (37 / 20 - 6 * (1 - c₁ ^ 4)) := by
    have hsl : 37 / 20 - 6 * (1 - (377 / 380 : ℝ) ^ 4) ≤ 37 / 20 - 6 * (1 - c₁ ^ 4) := by linarith
    have h49 : 117 * (694 / 1000 : ℝ) ≤ 49 * (37 / 20 - 6 * (1 - (377 / 380 : ℝ) ^ 4)) := by norm_num
    have hpos_sl : 0 ≤ 37 / 20 - 6 * (1 - (377 / 380 : ℝ) ^ 4) := by norm_num
    exact h49.trans ((mul_le_mul_of_nonneg_right hβ hpos_sl).trans
      (mul_le_mul_of_nonneg_left hsl (by linarith)))
  have hexp_decay : Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) ≤ (1 / 2 : ℝ) ^ 117 := by
    have hpow2 : (2 : ℝ) ^ 117 ≤ Real.exp (β * (37 / 20 - 6 * (1 - c₁ ^ 4))) := by
      calc (2 : ℝ) ^ 117 ≤ (Real.exp (694 / 1000)) ^ 117 :=
            pow_le_pow_left₀ (by norm_num) two_le_exp_694_div_1000 117
        _ = Real.exp (117 * (694 / 1000 : ℝ)) := (Real.exp_nat_mul _ 117).symm
        _ ≤ Real.exp (β * (37 / 20 - 6 * (1 - c₁ ^ 4))) := Real.exp_le_exp.mpr hbeta_arg
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) hpow2
  calc Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4)))) * d ^ 4
      ≤ ((1 / 2 : ℝ) ^ 117) * ((7857000 / 4373 : ℝ) ^ 4) :=
        mul_le_mul hexp_decay (pow_le_pow_left₀ hd_pos.le hd_le 4) (by positivity) (by norm_num)
    _ ≤ (1 / 64 : ℝ) ^ 12 := by norm_num

/-- **Volume-Entropy-Free Wrapping-Contour Bessel-Peierls Union Bound for `β ≥ 49` and All `ℓ ≥ 1`**:
`wilsonMeasure 2 L β (⋃ P ∈ ℱ, {U | ∀ p ∈ P, 37 / 20 ≤ 1 - Re Tr U_p / 2}) ≤ 16 * ℓ⁴ * (1 / 4)^ℓ`. -/
theorem su2_wilsonMeasure_biUnion_wrappingContours_le_quarter_pow_of_fortyNine_le
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (heven : ∀ μ : Fin 4, Even (L μ))
    (hL4 : ∀ μ : Fin 4, 4 ≤ L μ)
    {β : ℝ} (hβ : 49 ≤ β)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ℱ : Finset (Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L)))
    (hcard_F : (ℱ.card : ℝ) ≤ 16 * (ℓ : ℝ) ^ 4 * (16 : ℝ) ^ ℓ)
    (hsize_P : ∀ P ∈ ℱ, ℓ ≤ 2 * P.card) :
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        (⋃ P ∈ ℱ,
          { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
            ∀ p ∈ P,
              (37 / 20 : ℝ) ≤
                1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 }) ≤
      16 * (ℓ : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ ℓ) := by
  let E : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) →
      Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) := fun P =>
    { U | ∀ p ∈ P, (37 / 20 : ℝ) ≤
      1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2 }
  let k : ℕ := (ℓ + 11) / 12
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hℓ_le_12k : ℓ ≤ 12 * k := by dsimp only [k]; omega
  let c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 190
  let d := (besselTiltEntropyFactor 190)⁻¹
  let q := Real.exp (- (β * (37 / 20 - 6 * (1 - c₁ ^ 4))))
  obtain ⟨hent_pos, hent_le1⟩ := besselTiltEntropyFactor_mem_Ioc (by norm_num : (0 : ℝ) < 190)
  have h1_le_d : 1 ≤ d := (one_le_inv₀ hent_pos).mpr hent_le1
  have hfac := su2PeierlsBesselFactor_d4_le_inv_64_pow_12_of_fortyNine_le hβ
  have hterm : ∀ P ∈ ℱ,
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) ≤
        (1 / 64 : ℝ) ^ ℓ := fun P hP => by
    have hk : 6 * k ≤ P.card + 5 := by have := hsize_P P hP; dsimp only [k]; omega
    have hpeierls := su2_wilsonMeasure_forall_plaquetteDefect_ge_le_besselTilt
      L heven hL4 (by linarith : (0 : ℝ) ≤ β) (by norm_num : (0 : ℝ) < 190) (37 / 20) P hk
    change (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) ≤
      d * (q * d ^ 3) ^ k at hpeierls
    have hd_le_dk : d ≤ d ^ k := by simpa using pow_le_pow_right₀ h1_le_d hk1
    calc (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P)
        ≤ d * (q * d ^ 3) ^ k := hpeierls
      _ ≤ d ^ k * (q * d ^ 3) ^ k := mul_le_mul_of_nonneg_right hd_le_dk (by positivity)
      _ = (q * d ^ 4) ^ k := by rw [← mul_pow]; congr 1; ring
      _ ≤ ((1 / 64 : ℝ) ^ 12) ^ k := pow_le_pow_left₀ (by positivity) hfac k
      _ ≤ (1 / 64 : ℝ) ^ ℓ := by
          rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ_le_12k
  calc (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (⋃ P ∈ ℱ, E P)
      ≤ ∑ P ∈ ℱ, (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E P) :=
        measureReal_biUnion_finset_le ℱ E
    _ ≤ ∑ _P ∈ ℱ, ((1 / 64 : ℝ) ^ ℓ) := Finset.sum_le_sum hterm
    _ = (ℱ.card : ℝ) * ((1 / 64 : ℝ) ^ ℓ) := by simp
    _ ≤ (16 * (ℓ : ℝ) ^ 4 * (16 : ℝ) ^ ℓ) * ((1 / 64 : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_right hcard_F (by positivity)
    _ = 16 * (ℓ : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ ℓ) := by
        rw [mul_assoc (16 * (ℓ : ℝ) ^ 4), ← mul_pow]; norm_num

/-! ## Section 8: `δ ≤ 1 / 50` Convolved-Plaquette Re-Entry Certificates & Creutz `SU(2)` Real-Staple Quaternion Linearity -/

private lemma half_log_one_add_div_one_sub_le_one_fiftieth
    {η : ℝ} (h0 : 0 ≤ η) (hhi : η ≤ 19 / 1000) :
    0 ≤ (1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η)) ∧
    (1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η)) ≤ 1 / 50 := by
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  have hnn : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + η) / (1 - η)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div h1m).mpr (by linarith)))
  have hlog_le : Real.log ((1 + η) / (1 - η)) ≤ (1 + η) / (1 - η) - 1 := by
    have h := Real.add_one_le_exp (Real.log ((1 + η) / (1 - η)))
    rw [Real.exp_log hrat_pos] at h; linarith
  have hdiff : (1 / 2 : ℝ) * ((1 + η) / (1 - η) - 1) = η / (1 - η) := by
    field_simp [h1m.ne']; ring
  have hdiv : η / (1 - η) ≤ (19 / 1000 : ℝ) / (1 - 19 / 1000) := by
    calc η / (1 - η) ≤ η / (1 - 19 / 1000) :=
          div_le_div_of_nonneg_left h0 (by norm_num) (by linarith)
      _ ≤ (19 / 1000 : ℝ) / (1 - 19 / 1000) :=
          div_le_div_of_nonneg_right hhi (by norm_num)
  exact ⟨hnn, by linarith [show (19 / 1000 : ℝ) / (1 - 19 / 1000) ≤ 1 / 50 by norm_num]⟩

/-- **Certified Convolved `SU(2)` Plaquette Half-Log-Oscillation `0 ≤ δ ≤ 1 / 50` Re-Entry Windows**
(directly discharging the `0 ≤ δ ≤ 1 / 50` single-plaquette half-log-oscillation hypothesis of
Front-2 `SingleTorusFiniteRangeDobrushinReentry.lean`):
1. `m = 4` (`2 × 2` coarse plaquette) across `β ∈ (0, 11 / 10]` (`β ≤ 1.10`),
2. `m = 8` across `β ∈ (0, 12 / 5]` (`β ≤ 2.40`),
3. `m = 16` (`4 × 4` coarse plaquette) across `β ∈ (0, 7 / 2]` (`β ≤ 3.50`). -/
theorem convolvedCharacter_halfLogOscillation_le_one_fiftieth :
    (∀ β ∈ Set.Ioc (0 : ℝ) (11 / 10),
      convolvedCharacterL1Norm 4 β ≤ 19 / 1000 ∧
      0 ≤ (1 / 2 : ℝ) * Real.log ((1 + convolvedCharacterL1Norm 4 β) /
        (1 - convolvedCharacterL1Norm 4 β)) ∧
      (1 / 2 : ℝ) * Real.log ((1 + convolvedCharacterL1Norm 4 β) /
        (1 - convolvedCharacterL1Norm 4 β)) ≤ 1 / 50) ∧
    (∀ β ∈ Set.Ioc (0 : ℝ) (12 / 5),
      convolvedCharacterL1Norm 8 β ≤ 19 / 1000 ∧
      0 ≤ (1 / 2 : ℝ) * Real.log ((1 + convolvedCharacterL1Norm 8 β) /
        (1 - convolvedCharacterL1Norm 8 β)) ∧
      (1 / 2 : ℝ) * Real.log ((1 + convolvedCharacterL1Norm 8 β) /
        (1 - convolvedCharacterL1Norm 8 β)) ≤ 1 / 50) ∧
    (∀ β ∈ Set.Ioc (0 : ℝ) (7 / 2),
      convolvedCharacterL1Norm 16 β ≤ 19 / 1000 ∧
      0 ≤ (1 / 2 : ℝ) * Real.log ((1 + convolvedCharacterL1Norm 16 β) /
        (1 - convolvedCharacterL1Norm 16 β)) ∧
      (1 / 2 : ℝ) * Real.log ((1 + convolvedCharacterL1Norm 16 β) /
        (1 - convolvedCharacterL1Norm 16 β)) ≤ 1 / 50) := by
  have hnn : ∀ (m : ℕ) (β : ℝ), 0 < β → 0 ≤ convolvedCharacterL1Norm m β := fun m β hβ =>
    tsum_nonneg fun k => mul_nonneg (by positivity)
      (pow_nonneg (su2CharacterRatio_pos _ hβ).le m)
  refine ⟨fun β hβ => ?_, fun β hβ => ?_, fun β hβ => ?_⟩
  · have hle : convolvedCharacterL1Norm 4 β ≤ 19 / 1000 :=
      (convolvedCharacterL1Norm_le_upperEnvelope (N_star := 2) (M := 3)
        (by decide) (by decide) (by decide) hβ.1 hβ.2 (by norm_num) (by norm_num)).trans
        (by norm_num [convolvedCharacterL1UpperEnvelope, besselIGeomUpperBound, besselIPartialSum,
          besselITerm, Finset.sum_range_succ, Nat.factorial])
    exact ⟨hle, half_log_one_add_div_one_sub_le_one_fiftieth (hnn 4 β hβ.1) hle⟩
  · have hle : convolvedCharacterL1Norm 8 β ≤ 19 / 1000 :=
      (convolvedCharacterL1Norm_le_upperEnvelope (N_star := 3) (M := 4)
        (by decide) (by decide) (by decide) hβ.1 hβ.2 (by norm_num) (by norm_num)).trans
        (by norm_num [convolvedCharacterL1UpperEnvelope, besselIGeomUpperBound, besselIPartialSum,
          besselITerm, Finset.sum_range_succ, Nat.factorial])
    exact ⟨hle, half_log_one_add_div_one_sub_le_one_fiftieth (hnn 8 β hβ.1) hle⟩
  · have hle : convolvedCharacterL1Norm 16 β ≤ 19 / 1000 :=
      (convolvedCharacterL1Norm_le_upperEnvelope (N_star := 4) (M := 5)
        (by decide) (by decide) (by decide) hβ.1 hβ.2 (by norm_num) (by norm_num)).trans
        (by norm_num [convolvedCharacterL1UpperEnvelope, besselIGeomUpperBound, besselIPartialSum,
          besselITerm, Finset.sum_range_succ, Nat.factorial])
    exact ⟨hle, half_log_one_add_div_one_sub_le_one_fiftieth (hnn 16 β hβ.1) hle⟩

/-- Real quaternion matrix subspace `ℝ · SU(2)` inside `Matrix (Fin 2) (Fin 2) ℂ`. -/
def IsSU2QuatMultiple (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 1 = star (M 0 0) ∧ M 1 0 = - star (M 0 1)

private lemma isSU2QuatMultiple_sun (g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    IsSU2QuatMultiple g.1 := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp g.2 with ⟨hu, hdet⟩
  have hstar_mul : star g.1 * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  let adj : Matrix (Fin 2) (Fin 2) ℂ := !![g.1 1 1, - g.1 0 1; - g.1 1 0, g.1 0 0]
  have hmul_adj : g.1 * adj = 1 := by
    have hdet2 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    ext i j; fin_cases i <;> fin_cases j
    · simp [adj, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet2
    · simp [adj, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [adj, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [adj, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet2
  have heq : star g.1 = adj := by
    calc star g.1 = star g.1 * (g.1 * adj) := by rw [hmul_adj, mul_one]
      _ = (star g.1 * g.1) * adj := (Matrix.mul_assoc _ _ _).symm
      _ = adj := by rw [hstar_mul, one_mul]
  have h11 := congrFun (congrFun heq 1) 1
  have h01 := congrFun (congrFun heq 0) 1
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, adj,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h11 h01
  refine ⟨?_, ?_⟩
  · simpa using congrArg star h11
  · simpa [star_neg] using congrArg star h01

private lemma isSU2QuatMultiple_finsetSum {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (A : ι → _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    IsSU2QuatMultiple (∑ i ∈ s, ((w i : ℂ) • (A i).1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsSU2QuatMultiple]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rcases isSU2QuatMultiple_sun (A a) with ⟨ha1, ha2⟩
      rcases ih with ⟨hs1, hs2⟩
      refine ⟨?_, ?_⟩
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ha1, hs1, star_add, star_mul]
        rw [Complex.star_def, Complex.conj_ofReal]; ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ha2, hs2, star_add, star_mul]
        rw [Complex.star_def, Complex.conj_ofReal]; ring

private lemma isSU2QuatMultiple_polar_decomposition
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU2QuatMultiple M) :
    M.det = ((Complex.normSq (M 0 0) + Complex.normSq (M 0 1) : ℝ) : ℂ) ∧
    0 ≤ M.det.re ∧
    ∃ W : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      M = ((Real.sqrt M.det.re : ℝ) : ℂ) • W.1 := by
  rcases hM with ⟨h11, h10⟩
  have hdet : M.det = ((Complex.normSq (M 0 0) + Complex.normSq (M 0 1) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two, h11, h10]
    simp [Complex.mul_conj, sub_neg_eq_add]
  have hre : M.det.re = Complex.normSq (M 0 0) + Complex.normSq (M 0 1) := by
    rw [hdet, Complex.ofReal_re]
  have hnn : 0 ≤ M.det.re := by
    rw [hre]; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  refine ⟨hdet, hnn, ?_⟩
  by_cases h0 : M.det.re = 0
  · refine ⟨1, ?_⟩
    rw [h0, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    have hn00 : Complex.normSq (M 0 0) = 0 := by
      nlinarith [hre, h0, Complex.normSq_nonneg (M 0 0), Complex.normSq_nonneg (M 0 1)]
    have hn01 : Complex.normSq (M 0 1) = 0 := by
      nlinarith [hre, h0, Complex.normSq_nonneg (M 0 0), Complex.normSq_nonneg (M 0 1)]
    have hm00 : M 0 0 = 0 := Complex.normSq_eq_zero.mp hn00
    have hm01 : M 0 1 = 0 := Complex.normSq_eq_zero.mp hn01
    ext i j; fin_cases i <;> fin_cases j <;> simp [h11, h10, hm00, hm01]
  · have hpos : 0 < M.det.re := lt_of_le_of_ne hnn (Ne.symm h0)
    let γ : ℝ := Real.sqrt M.det.re
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hpos
    have hγ_sq : γ ^ 2 = M.det.re := Real.sq_sqrt hnn
    have hMM : M * star M = (M.det.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, h11, h10, hre, Complex.mul_conj] <;> ring
    let Wmat : Matrix (Fin 2) (Fin 2) ℂ := ((γ⁻¹ : ℝ) : ℂ) • M
    have hW_mem : Wmat ∈ _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · dsimp only [Wmat]
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
          hMM, smul_smul, smul_smul]
        have hc : ((γ⁻¹ : ℝ) : ℂ) * ((γ⁻¹ : ℝ) : ℂ) * (M.det.re : ℂ) = 1 := by
          rw [← hγ_sq]; push_cast; field_simp [hγ_pos.ne']
        rw [hc, one_smul]
      · dsimp only [Wmat]
        rw [Matrix.det_smul, Fintype.card_fin, hdet, ← hre, ← hγ_sq]
        push_cast; field_simp [hγ_pos.ne']
    refine ⟨⟨Wmat, hW_mem⟩, ?_⟩
    dsimp only [Wmat]
    rw [smul_smul]
    have hc : ((γ : ℂ) * ((γ⁻¹ : ℝ) : ℂ)) = 1 := by push_cast; field_simp [hγ_pos.ne']
    rw [hc, one_smul]

private lemma integral_exp_half_re_trace_quatMultiple
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU2QuatMultiple M) :
    let γ := Real.sqrt M.det.re
    (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      Real.exp ((M * g.1).trace.re / 2)
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) =
    Real.exp γ *
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 γ := by
  intro γ
  obtain ⟨_, _, W, hMW⟩ := isSU2QuatMultiple_polar_decomposition hM
  let K : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 → ℝ := fun u =>
    Real.exp γ *
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel γ u *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 0 u)
  have hrew : ∀ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      Real.exp ((M * g.1).trace.re / 2) = K (MeasurableEquiv.mulLeft W g) := fun g => by
    have hml : MeasurableEquiv.mulLeft W g = W * g := rfl
    rw [hml]
    dsimp only [K,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_zero,
      mul_one, ← Real.exp_add, hMW, Matrix.smul_mul, Matrix.trace_smul]
    congr 1
    have htr' : ((γ : ℂ) • (W.1 * g.1).trace).re = γ * (W * g).1.trace.re := by
      simp [smul_eq_mul]
    rw [htr']; ring
  simp_rw [hrew]
  rw [(measurePreserving_mul_left
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2) W).integral_comp' K]
  dsimp only [K]
  rw [integral_const_mul]
  rfl

/-- **Creutz `SU(2)` Real-Weighted Staple Single-Link Partition Function Identity**:
For any finite family of `SU(2)` staple holonomies `A : ι → SUN 2` and real couplings `w : ι → ℝ`,
`∫ g : SUN 2, exp ((1 / 2) ∑ i, w i * Re Tr((A i * g).1)) ∂(sunHaar 2) = exp γ * Z₁(γ)`,
where `γ = √(Re det(∑ i, (w i : ℂ) • (A i).1)) ≥ 0`. -/
theorem integral_exp_sum_re_trace_su2_eq_wilsonCharacterCoeff
    {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (A : ι → _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : ι, ((w i : ℂ) • (A i).1)
    let γ : ℝ := Real.sqrt M.det.re
    (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      Real.exp ((1 / 2 : ℝ) * ∑ i : ι, w i * ((A i * g).1.trace.re))
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) =
    Real.exp γ *
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 γ := by
  intro M γ
  have hcongr : (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      Real.exp ((1 / 2 : ℝ) * ∑ i : ι, w i * ((A i * g).1.trace.re))) =
      fun g => Real.exp ((M * g.1).trace.re / 2) := by
    funext g; congr 1
    dsimp only [M]
    rw [Matrix.sum_mul,
      show (∑ x : ι, ((w x : ℂ) • (A x).1) * g.1).trace =
        ∑ x : ι, (((w x : ℂ) • (A x).1) * g.1).trace from
        map_sum (Matrix.traceLinearMap (Fin 2) ℂ ℂ) _ _,
      Complex.re_sum]
    have hsum : (∑ x : ι, (((w x : ℂ) • (A x).1) * g.1).trace.re) =
        ∑ i : ι, w i * ((A i * g).1.trace.re) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul]
      simp [smul_eq_mul]
    rw [hsum]; ring
  rw [hcongr]
  exact integral_exp_half_re_trace_quatMultiple (isSU2QuatMultiple_finsetSum Finset.univ w A)

/-- **Closed-Form Authentic Two-Plaquette `SUN 2` Haar Convolution Identity**:
For all `α, β : ℝ` and `A, B : SUN 2`,
`∫ g : SUN 2, wilsonPlaquetteKernel α (A * g) * wilsonPlaquetteKernel β (g⁻¹ * B) ∂(sunHaar 2) =
  exp (γ - α - β) * wilsonCharacterCoeff 0 γ`,
where `γ = √(α² + β² + 2 * α * β * halfTrace (A * B))`. -/
theorem integral_wilsonPlaquetteKernel_two_convolve_eq
    (α β : ℝ) (A B : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    let γ : ℝ := Real.sqrt (α ^ 2 + β ^ 2 +
      2 * α * β * _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace (A * B))
    (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α (A * g) *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel β (g⁻¹ * B))
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) =
    Real.exp (γ - α - β) *
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 γ := by
  intro γ
  let w : Fin 2 → ℝ := ![α, β]
  let S : Fin 2 → _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 := ![A, B⁻¹]
  let M : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : Fin 2, ((w i : ℂ) • (S i).1)
  have hM_det : M.det.re = α ^ 2 + β ^ 2 +
      2 * α * β * _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace (A * B) := by
    have hM_eq : M = A.1 * ((α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (β : ℂ) • (A⁻¹ * B⁻¹).1) := by
      dsimp only [M, w, S]
      rw [Fin.sum_univ_two, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Submonoid.coe_mul]
      rw [← Matrix.mul_assoc, show A.1 * (A⁻¹).1 = 1 from Subtype.ext_iff.mp (mul_inv_cancel A),
        Matrix.one_mul]
    have hdetA : A.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp A.2).2
    let W := A⁻¹ * B⁻¹
    have hdetW : W.1 0 0 * W.1 1 1 - W.1 0 1 * W.1 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using (Matrix.mem_specialUnitaryGroup_iff.mp W.2).2
    have hM_detC : M.det = (α : ℂ) ^ 2 + (β : ℂ) ^ 2 + (α : ℂ) * (β : ℂ) * W.1.trace := by
      rw [hM_eq, Matrix.det_mul, hdetA, one_mul, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_add,
        Matrix.trace_fin_two]
      linear_combination (β : ℂ) ^ 2 * hdetW
    have hW_tr : W.1.trace.re = (A * B).1.trace.re := by
      have hWinv : W = (B * A)⁻¹ := (_root_.mul_inv_rev B A).symm
      rw [hWinv, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.re_trace_sun_inv]
      change (B.1 * A.1).trace.re = (A.1 * B.1).trace.re
      rw [Matrix.trace_mul_comm]
    have hre : M.det.re = α ^ 2 + β ^ 2 + α * β * W.1.trace.re := by
      have h := congrArg Complex.re hM_detC
      simpa [sq] using h
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace
    rw [hre, hW_tr]; ring
  have hγ_eq : Real.sqrt M.det.re = γ := by rw [hM_det]
  have hpt : (fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel α (A * g) *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel β (g⁻¹ * B)) =
      fun g => Real.exp (-(α + β)) *
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin 2, w i * ((S i * g).1.trace.re)) := by
    funext g
    dsimp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace, w, S]
    rw [Fin.sum_univ_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have htrB : (g⁻¹ * B).1.trace.re = (B⁻¹ * g).1.trace.re := by
      rw [← _root_.TruthMines.Core.MeasureTheory.GaugeTheory.re_trace_sun_inv (g⁻¹ * B),
        _root_.mul_inv_rev, inv_inv]
    rw [htrB]; ring
  rw [hpt, integral_const_mul, integral_exp_sum_re_trace_su2_eq_wilsonCharacterCoeff w S,
    hγ_eq, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma strictMonoOn_exp_mul_wilsonCharacterCoeff_zero :
    StrictMonoOn (fun γ : ℝ =>
      Real.exp γ *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 γ)
      (Set.Ici 0) := by
  have heq : (fun γ : ℝ => Real.exp γ *
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 γ) =
      fun γ => (2 / Real.pi) *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment 1 0 γ := by
    funext γ
    rw [wilsonCharacterCoeff_zero_eq_angularMoment γ, ← mul_assoc,
      show Real.exp γ * ((2 / Real.pi) * Real.exp (-γ)) = (2 / Real.pi) * (Real.exp γ * Real.exp (-γ)) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [heq]
  have hd : ∀ γ : ℝ, HasDerivAt (fun t => (2 / Real.pi) *
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment 1 0 t)
      ((2 / Real.pi) *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment 1 1 γ) γ :=
    fun γ => (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.hasDerivAt_angularMoment 1 0 γ).const_mul _
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((continuous_iff_continuousAt.mpr fun γ => (hd γ).continuousAt).continuousOn) ?_
  intro γ hγ_int
  have hγ : 0 < γ := by simpa [interior_Ici] using hγ_int
  rw [(hd γ).deriv]
  have hm0 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment_zero_pos 1 γ
  have hadj := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio_pos 1 hγ
  have hm1_pos : 0 < _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.angularMoment 1 1 γ := by
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.adjacentRatio at hadj
    exact (div_pos_iff_of_pos_right hm0).mp hadj
  exact mul_pos (by positivity) hm1_pos

/-- **Sharp `O(β²)` Non-Perturbative Sandwich on the Authentic Two-Plaquette `SUN 2` Convolution**:
For all `β ≥ 0` and `A, B : SUN 2`,
`exp (- 2 * β) ≤ ∫ g : SUN 2, K_β(A * g) * K_β(g⁻¹ * B) ∂(sunHaar 2) ≤ wilsonCharacterCoeff 0 (2 * β)`. -/
theorem integral_wilsonPlaquetteKernel_two_convolve_mem_Icc
    {β : ℝ} (hβ : 0 ≤ β)
    (A B : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    Real.exp (- (2 * β)) ≤
      (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel β (A * g) *
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel β (g⁻¹ * B))
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) ∧
    (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel β (A * g) *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel β (g⁻¹ * B))
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 (2 * β) := by
  rw [integral_wilsonPlaquetteKernel_two_convolve_eq β β A B]
  set x := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace (A * B)
  have hx_abs : |x| ≤ 1 := by
    have h := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.abs_spinCharacter_le 1 (A * B)
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_one] at h
    dsimp only [x, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
  rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
  set γ := Real.sqrt (β ^ 2 + β ^ 2 + 2 * β * β * x)
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_le : γ ≤ 2 * β := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * β)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg β])
  have hmono := strictMonoOn_exp_mul_wilsonCharacterCoeff_zero.monotoneOn
  have h0_val : Real.exp 0 *
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 0 = 1 := by
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonPlaquetteKernel
    simp [Measure.real, measure_univ]
  have hlo := hmono (le_refl (0 : ℝ)) hγ_nn hγ_nn
  have hhi := hmono hγ_nn (Set.mem_Ici.mpr (by positivity : 0 ≤ 2 * β)) hγ_le
  dsimp only at hlo hhi
  rw [h0_val] at hlo
  have hrew : Real.exp (γ - β - β) *
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 γ =
      Real.exp (-(2 * β)) *
        (Real.exp γ *
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 γ) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew]
  refine ⟨?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
  · calc Real.exp (-(2 * β)) *
          (Real.exp γ *
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 γ)
        ≤ Real.exp (-(2 * β)) *
          (Real.exp (2 * β) *
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 (2 * β)) :=
          mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le
      _ = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 (2 * β) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ## Section 9: Exact Group-Level Even-Plaquette Detail Holonomy & All-`V` Non-Perturbative Jensen Lower Bound on `periodicAxisCoarseWeight` -/

private lemma liftCoarseEvenSite_val_and_project_local
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (y : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M)) :
    let x := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y
    (x μ₀).val % 2 = 0 ∧
    ¬(((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ₀) μ₀).val % 2 = 0) ∧
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite μ₀ M x = y ∧
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite μ₀ M
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ₀) = y := by
  intro x
  have hy_lt : (y μ₀).val < M := by
    simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim] using ZMod.val_lt (y μ₀)
  have hx_val : (x μ₀).val = 2 * (y μ₀).val := by
    simp only [x, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite, ↓reduceIte]
    exact ZMod.val_natCast_of_lt (by omega)
  have hsh_val : ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ₀) μ₀).val =
      2 * (y μ₀).val + 1 := by
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.val_shiftSite_self_of_lt (by omega), hx_val]
  have hproj_x : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite μ₀ M x = y := by
    ext ν; by_cases hν : ν = μ₀
    · subst hν
      simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite, ↓reduceIte, hx_val]
      rw [show 2 * (y ν).val / 2 = (y ν).val by omega, ZMod.natCast_zmod_val]
    · simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite,
        x, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite, hν, ↓reduceIte]
      have hlt : (y ν).val < L ν := by
        simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim,
          Function.update_of_ne hν] using ZMod.val_lt (y ν)
      rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
  have hproj_sh : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite μ₀ M
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ₀) = y := by
    ext ν; by_cases hν : ν = μ₀
    · subst hν
      simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite, ↓reduceIte, hsh_val]
      rw [show (2 * (y ν).val + 1) / 2 = (y ν).val by omega, ZMod.natCast_zmod_val]
    · simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite, hν,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite] using congrFun hproj_x ν
  exact ⟨by rw [hx_val]; omega, by rw [hsh_val]; omega, hproj_x, hproj_sh⟩

/-- **All-`N`, All-`φ`, All-`V` Exact Group-Level Even-Plaquette Holonomy Identity**:
For **every** `N : ℕ`, balancing map `φ : SUN N → SUN N`, coarse configuration `V`, detail field
`Ξ`, and transverse coarse link `e`, `V` and `φ(Ξ e)` cancel at the group-element level in
`evenIntraPairPlaquette μ₀ M e`, yielding `(Ξ e)` (when `μ₀ < e.1.2`) or `(Ξ e)⁻¹` (when
`e.1.2 < μ₀`). -/
theorem plaquetteHolonomy_evenIntraPairPlaquette_reconstructPeriodicAxisCfg
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN N →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN N)
    (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig N
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M))
    (Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.TransverseCoarseLink L μ₀ M →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN N)
    (e : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.TransverseCoarseLink L μ₀ M) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
        (evenIntraPairPlaquette μ₀ M e) =
      if μ₀ < e.1.2 then Ξ e else (Ξ e)⁻¹ := by
  let y := e.1.1
  let j := e.1.2
  have hj : j ≠ μ₀ := e.2
  let x := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y
  let U := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ
  obtain ⟨hx_ev, hsh_odd, hproj_x, hproj_sh⟩ := liftCoarseEvenSite_val_and_project_local heven y
  change (x μ₀).val % 2 = 0 at hx_ev
  change ¬(((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ₀) μ₀).val % 2 = 0) at hsh_odd
  change _root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite μ₀ M x = y at hproj_x
  change _root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite μ₀ M
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ₀) = y at hproj_sh
  have he_eq : (⟨(y, j), hj⟩ :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.TransverseCoarseLink L μ₀ M) = e := by
    ext1; exact Prod.ext rfl rfl
  have hU1 : U (x, μ₀) = 1 :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_mem _ _
      (by simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest, hx_ev])
  have hU3 : U (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x j, μ₀) = 1 :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_mem _ _
      (by simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite,
        Function.update_of_ne (Ne.symm hj), hx_ev])
  have hU4 : U (x, j) = (φ (Ξ e))⁻¹ * V (y, j) := by
    dsimp only [U, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_notMem _ _
      (by simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest, hj])]
    simp [hj, hx_ev, hproj_x, he_eq,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructAxisChordCfg]
  have hU2 : U (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ₀, j) =
      Ξ e * ((φ (Ξ e))⁻¹ * V (y, j)) := by
    dsimp only [U, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_notMem _ _
      (by simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest, hj])]
    simp [hj, hsh_odd, hproj_sh, he_eq,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructAxisChordCfg]
  unfold evenIntraPairPlaquette
  by_cases hlt : μ₀ < e.1.2
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    change _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U ⟨(x, μ₀, j), hlt⟩ = Ξ e
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
    dsimp only; rw [hU1, hU2, hU3, hU4]; group
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    have hlt' : j < μ₀ := lt_of_le_of_ne (not_lt.mp hlt) hj
    change _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U ⟨(x, j, μ₀), hlt'⟩ = (Ξ e)⁻¹
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
    dsimp only; rw [hU4, hU3, hU2, hU1]; group

/-- **Exact `V`-Independent Unit Mean Defect of Even Longitudinal Plaquettes Under Detail Haar**:
For every balancing map `φ : SUN 2 → SUN 2`, coarse configuration `V`, and transverse coarse link `e`,
`∫ Ξ, (1 - Re Tr U_{evenIntraPairPlaquette μ₀ M e}(reconstructPeriodicAxisCfg φ μ₀ M V Ξ) / 2)
  ∂(transverseDetailHaar 2 L μ₀ M) = 1`. -/
theorem integral_evenIntraPairPlaquette_defect_eq_one
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
    (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M))
    (e : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.TransverseCoarseLink L μ₀ M) :
    (∫ Ξ, (1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
        (evenIntraPairPlaquette μ₀ M e)).1.trace.re) / 2)
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.transverseDetailHaar 2 L μ₀ M)) = 1 := by
  have hpt : (fun Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.TransverseCoarseLink L μ₀ M →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
        (evenIntraPairPlaquette μ₀ M e)).1.trace.re) / 2) =
      fun Ξ => 1 - (Ξ e).1.trace.re / 2 := by
    funext Ξ
    rw [plaquetteHolonomy_evenIntraPairPlaquette_reconstructPeriodicAxisCfg heven φ V Ξ e]
    by_cases hlt : μ₀ < e.1.2
    · simp [hlt]
    · simp [hlt, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.re_trace_sun_inv]
  rw [hpt]
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.transverseDetailHaar
  have heval := MeasureTheory.integral_comp_eval
    (μ := fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.TransverseCoarseLink L μ₀ M =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
    (i := e)
    (f := fun g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 => 1 - g.1.trace.re / 2)
    ((continuous_const.sub (continuous_su2_re_trace.div_const 2)).aestronglyMeasurable)
  rw [heval]
  have htr0 : (∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      g.1.trace.re ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) = 0 := by
    have hsp := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.integral_spinCharacter_mul 1 0
    simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_one,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_zero] using hsp
  rw [integral_sub (integrable_const 1)
    ((continuous_su2_re_trace.div_const 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    integral_const, integral_div, htr0]
  simp [Measure.real, measure_univ]

/-- **All-`N`, All-`φ`, All-`V` Non-Perturbative Gibbs–Bogoliubov–Feynman Lower Bound on
`periodicAxisCoarseWeight`** (lower-bound companion to
`periodicAxisCoarseWeight_su2GeodesicMidpoint_le_subGaussian_pow`):
For every `N : ℕ`, measurable balancing map `φ : SUN N → SUN N`, `β : ℝ`, and coarse configuration
`V`,
`exp (- ∫ Ξ, wilsonAction β (reconstructPeriodicAxisCfg φ μ₀ M V Ξ) ∂(transverseDetailHaar N L μ₀ M))
  ≤ periodicAxisCoarseWeight φ μ₀ M β V`. -/
theorem periodicAxisCoarseWeight_ge_exp_neg_actionIntegral
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M]
    (φ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN N →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN N)
    (hφ : Measurable φ) (β : ℝ)
    (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig N
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M)) :
    Real.exp (- (∫ Ξ,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.transverseDetailHaar N L μ₀ M))) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.periodicAxisCoarseWeight φ μ₀ M β V := by
  let μ_det := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.transverseDetailHaar N L μ₀ M
  have hrec_meas :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.measurable_reconstructPeriodicAxisCfg φ hφ μ₀ M V
  let f := fun Ξ => - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
  have hf_meas : Measurable f :=
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_wilsonAction β).neg.measurable.comp
      hrec_meas
  have hbd : ∀ Ξ, |f Ξ| ≤ |β| * (2 * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) : ℝ)) := by
    intro Ξ
    dsimp only [f]
    rw [abs_neg]
    have hlo := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.exp_neg_le_boltzmannWeight β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
    have hhi := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight_le_exp β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight at hlo hhi
    rw [Real.exp_le_exp] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf_int : Integrable f μ_det :=
    Integrable.of_bound hf_meas.aestronglyMeasurable
      (|β| * (2 * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) : ℝ)))
      (Filter.Eventually.of_forall fun Ξ => by rw [Real.norm_eq_abs]; exact hbd Ξ)
  have hexp_int : Integrable (fun Ξ => Real.exp (f Ξ)) μ_det :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hf_meas).aestronglyMeasurable
      (Real.exp (|β| * (2 * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) : ℝ))))
      (Filter.Eventually.of_forall fun Ξ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact (abs_le.mp (hbd Ξ)).2)
  have hj := exp_integral_le_integral_exp_prob μ_det hf_int hexp_int
  have hmean : (∫ Ξ, f Ξ ∂μ_det) =
      - (∫ Ξ, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg φ μ₀ M V Ξ) ∂μ_det) :=
    integral_neg _
  rw [hmean] at hj
  exact hj

end TruthMines.YangMills4DMassGap
