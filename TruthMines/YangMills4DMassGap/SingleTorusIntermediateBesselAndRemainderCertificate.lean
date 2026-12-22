module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Data.Nat.Choose.Vandermonde
public import TruthMines.Core.MeasureTheory.GaugeTheory.FourAxisPlaquetteChessboard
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
  let actFn := fun uC : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
    - _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)
  have hact_cont : Continuous actFn := by
    have hB_c := (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_boltzmannWeight 1).comp
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_forestChordEmbed (N := 2) T)
    have heq : actFn = fun uC => β * Real.log
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight 1
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC)) := by
      funext uC; unfold actFn _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction
      rw [Real.log_exp]; ring
    rw [heq]
    exact continuous_const.mul (Continuous.log hB_c fun _ =>
      ne_of_gt (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight_pos 1 _))
  have hjensen := exp_integral_le_integral_exp_prob P_Ω
    (hact_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hact_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hact_le := wilsonAction_integral_treeSymmetricBall_le hL2 hβ hr₀ hr_lt1
  have hmean_ge : - (48 * β * (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) * r ^ 2) ≤
      ∫ uC, actFn uC ∂P_Ω := by
    dsimp only [P_Ω, actFn]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, integral_neg]
    change _ ≤ (μ_pi.real Set.univ)⁻¹ * (- ∫ uC, _ ∂μ_pi)
    rw [le_inv_mul_iff₀ hW_pos]; linarith
  have hexp_le : Real.exp (- (48 * β *
      (Fintype.card (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L) : ℝ) * r ^ 2)) *
      μ_pi.real Set.univ ≤ ∫ uC,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) ∂μ_pi := by
    have h1 := (Real.exp_le_exp.mpr hmean_ge).trans hjensen
    dsimp only [P_Ω, actFn] at h1
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h1
    have hm := (le_inv_mul_iff₀ hW_pos).mp h1
    rwa [mul_comm (μ_pi.real Set.univ)] at hm
  have hle_Z : (∫ uC, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed T uC) ∂μ_pi) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_eq_chordHaar_integral 2 L
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.isRankedForest_maximalAxialCombTree L) β]
    have hpi_eq : μ_pi =
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.chordHaar 2 T).restrict
          (Set.univ.pi fun _ => B) := by
      change (Measure.pi fun _ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.ChordLinkSub T => ν) =
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.chordHaar 2 T).restrict
          (Set.univ.pi fun _ => B)
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.restrict_apply (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
      have hinter : (Set.univ.pi s) ∩ (Set.univ.pi fun _ => B) =
          Set.univ.pi (fun i => s i ∩ B) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_univ_pi]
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
  refine le_trans ?_ (hexp_le.trans hle_Z)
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
      Real.exp (- (β * (δ - 48 * r ^ 2))) *
        (c⁻¹) ^ ((3 : ℝ) + 1 / (V : ℝ)) := by
  intro c V
  rcases p with ⟨⟨x₀, ⟨μ, ν⟩⟩, hμν⟩
  have hV_pos_nat : 0 < V := Fintype.card_pos_iff.mpr ⟨0⟩
  have hV_ne : V ≠ 0 := hV_pos_nat.ne'
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV_pos_nat
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by
    rcases heven α with ⟨m, hm⟩; have := NeZero.ne (L α); omega
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hRHS_nn : 0 ≤ Real.exp (- (β * (δ - 48 * r ^ 2))) *
      (c⁻¹) ^ ((3 : ℝ) + 1 / (V : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hcinv_pos.le _)
  refine le_of_pow_le_pow_left₀ hV_ne hRHS_nn ?_
  have hset :
      { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
        δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U
          ⟨(x₀, (μ, ν)), hμν⟩).1.trace.re) / 2 } =
      { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
        ∀ x ∈ ({x₀} : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)),
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U
            ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } := by
    ext U; simp
  rw [hset]
  have hchess :
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U | ∀ x ∈ ({x₀} : Finset (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D L)),
          δ ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U
            ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 }) ^ V ≤
        (Real.exp (- (β * δ))) ^ V *
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ := by
    have hraw :=
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le
        (by decide : 1 ≤ 2) L μ ν hμν heven hperp hβ δ {x₀}
    simpa only [Nat.cast_ofNat, Finset.card_singleton, mul_one, pow_one] using hraw
  have hZ_ge := su2_partitionFunction_ge_of_treeSymmetricBall L hL2 hβ hr₀ hr₁.le
  have hlow_pos : 0 < Real.exp (- (48 * β * (V : ℝ) * r ^ 2)) * c ^ (3 * V + 1) :=
    mul_pos (Real.exp_pos _) (pow_pos hc_pos _)
  have hinv_le : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β)⁻¹ ≤
      Real.exp (48 * β * (V : ℝ) * r ^ 2) * (c⁻¹) ^ (3 * V + 1) :=
    (inv_anti₀ hlow_pos hZ_ge).trans (le_of_eq (by rw [mul_inv, Real.exp_neg, inv_inv, inv_pow]))
  refine hchess.trans ((mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans (le_of_eq ?_))
  rw [mul_pow, ← Real.rpow_natCast (c⁻¹ ^ ((3 : ℝ) + 1 / (V : ℝ))) V,
    ← Real.rpow_mul hcinv_pos.le]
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

end TruthMines.YangMills4DMassGap
