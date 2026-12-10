import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Binary Entropy and the Exact Stationary Ceiling Constant of Liu's Protocol Framework

For natural-logarithm binary Shannon entropy `binEntropy x = -x ln x - (1 - x) ln(1 - x)` on
`[0, 1]`, the stationary functional governing the limit of conditionally i.i.d. entropy protocols
for Frankl's union-closed sets conjecture is

`ceilingProfile x = x * binEntropy x - (1 / 2) * binEntropy (x ^ 2)`,

with universal threshold limit

`liuCeilingConst = 1 / 2 - (⨆ x ∈ Icc 0 1, ceilingProfile x) / ln 2`.

This module proves:
1. Basic analytic properties of `binEntropy` on `[0, 1]`, including concavity, strict monotonicity
   on `[0, 1 / 2]`, and the sharp global upper bound `binEntropy x ≤ ln 2`.
2. Uniqueness of the interior stationary root `liuCeilingRoot ∈ (0, 1)` solving
   `-(1 - r) ln(1 - r) - r ln(1 + r) = 0`, strict global maximality of `ceilingProfile` at
   `liuCeilingRoot`, and the closed-form stationary identity
   `liuCeilingConst = 1 / 2 - (1 - liuCeilingRoot) * ln(1 + liuCeilingRoot) / (2 * ln 2)`.
3. Pure-kernel ten-digit rational enclosures
   `6909077387 / 10000000000 < liuCeilingRoot < 6909077388 / 10000000000` and
   `3828852599 / 10000000000 < liuCeilingConst < 38288526 / 100000000`,
   together with `0 < liuTangencyTau < 1 / 2` for the ceiling-tangency coupling parameter
   `liuTangencyTau = (1 / 2 - liuCeilingRoot ^ 2) / (liuCeilingRoot ^ 2 * (1 - liuCeilingRoot) ^ 2)`.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosedProtocolCeiling

open Real Set

/-! ### Section 1: Natural-logarithm binary entropy on `[0, 1]` -/

/-- Natural-logarithm binary Shannon entropy `h(x) = -x ln x - (1 - x) ln(1 - x)`. -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

lemma binEntropy_eq_negMulLog (x : ℝ) :
    binEntropy x = Real.negMulLog x + Real.negMulLog (1 - x) := by
  simp only [binEntropy, Real.negMulLog]
  ring

@[simp]
lemma binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy]

@[simp]
lemma binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy]

lemma binEntropy_symm (x : ℝ) : binEntropy (1 - x) = binEntropy x := by
  unfold binEntropy
  ring_nf

lemma binEntropy_half : binEntropy (1 / 2) = Real.log 2 := by
  unfold binEntropy
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub]
  have hlog : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog]
  ring

lemma continuous_binEntropy : Continuous binEntropy := by
  have h1 : Continuous (fun x : ℝ => -x * Real.log x) := by
    have hc : Continuous (fun x : ℝ => -(x * Real.log x)) := Real.continuous_mul_log.neg
    convert hc using 1
    ext x
    ring
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact h1.sub h2

lemma binEntropy_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < binEntropy x := by
  have hlog1 : Real.log x < 0 := Real.log_neg hx0 hx1
  have hlog2 : Real.log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx1) (sub_lt_self 1 hx0)
  unfold binEntropy
  nlinarith

lemma binEntropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEntropy x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · simp
    · exact le_of_lt (binEntropy_pos hx0' hx1')

lemma concaveOn_binEntropy : ConcaveOn ℝ (Icc 0 1) binEntropy := by
  have h1 : ConcaveOn ℝ (Icc 0 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun _ hx => hx.1) (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Icc 0 1) (fun x : ℝ => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Ici (0 : ℝ) := sub_nonneg.mpr hx.2
    have hy' : 1 - y ∈ Ici (0 : ℝ) := sub_nonneg.mpr hy.2
    have hlin : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      linarith
    dsimp only
    rw [hlin]
    exact Real.concaveOn_negMulLog.2 hx' hy' ha hb hab
  have hsum := h1.add h2
  refine ⟨hsum.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hval := hsum.2 hx hy ha hb hab
  simpa only [Pi.add_apply, binEntropy_eq_negMulLog] using hval

lemma binEntropy_le_log_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binEntropy x ≤ Real.log 2 := by
  have hmem1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hmem2 : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hconc := concaveOn_binEntropy.2 hmem1 hmem2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : (1 : ℝ) / 2 * x + 1 / 2 * (1 - x) = 1 / 2 := by ring
  rw [hmid, binEntropy_half, binEntropy_symm] at hconc
  linarith

lemma hasDerivAt_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEntropy (Real.log (1 - x) - Real.log x) x := by
  have d1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-Real.log x - 1) x := by
    have dt : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id' x).mul (Real.hasDerivAt_log (ne_of_gt hx0))
    rw [one_mul, mul_inv_cancel₀ (ne_of_gt hx0)] at dt
    have dneg : HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-(Real.log x + 1)) x := dt.neg
    have hfun : (fun t : ℝ => -t * Real.log t) = (fun t : ℝ => -(t * Real.log t)) := by
      ext t
      ring
    rw [hfun]
    convert dneg using 1
    ring
  have d2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
    have dsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      convert h using 1
      ring
    have dlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
      have h := (Real.hasDerivAt_log (ne_of_gt (sub_pos.mpr hx1))).comp x dsub
      change HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * -1) x at h
      convert h using 1
      ring
    have dmul : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * (-(1 - x)⁻¹)) x := dsub.mul dlog
    convert dmul using 1
    have hne : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
    field_simp [hne]
    ring
  have dtot : HasDerivAt binEntropy ((-Real.log x - 1) - (-Real.log (1 - x) - 1)) x :=
    d1.sub d2
  convert dtot using 1
  ring

lemma strictMonoOn_binEntropy_half : StrictMonoOn binEntropy (Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) continuous_binEntropy.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hd := hasDerivAt_binEntropy hx.1 (by linarith [hx.2])
  rw [hd.deriv, sub_pos]
  exact Real.log_lt_log hx.1 (by linarith [hx.2])

/-! ### Section 2: General `artanh` rational enclosures for `Real.log` -/

/-- Truncated `n`-term `2 * artanh(z)` series `∑_{j < n} 2 z^(2j + 1) / (2j + 1)`. -/
noncomputable def artanhSeries (n : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, 2 * z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)

/-- Outward rational upper bound for `2 * artanh(z)` on `[0, 1)`. -/
noncomputable def artanhSeriesUpper (n : ℕ) (z : ℝ) : ℝ :=
  artanhSeries n z + 2 * z ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - z ^ 2))

private lemma geom_even_sum_identity (n : ℕ) {t : ℝ} (hne : 1 - t ^ 2 ≠ 0) :
    (∑ j ∈ Finset.range n, 2 * t ^ (2 * j)) + 2 * t ^ (2 * n) / (1 - t ^ 2) =
      2 / (1 - t ^ 2) := by
  induction n with
  | zero =>
      simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep :
          2 * t ^ (2 * k) + 2 * t ^ (2 * (k + 1)) / (1 - t ^ 2) =
            2 * t ^ (2 * k) / (1 - t ^ 2) := by
        have hpow : t ^ (2 * (k + 1)) = t ^ (2 * k) * t ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        rw [hpow]
        field_simp [hne]
        ring
      linarith

private lemma hasDerivAt_artanhSeries (n : ℕ) (t : ℝ) :
    HasDerivAt (artanhSeries n) (∑ j ∈ Finset.range n, 2 * t ^ (2 * j)) t := by
  unfold artanhSeries
  have hterm : ∀ j ∈ Finset.range n,
      HasDerivAt (fun s : ℝ => 2 * s ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (2 * t ^ (2 * j)) t := by
    intro j _
    have hpos : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have hd := ((hasDerivAt_pow (2 * j + 1) t).const_mul (2 : ℝ)).div_const (2 * (j : ℝ) + 1)
    have hsub : 2 * j + 1 - 1 = 2 * j := Nat.add_sub_cancel _ 1
    have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
    have heq_d : 2 * (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j + 1 - 1)) / (2 * (j : ℝ) + 1) =
        2 * t ^ (2 * j) := by
      rw [hsub, hcast]
      field_simp [hpos]
    rwa [heq_d] at hd
  exact HasDerivAt.fun_sum hterm

/-- Two-sided rational `artanh` bounds for `ln(1 + z) - ln(1 - z)` when `z ∈ [0, 1)`. -/
lemma artanhSeries_bounds (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    artanhSeries n z ≤ Real.log (1 + z) - Real.log (1 - z) ∧
      Real.log (1 + z) - Real.log (1 - z) ≤ artanhSeriesUpper n z := by
  have hd_artanh : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt (fun s => Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
    intro t ht0 ht1
    have d1 : HasDerivAt (fun s => Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        have h : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
          (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)
        simpa using h
      have hc := hadd.log (by linarith)
      convert hc using 1
      ring
    have d2 : HasDerivAt (fun s => Real.log (1 - s)) (-(1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
        convert h using 1
        ring
      have hc := hsub.log (by linarith)
      convert hc using 1
      ring
    have ds := d1.sub d2
    convert ds using 1
    have hp : 1 + t ≠ 0 := by linarith
    have hm : 1 - t ≠ 0 := by linarith
    have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [hsq]
    field_simp [hp, hm]
    ring
  constructor
  · let f1 : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) - artanhSeries n t
    have hf1_0 : f1 0 = 0 := by
      simp [f1, artanhSeries]
    have hcont1 : ContinuousOn f1 (Icc 0 z) := by
      intro t ht
      exact ((hd_artanh t ht.1 (lt_of_le_of_lt ht.2 hz1)).sub
        (hasDerivAt_artanhSeries n t)).continuousAt.continuousWithinAt
    have hmono1 : MonotoneOn f1 (Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hcont1 ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hd_artanh t (le_of_lt ht.1) (lt_trans ht.2 hz1)).sub
          (hasDerivAt_artanhSeries n t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hz1
        have hd1 := (hd_artanh t (le_of_lt ht.1) ht1).sub (hasDerivAt_artanhSeries n t)
        change HasDerivAt f1 _ t at hd1
        rw [hd1.deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht1]
        have hid := geom_even_sum_identity n (ne_of_gt h1t)
        have hdiff : 2 / (1 - t ^ 2) - (∑ j ∈ Finset.range n, 2 * t ^ (2 * j)) =
            2 * t ^ (2 * n) / (1 - t ^ 2) := by linarith
        rw [hdiff]
        have ht_nn : 0 ≤ t := le_of_lt ht.1
        exact div_nonneg (by positivity) (le_of_lt h1t)
    have h0z : f1 0 ≤ f1 z := hmono1 ⟨le_refl 0, hz0⟩ ⟨hz0, le_refl z⟩ hz0
    dsimp [f1] at hf1_0 h0z
    linarith
  · have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz0, hz1]
    let cRem : ℝ := 2 / ((2 * (n : ℝ) + 1) * (1 - z ^ 2))
    let f2 : ℝ → ℝ := fun t =>
      (artanhSeries n t + cRem * t ^ (2 * n + 1)) - (Real.log (1 + t) - Real.log (1 - t))
    have hf2_0 : f2 0 = 0 := by
      simp [f2, artanhSeries]
    have hd_rem : ∀ t : ℝ,
        HasDerivAt (fun s => cRem * s ^ (2 * n + 1)) (2 * t ^ (2 * n) / (1 - z ^ 2)) t := by
      intro t
      have hc := (hasDerivAt_pow (2 * n + 1) t).const_mul cRem
      convert hc using 1
      dsimp [cRem]
      have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hne : 1 - z ^ 2 ≠ 0 := ne_of_gt h1z2
      have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hpos, hne]
    have hcont2 : ContinuousOn f2 (Icc 0 z) := by
      intro t ht
      exact (((hasDerivAt_artanhSeries n t).add (hd_rem t)).sub
        (hd_artanh t ht.1 (lt_of_le_of_lt ht.2 hz1))).continuousAt.continuousWithinAt
    have hmono2 : MonotoneOn f2 (Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hcont2 ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (((hasDerivAt_artanhSeries n t).add (hd_rem t)).sub
          (hd_artanh t (le_of_lt ht.1) (lt_trans ht.2 hz1))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hz1
        have hd2 := ((hasDerivAt_artanhSeries n t).add (hd_rem t)).sub
          (hd_artanh t (le_of_lt ht.1) ht1)
        change HasDerivAt f2 _ t at hd2
        rw [hd2.deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht1]
        have hid := geom_even_sum_identity n (ne_of_gt h1t)
        have hrew : (∑ j ∈ Finset.range n, 2 * t ^ (2 * j)) + 2 * t ^ (2 * n) / (1 - z ^ 2) -
              2 / (1 - t ^ 2) =
            2 * t ^ (2 * n) / (1 - z ^ 2) - 2 * t ^ (2 * n) / (1 - t ^ 2) := by linarith
        rw [hrew, sub_nonneg]
        have hle_den : 1 - z ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have ht_nn : 0 ≤ t := le_of_lt ht.1
        exact div_le_div_of_nonneg_left (by positivity) h1z2 hle_den
    have h0z : f2 0 ≤ f2 z := hmono2 ⟨le_refl 0, hz0⟩ ⟨hz0, le_refl z⟩ hz0
    have hrew_up : artanhSeries n z + cRem * z ^ (2 * n + 1) = artanhSeriesUpper n z := by
      unfold artanhSeriesUpper
      dsimp [cRem]
      ring
    dsimp [f2] at hf2_0 h0z
    linarith

/-- Two-sided rational bounds for `-ln y` when `0 < y ≤ 1`. -/
lemma neg_log_artanh_bounds (n : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    let z := (1 - y) / (1 + y)
    artanhSeries n z ≤ -Real.log y ∧ -Real.log y ≤ artanhSeriesUpper n z := by
  intro z
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by
    dsimp [z]
    rw [div_lt_one (by linarith)]
    linarith
  have hy_eq : (1 + z) / (1 - z) = 1 / y := by
    dsimp [z]
    have h1 : 1 + y ≠ 0 := by linarith
    have h2 : 1 - (1 - y) / (1 + y) ≠ 0 := by
      have hrew : 1 - (1 - y) / (1 + y) = 2 * y / (1 + y) := by
        field_simp [h1]
        ring
      rw [hrew]
      positivity
    field_simp [h1, h2, ne_of_gt hy0]
    ring
  have hlog : Real.log (1 + z) - Real.log (1 - z) = -Real.log y := by
    rw [← Real.log_div (by linarith) (by linarith), hy_eq, one_div, Real.log_inv]
  have hb := artanhSeries_bounds n hz0 hz1
  rw [hlog] at hb
  exact hb

/-- Dyadic-scaled two-sided rational bounds for `-ln y` using `-ln y = m ln 2 - ln(2^m y)`. -/
lemma dyadic_neg_log_artanh_bounds (n m : ℕ) {y : ℝ} (hy0 : 0 < y) (hym1 : (2 : ℝ) ^ m * y ≤ 1) :
    let ym := (2 : ℝ) ^ m * y
    let zm := (1 - ym) / (1 + ym)
    (m : ℝ) * artanhSeries n (1 / 3) + artanhSeries n zm ≤ -Real.log y ∧
      -Real.log y ≤ (m : ℝ) * artanhSeriesUpper n (1 / 3) + artanhSeriesUpper n zm := by
  intro ym zm
  have hym0 : 0 < ym := mul_pos (by positivity) hy0
  have hb_ym := neg_log_artanh_bounds n hym0 hym1
  have hb_half := neg_log_artanh_bounds n (y := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have h13 : (1 - (1 : ℝ) / 2) / (1 + (1 : ℝ) / 2) = 1 / 3 := by norm_num
  dsimp only at hb_ym hb_half
  rw [h13] at hb_half
  have hlog_half : -Real.log ((1 : ℝ) / 2) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlog_half] at hb_half
  have hlog_ym : -Real.log y = (m : ℝ) * Real.log 2 + (-Real.log ym) := by
    dsimp [ym]
    rw [Real.log_mul (by positivity) (ne_of_gt hy0), Real.log_pow]
    ring
  rw [hlog_ym]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hb_half.1 hm_nn) hb_ym.1,
    add_le_add (mul_le_mul_of_nonneg_left hb_half.2 hm_nn) hb_ym.2⟩

/-- Two-sided rational bounds for `ln y` when `1 ≤ y`. -/
lemma pos_log_artanh_bounds (n : ℕ) {y : ℝ} (hy1 : 1 ≤ y) :
    let z := (y - 1) / (y + 1)
    artanhSeries n z ≤ Real.log y ∧ Real.log y ≤ artanhSeriesUpper n z := by
  intro z
  have hy0 : 0 < y := by linarith
  have hinv0 : 0 < 1 / y := by positivity
  have hinv1 : 1 / y ≤ 1 := by
    rw [div_le_one hy0]
    exact hy1
  have hb := neg_log_artanh_bounds n hinv0 hinv1
  dsimp only at hb
  have hz_eq : (1 - 1 / y) / (1 + 1 / y) = z := by
    dsimp [z]
    have hne : y ≠ 0 := ne_of_gt hy0
    have hden : 1 + 1 / y ≠ 0 := by positivity
    have hden2 : y + 1 ≠ 0 := by linarith
    field_simp [hne, hden, hden2]
  have hlog_eq : -Real.log (1 / y) = Real.log y := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hz_eq, hlog_eq] at hb
  exact hb

/-! ### Section 3: Stationary root `liuCeilingRoot` and ten-digit ceiling enclosure -/

/-- Stationary profile `J(x) = x h(x) - (1 / 2) h(x^2)` governing the entropy protocol ceiling. -/
noncomputable def ceilingProfile (x : ℝ) : ℝ :=
  x * binEntropy x - (1 / 2) * binEntropy (x ^ 2)

/-- First derivative `J'(x) = -(1 - x) ln(1 - x) - x ln(1 + x)` of `ceilingProfile` on `(0, 1)`. -/
noncomputable def ceilingDeriv (x : ℝ) : ℝ :=
  -(1 - x) * Real.log (1 - x) - x * Real.log (1 + x)

lemma continuous_ceilingProfile : Continuous ceilingProfile :=
  (continuous_id.mul continuous_binEntropy).sub
    (continuous_const.mul (continuous_binEntropy.comp (continuous_pow 2)))

lemma continuousOn_ceilingDeriv : ContinuousOn ceilingDeriv (Icc 0 1) := by
  unfold ceilingDeriv
  have h1 : Continuous (fun x : ℝ => -(1 - x) * Real.log (1 - x)) := by
    have hc : Continuous (fun x : ℝ => -((1 - x) * Real.log (1 - x))) :=
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg
    convert hc using 1
    ext x
    ring
  have h2 : ContinuousOn (fun x : ℝ => x * Real.log (1 + x)) (Icc 0 1) := by
    refine continuousOn_id.mul ?_
    intro x hx
    have h1px : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hc : ContinuousAt (fun s : ℝ => Real.log (1 + s)) x :=
      (continuousAt_const.add continuousAt_id).log h1px
    exact hc.continuousWithinAt
  exact h1.continuousOn.sub h2

/-- Exact algebraic decomposition of `ceilingProfile` in terms of `ceilingDeriv` on `(0, 1)`. -/
lemma ceilingProfile_eq_of_mem_Ioo {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    ceilingProfile x =
      -(1 / 2) * (1 - x) * ceilingDeriv x + (1 / 2) * (1 - x) * Real.log (1 + x) := by
  unfold ceilingProfile ceilingDeriv binEntropy
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1px : 0 < 1 + x := by linarith
  have hsq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [Real.log_pow, hsq, Real.log_mul (ne_of_gt h1mx) (ne_of_gt h1px)]
  push_cast
  ring

lemma hasDerivAt_ceilingProfile {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt ceilingProfile (ceilingDeriv x) x := by
  have hx2_0 : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_1 : x ^ 2 < 1 := by nlinarith
  have d1 : HasDerivAt (fun t : ℝ => t * binEntropy t)
      (1 * binEntropy x + x * (Real.log (1 - x) - Real.log x)) x :=
    (hasDerivAt_id' x).mul (hasDerivAt_binEntropy hx0 hx1)
  have d2 : HasDerivAt (fun t : ℝ => binEntropy (t ^ 2))
      ((Real.log (1 - x ^ 2) - Real.log (x ^ 2)) * (2 * x)) x := by
    have dp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      have h := hasDerivAt_pow 2 x
      simpa using h
    exact HasDerivAt.comp (f := fun t : ℝ => t ^ 2) x (hasDerivAt_binEntropy hx2_0 hx2_1) dp
  have dtot : HasDerivAt ceilingProfile
      ((1 * binEntropy x + x * (Real.log (1 - x) - Real.log x)) -
        (1 / 2 : ℝ) * ((Real.log (1 - x ^ 2) - Real.log (x ^ 2)) * (2 * x))) x :=
    d1.sub (d2.const_mul ((1 : ℝ) / 2))
  convert dtot using 1
  unfold ceilingDeriv binEntropy
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1px : 0 < 1 + x := by linarith
  have hsq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [Real.log_pow, hsq, Real.log_mul (ne_of_gt h1mx) (ne_of_gt h1px)]
  push_cast
  ring

private lemma quad_lt_neg_log_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x + x ^ 2 / 2 < -Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => -Real.log (1 - t) - t - t ^ 2 / 2
  have hg0 : g 0 = 0 := by simp [g]
  have hd_g : ∀ t : ℝ, 0 ≤ t → t < 1 → HasDerivAt g (t ^ 2 / (1 - t)) t := by
    intro t _ ht1
    have dsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      convert h using 1
      ring
    have dlog : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) ((1 - t)⁻¹) t := by
      have h := (dsub.log (by linarith)).neg
      convert h using 1
      ring
    have dq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      convert h using 1
      ring
    have dtot := (dlog.sub (hasDerivAt_id' t)).sub dq
    convert dtot using 1
    have hne : 1 - t ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hcont : ContinuousOn g (Icc 0 x) := by
    intro t ht
    exact (hd_g t ht.1 (lt_of_le_of_lt ht.2 hx1)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht1 : t < 1 := lt_trans ht.2 hx1
    have hd := hd_g t (le_of_lt ht.1) ht1
    rw [hd.deriv]
    exact div_pos (sq_pos_of_pos ht.1) (sub_pos.mpr ht1)
  have hlt : g 0 < g x := hmono ⟨le_refl 0, le_of_lt hx0⟩ ⟨le_of_lt hx0, le_refl x⟩ hx0
  dsimp [g] at hg0 hlt
  linarith

lemma ceilingDeriv_pos_on_lower {x : ℝ} (hx0 : 0 < x) (hxhalf : x ≤ 1 / 2) :
    0 < ceilingDeriv x := by
  have hx1 : x < 1 := by linarith
  have hlog1 : x + x ^ 2 / 2 < -Real.log (1 - x) := quad_lt_neg_log_one_sub hx0 hx1
  have hlog2 : Real.log (1 + x) < x := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + x) (by linarith : 1 + x ≠ 1)
    linarith
  unfold ceilingDeriv
  have h1mx : 0 < 1 - x := by linarith
  have hp1 : (1 - x) * (x + x ^ 2 / 2) < -(1 - x) * Real.log (1 - x) := by nlinarith
  have hp2 : x * Real.log (1 + x) < x ^ 2 := by nlinarith
  have hpoly : 0 < (1 - x) * (x + x ^ 2 / 2) - x ^ 2 := by
    have hrew : (1 - x) * (x + x ^ 2 / 2) - x ^ 2 = x * (2 - 3 * x - x ^ 2) / 2 := by ring
    rw [hrew]
    have hbr : 0 < 2 - 3 * x - x ^ 2 := by nlinarith
    positivity
  linarith

lemma hasDerivAt_ceilingDeriv {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt ceilingDeriv (Real.log (1 - x) - Real.log (1 + x) + 1 / (1 + x)) x := by
  unfold ceilingDeriv
  have dsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    convert h using 1
    ring
  have dadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
    have h : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) x :=
      (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)
    simpa using h
  have d1 : HasDerivAt (fun t : ℝ => -(1 - t) * Real.log (1 - t)) (Real.log (1 - x) + 1) x := by
    have dmul := dsub.mul (dsub.log (by linarith))
    have dneg := dmul.neg
    have hfun : (fun t : ℝ => -(1 - t) * Real.log (1 - t)) =
        (fun t : ℝ => -((1 - t) * Real.log (1 - t))) := by
      ext t
      ring
    rw [hfun]
    convert dneg using 1
    have hne : 1 - x ≠ 0 := by linarith
    field_simp [hne]
    ring
  have d2 : HasDerivAt (fun t : ℝ => t * Real.log (1 + t))
      (Real.log (1 + x) + x / (1 + x)) x := by
    have dmul := (hasDerivAt_id' x).mul (dadd.log (by linarith))
    convert dmul using 1
    ring
  have dtot := d1.sub d2
  convert dtot using 1
  have hp : 1 + x ≠ 0 := by linarith
  field_simp [hp]
  ring

lemma strictAntiOn_ceilingDeriv_upper : StrictAntiOn ceilingDeriv (Icc (1 / 2) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1)
    (continuousOn_ceilingDeriv.mono (Icc_subset_Icc_left (by norm_num))) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hd := hasDerivAt_ceilingDeriv hx0 hx.2
  rw [hd.deriv]
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have h1px : 0 < 1 + x := by linarith
  have hquot_pos : 0 < (1 - x) / (1 + x) := div_pos h1mx h1px
  have hquot_ne : (1 - x) / (1 + x) ≠ 1 := by
    intro heq
    rw [div_eq_iff (ne_of_gt h1px)] at heq
    linarith
  have hlog_lt := Real.log_lt_sub_one_of_pos hquot_pos hquot_ne
  rw [Real.log_div (ne_of_gt h1mx) (ne_of_gt h1px)] at hlog_lt
  have hbound : (1 - x) / (1 + x) - 1 + 1 / (1 + x) < 0 := by
    have hrew : (1 - x) / (1 + x) - 1 + 1 / (1 + x) = (1 - 2 * x) / (1 + x) := by
      field_simp [ne_of_gt h1px]
      ring
    rw [hrew]
    exact div_neg_of_neg_of_pos (by linarith [hx.1]) h1px
  linarith

/-- Lower rational endpoint `6909077387 / 10000000000` for `liuCeilingRoot`. -/
noncomputable def liuRootLower : ℝ := 6909077387 / 10000000000

/-- Upper rational endpoint `6909077388 / 10000000000` for `liuCeilingRoot`. -/
noncomputable def liuRootUpper : ℝ := 6909077388 / 10000000000

lemma ceilingDeriv_liuRootLower_pos : 0 < ceilingDeriv liuRootLower := by
  have h1mr0 : 0 < 1 - liuRootLower := by unfold liuRootLower; norm_num
  have h1mr_dy : (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootLower) ≤ 1 := by unfold liuRootLower; norm_num
  have h1pr1 : 1 ≤ 1 + liuRootLower := by unfold liuRootLower; norm_num
  have hnl := (dyadic_neg_log_artanh_bounds 10 1 h1mr0 h1mr_dy).1
  have hpl := (pos_log_artanh_bounds 10 h1pr1).2
  unfold ceilingDeriv
  have hr_pos : 0 < liuRootLower := by unfold liuRootLower; norm_num
  have hm1 : (1 - liuRootLower) *
      (((1 : ℕ) : ℝ) * artanhSeries 10 (1 / 3) +
        artanhSeries 10 ((1 - (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootLower)) /
          (1 + (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootLower)))) ≤
      -(1 - liuRootLower) * Real.log (1 - liuRootLower) := by
    have hmul := mul_le_mul_of_nonneg_left hnl (le_of_lt h1mr0)
    linarith
  have hm2 : liuRootLower * Real.log (1 + liuRootLower) ≤
      liuRootLower * artanhSeriesUpper 10 ((1 + liuRootLower - 1) / (1 + liuRootLower + 1)) :=
    mul_le_mul_of_nonneg_left hpl (le_of_lt hr_pos)
  have hnum : 0 < (1 - liuRootLower) *
      (((1 : ℕ) : ℝ) * artanhSeries 10 (1 / 3) +
        artanhSeries 10 ((1 - (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootLower)) /
          (1 + (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootLower)))) -
      liuRootLower * artanhSeriesUpper 10 ((1 + liuRootLower - 1) / (1 + liuRootLower + 1)) := by
    unfold liuRootLower artanhSeriesUpper artanhSeries
    norm_num [Finset.sum_range_succ]
  linarith

lemma ceilingDeriv_liuRootUpper_neg : ceilingDeriv liuRootUpper < 0 := by
  have h1mr0 : 0 < 1 - liuRootUpper := by unfold liuRootUpper; norm_num
  have h1mr_dy : (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootUpper) ≤ 1 := by unfold liuRootUpper; norm_num
  have h1pr1 : 1 ≤ 1 + liuRootUpper := by unfold liuRootUpper; norm_num
  have hnl := (dyadic_neg_log_artanh_bounds 10 1 h1mr0 h1mr_dy).2
  have hpl := (pos_log_artanh_bounds 10 h1pr1).1
  unfold ceilingDeriv
  have hr_pos : 0 < liuRootUpper := by unfold liuRootUpper; norm_num
  have hm1 : -(1 - liuRootUpper) * Real.log (1 - liuRootUpper) ≤
      (1 - liuRootUpper) *
        (((1 : ℕ) : ℝ) * artanhSeriesUpper 10 (1 / 3) +
          artanhSeriesUpper 10 ((1 - (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootUpper)) /
            (1 + (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootUpper)))) := by
    have hmul := mul_le_mul_of_nonneg_left hnl (le_of_lt h1mr0)
    linarith
  have hm2 : liuRootUpper * artanhSeries 10 ((1 + liuRootUpper - 1) / (1 + liuRootUpper + 1)) ≤
      liuRootUpper * Real.log (1 + liuRootUpper) :=
    mul_le_mul_of_nonneg_left hpl (le_of_lt hr_pos)
  have hnum : (1 - liuRootUpper) *
      (((1 : ℕ) : ℝ) * artanhSeriesUpper 10 (1 / 3) +
        artanhSeriesUpper 10 ((1 - (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootUpper)) /
          (1 + (2 : ℝ) ^ (1 : ℕ) * (1 - liuRootUpper)))) -
      liuRootUpper * artanhSeries 10 ((1 + liuRootUpper - 1) / (1 + liuRootUpper + 1)) < 0 := by
    unfold liuRootUpper artanhSeriesUpper artanhSeries
    norm_num [Finset.sum_range_succ]
  linarith

lemma exists_unique_liuCeilingRoot :
    ∃ r : ℝ, liuRootLower < r ∧ r < liuRootUpper ∧ ceilingDeriv r = 0 ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, ceilingDeriv y = 0 → y = r := by
  have hsub : Icc liuRootLower liuRootUpper ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    unfold liuRootLower liuRootUpper at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle : liuRootLower ≤ liuRootUpper := by unfold liuRootLower liuRootUpper; norm_num
  have h0_mem : (0 : ℝ) ∈ Icc (ceilingDeriv liuRootUpper) (ceilingDeriv liuRootLower) :=
    ⟨le_of_lt ceilingDeriv_liuRootUpper_neg, le_of_lt ceilingDeriv_liuRootLower_pos⟩
  rcases intermediate_value_Icc' hle (continuousOn_ceilingDeriv.mono hsub) h0_mem with ⟨r, hr_mem, hr_eq⟩
  have hr_gt : liuRootLower < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
    · exfalso
      linarith [ceilingDeriv_liuRootLower_pos]
    · exact hlt
  have hr_lt : r < liuRootUpper := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · exfalso
      linarith [ceilingDeriv_liuRootUpper_neg]
    · exact hlt
  refine ⟨r, hr_gt, hr_lt, hr_eq, ?_⟩
  intro y hy hy_zero
  rcases le_or_gt y (1 / 2) with hy_low | hy_high
  · exfalso
    have hpos := ceilingDeriv_pos_on_lower hy.1 hy_low
    linarith
  · have hr_upper : r ∈ Icc (1 / 2 : ℝ) 1 := by
      unfold liuRootLower at hr_gt
      unfold liuRootUpper at hr_lt
      exact ⟨by linarith, by linarith⟩
    have hy_upper : y ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_of_lt hy_high, le_of_lt hy.2⟩
    rcases lt_trichotomy y r with hlt | heq | hgt
    · have hanti := strictAntiOn_ceilingDeriv_upper hy_upper hr_upper hlt
      linarith
    · exact heq
    · have hanti := strictAntiOn_ceilingDeriv_upper hr_upper hy_upper hgt
      linarith

/-- The unique root `r* ∈ (0, 1)` of `-(1 - r) ln(1 - r) - r ln(1 + r) = 0`. -/
noncomputable def liuCeilingRoot : ℝ :=
  Classical.choose exists_unique_liuCeilingRoot

lemma liuCeilingRoot_spec :
    liuRootLower < liuCeilingRoot ∧ liuCeilingRoot < liuRootUpper ∧
      ceilingDeriv liuCeilingRoot = 0 ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, ceilingDeriv y = 0 → y = liuCeilingRoot :=
  Classical.choose_spec exists_unique_liuCeilingRoot

lemma liuCeilingRoot_mem_Ioo : liuCeilingRoot ∈ Ioo (0 : ℝ) 1 := by
  have hs := liuCeilingRoot_spec
  have h1 : liuRootLower < liuCeilingRoot := hs.1
  have h2 : liuCeilingRoot < liuRootUpper := hs.2.1
  unfold liuRootLower at h1
  unfold liuRootUpper at h2
  exact ⟨by linarith, by linarith⟩

lemma liuCeilingRoot_sq_lt_half : liuCeilingRoot ^ 2 < 1 / 2 := by
  have h1 := liuCeilingRoot_spec.1
  have h2 := liuCeilingRoot_spec.2.1
  unfold liuRootLower at h1
  unfold liuRootUpper at h2
  nlinarith

/-- At `liuCeilingRoot`, `ceilingProfile` simplifies to `(1 - r*) ln(1 + r*) / 2`. -/
lemma ceilingProfile_liuCeilingRoot :
    ceilingProfile liuCeilingRoot =
      (1 / 2) * (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) := by
  have hm := liuCeilingRoot_mem_Ioo
  rw [ceilingProfile_eq_of_mem_Ioo hm.1 hm.2, liuCeilingRoot_spec.2.2.1]
  ring

/-- `liuCeilingRoot` is the strict unique global maximizer of `ceilingProfile` on `[0, 1]`. -/
theorem ceilingProfile_le_at_root {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ceilingProfile x ≤ ceilingProfile liuCeilingRoot ∧
      (ceilingProfile x = ceilingProfile liuCeilingRoot → x = liuCeilingRoot) := by
  have hr := liuCeilingRoot_mem_Ioo
  have hmono_left : StrictMonoOn ceilingProfile (Icc 0 liuCeilingRoot) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 liuCeilingRoot)
      continuous_ceilingProfile.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd := hasDerivAt_ceilingProfile ht.1 (lt_trans ht.2 hr.2)
    rw [hd.deriv]
    rcases le_or_gt t (1 / 2) with hth | hth
    · exact ceilingDeriv_pos_on_lower ht.1 hth
    · have hr_mem : liuCeilingRoot ∈ Icc (1 / 2 : ℝ) 1 := by
        have h1 := liuCeilingRoot_spec.1
        unfold liuRootLower at h1
        exact ⟨by linarith, le_of_lt hr.2⟩
      have ht_mem : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_of_lt hth, le_of_lt (lt_trans ht.2 hr.2)⟩
      have hgt := strictAntiOn_ceilingDeriv_upper ht_mem hr_mem ht.2
      rw [liuCeilingRoot_spec.2.2.1] at hgt
      exact hgt
  have hanti_right : StrictAntiOn ceilingProfile (Icc liuCeilingRoot 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc liuCeilingRoot 1)
      continuous_ceilingProfile.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd := hasDerivAt_ceilingProfile (lt_trans hr.1 ht.1) ht.2
    rw [hd.deriv]
    have hr_mem : liuCeilingRoot ∈ Icc (1 / 2 : ℝ) 1 := by
      have h1 := liuCeilingRoot_spec.1
      unfold liuRootLower at h1
      exact ⟨by linarith, le_of_lt hr.2⟩
    have ht_mem : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_trans hr_mem.1 (le_of_lt ht.1), le_of_lt ht.2⟩
    have hlt := strictAntiOn_ceilingDeriv_upper hr_mem ht_mem ht.1
    rw [liuCeilingRoot_spec.2.2.1] at hlt
    exact hlt
  rcases lt_trichotomy x liuCeilingRoot with hlt | rfl | hgt
  · have hval := hmono_left ⟨hx0, le_of_lt hlt⟩ ⟨le_of_lt hr.1, le_refl _⟩ hlt
    exact ⟨le_of_lt hval, fun heq => absurd heq (ne_of_lt hval)⟩
  · exact ⟨le_refl _, fun _ => rfl⟩
  · have hval := hanti_right ⟨le_refl _, le_of_lt hr.2⟩ ⟨le_of_lt hgt, hx1⟩ hgt
    exact ⟨le_of_lt hval, fun heq => absurd heq (ne_of_lt hval)⟩

/-- Limiting mean parameter `m̂ = 1 / 2 + ceilingProfile(r*) / ln 2` of Liu's protocol framework. -/
noncomputable def liuCeilingMean : ℝ :=
  1 / 2 + ceilingProfile liuCeilingRoot / Real.log 2

/-- Universal threshold ceiling `ĉ = 1 - m̂ = 1 / 2 - ceilingProfile(r*) / ln 2`. -/
noncomputable def liuCeilingConst : ℝ :=
  1 - liuCeilingMean

/-- Closed-form stationary representation `ĉ = 1 / 2 - (1 - r*) ln(1 + r*) / (2 ln 2)`. -/
lemma liuCeilingConst_closed_form :
    liuCeilingConst =
      1 / 2 - (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) / (2 * Real.log 2) := by
  unfold liuCeilingConst liuCeilingMean
  rw [ceilingProfile_liuCeilingRoot]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2]
  ring

/-- Ten-digit certified rational enclosure for `liuCeilingConst`:
`3828852599 / 10000000000 < liuCeilingConst < 38288526 / 100000000`. -/
theorem liuCeilingConst_enclosure :
    (3828852599 : ℝ) / 10000000000 < liuCeilingConst ∧
      liuCeilingConst < (38288526 : ℝ) / 100000000 := by
  rw [liuCeilingConst_closed_form]
  have hr_lo := liuCeilingRoot_spec.1
  have hr_hi := liuCeilingRoot_spec.2.1
  have h1pr_lo_ge : 1 ≤ 1 + liuRootLower := by unfold liuRootLower; norm_num
  have h1pr_hi_ge : 1 ≤ 1 + liuRootUpper := by unfold liuRootUpper; norm_num
  have hlog1p_lo : artanhSeries 10 ((1 + liuRootLower - 1) / (1 + liuRootLower + 1)) <
      Real.log (1 + liuCeilingRoot) := by
    have hb := (pos_log_artanh_bounds 10 h1pr_lo_ge).1
    have hlt := Real.log_lt_log (by linarith) (by linarith : 1 + liuRootLower < 1 + liuCeilingRoot)
    linarith
  have hlog1p_hi : Real.log (1 + liuCeilingRoot) <
      artanhSeriesUpper 10 ((1 + liuRootUpper - 1) / (1 + liuRootUpper + 1)) := by
    have hb := (pos_log_artanh_bounds 10 h1pr_hi_ge).2
    have hlt := Real.log_lt_log (by unfold liuRootLower at hr_lo; linarith)
      (by linarith : 1 + liuCeilingRoot < 1 + liuRootUpper)
    linarith
  have hln2_bounds := neg_log_artanh_bounds 10 (y := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have h13 : (1 - (1 : ℝ) / 2) / (1 + (1 : ℝ) / 2) = 1 / 3 := by norm_num
  have hlog_half : -Real.log ((1 : ℝ) / 2) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  dsimp only at hln2_bounds
  rw [h13, hlog_half] at hln2_bounds
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lo_pos : 0 < artanhSeries 10 (1 / 3) := by
    unfold artanhSeries
    norm_num [Finset.sum_range_succ]
  have hln2_hi_pos : 0 < artanhSeriesUpper 10 (1 / 3) := lt_of_lt_of_le hln2_pos hln2_bounds.2
  have hlog1p_lo_pos : 0 < artanhSeries 10 ((1 + liuRootLower - 1) / (1 + liuRootLower + 1)) := by
    unfold liuRootLower artanhSeries
    norm_num [Finset.sum_range_succ]
  constructor
  · have hnum_le : (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) <
        (1 - liuRootLower) *
          artanhSeriesUpper 10 ((1 + liuRootUpper - 1) / (1 + liuRootUpper + 1)) :=
      mul_lt_mul (by linarith) (le_of_lt hlog1p_hi)
        (Real.log_pos (by unfold liuRootLower at hr_lo; linarith))
        (by unfold liuRootLower; norm_num)
    have hdiv_lt :
        (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) / (2 * Real.log 2) <
          (1 - liuRootLower) *
            artanhSeriesUpper 10 ((1 + liuRootUpper - 1) / (1 + liuRootUpper + 1)) /
            (2 * artanhSeries 10 (1 / 3)) := by
      have h1 : (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) / (2 * Real.log 2) ≤
          (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) / (2 * artanhSeries 10 (1 / 3)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (by unfold liuRootUpper at hr_hi; linarith)
            (le_of_lt (Real.log_pos (by unfold liuRootLower at hr_lo; linarith))))
          (mul_pos two_pos hln2_lo_pos) (by linarith [hln2_bounds.1])
      have h2 : (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) / (2 * artanhSeries 10 (1 / 3)) <
          (1 - liuRootLower) *
            artanhSeriesUpper 10 ((1 + liuRootUpper - 1) / (1 + liuRootUpper + 1)) /
            (2 * artanhSeries 10 (1 / 3)) :=
        div_lt_div_of_pos_right hnum_le (mul_pos two_pos hln2_lo_pos)
      exact lt_of_le_of_lt h1 h2
    have hrat :
        (3828852599 : ℝ) / 10000000000 <
          1 / 2 - (1 - liuRootLower) *
            artanhSeriesUpper 10 ((1 + liuRootUpper - 1) / (1 + liuRootUpper + 1)) /
            (2 * artanhSeries 10 (1 / 3)) := by
      unfold liuRootLower liuRootUpper artanhSeriesUpper artanhSeries
      norm_num [Finset.sum_range_succ]
    linarith
  · have hnum_gt :
        (1 - liuRootUpper) *
          artanhSeries 10 ((1 + liuRootLower - 1) / (1 + liuRootLower + 1)) <
        (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) :=
      mul_lt_mul (by linarith) (le_of_lt hlog1p_lo) hlog1p_lo_pos
        (by unfold liuRootUpper at hr_hi; linarith)
    have hdiv_gt :
        (1 - liuRootUpper) *
          artanhSeries 10 ((1 + liuRootLower - 1) / (1 + liuRootLower + 1)) /
          (2 * artanhSeriesUpper 10 (1 / 3)) <
        (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) / (2 * Real.log 2) := by
      have h1 :
          (1 - liuRootUpper) *
            artanhSeries 10 ((1 + liuRootLower - 1) / (1 + liuRootLower + 1)) /
            (2 * artanhSeriesUpper 10 (1 / 3)) <
          (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) /
            (2 * artanhSeriesUpper 10 (1 / 3)) :=
        div_lt_div_of_pos_right hnum_gt (mul_pos two_pos hln2_hi_pos)
      have h2 :
          (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) /
            (2 * artanhSeriesUpper 10 (1 / 3)) ≤
          (1 - liuCeilingRoot) * Real.log (1 + liuCeilingRoot) / (2 * Real.log 2) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (by unfold liuRootUpper at hr_hi; linarith)
            (le_of_lt (Real.log_pos (by unfold liuRootLower at hr_lo; linarith))))
          (mul_pos two_pos hln2_pos) (by linarith [hln2_bounds.2])
      exact lt_of_lt_of_le h1 h2
    have hrat :
        1 / 2 - (1 - liuRootUpper) *
          artanhSeries 10 ((1 + liuRootLower - 1) / (1 + liuRootLower + 1)) /
          (2 * artanhSeriesUpper 10 (1 / 3)) <
        (38288526 : ℝ) / 100000000 := by
      unfold liuRootLower liuRootUpper artanhSeriesUpper artanhSeries
      norm_num [Finset.sum_range_succ]
    linarith

lemma liuCeilingMean_bounds :
    1 / 2 < liuCeilingMean ∧ liuCeilingMean < 2 / 3 ∧ liuCeilingMean < liuCeilingRoot := by
  have hc := liuCeilingConst_enclosure
  have hr := liuCeilingRoot_spec.1
  unfold liuRootLower at hr
  unfold liuCeilingConst at hc
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Ceiling-tangency coupling parameter `τ* = (1 / 2 - r*^2) / (r*^2 (1 - r*)^2)` at which
`I_{τ*}(r*, r*) = 1 / 2`. -/
noncomputable def liuTangencyTau : ℝ :=
  (1 / 2 - liuCeilingRoot ^ 2) / (liuCeilingRoot ^ 2 * (1 - liuCeilingRoot) ^ 2)

lemma liuTangencyTau_mem_Ioo : 0 < liuTangencyTau ∧ liuTangencyTau < 1 / 2 := by
  unfold liuTangencyTau
  have hr_lo := liuCeilingRoot_spec.1
  have hr_hi := liuCeilingRoot_spec.2.1
  unfold liuRootLower at hr_lo
  unfold liuRootUpper at hr_hi
  have hden : 0 < liuCeilingRoot ^ 2 * (1 - liuCeilingRoot) ^ 2 := by
    have h1 : 0 < liuCeilingRoot := by linarith
    have h2 : 0 < 1 - liuCeilingRoot := by linarith
    positivity
  constructor
  · exact div_pos (by nlinarith) hden
  · rw [div_lt_iff₀ hden]
    have hlo_sq : ((6909077387 : ℝ) / 10000000000) ^ 2 < liuCeilingRoot ^ 2 := by nlinarith
    have h1m_sq : ((1 - (6909077388 : ℝ) / 10000000000)) ^ 2 < (1 - liuCeilingRoot) ^ 2 := by
      nlinarith
    have hprod :
        ((6909077387 : ℝ) / 10000000000) ^ 2 * (1 - (6909077388 : ℝ) / 10000000000) ^ 2 <
          liuCeilingRoot ^ 2 * (1 - liuCeilingRoot) ^ 2 :=
      mul_lt_mul hlo_sq (le_of_lt h1m_sq) (by positivity) (le_of_lt (by positivity))
    nlinarith

end TruthMines.UnionClosedProtocolCeiling
