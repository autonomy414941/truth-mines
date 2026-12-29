module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import TruthMines.Results.QuarticDelPezzoD4Manin.Torsor

/-!
# Local Tamagawa Densities, Quadratic `L(1, χ_{D_K}) > 0`, Euler Product, and `peyreConstant_pos`

This module establishes the archimedean, quadratic-character, and non-archimedean analytic
properties required for `peyreConstant_pos` and for the Euler-product and convolution–Fubini
asymptotic across `HyperbolaSieve.lean`, `AdicEulerProduct.lean`, and
`ConvolutionAsymptotic.lean`:

1. **Archimedean height denominator `M_d(t₂, t₃)` and real hyperbolic cusp integrability**:
   Proves `(archHeightDenom d t) ^ (-7/8)` is Lebesgue-integrable on `ℝ × ℝ` for every `d ≠ 0`
   (and hence for every `¬ IsSquare d`, handling both compact imaginary-quadratic fibers `d < 0`
   and unbounded real-quadratic cusps `t₃ = ±√d t₂²` for `d > 0` via a unified
   translation-invariant `lintegral` majorant), deduces whole-space integrability of the
   logarithmic moments `(archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k` for
   `0 ≤ k ≤ 3`, proves the `O_d(B^{-1/8})` exterior tail bound for the unweighted reciprocal
   `∫_{M_d(t) > B} M_d(t)⁻¹ dt`, and proves `0 < omegaInfty d`.
2. **Quadratic Dirichlet character `χ_{D_K}` (`quadChar d`) and `0 < dirichletLOne d`**:
   Lifts `quadChar d` to a genuine `DirichletCharacter ℂ (fundamentalDisc d).natAbs`, proves
   complete multiplicativity on `ℕ`, periodicity modulo `|D_K|`, agreement with the Jacobi symbol
   `J(d | n)` on all `n` coprime to `4 |d|`, non-triviality for `¬ IsSquare d`, strict positivity
   `0 < dirichletLOne d` via `DirichletCharacter.LFunction_apply_one_ne_zero`, and the quantitative
   Abel-summation bound `|(∑_{n=1}^N quadChar d n / n) - dirichletLOne d| ≤ (2 |D_K|) / N`.
3. **Non-archimedean densities `ω_p(S̃_d)`, Euler product convergence, and `peyreConstant_pos`**:
   Proves `1 / 64 ≤ localEulerFactor d p` for every prime `p` (including `p = 2` and `p ∣ d`),
   evaluates `omegaAdic d p = 1 + (4 + 2 χ_{D_K}(p)) / p + 1 / p²` for every odd prime `p` with
   `p ∤ 2 d`, establishes `|localEulerFactor d p - 1| ≤ 32 / p²` for `p > 2 |d| + 2`, proves
   `0 < eulerProductAdic d`, and concludes `0 < peyreConstant d`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal Classical NumberTheorySymbols

noncomputable section

namespace QuarticDelPezzoD4Manin

/-! ### Part 1: Archimedean Cusp Integrability, Log-Moments, Tail Decay, and `0 < omegaInfty d` -/

/-- Two-variable affine-chart height denominator on `x₁ = 1`:
`M_d(t₂, t₃) = max(1, t₂², |t₃|, |t₃² - d t₂⁴|) ≥ 1`. -/
def archHeightDenom (d : ℤ) (t : ℝ × ℝ) : ℝ :=
  max (1 : ℝ) (max (t.1 ^ 2) (max |t.2| |t.2 ^ 2 - (d : ℝ) * t.1 ^ 4|))

lemma one_le_archHeightDenom (d : ℤ) (t : ℝ × ℝ) : 1 ≤ archHeightDenom d t :=
  le_max_left _ _

lemma archHeightDenom_pos (d : ℤ) (t : ℝ × ℝ) : 0 < archHeightDenom d t :=
  lt_of_lt_of_le zero_lt_one (one_le_archHeightDenom d t)

lemma omegaInfty_eq_integral_archHeightDenom (d : ℤ) :
    omegaInfty d = ∫ t : ℝ × ℝ, (archHeightDenom d t)⁻¹ := rfl

lemma measurable_archHeightDenom (d : ℤ) : Measurable (archHeightDenom d) := by
  have h1 : Measurable fun t : ℝ × ℝ => t.1 ^ 2 := measurable_fst.pow_const 2
  have h2 : Measurable fun t : ℝ × ℝ => |t.2| := continuous_abs.measurable.comp measurable_snd
  have h3 : Measurable fun t : ℝ × ℝ => |t.2 ^ 2 - (d : ℝ) * t.1 ^ 4| :=
    continuous_abs.measurable.comp
      ((measurable_snd.pow_const 2).sub (measurable_const.mul (measurable_fst.pow_const 4)))
  exact measurable_const.max (h1.max (h2.max h3))

private lemma rpow_neg_anti_of_pos {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 0 ≤ q) :
    b ^ (-q) ≤ a ^ (-q) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha q) (Real.rpow_le_rpow ha.le hab hq)

private lemma integrable_max_one_abs_rpow {p : ℝ} (hp : p < -1) :
    Integrable (fun u : ℝ => (max (1 : ℝ) |u|) ^ p) := by
  have h_in : Integrable ((Icc (-1 : ℝ) 1).indicator fun u : ℝ => (max (1 : ℝ) |u|) ^ p) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hconst.congr_fun (fun u hu => ?_) measurableSet_Icc
    have habs : |u| ≤ 1 := abs_le.mpr hu
    rw [max_eq_left habs, Real.one_rpow]
  have h_out : Integrable ((Icc (-1 : ℝ) 1)ᶜ.indicator fun u : ℝ => (max (1 : ℝ) |u|) ^ p) := by
    rw [integrable_indicator_iff measurableSet_Icc.compl]
    have heq : (Icc (-1 : ℝ) 1)ᶜ = Iio (-1 : ℝ) ∪ Ioi (1 : ℝ) := by
      ext u
      simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
      constructor
      · intro h
        by_cases hu : u < -1
        · exact Or.inl hu
        · right; by_contra hle; exact h ⟨not_lt.mp hu, not_lt.mp hle⟩
      · rintro (h | h) ⟨h1, h2⟩ <;> linarith
    rw [heq, integrableOn_union]
    have hpos : IntegrableOn (fun u : ℝ => u ^ p) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hp zero_lt_one
    refine ⟨?_, ?_⟩
    · have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun u : ℝ => u ^ p) measurableEmbedding_neg (s := Ioi (1 : ℝ))
      have hpre : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
        ext u; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> (intro h; linarith)
      rw [hpre] at hcomp
      refine (hcomp.mpr hpos).congr_fun (fun u hu => ?_) measurableSet_Iio
      dsimp only [Function.comp_apply]
      have hu_neg : u < 0 := lt_trans hu (by norm_num)
      have habs : 1 ≤ |u| := by rw [abs_of_neg hu_neg]; linarith [mem_Iio.mp hu]
      rw [max_eq_right habs, abs_of_neg hu_neg]
    · refine hpos.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      have habs : 1 ≤ |u| := by rw [abs_of_pos hu_pos]; exact (mem_Ioi.mp hu).le
      rw [max_eq_right habs, abs_of_pos hu_pos]
  refine (h_in.add h_out).congr (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ Icc (-1 : ℝ) 1 <;> simp [hu]

/-- Unified cusp inequality on `ℝ × ℝ`: for every `d ≠ 0` and `(x, y) ∈ ℝ × ℝ`, setting
`a(x) = √(max 0 d) · x²`, we have
`(archHeightDenom d (x, y)) ^ (-7/8) ≤ (max 1 |x|) ^ (-7/6) * ((max 1 |y - a(x)|) ^ (-7/6) + (max 1 |y + a(x)|) ^ (-7/6))`. -/
private lemma archHeightDenom_rpow_neg_seven_eighths_le {d : ℤ} (hd : d ≠ 0) (x y : ℝ) :
    (archHeightDenom d (x, y)) ^ (-(7 : ℝ) / 8) ≤
      (max (1 : ℝ) |x|) ^ (-(7 : ℝ) / 6) *
        ((max (1 : ℝ) |y - Real.sqrt (max 0 (d : ℝ)) * x ^ 2|) ^ (-(7 : ℝ) / 6) +
          (max (1 : ℝ) |y + Real.sqrt (max 0 (d : ℝ)) * x ^ 2|) ^ (-(7 : ℝ) / 6)) := by
  set s : ℝ := Real.sqrt (max 0 (d : ℝ))
  set a : ℝ := s * x ^ 2
  set M : ℝ := archHeightDenom d (x, y)
  have hM_ge1 : 1 ≤ M := one_le_archHeightDenom d (x, y)
  have hM_ge_x2 : x ^ 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_ge_quad : |y ^ 2 - (d : ℝ) * x ^ 4| ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hmx_sq : (max (1 : ℝ) |x|) ^ 2 = max (1 : ℝ) (x ^ 2) := by
    rcases le_total (1 : ℝ) |x| with hx | hx
    · have hx2 : 1 ≤ x ^ 2 := by have := pow_le_pow_left₀ zero_le_one hx 2; rwa [one_pow, sq_abs] at this
      rw [max_eq_right hx, max_eq_right hx2, sq_abs]
    · have hx2 : x ^ 2 ≤ 1 := by have := pow_le_pow_left₀ (abs_nonneg x) hx 2; rwa [one_pow, sq_abs] at this
      rw [max_eq_left hx, max_eq_left hx2, one_pow]
  have hM_ge_mx2 : (max (1 : ℝ) |x|) ^ 2 ≤ M := by
    rw [hmx_sq]; exact max_le hM_ge1 hM_ge_x2
  have hmx_pos : 0 < max (1 : ℝ) |x| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1_nn : 0 ≤ (max (1 : ℝ) |y - a|) ^ (-(7 : ℝ) / 6) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have h2_nn : 0 ≤ (max (1 : ℝ) |y + a|) ^ (-(7 : ℝ) / 6) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  -- Helper: from `M ≥ (max 1 |x|)^(4/3) * (max 1 U)^(4/3)`, deduce `M^(-7/8) ≤ (max 1 |x|)^(-7/6) * (max 1 U)^(-7/6)`
  have h_from_prod : ∀ U : ℝ, 0 ≤ U →
      ((max (1 : ℝ) |x|) ^ 2 * max (1 : ℝ) U) ^ (2 : ℕ) * ((max (1 : ℝ) U) ^ 2) ≤ M ^ 3 →
      M ^ (-(7 : ℝ) / 8) ≤ (max (1 : ℝ) |x|) ^ (-(7 : ℝ) / 6) * (max (1 : ℝ) U) ^ (-(7 : ℝ) / 6) := by
    intro U _ hcube
    set A : ℝ := max (1 : ℝ) |x|
    set B : ℝ := max (1 : ℝ) U
    have hA_pos : 0 < A := hmx_pos
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hAB4 : (A * B) ^ 4 ≤ M ^ 3 := by
      calc (A * B) ^ 4 = (A ^ 2 * B) ^ 2 * B ^ 2 := by ring
        _ ≤ M ^ 3 := hcube
    have hpow : ((A * B) ^ 4 : ℝ) ^ (-(7 : ℝ) / 24) ≥ (M ^ 3 : ℝ) ^ (-(7 : ℝ) / 24) := by
      have hp : 0 < (A * B) ^ 4 := pow_pos (mul_pos hA_pos hB_pos) 4
      simpa [show -(7 / 24 : ℝ) = -(7 : ℝ) / 24 by ring] using
        rpow_neg_anti_of_pos hp hAB4 (by norm_num : (0 : ℝ) ≤ 7 / 24)
    have hlhs : ((M ^ 3 : ℝ) ^ (-(7 : ℝ) / 24)) = M ^ (-(7 : ℝ) / 8) := by
      rw [← Real.rpow_natCast M 3, ← Real.rpow_mul (lt_of_lt_of_le zero_lt_one hM_ge1).le]
      norm_num
    have hrhs : (((A * B) ^ 4 : ℝ) ^ (-(7 : ℝ) / 24)) =
        A ^ (-(7 : ℝ) / 6) * B ^ (-(7 : ℝ) / 6) := by
      have h4 : ((4 : ℕ) : ℝ) * (-(7 : ℝ) / 24) = -(7 : ℝ) / 6 := by norm_num
      rw [← Real.rpow_natCast (A * B) 4, ← Real.rpow_mul (mul_pos hA_pos hB_pos).le, h4,
        Real.mul_rpow hA_pos.le hB_pos.le]
    linarith
  have hd_cases : d ≤ -1 ∨ 1 ≤ d := by omega
  rcases hd_cases with hd_neg | hd_pos
  · -- Imaginary quadratic `d ≤ -1`: `a = 0`, `|y^2 - d x^4| ≥ y^2 + x^4`
    have hd_le : (d : ℝ) ≤ -1 := by exact_mod_cast hd_neg
    have ha0 : a = 0 := by
      dsimp [a, s]; rw [max_eq_left (by linarith), Real.sqrt_zero, zero_mul]
    suffices hmain : M ^ (-(7 : ℝ) / 8) ≤
        (max (1 : ℝ) |x|) ^ (-(7 : ℝ) / 6) * (max (1 : ℝ) |y - a|) ^ (-(7 : ℝ) / 6) by
      nlinarith [Real.rpow_nonneg hmx_pos.le (-(7 : ℝ) / 6)]
    apply h_from_prod |y - a| (abs_nonneg _)
    rw [ha0, sub_zero]
    rcases le_total |y| 1 with hy1 | hy1
    · rw [max_eq_left hy1, mul_one, one_pow, mul_one]
      have hM_ge_A2 : (max (1 : ℝ) |x|) ^ 2 ≤ M := hM_ge_mx2
      have hA2_ge1 : 1 ≤ (max (1 : ℝ) |x|) ^ 2 := one_le_pow₀ (le_max_left _ _)
      calc ((max (1 : ℝ) |x|) ^ 2) ^ 2
          ≤ ((max (1 : ℝ) |x|) ^ 2) ^ 2 * ((max (1 : ℝ) |x|) ^ 2) :=
            le_mul_of_one_le_right (by positivity) hA2_ge1
        _ = ((max (1 : ℝ) |x|) ^ 2) ^ 3 := by ring
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hM_ge_A2 3
    · rw [max_eq_right hy1]
      have hquad_ge : y ^ 2 + x ^ 4 ≤ M := by
        have h1 : y ^ 2 + x ^ 4 ≤ y ^ 2 - (d : ℝ) * x ^ 4 := by
          have hx4 : 0 ≤ x ^ 4 := by positivity
          nlinarith
        exact le_trans h1 (le_trans (le_abs_self _) hM_ge_quad)
      have hM_y2 : |y| ^ 2 ≤ M := by
        rw [sq_abs]
        have hx4_nn : 0 ≤ x ^ 4 := by positivity
        linarith [hquad_ge, hx4_nn]
      have hM_A2y : (max (1 : ℝ) |x|) ^ 2 * |y| ≤ M := by
        rw [hmx_sq, max_mul_of_nonneg _ _ (abs_nonneg y), one_mul]
        refine max_le (le_trans (by nlinarith) hM_y2) ?_
        have hamgm : 2 * (x ^ 2 * |y|) ≤ x ^ 4 + |y| ^ 2 := by
          nlinarith [sq_nonneg (x ^ 2 - |y|)]
        rw [sq_abs] at hamgm
        nlinarith [abs_nonneg y, sq_nonneg x]
      calc ((max (1 : ℝ) |x|) ^ 2 * |y|) ^ 2 * |y| ^ 2
          ≤ M ^ 2 * M := mul_le_mul (pow_le_pow_left₀ (by positivity) hM_A2y 2)
              hM_y2 (sq_nonneg _) (by positivity)
        _ = M ^ 3 := by ring
  · -- Real quadratic `d ≥ 1`: `s = √d ≥ 1`, `a = s x²`, split on `0 ≤ y` vs `y < 0`
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hs_sq : s ^ 2 = (d : ℝ) := by
      dsimp [s]; rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
    have hs_ge1 : 1 ≤ s := by
      dsimp [s]; rw [max_eq_right (by linarith)]; exact Real.one_le_sqrt.mpr hd_ge1
    have ha_ge_x2 : x ^ 2 ≤ a := by
      dsimp [a]; exact le_mul_of_one_le_left (sq_nonneg x) hs_ge1
    rcases le_or_gt 0 y with hy_nn | hy_neg
    · suffices hmain : M ^ (-(7 : ℝ) / 8) ≤
          (max (1 : ℝ) |x|) ^ (-(7 : ℝ) / 6) * (max (1 : ℝ) |y - a|) ^ (-(7 : ℝ) / 6) by
        nlinarith [Real.rpow_nonneg hmx_pos.le (-(7 : ℝ) / 6)]
      apply h_from_prod |y - a| (abs_nonneg _)
      rcases le_total |y - a| 1 with hya1 | hya1
      · rw [max_eq_left hya1, mul_one, one_pow, mul_one]
        have hA2_ge1 : 1 ≤ (max (1 : ℝ) |x|) ^ 2 := one_le_pow₀ (le_max_left _ _)
        calc ((max (1 : ℝ) |x|) ^ 2) ^ 2
            ≤ ((max (1 : ℝ) |x|) ^ 2) ^ 3 := by
              calc ((max (1 : ℝ) |x|) ^ 2) ^ 2
                  ≤ ((max (1 : ℝ) |x|) ^ 2) ^ 2 * (max (1 : ℝ) |x|) ^ 2 :=
                    le_mul_of_one_le_right (by positivity) hA2_ge1
                _ = ((max (1 : ℝ) |x|) ^ 2) ^ 3 := by ring
          _ ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hM_ge_mx2 3
      · rw [max_eq_right hya1]
        have hquad_fac : |y ^ 2 - (d : ℝ) * x ^ 4| = (y + a) * |y - a| := by
          have h1 : y ^ 2 - (d : ℝ) * x ^ 4 = (y + a) * (y - a) := by
            dsimp [a]; rw [← hs_sq]; ring
          have hya_nn : 0 ≤ y + a := by linarith [sq_nonneg x, ha_ge_x2]
          rw [h1, abs_mul, abs_of_nonneg hya_nn]
        have hya_ge_diff : |y - a| ≤ y + a := by
          rw [abs_le]; constructor <;> linarith [sq_nonneg x, ha_ge_x2]
        have hya_ge_x2 : x ^ 2 ≤ y + a := by linarith
        have hM_diff2 : |y - a| ^ 2 ≤ M := by
          calc |y - a| ^ 2 = |y - a| * |y - a| := sq _
            _ ≤ (y + a) * |y - a| := mul_le_mul_of_nonneg_right hya_ge_diff (abs_nonneg _)
            _ = |y ^ 2 - (d : ℝ) * x ^ 4| := hquad_fac.symm
            _ ≤ M := hM_ge_quad
        have hM_A2diff : (max (1 : ℝ) |x|) ^ 2 * |y - a| ≤ M := by
          rw [hmx_sq, max_mul_of_nonneg _ _ (abs_nonneg _), one_mul]
          refine max_le (le_trans (by nlinarith) hM_diff2) ?_
          calc x ^ 2 * |y - a| ≤ (y + a) * |y - a| :=
                mul_le_mul_of_nonneg_right hya_ge_x2 (abs_nonneg _)
            _ = |y ^ 2 - (d : ℝ) * x ^ 4| := hquad_fac.symm
            _ ≤ M := hM_ge_quad
        calc ((max (1 : ℝ) |x|) ^ 2 * |y - a|) ^ 2 * |y - a| ^ 2
            ≤ M ^ 2 * M := mul_le_mul (pow_le_pow_left₀ (by positivity) hM_A2diff 2)
                hM_diff2 (sq_nonneg _) (by positivity)
          _ = M ^ 3 := by ring
    · suffices hmain : M ^ (-(7 : ℝ) / 8) ≤
          (max (1 : ℝ) |x|) ^ (-(7 : ℝ) / 6) * (max (1 : ℝ) |y + a|) ^ (-(7 : ℝ) / 6) by
        nlinarith [Real.rpow_nonneg hmx_pos.le (-(7 : ℝ) / 6)]
      apply h_from_prod |y + a| (abs_nonneg _)
      rcases le_total |y + a| 1 with hya1 | hya1
      · rw [max_eq_left hya1, mul_one, one_pow, mul_one]
        have hA2_ge1 : 1 ≤ (max (1 : ℝ) |x|) ^ 2 := one_le_pow₀ (le_max_left _ _)
        calc ((max (1 : ℝ) |x|) ^ 2) ^ 2
            ≤ ((max (1 : ℝ) |x|) ^ 2) ^ 3 := by
              calc ((max (1 : ℝ) |x|) ^ 2) ^ 2
                  ≤ ((max (1 : ℝ) |x|) ^ 2) ^ 2 * (max (1 : ℝ) |x|) ^ 2 :=
                    le_mul_of_one_le_right (by positivity) hA2_ge1
                _ = ((max (1 : ℝ) |x|) ^ 2) ^ 3 := by ring
          _ ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hM_ge_mx2 3
      · rw [max_eq_right hya1]
        have hquad_fac : |y ^ 2 - (d : ℝ) * x ^ 4| = (-y + a) * |y + a| := by
          have h1 : y ^ 2 - (d : ℝ) * x ^ 4 = -( (-y + a) * (y + a) ) := by
            dsimp [a]; rw [← hs_sq]; ring
          have hya_nn : 0 ≤ -y + a := by linarith [sq_nonneg x, ha_ge_x2]
          rw [h1, abs_neg, abs_mul, abs_of_nonneg hya_nn]
        have hya_ge_sum : |y + a| ≤ -y + a := by
          rw [abs_le]; constructor <;> linarith [sq_nonneg x, ha_ge_x2]
        have hya_ge_x2 : x ^ 2 ≤ -y + a := by linarith
        have hM_sum2 : |y + a| ^ 2 ≤ M := by
          calc |y + a| ^ 2 = |y + a| * |y + a| := sq _
            _ ≤ (-y + a) * |y + a| := mul_le_mul_of_nonneg_right hya_ge_sum (abs_nonneg _)
            _ = |y ^ 2 - (d : ℝ) * x ^ 4| := hquad_fac.symm
            _ ≤ M := hM_ge_quad
        have hM_A2sum : (max (1 : ℝ) |x|) ^ 2 * |y + a| ≤ M := by
          rw [hmx_sq, max_mul_of_nonneg _ _ (abs_nonneg _), one_mul]
          refine max_le (le_trans (by nlinarith) hM_sum2) ?_
          calc x ^ 2 * |y + a| ≤ (-y + a) * |y + a| :=
                mul_le_mul_of_nonneg_right hya_ge_x2 (abs_nonneg _)
            _ = |y ^ 2 - (d : ℝ) * x ^ 4| := hquad_fac.symm
            _ ≤ M := hM_ge_quad
        calc ((max (1 : ℝ) |x|) ^ 2 * |y + a|) ^ 2 * |y + a| ^ 2
            ≤ M ^ 2 * M := mul_le_mul (pow_le_pow_left₀ (by positivity) hM_A2sum 2)
                hM_sum2 (sq_nonneg _) (by positivity)
          _ = M ^ 3 := by ring

/-- Strong `L^{7/8}` cusp integrability: `(archHeightDenom d t) ^ (-7/8)` is Lebesgue-integrable on
`ℝ × ℝ` for every `d ≠ 0`. -/
theorem integrable_archHeightDenom_rpow_neg_seven_eighths {d : ℤ} (hd : d ≠ 0) :
    Integrable (fun t : ℝ × ℝ => (archHeightDenom d t) ^ (-(7 : ℝ) / 8)) := by
  set s : ℝ := Real.sqrt (max 0 (d : ℝ))
  let h : ℝ → ℝ := fun u => (max (1 : ℝ) |u|) ^ (-(7 : ℝ) / 6)
  have hh_meas : Measurable h :=
    (measurable_const.max continuous_abs.measurable).pow_const (-(7 : ℝ) / 6)
  have hh_int : Integrable h := integrable_max_one_abs_rpow (by norm_num : -(7 : ℝ) / 6 < -1)
  have hh_nn : ∀ u : ℝ, 0 ≤ h u := fun u =>
    Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  let maj : ℝ × ℝ → ℝ := fun t =>
    h t.1 * (h (t.2 + (-(s * t.1 ^ 2))) + h (t.2 + s * t.1 ^ 2))
  have hmaj_meas : Measurable maj := by
    have ha : Measurable fun t : ℝ × ℝ => s * t.1 ^ 2 :=
      measurable_const.mul (measurable_fst.pow_const 2)
    exact (hh_meas.comp measurable_fst).mul
      ((hh_meas.comp (measurable_snd.add ha.neg)).add (hh_meas.comp (measurable_snd.add ha)))
  have hmaj_nn : ∀ t : ℝ × ℝ, 0 ≤ maj t := fun t =>
    mul_nonneg (hh_nn t.1) (add_nonneg (hh_nn _) (hh_nn _))
  have hmaj_int : Integrable maj := by
    refine ⟨hmaj_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hmaj_nn)]
    change (∫⁻ t : ℝ × ℝ, ENNReal.ofReal (maj t) ∂(volume.prod volume)) < ⊤
    rw [lintegral_prod (fun t => ENNReal.ofReal (maj t))
      (ENNReal.measurable_ofReal.comp hmaj_meas).aemeasurable]
    have hL1 : (∫⁻ u : ℝ, ENNReal.ofReal (h u)) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hh_nn)).mp hh_int.hasFiniteIntegral
    have hinner : ∀ x : ℝ,
        ∫⁻ y : ℝ, ENNReal.ofReal (maj (x, y)) =
          ENNReal.ofReal (h x) * (2 * ∫⁻ u : ℝ, ENNReal.ofReal (h u)) := by
      intro x
      have hsplit : ∀ y : ℝ,
          ENNReal.ofReal (maj (x, y)) =
            ENNReal.ofReal (h x) *
              (ENNReal.ofReal (h (y + (-(s * x ^ 2)))) + ENNReal.ofReal (h (y + s * x ^ 2))) := by
        intro y
        dsimp [maj]
        rw [ENNReal.ofReal_mul (hh_nn x), ENNReal.ofReal_add (hh_nn _) (hh_nn _)]
      simp_rw [hsplit]
      have hm1 : Measurable fun y : ℝ => ENNReal.ofReal (h (y + (-(s * x ^ 2)))) :=
        ENNReal.measurable_ofReal.comp (hh_meas.comp (measurable_id.add measurable_const))
      have hm2 : Measurable fun y : ℝ => ENNReal.ofReal (h (y + s * x ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hh_meas.comp (measurable_id.add measurable_const))
      have hm12 : Measurable fun y : ℝ =>
          ENNReal.ofReal (h (y + (-(s * x ^ 2)))) + ENNReal.ofReal (h (y + s * x ^ 2)) :=
        Measurable.add hm1 hm2
      rw [lintegral_const_mul _ hm12, lintegral_add_left hm1,
        lintegral_add_right_eq_self (fun u => ENNReal.ofReal (h u)) (-(s * x ^ 2)),
        lintegral_add_right_eq_self (fun u => ENNReal.ofReal (h u)) (s * x ^ 2), two_mul]
    simp_rw [hinner]
    have hm_hx : Measurable fun x : ℝ => ENNReal.ofReal (h x) :=
      ENNReal.measurable_ofReal.comp hh_meas
    rw [lintegral_mul_const _ hm_hx]
    exact ENNReal.mul_lt_top hL1 (ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) hL1)
  have hf_meas : Measurable fun t : ℝ × ℝ => (archHeightDenom d t) ^ (-(7 : ℝ) / 8) :=
    (measurable_archHeightDenom d).pow_const _
  refine hmaj_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ => ?_)
  have hf_nn : 0 ≤ (archHeightDenom d (x, y)) ^ (-(7 : ℝ) / 8) :=
    Real.rpow_nonneg (archHeightDenom_pos d (x, y)).le _
  rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]
  simpa [maj, h, s, sub_eq_add_neg] using archHeightDenom_rpow_neg_seven_eighths_le hd x y

/-- Elementary bound `Real.log x ≤ 24 * x ^ (1 / 24)` for all `x ≥ 1`. -/
private lemma log_le_twenty_four_mul_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 24 * x ^ ((1 : ℝ) / 24) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 24))
  rw [Real.log_rpow hx_pos] at h1
  have hr_nn : 0 ≤ x ^ ((1 : ℝ) / 24) := Real.rpow_nonneg hx_pos.le _
  linarith

/-- Integrability of `(archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k` on `ℝ × ℝ`
for every `d ≠ 0` and every `k ≤ 3` (including `k = 0`, which is the `omegaInfty d` integrand). -/
theorem integrable_inv_archHeightDenom_mul_log_pow {d : ℤ} (hd : d ≠ 0) {k : ℕ} (hk : k ≤ 3) :
    Integrable (fun t : ℝ × ℝ =>
      (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k) := by
  have hdom := (integrable_archHeightDenom_rpow_neg_seven_eighths hd).const_mul ((24 : ℝ) ^ k)
  have hmeas : Measurable fun t : ℝ × ℝ =>
      (archHeightDenom d t)⁻¹ * (Real.log (archHeightDenom d t)) ^ k :=
    (measurable_archHeightDenom d).inv.mul
      ((Real.measurable_log.comp (measurable_archHeightDenom d)).pow_const k)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  set M : ℝ := archHeightDenom d t
  have hM1 : 1 ≤ M := one_le_archHeightDenom d t
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hnn : 0 ≤ M⁻¹ * (Real.log M) ^ k := mul_nonneg (inv_nonneg.mpr hM_pos.le) (pow_nonneg hlog_nn k)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hpow_log : (Real.log M) ^ k ≤ (24 : ℝ) ^ k * M ^ ((k : ℝ) / 24) := by
    calc (Real.log M) ^ k
        ≤ (24 * M ^ ((1 : ℝ) / 24)) ^ k :=
          pow_le_pow_left₀ hlog_nn (log_le_twenty_four_mul_rpow hM1) k
      _ = (24 : ℝ) ^ k * (M ^ ((1 : ℝ) / 24)) ^ (k : ℝ) := by
          rw [mul_pow, Real.rpow_natCast]
      _ = (24 : ℝ) ^ k * M ^ ((k : ℝ) / 24) := by
          rw [← Real.rpow_mul hM_pos.le, one_div_mul_eq_div]
  have hk_exp : (k : ℝ) / 24 ≤ 1 / 8 := by
    have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    linarith
  have hrpow_le : M ^ ((k : ℝ) / 24) ≤ M ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hM1 hk_exp
  calc M⁻¹ * (Real.log M) ^ k
      ≤ M⁻¹ * ((24 : ℝ) ^ k * M ^ ((1 : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left
          (le_trans hpow_log (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
          (inv_nonneg.mpr hM_pos.le)
    _ = (24 : ℝ) ^ k * (M ^ (-1 : ℝ) * M ^ ((1 : ℝ) / 8)) := by
        rw [Real.rpow_neg_one]; ring
    _ = (24 : ℝ) ^ k * M ^ (-(7 : ℝ) / 8) := by
        rw [← Real.rpow_add hM_pos]; norm_num

theorem integrable_inv_archHeightDenom {d : ℤ} (hd : d ≠ 0) :
    Integrable (fun t : ℝ × ℝ => (archHeightDenom d t)⁻¹) := by
  simpa using integrable_inv_archHeightDenom_mul_log_pow hd (Nat.zero_le 3)

/-- Quantitative `O_d(B^{-1/8})` exterior cusp-tail estimate for `∫_{M_d(t) > B} M_d(t)⁻¹ dt`. -/
theorem setIntegral_inv_archHeightDenom_gt_le {d : ℤ} (hd : d ≠ 0) {B : ℝ} (hB : 1 ≤ B) :
    (∫ t in {t : ℝ × ℝ | B < archHeightDenom d t}, (archHeightDenom d t)⁻¹) ≤
      (∫ t : ℝ × ℝ, (archHeightDenom d t) ^ (-(7 : ℝ) / 8)) * B ^ (-(1 : ℝ) / 8) := by
  set S : Set (ℝ × ℝ) := {t : ℝ × ℝ | B < archHeightDenom d t}
  have hS_meas : MeasurableSet S := measurableSet_Ioi.preimage (measurable_archHeightDenom d)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hint_inv : IntegrableOn (fun t : ℝ × ℝ => (archHeightDenom d t)⁻¹) S :=
    (integrable_inv_archHeightDenom hd).integrableOn
  have hint_dom : Integrable (fun t : ℝ × ℝ =>
      (archHeightDenom d t) ^ (-(7 : ℝ) / 8) * B ^ (-(1 : ℝ) / 8)) :=
    (integrable_archHeightDenom_rpow_neg_seven_eighths hd).mul_const _
  have hpt : ∀ t ∈ S,
      (archHeightDenom d t)⁻¹ ≤
        (archHeightDenom d t) ^ (-(7 : ℝ) / 8) * B ^ (-(1 : ℝ) / 8) := by
    intro t ht
    have hMB : B ≤ archHeightDenom d t := ht.le
    have hM_pos : 0 < archHeightDenom d t := archHeightDenom_pos d t
    have h1 : (archHeightDenom d t) ^ (-(1 : ℝ) / 8) ≤ B ^ (-(1 : ℝ) / 8) := by
      have hr := rpow_neg_anti_of_pos hB_pos hMB (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [show -((1 : ℝ) / 8) = -(1 : ℝ) / 8 by ring] at hr
    calc (archHeightDenom d t)⁻¹
        = (archHeightDenom d t) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ = (archHeightDenom d t) ^ (-(7 : ℝ) / 8) * (archHeightDenom d t) ^ (-(1 : ℝ) / 8) := by
          rw [← Real.rpow_add hM_pos]; norm_num
      _ ≤ (archHeightDenom d t) ^ (-(7 : ℝ) / 8) * B ^ (-(1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM_pos.le _)
  calc (∫ t in S, (archHeightDenom d t)⁻¹)
      ≤ ∫ t in S, (archHeightDenom d t) ^ (-(7 : ℝ) / 8) * B ^ (-(1 : ℝ) / 8) :=
        setIntegral_mono_on hint_inv hint_dom.integrableOn hS_meas hpt
    _ ≤ ∫ t in (univ : Set (ℝ × ℝ)),
          (archHeightDenom d t) ^ (-(7 : ℝ) / 8) * B ^ (-(1 : ℝ) / 8) :=
        setIntegral_mono_set hint_dom.integrableOn
          (ae_of_all _ fun t => mul_nonneg
            (Real.rpow_nonneg (archHeightDenom_pos d t).le _) (Real.rpow_nonneg hB_pos.le _))
          (Eventually.of_forall fun _ _ => trivial)
    _ = (∫ t : ℝ × ℝ, (archHeightDenom d t) ^ (-(7 : ℝ) / 8)) * B ^ (-(1 : ℝ) / 8) := by
        rw [setIntegral_univ, integral_mul_const]

/-- Strict positivity of Peyre's archimedean Tamagawa density: `0 < omegaInfty d` for all `d ≠ 0`. -/
theorem omegaInfty_pos {d : ℤ} (hd : d ≠ 0) : 0 < omegaInfty d := by
  rw [omegaInfty_eq_integral_archHeightDenom]
  set box : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  set K : ℝ := 1 + |(d : ℝ)|
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hint := integrable_inv_archHeightDenom hd
  have hbox_le : ∀ t ∈ box, K⁻¹ ≤ (archHeightDenom d t)⁻¹ := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    dsimp only at hx0 hx1 hy0 hy1
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx4 : x ^ 4 ≤ 1 := by nlinarith
    have hy_abs : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; exact hy1
    have hquad : |y ^ 2 - (d : ℝ) * x ^ 4| ≤ K := by
      have h1 : |y ^ 2 - (d : ℝ) * x ^ 4| ≤ |y ^ 2| + |(d : ℝ) * x ^ 4| := abs_sub _ _
      rw [abs_of_nonneg (sq_nonneg y), abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)] at h1
      have hy2 : y ^ 2 ≤ 1 := by nlinarith
      have hdx4 : |(d : ℝ)| * x ^ 4 ≤ |(d : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) hx4
      dsimp [K]; linarith
    have hM_le : archHeightDenom d (x, y) ≤ K := by
      have h1K : (1 : ℝ) ≤ K := by dsimp [K]; linarith [abs_nonneg (d : ℝ)]
      exact max_le h1K (max_le (le_trans hx2 h1K) (max_le (le_trans hy_abs h1K) hquad))
    exact inv_anti₀ (archHeightDenom_pos d (x, y)) hM_le
  have hvol_box : (volume box).toReal = 1 := by
    dsimp [box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => K⁻¹) box := by
    refine integrableOn_const (hs := ?_)
    dsimp [box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hset_le : K⁻¹ ≤ ∫ t in box, (archHeightDenom d t)⁻¹ := by
    calc K⁻¹ = (volume box).toReal * K⁻¹ := by rw [hvol_box, one_mul]
      _ = ∫ _ in box, K⁻¹ := by rw [setIntegral_const, Measure.real, smul_eq_mul]
      _ ≤ ∫ t in box, (archHeightDenom d t)⁻¹ :=
          setIntegral_mono_on hconst_int hint.integrableOn hbox_meas hbox_le
  have hbox_le_all : ∫ t in box, (archHeightDenom d t)⁻¹ ≤ ∫ t, (archHeightDenom d t)⁻¹ := by
    calc ∫ t in box, (archHeightDenom d t)⁻¹
        ≤ ∫ t in (univ : Set (ℝ × ℝ)), (archHeightDenom d t)⁻¹ :=
          setIntegral_mono_set hint.integrableOn
            (ae_of_all _ fun t => inv_nonneg.mpr (archHeightDenom_pos d t).le)
            (Eventually.of_forall fun _ _ => trivial)
      _ = ∫ t, (archHeightDenom d t)⁻¹ := setIntegral_univ
  exact lt_of_lt_of_le (inv_pos.mpr hK_pos) (le_trans hset_le hbox_le_all)

/-! ### Part 2: Quadratic Dirichlet Character `χ_{D_K}` (`quadChar d`) and `0 < dirichletLOne d` -/

lemma squarefreeCore_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) :
    ¬ IsSquare (squarefreeCore d) := by
  rintro ⟨r, hr⟩
  apply hd
  refine ⟨(squarePart d : ℤ) * r, ?_⟩
  calc d = ((squarePart d : ℤ) ^ 2) * squarefreeCore d := (mul_squarefreeCore_eq d).symm
    _ = ((squarePart d : ℤ) ^ 2) * (r * r) := by rw [hr]
    _ = ((squarePart d : ℤ) * r) * ((squarePart d : ℤ) * r) := by ring

lemma three_le_fundamentalDisc_natAbs {d : ℤ} (hd : ¬ IsSquare d) :
    3 ≤ (fundamentalDisc d).natAbs := by
  have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
  have hdsf0 : squarefreeCore d ≠ 0 := squarefreeCore_ne_zero hd0
  have hdsf1 : squarefreeCore d ≠ 1 := fun h1 =>
    squarefreeCore_not_isSquare hd ⟨1, by rw [h1]; ring⟩
  unfold fundamentalDisc
  split_ifs with hmod
  · omega
  · omega

lemma fundamentalDisc_natAbs_dvd_four_mul {d : ℤ} :
    (fundamentalDisc d).natAbs ∣ 4 * d.natAbs := by
  have hmul : (squarePart d) ^ 2 * (squarefreeCore d).natAbs = d.natAbs := by
    have := congrArg Int.natAbs (mul_squarefreeCore_eq d)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  unfold fundamentalDisc
  split_ifs with hmod
  · refine ⟨4 * (squarePart d) ^ 2, ?_⟩
    rw [← hmul]; ring
  · refine ⟨(squarePart d) ^ 2, ?_⟩
    have habs : (4 * squarefreeCore d).natAbs = 4 * (squarefreeCore d).natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [habs, ← hmul]; ring

/-- Left-argument Jacobi symbol `x ↦ J((x.val : ℤ) | M)` as a `DirichletCharacter ℤ M` (`M ≥ 1`). -/
def jacobiLeftMulChar (M : ℕ) (hM : 1 ≤ M) : DirichletCharacter ℤ M where
  toFun x := J((x.val : ℤ) | M)
  map_one' := by
    rcases eq_or_lt_of_le hM with rfl | hgt
    · simp [jacobiSym.one_right]
    · have : Fact (1 < M) := ⟨hgt⟩
      rw [ZMod.val_one, Nat.cast_one, jacobiSym.one_left]
  map_mul' x y := by
    have : NeZero M := ⟨by omega⟩
    rw [ZMod.val_mul, Int.natCast_emod, ← jacobiSym.mod_left, Nat.cast_mul, jacobiSym.mul_left]
  map_nonunit' x hx := by
    rcases eq_or_lt_of_le hM with rfl | hgt
    · exact False.elim (hx (Subsingleton.elim x 1 ▸ isUnit_one))
    · have : NeZero M := ⟨by omega⟩
      have hnot_cop : ¬ Nat.Coprime x.val M := fun hc =>
        hx (by
          rw [← ZMod.natCast_zmod_val x]
          exact (ZMod.isUnit_iff_coprime x.val M).mpr hc)
      have hgcd_ne : (x.val : ℤ).gcd M ≠ 1 := by
        rwa [Int.gcd, Int.natAbs_natCast]
      exact jacobiSym.eq_zero_iff.mpr ⟨by omega, hgcd_ne⟩

lemma jacobiLeftMulChar_natCast {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    jacobiLeftMulChar M hM (n : ZMod M) = J((n : ℤ) | M) := by
  have : NeZero M := ⟨by omega⟩
  change J(((n : ZMod M).val : ℤ) | M) = J((n : ℤ) | M)
  rw [ZMod.val_natCast, Int.natCast_emod, ← jacobiSym.mod_left]

private lemma mul_changeLevel_natCast {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (χ₁ : DirichletCharacter ℤ m₁) (χ₂ : DirichletCharacter ℤ m₂) (n : ℕ) :
    (DirichletCharacter.changeLevel (Nat.dvd_mul_right m₁ m₂) χ₁ *
      DirichletCharacter.changeLevel (Nat.dvd_mul_left m₂ m₁) χ₂) (n : ZMod (m₁ * m₂)) =
      χ₁ (n : ZMod m₁) * χ₂ (n : ZMod m₂) := by
  have : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂)⟩
  by_cases hc : Nat.Coprime n (m₁ * m₂)
  · have hic : IsCoprime (n : ℤ) (m₁ * m₂ : ℕ) := Nat.isCoprime_iff_coprime.mpr hc
    have hcast : ∀ k : ℕ, ((n : ℕ) : ZMod k) = ((n : ℤ) : ZMod k) :=
      fun _ => (Int.cast_natCast n).symm
    rw [MulChar.mul_apply, hcast (m₁ * m₂), hcast m₁, hcast m₂,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (Nat.dvd_mul_right m₁ m₂) hic,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (Nat.dvd_mul_left m₂ m₁) hic]
  · have hnu : ¬ IsUnit (n : ZMod (m₁ * m₂)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnu]
    by_cases hc1 : Nat.Coprime n m₁
    · have hc2 : ¬ Nat.Coprime n m₂ := fun h2 => hc (hc1.mul_right h2)
      have hnu2 : ¬ IsUnit (n : ZMod m₂) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hnu2, mul_zero]
    · have hnu1 : ¬ IsUnit (n : ZMod m₁) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hnu1, zero_mul]

/-- Exact `ℤ`-valued `DirichletCharacter` of level `|D_K| = (fundamentalDisc d).natAbs` representing
`quadChar d` on all `n : ℕ`. -/
def quadIntDirichletChar {d : ℤ} (hd : ¬ IsSquare d) :
    DirichletCharacter ℤ (fundamentalDisc d).natAbs :=
  have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
  have hdsf_pos : 1 ≤ (squarefreeCore d).natAbs :=
    Int.natAbs_pos.mpr (squarefreeCore_ne_zero hd0)
  if h1 : squarefreeCore d % 4 = 1 then
    have hQ : (fundamentalDisc d).natAbs = (squarefreeCore d).natAbs := by
      unfold fundamentalDisc; simp [h1]
    hQ ▸ jacobiLeftMulChar (squarefreeCore d).natAbs hdsf_pos
  else if h2 : squarefreeCore d % 2 ≠ 0 then
    have hQ : (fundamentalDisc d).natAbs = 4 * (squarefreeCore d).natAbs := by
      unfold fundamentalDisc; simp [h1, Int.natAbs_mul]
    letI : NeZero (squarefreeCore d).natAbs := ⟨by omega⟩
    hQ ▸ (DirichletCharacter.changeLevel (Nat.dvd_mul_right 4 (squarefreeCore d).natAbs) ZMod.χ₄ *
      DirichletCharacter.changeLevel (Nat.dvd_mul_left (squarefreeCore d).natAbs 4)
        (jacobiLeftMulChar (squarefreeCore d).natAbs hdsf_pos))
  else
    let m : ℤ := squarefreeCore d / 2
    have hm_mul : 2 * m = squarefreeCore d :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (not_ne_iff.mp h2))
    have hm_pos : 1 ≤ m.natAbs := by
      have hm0 : m ≠ 0 := fun h0 => squarefreeCore_ne_zero hd0 (by rw [← hm_mul, h0, mul_zero])
      exact Int.natAbs_pos.mpr hm0
    have hQ : (fundamentalDisc d).natAbs = 8 * m.natAbs := by
      unfold fundamentalDisc
      simp only [h1, ↓reduceIte]
      rw [← hm_mul, show (4 : ℤ) * (2 * m) = 8 * m by ring, Int.natAbs_mul]
      rfl
    letI : NeZero m.natAbs := ⟨by omega⟩
    if _ : m % 4 = 1 then
      hQ ▸ (DirichletCharacter.changeLevel (Nat.dvd_mul_right 8 m.natAbs) ZMod.χ₈ *
        DirichletCharacter.changeLevel (Nat.dvd_mul_left m.natAbs 8)
          (jacobiLeftMulChar m.natAbs hm_pos))
    else
      hQ ▸ (DirichletCharacter.changeLevel (Nat.dvd_mul_right 8 m.natAbs) ZMod.χ₈' *
        DirichletCharacter.changeLevel (Nat.dvd_mul_left m.natAbs 8)
          (jacobiLeftMulChar m.natAbs hm_pos))

private lemma eq_rec_mulChar_natCast {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (χ : DirichletCharacter ℤ k₁) (n : ℕ) :
    (h ▸ χ) (n : ZMod k₂) = χ (n : ZMod k₁) := by
  subst h; rfl

/-- `quadIntDirichletChar hd (n : ZMod |D_K|) = quadChar d n` for **every** `n : ℕ` (including `0`). -/
theorem quadIntDirichletChar_natCast {d : ℤ} (hd : ¬ IsSquare d) (n : ℕ) :
    quadIntDirichletChar hd (n : ZMod (fundamentalDisc d).natAbs) = quadChar d n := by
  have hQ3 : 3 ≤ (fundamentalDisc d).natAbs := three_le_fundamentalDisc_natAbs hd
  have : NeZero (fundamentalDisc d).natAbs := ⟨by omega⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hne1 : (fundamentalDisc d).natAbs ≠ 1 := by omega
    have hnot_u : ¬ IsUnit (0 : ZMod (fundamentalDisc d).natAbs) := by
      have : Fact (1 < (fundamentalDisc d).natAbs) := ⟨by omega⟩
      exact not_isUnit_zero
    rw [Nat.cast_zero, MulChar.map_nonunit _ hnot_u]
    simp [quadChar]
  · have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
    have hdsf_ne : (squarefreeCore d).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (squarefreeCore_ne_zero hd0)
    have : NeZero (squarefreeCore d).natAbs := ⟨hdsf_ne⟩
    unfold quadIntDirichletChar quadChar
    simp only [hn0, ↓reduceIte]
    split_ifs with h1 h2 h3
    · rw [eq_rec_mulChar_natCast, jacobiLeftMulChar_natCast]
    · rw [eq_rec_mulChar_natCast, mul_changeLevel_natCast, jacobiLeftMulChar_natCast]
    · have hm_mul : 2 * (squarefreeCore d / 2) = squarefreeCore d :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (not_ne_iff.mp h2))
      have hm_ne : (squarefreeCore d / 2).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (fun h0 => squarefreeCore_ne_zero hd0 (by rw [← hm_mul, h0, mul_zero]))
      have : NeZero (squarefreeCore d / 2).natAbs := ⟨hm_ne⟩
      rw [eq_rec_mulChar_natCast, mul_changeLevel_natCast, jacobiLeftMulChar_natCast]
    · have hm_mul : 2 * (squarefreeCore d / 2) = squarefreeCore d :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (not_ne_iff.mp h2))
      have hm_ne : (squarefreeCore d / 2).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (fun h0 => squarefreeCore_ne_zero hd0 (by rw [← hm_mul, h0, mul_zero]))
      have : NeZero (squarefreeCore d / 2).natAbs := ⟨hm_ne⟩
      rw [eq_rec_mulChar_natCast, mul_changeLevel_natCast, jacobiLeftMulChar_natCast]

/-- Complex-valued `DirichletCharacter ℂ |D_K|` lift of `quadChar d`. -/
def quadComplexDirichletChar {d : ℤ} (hd : ¬ IsSquare d) :
    DirichletCharacter ℂ (fundamentalDisc d).natAbs :=
  (quadIntDirichletChar hd).ringHomComp (Int.castRingHom ℂ)

lemma quadComplexDirichletChar_natCast {d : ℤ} (hd : ¬ IsSquare d) (n : ℕ) :
    quadComplexDirichletChar hd (n : ZMod (fundamentalDisc d).natAbs) = (quadChar d n : ℂ) := by
  simp [quadComplexDirichletChar, quadIntDirichletChar_natCast hd n]

/-- Complete multiplicativity of `quadChar d` on all of `ℕ`. -/
theorem quadChar_mul {d : ℤ} (hd : ¬ IsSquare d) (a b : ℕ) :
    quadChar d (a * b) = quadChar d a * quadChar d b := by
  rw [← quadIntDirichletChar_natCast hd (a * b), Nat.cast_mul, map_mul,
    quadIntDirichletChar_natCast hd a, quadIntDirichletChar_natCast hd b]

theorem quadChar_one {d : ℤ} (hd : ¬ IsSquare d) : quadChar d 1 = 1 := by
  rw [← quadIntDirichletChar_natCast hd 1, Nat.cast_one, map_one]

/-- Periodicity of `quadChar d` modulo `|D_K| = (fundamentalDisc d).natAbs` on all of `ℕ`. -/
theorem quadChar_periodic {d : ℤ} (hd : ¬ IsSquare d) (n : ℕ) :
    quadChar d (n + (fundamentalDisc d).natAbs) = quadChar d n := by
  rw [← quadIntDirichletChar_natCast hd (n + (fundamentalDisc d).natAbs),
    ← quadIntDirichletChar_natCast hd n, Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma abs_intCast_le_one_of_trichotomy {z : ℤ} (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    |(z : ℝ)| ≤ 1 := by
  rcases hz with rfl | rfl | rfl <;> norm_num

private lemma abs_intCast_mul_le_one {a b : ℤ}
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) :
    |((a * b : ℤ) : ℝ)| ≤ 1 := by
  push_cast
  rw [abs_mul]
  calc |(a : ℝ)| * |(b : ℝ)| ≤ 1 * 1 :=
        mul_le_mul (abs_intCast_le_one_of_trichotomy ha) (abs_intCast_le_one_of_trichotomy hb)
          (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem abs_quadChar_le_one (d : ℤ) (n : ℕ) : |(quadChar d n : ℝ)| ≤ 1 := by
  unfold quadChar
  dsimp only
  split_ifs
  · norm_num
  · exact abs_intCast_le_one_of_trichotomy (jacobiSym.trichotomy (n : ℤ) _)
  · refine abs_intCast_mul_le_one ?_ (jacobiSym.trichotomy (n : ℤ) _)
    rcases ZMod.isQuadratic_χ₄ (n : ZMod 4) with h | h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
  · refine abs_intCast_mul_le_one ?_ (jacobiSym.trichotomy (n : ℤ) _)
    rcases ZMod.isQuadratic_χ₈ (n : ZMod 8) with h | h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
  · refine abs_intCast_mul_le_one ?_ (jacobiSym.trichotomy (n : ℤ) _)
    rcases ZMod.isQuadratic_χ₈' (n : ZMod 8) with h | h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]

lemma quadChar_sq_eq_one_of_coprime {d : ℤ} (hd : ¬ IsSquare d) {n : ℕ}
    (hcop : Nat.Coprime n (fundamentalDisc d).natAbs) :
    (quadChar d n) ^ 2 = 1 := by
  have hunit : IsUnit (n : ZMod (fundamentalDisc d).natAbs) :=
    (ZMod.isUnit_iff_coprime n _).mpr hcop
  have hne0 : quadChar d n ≠ 0 := by
    rw [← quadIntDirichletChar_natCast hd n]
    exact MulChar.apply_ne_zero_iff.mpr hunit
  have habs : |(quadChar d n : ℝ)| ≤ 1 := abs_quadChar_le_one d n
  have habs_int : (quadChar d n).natAbs ≤ 1 := by
    have h1 : |(quadChar d n)| ≤ 1 := by exact_mod_cast habs
    have h2 : ((quadChar d n).natAbs : ℤ) ≤ 1 := by rwa [Int.natCast_natAbs]
    exact_mod_cast h2
  have hcases : quadChar d n = 1 ∨ quadChar d n = -1 := by omega
  rcases hcases with h | h <;> simp [h]

private lemma odd_of_coprime_four_mul {d : ℤ} {n : ℕ} (hcop : Nat.Coprime n (4 * d.natAbs)) :
    Odd n := by
  have hcop2 : Nat.Coprime n 2 :=
    hcop.coprime_dvd_right (dvd_trans (by decide : 2 ∣ 4) (Nat.dvd_mul_right 4 d.natAbs))
  exact Nat.odd_iff.mpr (by
    have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop2.symm
    omega)

private lemma neg_one_pow_mul_odd {a b : ℕ} (ha : Odd a) :
    (-1 : ℤ) ^ (a * b) = (-1 : ℤ) ^ b := by
  rcases ha with ⟨j, rfl⟩
  have hrew : (2 * j + 1) * b = 2 * (j * b) + b := by ring
  rw [hrew, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]

/-- On every `n : ℕ` coprime to `4 |d|` (in particular every odd prime `p ∤ 2 d`), `quadChar d n`
agrees identically with the Jacobi symbol `J(d | n)`. -/
theorem quadChar_eq_jacobiSym_of_coprime {d : ℤ} (hd : d ≠ 0) {n : ℕ}
    (hcop : Nat.Coprime n (4 * d.natAbs)) :
    quadChar d n = J(d | n) := by
  have hn_odd : Odd n := odd_of_coprime_four_mul hcop
  have hn0 : n ≠ 0 := hn_odd.pos.ne'
  have hdsf0 : squarefreeCore d ≠ 0 := squarefreeCore_ne_zero hd
  have hsf : Squarefree (squarefreeCore d).natAbs := squarefree_natAbs_squarefreeCore hd
  have hJ_d : J(d | n) = J(squarefreeCore d | n) := by
    have hcop_sd : ((squarePart d : ℤ).gcd n) = 1 := by
      have hdvd : squarePart d ∣ 4 * d.natAbs := by
        have h1 : (squarePart d) ^ 2 ∣ d.natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr (sq_squarePart_dvd d)
          simpa [Int.natAbs_pow] using this
        exact dvd_trans (dvd_mul_left (squarePart d) (squarePart d) |>.trans (by simpa [sq] using h1))
          (Nat.dvd_mul_left d.natAbs 4)
      rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
      exact hcop.coprime_dvd_right hdvd
    conv_lhs => rw [← mul_squarefreeCore_eq d]
    rw [jacobiSym.mul_left, jacobiSym.sq_one' hcop_sd, one_mul]
  rw [hJ_d]
  have hchi4_sq : (ZMod.χ₄ n) ^ 2 = 1 := by
    obtain ⟨k, hk⟩ := hn_odd
    have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hmod with hm | hm
    · rw [ZMod.χ₄_nat_one_mod_four hm]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four hm]; norm_num
  unfold quadChar
  simp only [hn0, ↓reduceIte]
  split_ifs with h1 h2 h3
  · -- `dsf % 4 = 1`
    set M : ℕ := (squarefreeCore d).natAbs
    have hdsf_odd : Odd M := Nat.odd_iff.mpr (by dsimp [M]; omega)
    rcases Int.natAbs_eq (squarefreeCore d) with hpos | hneg
    · have hm4 : M % 4 = 1 := by dsimp [M]; omega
      rw [hpos, jacobiSym.quadratic_reciprocity_one_mod_four hm4 hn_odd]
    · have hm4 : M % 4 = 3 := by dsimp [M]; omega
      rw [hneg, jacobiSym.neg _ hn_odd]
      have hqr := jacobiSym.quadratic_reciprocity hdsf_odd hn_odd
      have hpow : (-1 : ℤ) ^ (M / 2 * (n / 2)) = ZMod.χ₄ n := by
        have hod : Odd (M / 2) := Nat.odd_iff.mpr (by omega)
        rw [neg_one_pow_mul_odd hod, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn_odd)]
      rw [hqr, hpow]
      calc J((n : ℤ) | M) = (ZMod.χ₄ n) ^ 2 * J((n : ℤ) | M) := by rw [hchi4_sq, one_mul]
        _ = ZMod.χ₄ n * (ZMod.χ₄ n * J((n : ℤ) | M)) := by ring
  · -- `dsf % 4 ≠ 1` and `dsf % 2 ≠ 0`
    set M : ℕ := (squarefreeCore d).natAbs
    have hdsf_odd : Odd M := Nat.odd_iff.mpr (by dsimp [M]; omega)
    rcases Int.natAbs_eq (squarefreeCore d) with hpos | hneg
    · have hm4 : M % 4 = 3 := by dsimp [M]; omega
      rw [hpos]
      have hqr := jacobiSym.quadratic_reciprocity hdsf_odd hn_odd
      have hpow : (-1 : ℤ) ^ (M / 2 * (n / 2)) = ZMod.χ₄ n := by
        have hod : Odd (M / 2) := Nat.odd_iff.mpr (by omega)
        rw [neg_one_pow_mul_odd hod, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn_odd)]
      rw [hqr, hpow]
    · have hm4 : M % 4 = 1 := by dsimp [M]; omega
      rw [hneg, jacobiSym.neg _ hn_odd,
        jacobiSym.quadratic_reciprocity_one_mod_four hm4 hn_odd]
  · -- `dsf % 2 = 0`, `(dsf / 2) % 4 = 1`
    set m : ℤ := squarefreeCore d / 2
    set M : ℕ := m.natAbs
    have hm_mul : 2 * m = squarefreeCore d :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (not_ne_iff.mp h2))
    have hm_odd : Odd M := Nat.odd_iff.mpr (by dsimp [M]; omega)
    have hchi8'_rel : ZMod.χ₈' n * ZMod.χ₄ n = ZMod.χ₈ n := by
      have hrel := ZMod.χ₈'_int_eq_χ₄_mul_χ₈ (n : ℤ)
      simp only [Int.cast_natCast] at hrel
      calc ZMod.χ₈' (n : ZMod 8) * ZMod.χ₄ (n : ZMod 4)
          = (ZMod.χ₄ (n : ZMod 4)) ^ 2 * ZMod.χ₈ (n : ZMod 8) := by rw [hrel]; ring
        _ = ZMod.χ₈ (n : ZMod 8) := by
            have h4 : (ZMod.χ₄ (n : ZMod 4)) ^ 2 = 1 := hchi4_sq
            rw [h4, one_mul]
    rcases Int.natAbs_eq m with hpos | hneg
    · have hm4 : M % 4 = 1 := by dsimp [M]; omega
      rw [← hm_mul, hpos, jacobiSym.mul_left, jacobiSym.at_two hn_odd,
        jacobiSym.quadratic_reciprocity_one_mod_four hm4 hn_odd]
    · have hm4 : M % 4 = 3 := by dsimp [M]; omega
      rw [← hm_mul, hneg, show (2 : ℤ) * -(M : ℤ) = (-2 : ℤ) * (M : ℤ) by ring,
        jacobiSym.mul_left, jacobiSym.at_neg_two hn_odd]
      have hqr := jacobiSym.quadratic_reciprocity hm_odd hn_odd
      have hpow : (-1 : ℤ) ^ (M / 2 * (n / 2)) = ZMod.χ₄ n := by
        have hod : Odd (M / 2) := Nat.odd_iff.mpr (by omega)
        rw [neg_one_pow_mul_odd hod, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn_odd)]
      rw [hqr, hpow]
      calc ZMod.χ₈ n * J((n : ℤ) | M)
          = (ZMod.χ₈' n * ZMod.χ₄ n) * J((n : ℤ) | M) := by rw [hchi8'_rel]
        _ = ZMod.χ₈' n * (ZMod.χ₄ n * J((n : ℤ) | M)) := by ring
  · -- `dsf % 2 = 0`, `(dsf / 2) % 4 ≠ 1`
    set m : ℤ := squarefreeCore d / 2
    set M : ℕ := m.natAbs
    have hm_mul : 2 * m = squarefreeCore d :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (not_ne_iff.mp h2))
    have hm_not_even : ¬ (2 ∣ M) := by
      intro h2m
      obtain ⟨k, hk⟩ := h2m
      have h4_dvd : 2 * 2 ∣ (squarefreeCore d).natAbs := by
        have habs : 2 * M = (squarefreeCore d).natAbs := by
          have := congrArg Int.natAbs hm_mul
          simpa [M, Int.natAbs_mul] using this
        exact ⟨k, by linarith⟩
      exact (by decide : ¬ IsUnit (2 : ℕ)) (hsf 2 h4_dvd)
    have hm_odd : Odd M := Nat.odd_iff.mpr (by omega)
    have hchi8_rel : ZMod.χ₈' n = ZMod.χ₄ n * ZMod.χ₈ n := by
      simpa only [Int.cast_natCast] using ZMod.χ₈'_int_eq_χ₄_mul_χ₈ (n : ℤ)
    rcases Int.natAbs_eq m with hpos | hneg
    · have hm4 : M % 4 = 3 := by omega
      rw [← hm_mul, hpos, jacobiSym.mul_left, jacobiSym.at_two hn_odd]
      have hqr := jacobiSym.quadratic_reciprocity hm_odd hn_odd
      have hpow : (-1 : ℤ) ^ (M / 2 * (n / 2)) = ZMod.χ₄ n := by
        have hod : Odd (M / 2) := Nat.odd_iff.mpr (by omega)
        rw [neg_one_pow_mul_odd hod, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn_odd)]
      rw [hqr, hpow, hchi8_rel]
      ring
    · have hm4 : M % 4 = 1 := by omega
      rw [← hm_mul, hneg, show (2 : ℤ) * -(M : ℤ) = (-2 : ℤ) * (M : ℤ) by ring,
        jacobiSym.mul_left, jacobiSym.at_neg_two hn_odd,
        jacobiSym.quadratic_reciprocity_one_mod_four hm4 hn_odd]

/-- Any non-zero non-square natural number factors as `p ^ a * m'` with `p` prime, `a` odd,
and `¬ p ∣ m'`. -/
private lemma exists_prime_odd_pow_of_not_isSquare_nat :
    ∀ m : ℕ, m ≠ 0 → ¬ IsSquare m →
      ∃ p a m' : ℕ, p.Prime ∧ Odd a ∧ ¬ (p ∣ m') ∧ m = p ^ a * m' := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm0 hmsq
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 1 := by omega
      subst hm1
      exact hmsq ⟨1, by norm_num⟩
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨a, m', hpm', hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
    have ha_pos : 0 < a := by
      by_contra ha0
      have ha_z : a = 0 := by omega
      rw [ha_z, pow_zero, one_mul] at hm_eq
      exact hpm' (hm_eq ▸ Nat.minFac_dvd m)
    by_cases ha_odd : Odd a
    · exact ⟨p, a, m', hp, ha_odd, hpm', hm_eq⟩
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ha_odd
      have hm'0 : m' ≠ 0 := fun h0 => hm0 (by rw [hm_eq, h0, mul_zero])
      have hm'_lt : m' < m := by
        have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ a * m' := Nat.mul_lt_mul_of_pos_right hpa_gt1 (Nat.pos_of_ne_zero hm'0)
          _ = m := hm_eq.symm
      have hm'_nsq : ¬ IsSquare m' := by
        rintro ⟨s, rfl⟩
        apply hmsq
        refine ⟨p ^ k * s, ?_⟩
        rw [hm_eq, hk, pow_add]; ring
      obtain ⟨q, b, m'', hq, hb_odd, hqm'', hm'_eq⟩ := ih m' hm'_lt hm'0 hm'_nsq
      have hqp : q ≠ p := by
        intro h_eq; subst h_eq
        exact hpm' (hm'_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p hb_odd.pos.ne') m'')
      have hq_not_pa : ¬ (q ∣ p ^ a) := fun h =>
        hqp ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one)
      have hq_not_prod : ¬ (q ∣ p ^ a * m'') := fun h =>
        (hq.dvd_mul.mp h).elim hq_not_pa hqm''
      refine ⟨q, b, p ^ a * m'', hq, hb_odd, hq_not_prod, ?_⟩
      rw [hm_eq, hm'_eq]; ring

/-- Quadratic non-triviality via Chinese Remainder Theorem and Quadratic Reciprocity:
for every non-square integer `d`, there exists `n : ℕ` coprime to `4 |d|` with `J(d | n) = -1`. -/
lemma exists_coprime_jacobiSym_neg_one {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ n : ℕ, Nat.Coprime n (4 * d.natAbs) ∧ jacobiSym d n = -1 := by
  have hd : d ≠ 0 := ne_zero_of_not_isSquare hd_sq
  have hd_abs0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  obtain ⟨e, m, hm_not2, hd_abs⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd_abs0 2 (by decide)
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm0 : m ≠ 0 := hm_odd.pos.ne'
  have hcop_8_m : Nat.Coprime 8 m := by
    have h2m : Nat.Coprime 2 m :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_not2
    exact (show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ h2m.pow_left 3
  by_cases hmsq : IsSquare m
  · obtain ⟨s, rfl⟩ := hmsq
    by_cases he_odd : Odd e
    · let _ : NeZero 8 := ⟨by decide⟩
      let _ : NeZero (s * s) := ⟨hm0⟩
      let _ : NeZero (8 * (s * s)) := ⟨mul_ne_zero (by decide) hm0⟩
      let e0 := ZMod.chineseRemainder hcop_8_m
      set z : ZMod (8 * (s * s)) := e0.symm ((5 : ZMod 8), (1 : ZMod (s * s)))
      set n : ℕ := z.val + 8 * (s * s)
      have hn_eq_z : ((n : ℕ) : ZMod (8 * (s * s))) = z := by
        dsimp [n]; rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      have hn_pair : (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (s * s))) =
          ((5 : ZMod 8), (1 : ZMod (s * s))) := by
        have hmap : e0 ((n : ℕ) : ZMod (8 * (s * s))) =
            (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (s * s))) := map_natCast e0 n
        rw [← hmap, hn_eq_z, e0.apply_symm_apply]
      have hn_mod8 : n % 8 = 5 := by
        have h2 := congr_arg ZMod.val (Prod.mk.injEq _ _ _ _ |>.mp hn_pair).1
        rwa [ZMod.val_natCast] at h2
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      have hn_mod4 : n % 4 = 1 := by omega
      have hcop_n_m : Nat.Coprime n (s * s) := by
        have h1 : ((n : ℕ) : ZMod (s * s)) = 1 := (Prod.mk.injEq _ _ _ _ |>.mp hn_pair).2
        exact (ZMod.isUnit_iff_coprime n (s * s)).mp (h1 ▸ isUnit_one)
      have hcop_n_4d : Nat.Coprime n (4 * d.natAbs) := by
        rw [hd_abs]
        have hcop_n_2 : Nat.Coprime n 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
        exact (hcop_n_2.pow_right 2).mul_right ((hcop_n_2.pow_right e).mul_right hcop_n_m)
      refine ⟨n, hcop_n_4d, ?_⟩
      have hJ_neg1 : jacobiSym (-1) n = 1 := by
        rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn_mod4]; rfl
      have hJ_2 : jacobiSym 2 n = -1 := by
        rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn_mod8]; rfl
      have hJ_s2 : jacobiSym ((s * s : ℕ) : ℤ) n = 1 := by
        have hcop_sn : ((s : ℤ).gcd n) = 1 := by
          have hs_cop : Nat.Coprime n s := hcop_n_m.coprime_dvd_right (dvd_mul_right s s)
          rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]; exact hs_cop
        have hsq : ((s * s : ℕ) : ℤ) = (s : ℤ) ^ 2 := by push_cast; ring
        rw [hsq, jacobiSym.sq_one' hcop_sn]
      have hJ_abs : jacobiSym (d.natAbs : ℤ) n = -1 := by
        rw [hd_abs, Nat.cast_mul, Nat.cast_pow, Nat.cast_two, jacobiSym.mul_left,
          jacobiSym.pow_left, hJ_2, hJ_s2, mul_one, Odd.neg_one_pow he_odd]
      rcases Int.natAbs_eq d with hd_pos | hd_neg
      · rwa [hd_pos]
      · rw [hd_neg, jacobiSym.neg _ hn_odd, ← jacobiSym.at_neg_one hn_odd, hJ_neg1, one_mul, hJ_abs]
    · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp he_odd
      have hd_neg : d = -(d.natAbs : ℤ) := by
        rcases Int.natAbs_eq d with hd_pos | hd_neg
        · exfalso; apply hd_sq
          refine ⟨((2 ^ k * s : ℕ) : ℤ), ?_⟩
          rw [hd_pos, hd_abs, pow_add]; push_cast; ring
        · exact hd_neg
      let _ : NeZero 8 := ⟨by decide⟩
      let _ : NeZero (s * s) := ⟨hm0⟩
      let _ : NeZero (8 * (s * s)) := ⟨mul_ne_zero (by decide) hm0⟩
      let e0 := ZMod.chineseRemainder hcop_8_m
      set z : ZMod (8 * (s * s)) := e0.symm ((3 : ZMod 8), (1 : ZMod (s * s)))
      set n : ℕ := z.val + 8 * (s * s)
      have hn_eq_z : ((n : ℕ) : ZMod (8 * (s * s))) = z := by
        dsimp [n]; rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      have hn_pair : (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (s * s))) =
          ((3 : ZMod 8), (1 : ZMod (s * s))) := by
        have hmap : e0 ((n : ℕ) : ZMod (8 * (s * s))) =
            (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (s * s))) := map_natCast e0 n
        rw [← hmap, hn_eq_z, e0.apply_symm_apply]
      have hn_mod8 : n % 8 = 3 := by
        have h2 := congr_arg ZMod.val (Prod.mk.injEq _ _ _ _ |>.mp hn_pair).1
        rwa [ZMod.val_natCast] at h2
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      have hn_mod4 : n % 4 = 3 := by omega
      have hcop_n_m : Nat.Coprime n (s * s) := by
        have h1 : ((n : ℕ) : ZMod (s * s)) = 1 := (Prod.mk.injEq _ _ _ _ |>.mp hn_pair).2
        exact (ZMod.isUnit_iff_coprime n (s * s)).mp (h1 ▸ isUnit_one)
      have hcop_n_2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      have hcop_n_4d : Nat.Coprime n (4 * d.natAbs) := by
        rw [hd_abs]
        exact (hcop_n_2.pow_right 2).mul_right ((hcop_n_2.pow_right (k + k)).mul_right hcop_n_m)
      refine ⟨n, hcop_n_4d, ?_⟩
      have hJ_neg1 : jacobiSym (-1) n = -1 := by
        rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn_mod4]; rfl
      have hJ_abs : jacobiSym (d.natAbs : ℤ) n = 1 := by
        have hsq_abs : (d.natAbs : ℤ) = ((2 ^ k * s : ℕ) : ℤ) ^ 2 := by
          rw [hd_abs, pow_add]; push_cast; ring
        have hcop_base : (((2 ^ k * s : ℕ) : ℤ).gcd n) = 1 := by
          have hs_cop : Nat.Coprime n s := hcop_n_m.coprime_dvd_right (dvd_mul_right s s)
          rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
          exact (hcop_n_2.pow_right k).mul_right hs_cop
        rw [hsq_abs, jacobiSym.sq_one' hcop_base]
      rw [hd_neg, jacobiSym.neg _ hn_odd, ← jacobiSym.at_neg_one hn_odd, hJ_neg1, hJ_abs]
      norm_num
  · obtain ⟨p, a, m', hp, ha_odd, hpm', hm_eq⟩ :=
      exists_prime_odd_pow_of_not_isSquare_nat m hm0 hmsq
    have ha_pos : 0 < a := ha_odd.pos
    have hp_dvd_m : p ∣ m := hm_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p ha_pos.ne') m'
    have hp2 : p ≠ 2 := fun h2 => hm_not2 (h2 ▸ hp_dvd_m)
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hm'_odd : Odd m' := by
      by_contra hnot
      obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot
      exact hm_not2 ⟨p ^ a * r, by rw [hm_eq, hr]; ring⟩
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, hu_nsq⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rwa [ZMod.ringChar_zmod_n p])
    have hu_ne0 : u ≠ 0 := fun h0 => hu_nsq ⟨0, by rw [h0, mul_zero]⟩
    have hcop_8_pa : Nat.Coprime 8 (p ^ a) :=
      hcop_8_m.coprime_dvd_right (hm_eq ▸ dvd_mul_right (p ^ a) m')
    have hcop_pa_m' : Nat.Coprime (p ^ a) m' :=
      ((hp.coprime_iff_not_dvd).mpr hpm').pow_left a
    have hcop_8pa_m' : Nat.Coprime (8 * p ^ a) m' :=
      (hcop_8_m.coprime_dvd_right (hm_eq ▸ dvd_mul_left m' (p ^ a))).mul_left hcop_pa_m'
    let _ : NeZero 8 := ⟨by decide⟩
    let _ : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    let _ : NeZero (8 * p ^ a) := ⟨mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)⟩
    let _ : NeZero m' := ⟨hm'_odd.pos.ne'⟩
    let _ : NeZero (8 * p ^ a * m') :=
      ⟨mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)) hm'_odd.pos.ne'⟩
    let e1 := ZMod.chineseRemainder hcop_8_pa
    let e2 := ZMod.chineseRemainder hcop_8pa_m'
    set z1 : ZMod (8 * p ^ a) := e1.symm ((1 : ZMod 8), ((u.val : ℕ) : ZMod (p ^ a)))
    set z2 : ZMod (8 * p ^ a * m') := e2.symm (z1, (1 : ZMod m'))
    set n : ℕ := z2.val + 8 * p ^ a * m'
    have hn_eq_z2 : ((n : ℕ) : ZMod (8 * p ^ a * m')) = z2 := by
      dsimp [n]; rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
    have hn_pair2 : (((n : ℕ) : ZMod (8 * p ^ a)), ((n : ℕ) : ZMod m')) = (z1, (1 : ZMod m')) := by
      have hmap : e2 ((n : ℕ) : ZMod (8 * p ^ a * m')) =
          (((n : ℕ) : ZMod (8 * p ^ a)), ((n : ℕ) : ZMod m')) := map_natCast e2 n
      rw [← hmap, hn_eq_z2, e2.apply_symm_apply]
    have hn_pair1 : (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (p ^ a))) =
        ((1 : ZMod 8), ((u.val : ℕ) : ZMod (p ^ a))) := by
      have hmap : e1 ((n : ℕ) : ZMod (8 * p ^ a)) =
          (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (p ^ a))) := map_natCast e1 n
      rw [← hmap, (Prod.mk.injEq _ _ _ _ |>.mp hn_pair2).1, e1.apply_symm_apply]
    have hn_mod8 : n % 8 = 1 := by
      have h2 := congr_arg ZMod.val (Prod.mk.injEq _ _ _ _ |>.mp hn_pair1).1
      rwa [ZMod.val_natCast] at h2
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hn_mod4 : n % 4 = 1 := by omega
    have hn_mod_p : ((n : ℕ) : ZMod p) = u := by
      have hpa_cast : ((n : ℕ) : ZMod (p ^ a)) = ((u.val : ℕ) : ZMod (p ^ a)) :=
        (Prod.mk.injEq _ _ _ _ |>.mp hn_pair1).2
      have hp_dvd_pa : p ∣ p ^ a := dvd_pow_self p ha_pos.ne'
      have hproj_p := congr_arg (ZMod.castHom hp_dvd_pa (ZMod p)) hpa_cast
      rwa [map_natCast, map_natCast, ZMod.natCast_zmod_val] at hproj_p
    have hcop_n_p : Nat.Coprime n p :=
      (ZMod.isUnit_iff_coprime n p).mp (hn_mod_p ▸ hu_ne0.isUnit)
    have hn_to_m' : ((n : ℕ) : ZMod m') = 1 := (Prod.mk.injEq _ _ _ _ |>.mp hn_pair2).2
    have hcop_n_m' : Nat.Coprime n m' :=
      (ZMod.isUnit_iff_coprime n m').mp (hn_to_m' ▸ isUnit_one)
    have hcop_n_2 : Nat.Coprime n 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
    have hcop_n_4d : Nat.Coprime n (4 * d.natAbs) := by
      rw [hd_abs, hm_eq]
      exact (hcop_n_2.pow_right 2).mul_right
        ((hcop_n_2.pow_right e).mul_right ((hcop_n_p.pow_right a).mul_right hcop_n_m'))
    refine ⟨n, hcop_n_4d, ?_⟩
    have hJ_neg1 : jacobiSym (-1) n = 1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn_mod4]; rfl
    have hJ_2 : jacobiSym 2 n = 1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn_mod8]; rfl
    have hJ_p : jacobiSym (p : ℤ) n = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hn_mod4]
      apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
      simpa [hn_mod_p] using hu_nsq
    have hJ_m' : jacobiSym (m' : ℤ) n = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm'_odd hn_mod4, jacobiSym.mod_left]
      by_cases hm'1 : m' = 1
      · subst hm'1; simp
      · have hn_mod_m' : (n : ℤ) % (m' : ℤ) = 1 := by
          have hval := congr_arg ZMod.val hn_to_m'
          have hm'_pos : 0 < m' := hm'_odd.pos
          have : Fact (1 < m') := ⟨by omega⟩
          rw [ZMod.val_natCast, ZMod.val_one] at hval
          exact_mod_cast hval
        rw [hn_mod_m', jacobiSym.one_left]
    have hJ_abs : jacobiSym (d.natAbs : ℤ) n = -1 := by
      rw [hd_abs, hm_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_two,
        jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left,
        hJ_2, hJ_p, hJ_m', one_pow, one_mul, mul_one, Odd.neg_one_pow ha_odd]
    rcases Int.natAbs_eq d with hd_pos | hd_neg
    · rwa [hd_pos]
    · rw [hd_neg, jacobiSym.neg _ hn_odd, ← jacobiSym.at_neg_one hn_odd, hJ_neg1, one_mul, hJ_abs]

theorem quadComplexDirichletChar_ne_one {d : ℤ} (hd : ¬ IsSquare d) :
    quadComplexDirichletChar hd ≠ 1 := by
  have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
  obtain ⟨n, hcop, hJ⟩ := exists_coprime_jacobiSym_neg_one hd
  intro h1
  have hcop_Q : Nat.Coprime n (fundamentalDisc d).natAbs :=
    hcop.coprime_dvd_right fundamentalDisc_natAbs_dvd_four_mul
  have hunit : IsUnit (n : ZMod (fundamentalDisc d).natAbs) :=
    (ZMod.isUnit_iff_coprime n _).mpr hcop_Q
  have heval : quadComplexDirichletChar hd (n : ZMod (fundamentalDisc d).natAbs) =
      (1 : DirichletCharacter ℂ (fundamentalDisc d).natAbs)
        (n : ZMod (fundamentalDisc d).natAbs) := by rw [h1]
  rw [quadComplexDirichletChar_natCast hd n, MulChar.one_apply hunit,
    quadChar_eq_jacobiSym_of_coprime hd0 hcop, hJ] at heval
  norm_num at heval

lemma sum_quadChar_range_period_eq_zero {d : ℤ} (hd : ¬ IsSquare d) :
    ∑ n ∈ Finset.range (fundamentalDisc d).natAbs, (quadChar d n : ℝ) = 0 := by
  have hQ3 : 3 ≤ (fundamentalDisc d).natAbs := three_le_fundamentalDisc_natAbs hd
  let _ : NeZero (fundamentalDisc d).natAbs := ⟨by omega⟩
  have hsum_zmod : ∑ x : ZMod (fundamentalDisc d).natAbs, quadComplexDirichletChar hd x = 0 :=
    MulChar.sum_eq_zero_of_ne_one (quadComplexDirichletChar_ne_one hd)
  have hbij : (∑ n ∈ Finset.range (fundamentalDisc d).natAbs, (quadChar d n : ℂ)) =
      ∑ x : ZMod (fundamentalDisc d).natAbs, quadComplexDirichletChar hd x := by
    refine Finset.sum_bij (fun n _ => (n : ZMod (fundamentalDisc d).natAbs)) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_univ _
    · intro n1 h1 n2 h2 heq
      rw [Finset.mem_range] at h1 h2
      have hval := congr_arg ZMod.val heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hval
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro n _
      exact (quadComplexDirichletChar_natCast hd n).symm
  set S : ℝ := ∑ n ∈ Finset.range (fundamentalDisc d).natAbs, (quadChar d n : ℝ)
  have hcast : (S : ℂ) = 0 := by
    dsimp [S]; push_cast; rw [hbij, hsum_zmod]
  exact Complex.ofReal_eq_zero.mp hcast

/-- Partial character sum `S_{D_K}(n) = ∑_{k=1}^n χ_{D_K}(k)`. -/
def sumQuadChar (d : ℤ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (quadChar d k : ℝ)

lemma sumQuadChar_succ (d : ℤ) (n : ℕ) :
    sumQuadChar d (n + 1) = sumQuadChar d n + (quadChar d (n + 1) : ℝ) := by
  unfold sumQuadChar
  have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), add_comm]

theorem abs_sumQuadChar_le {d : ℤ} (hd : ¬ IsSquare d) (N : ℕ) :
    |sumQuadChar d N| ≤ ((fundamentalDisc d).natAbs : ℝ) := by
  set Q : ℕ := (fundamentalDisc d).natAbs
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by norm_num) (three_le_fundamentalDisc_natAbs hd)
  unfold sumQuadChar
  have hrange_eq : ∑ n ∈ Finset.Icc 1 N, (quadChar d n : ℝ) =
      ∑ n ∈ Finset.range (N + 1), (quadChar d n : ℝ) := by
    have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
    have hq0 : (quadChar d 0 : ℝ) = 0 := by simp [quadChar]
    rw [hq0, zero_add]
  rw [hrange_eq]
  suffices hgen : ∀ M : ℕ, |∑ n ∈ Finset.range M, (quadChar d n : ℝ)| ≤ (Q : ℝ) by
    simpa [Q] using hgen (N + 1)
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hlt : M < Q
    · calc |∑ n ∈ Finset.range M, (quadChar d n : ℝ)|
          ≤ ∑ n ∈ Finset.range M, |(quadChar d n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => abs_quadChar_le_one d n
        _ = (M : ℝ) := by simp
        _ ≤ (Q : ℝ) := by exact_mod_cast hlt.le
    · have hge : Q ≤ M := le_of_not_gt hlt
      have hsplit : ∑ n ∈ Finset.range M, (quadChar d n : ℝ) =
          (∑ n ∈ Finset.range (M - Q), (quadChar d n : ℝ)) +
            ∑ j ∈ Finset.range Q, (quadChar d (j + (M - Q)) : ℝ) := by
        have hM_eq : M = (M - Q) + Q := (Nat.sub_add_cancel hge).symm
        conv_lhs => rw [hM_eq]
        rw [Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
      have hblock0 : ∀ K : ℕ, ∑ j ∈ Finset.range Q, (quadChar d (j + K) : ℝ) = 0 := by
        intro K
        induction K with
        | zero => simpa [Q] using sum_quadChar_range_period_eq_zero hd
        | succ K ihK =>
          have hstep : (∑ j ∈ Finset.range Q, (quadChar d (j + (K + 1)) : ℝ)) -
              (∑ j ∈ Finset.range Q, (quadChar d (j + K) : ℝ)) =
              (quadChar d (K + Q) : ℝ) - (quadChar d K : ℝ) := by
            have h1 : ∑ j ∈ Finset.range Q, (quadChar d (j + (K + 1)) : ℝ) =
                ∑ j ∈ Finset.Ico 1 (Q + 1), (quadChar d (j + K) : ℝ) := by
              refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range] at hj
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · intro j1 _ j2 _ h; omega
              · intro j hj; rw [Finset.mem_Ico] at hj
                exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro j _; congr 2; omega
            have h2 : ∑ j ∈ Finset.range Q, (quadChar d (j + K) : ℝ) =
                (quadChar d K : ℝ) + ∑ j ∈ Finset.Ico 1 Q, (quadChar d (j + K) : ℝ) := by
              rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hQ_pos, zero_add]
            have h3 : ∑ j ∈ Finset.Ico 1 (Q + 1), (quadChar d (j + K) : ℝ) =
                (∑ j ∈ Finset.Ico 1 Q, (quadChar d (j + K) : ℝ)) + (quadChar d (Q + K) : ℝ) := by
              rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ Q)]
            rw [h1, h2, h3, add_comm Q K]
            ring
          rw [quadChar_periodic hd K, sub_self] at hstep
          linarith
      rw [hsplit, hblock0 (M - Q), add_zero]
      exact ih (M - Q) (Nat.sub_lt (lt_of_lt_of_le hQ_pos hge) hQ_pos)

lemma sum_quadChar_mul_by_parts (d : ℤ) (w : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (quadChar d n : ℝ) * w n =
      (∑ n ∈ Finset.Ico 1 N, sumQuadChar d n * (w n - w (n + 1))) +
        sumQuadChar d N * w N := by
  induction N, hN using Nat.le_induction with
  | base => simp [sumQuadChar]
  | succ m hm ih =>
    have h_icc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_icc, Finset.sum_insert (by rw [Finset.mem_Icc]; omega),
      add_comm _ (∑ n ∈ Finset.Icc 1 m, _), ih, Finset.sum_Ico_succ_top hm]
    have hchi : (quadChar d (m + 1) : ℝ) = sumQuadChar d (m + 1) - sumQuadChar d m := by
      linarith [sumQuadChar_succ d m]
    rw [hchi]; ring

private lemma rpow_neg_sub_le_three_div_sq {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ∧
      (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 3 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [sub_nonneg, Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos σ)
      (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast (Nat.le_succ n)) (by linarith))
  refine ⟨hnonneg, ?_⟩
  have hfac : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) =
      (n : ℝ) ^ (-σ) * (1 - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ) := by
    have h1 := (Real.rpow_pos_of_pos hn_pos σ).ne'
    have h2 := (Real.rpow_pos_of_pos hn1_pos σ).ne'
    rw [Real.div_rpow hn_pos.le hn1_pos.le, Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
    field_simp [h1, h2]
  rw [hfac]
  have hpow_n : (n : ℝ) ^ (-σ) ≤ (n : ℝ)⁻¹ := by
    calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = (n : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
  have hratio_pos : 0 < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos hn1_pos
  have hratio_le1 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hn1_pos).mpr (by exact_mod_cast (Nat.le_succ n))
  have hratio_pow : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 (by exact_mod_cast hσ2)
  have h1_sub_nn : 0 ≤ 1 - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ := by
    have : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ ≤ 1 :=
      Real.rpow_le_one hratio_pos.le hratio_le1 (by linarith)
    linarith
  calc (n : ℝ) ^ (-σ) * (1 - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ)
      ≤ (n : ℝ)⁻¹ * (1 - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul hpow_n (by linarith) h1_sub_nn (by positivity)
    _ ≤ 3 / (n : ℝ) ^ 2 := by
        push_cast
        rw [inv_eq_one_div, div_pow, one_div_mul_eq_div]
        have hn1_sq_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
        have hrew : (1 - (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) / (n : ℝ) =
            (2 * (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
          field_simp [hn_pos.ne', hn1_sq_pos.ne']; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- Strict positivity of `((quadComplexDirichletChar hd).LFunction 1).re > 0` via Mathlib's
`DirichletCharacter.LFunction_apply_one_ne_zero` and the real Euler product for `σ > 1`. -/
lemma quadLFunction_one_re_pos {d : ℤ} (hd : ¬ IsSquare d)
    [NeZero (fundamentalDisc d).natAbs] :
    0 < ((quadComplexDirichletChar hd).LFunction 1).re := by
  have hχ_ne : quadComplexDirichletChar hd ≠ 1 := quadComplexDirichletChar_ne_one hd
  have hL1_ne : (quadComplexDirichletChar hd).LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_apply_one_ne_zero hχ_ne
  have hreal_pos : ∀ x : ℝ, 1 < x →
      ((quadComplexDirichletChar hd).LFunction (x : ℂ)).im = 0 ∧
        0 < ((quadComplexDirichletChar hd).LFunction (x : ℂ)).re := by
    intro x hx
    have hx_re : 1 < ((x : ℂ)).re := by simpa using hx
    rw [DirichletCharacter.LFunction_eq_LSeries (quadComplexDirichletChar hd) hx_re,
      ← DirichletCharacter.LSeries_eulerProduct_exp_log (quadComplexDirichletChar hd) hx_re]
    let termR : Nat.Primes → ℝ :=
      fun p => -Real.log (1 - (quadChar d p.1 : ℝ) * (p.1 : ℝ) ^ (-x))
    have hterm_eq : (fun p : Nat.Primes =>
        -Complex.log (1 - quadComplexDirichletChar hd p.1 * (p.1 : ℂ) ^ (-(x : ℂ)))) =
        fun p : Nat.Primes => (termR p : ℂ) := by
      ext p
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
      have hp_ge2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
      have hrpow_lt1 : (p.1 : ℝ) ^ (-x) < 1 := by
        rw [Real.rpow_neg hp_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
      have harg_pos : 0 < 1 - (quadChar d p.1 : ℝ) * (p.1 : ℝ) ^ (-x) := by
        have habs : |(quadChar d p.1 : ℝ) * (p.1 : ℝ) ^ (-x)| ≤ (p.1 : ℝ) ^ (-x) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
          exact mul_le_of_le_one_left (by positivity) (abs_quadChar_le_one d p.1)
        linarith [le_abs_self ((quadChar d p.1 : ℝ) * (p.1 : ℝ) ^ (-x))]
      have hcast_in : (1 - quadComplexDirichletChar hd p.1 * (p.1 : ℂ) ^ (-(x : ℂ))) =
          ((1 - (quadChar d p.1 : ℝ) * (p.1 : ℝ) ^ (-x) : ℝ) : ℂ) := by
        have hchi_p := quadComplexDirichletChar_natCast hd p.1
        have hcpow : ((p.1 : ℂ) ^ (-(x : ℂ))) = (((p.1 : ℝ) ^ (-x) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_pos.le (-x)]
        rw [hchi_p, hcpow]; push_cast; rfl
      rw [hcast_in, ← Complex.ofReal_log harg_pos.le, ← Complex.ofReal_neg]
    rw [hterm_eq, ← Complex.ofReal_tsum, ← Complex.ofReal_exp]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Real.exp_pos _⟩
  have hcont : Continuous fun x : ℝ => (quadComplexDirichletChar hd).LFunction (x : ℂ) :=
    (DirichletCharacter.differentiable_LFunction hχ_ne).continuous.comp Complex.continuous_ofReal
  let xseq : ℕ → ℝ := fun n => (1 : ℝ) + ((n : ℝ) + 1)⁻¹
  have hxseq_gt1 : ∀ n : ℕ, 1 < xseq n := fun n => by
    dsimp [xseq]; have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity); linarith
  have hseq_tendsto : Tendsto xseq atTop (𝓝 1) := by
    simpa [xseq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hL_tendsto : Tendsto (fun n : ℕ => (quadComplexDirichletChar hd).LFunction (xseq n : ℂ))
      atTop (𝓝 ((quadComplexDirichletChar hd).LFunction 1)) := by
    simpa [Function.comp_def] using (hcont.tendsto (1 : ℝ)).comp hseq_tendsto
  have him_zero : ((quadComplexDirichletChar hd).LFunction 1).im = 0 := by
    have him_t : Tendsto (fun n : ℕ => ((quadComplexDirichletChar hd).LFunction (xseq n : ℂ)).im)
        atTop (𝓝 (((quadComplexDirichletChar hd).LFunction 1).im)) :=
      (Complex.continuous_im.continuousAt.tendsto).comp hL_tendsto
    have him_c : (fun n : ℕ => ((quadComplexDirichletChar hd).LFunction (xseq n : ℂ)).im) =
        fun _ => 0 := by ext n; exact (hreal_pos (xseq n) (hxseq_gt1 n)).1
    rw [him_c] at him_t
    exact tendsto_nhds_unique him_t tendsto_const_nhds
  have hre_nonneg : 0 ≤ ((quadComplexDirichletChar hd).LFunction 1).re := by
    have hre_t : Tendsto (fun n : ℕ => ((quadComplexDirichletChar hd).LFunction (xseq n : ℂ)).re)
        atTop (𝓝 (((quadComplexDirichletChar hd).LFunction 1).re)) :=
      (Complex.continuous_re.continuousAt.tendsto).comp hL_tendsto
    exact ge_of_tendsto' hre_t fun n => (hreal_pos (xseq n) (hxseq_gt1 n)).2.le
  have hre_ne : ((quadComplexDirichletChar hd).LFunction 1).re ≠ 0 :=
    fun hre0 => hL1_ne (Complex.ext hre0 him_zero)
  exact lt_of_le_of_ne hre_nonneg hre_ne.symm

/-- Exact Abel-summation convergence of `∑_{n=1}^N χ_{D_K}(n) / n` to `L(1, χ_{D_K})`, proving
`dirichletLOne d = ((quadComplexDirichletChar hd).LFunction 1).re > 0` and the quantitative
`O(|D_K| / N)` partial-sum error bound. -/
theorem dirichletLOne_pos_and_tail_bound {d : ℤ} (hd : ¬ IsSquare d) :
    0 < dirichletLOne d ∧
      ∀ {N : ℕ}, 1 ≤ N →
        |(∑ n ∈ Finset.Icc 1 N, (quadChar d n : ℝ) / (n : ℝ)) - dirichletLOne d| ≤
          (2 * (fundamentalDisc d).natAbs : ℝ) / (N : ℝ) := by
  have hQ3 : 3 ≤ (fundamentalDisc d).natAbs := three_le_fundamentalDisc_natAbs hd
  have : NeZero (fundamentalDisc d).natAbs := ⟨by omega⟩
  set Q : ℝ := ((fundamentalDisc d).natAbs : ℝ)
  set Lval : ℝ := ((quadComplexDirichletChar hd).LFunction 1).re
  let F : ℝ → ℕ → ℝ := fun σ m =>
    sumQuadChar d (m + 1) * (((m + 1 : ℕ) : ℝ) ^ (-σ) - ((m + 2 : ℕ) : ℝ) ^ (-σ))
  have hbound_S : Summable fun m : ℕ => 3 * Q / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have hsq : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hshift := (hsq.comp_injective (fun a b h => Nat.succ.inj h)).mul_left (3 * Q)
    refine hshift.congr fun m => ?_
    dsimp; ring
  have hF_le : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ 2 → ∀ m : ℕ, ‖F σ m‖ ≤ 3 * Q / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    intro σ hσ1 hσ2 m
    rw [Real.norm_eq_abs]
    dsimp [F]
    have hdiff := rpow_neg_sub_le_three_div_sq hσ1 hσ2 (by omega : 1 ≤ m + 1)
    rw [abs_mul, abs_of_nonneg hdiff.1]
    calc |sumQuadChar d (m + 1)| * (((m + 1 : ℕ) : ℝ) ^ (-σ) - ((m + 2 : ℕ) : ℝ) ^ (-σ))
        ≤ Q * (3 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul (abs_sumQuadChar_le hd (m + 1)) hdiff.2 hdiff.1 (by dsimp [Q]; positivity)
      _ = 3 * Q / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hF_summable : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ 2 → Summable (F σ) := fun hσ1 hσ2 =>
    (hbound_S.of_nonneg_of_le (fun _ => norm_nonneg _) (hF_le hσ1 hσ2)).of_norm
  have hF_eq_L : ∀ {σ : ℝ}, 1 < σ → σ ≤ 2 →
      (∑' m : ℕ, F σ m) = ((quadComplexDirichletChar hd).LFunction (σ : ℂ)).re := by
    intro σ hσ1 hσ2
    have hσ_re : 1 < ((σ : ℂ)).re := by simpa using hσ1
    have hterm_re : ∀ n : ℕ,
        (LSeries.term (fun n => (quadComplexDirichletChar hd n : ℂ)) (σ : ℂ) n).re =
          if n = 0 then 0 else (quadChar d n : ℝ) * (n : ℝ) ^ (-σ) := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [LSeries.term_of_ne_zero hn0, quadComplexDirichletChar_natCast hd n]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le σ]
        simp only [hn0, ↓reduceIte]
        rw [← Complex.ofReal_intCast, hcpow, ← Complex.ofReal_div, Complex.ofReal_re,
          Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    have hL_tendsto_part :
        Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 (M + 1), (quadChar d n : ℝ) * (n : ℝ) ^ (-σ))
          atTop (𝓝 (((quadComplexDirichletChar hd).LFunction (σ : ℂ)).re)) := by
      have hc_sum := ((ZMod.LSeriesSummable_of_one_lt_re (quadComplexDirichletChar hd) hσ_re).hasSum.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 2)
      rw [← LSeries, ← DirichletCharacter.LFunction_eq_LSeries (quadComplexDirichletChar hd) hσ_re]
        at hc_sum
      have hsum_re : Tendsto
          (fun M : ℕ => (∑ n ∈ Finset.range (M + 2),
            LSeries.term (fun n => (quadComplexDirichletChar hd n : ℂ)) (σ : ℂ) n).re)
          atTop (𝓝 (((quadComplexDirichletChar hd).LFunction (σ : ℂ)).re)) :=
        (Complex.continuous_re.continuousAt.tendsto).comp hc_sum
      refine hsum_re.congr fun M => ?_
      rw [Complex.re_sum]
      simp_rw [hterm_re]
      have h0 : Finset.range (M + 2) = insert 0 (Finset.Icc 1 (M + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [hne]
    have hF_part := (hF_summable hσ1.le hσ2).hasSum.tendsto_sum_nat
    have hrem0 : Tendsto (fun M : ℕ => sumQuadChar d (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-σ))
        atTop (𝓝 0) := by
      have hr0 : Tendsto (fun M : ℕ => Q * ((M + 1 : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0) := by
        simpa [mul_zero] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < σ)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul Q
      refine squeeze_zero_norm (fun M => ?_) hr0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      exact mul_le_mul_of_nonneg_right (abs_sumQuadChar_le hd (M + 1)) (by positivity)
    have hrhs_tendsto := hF_part.add hrem0
    rw [add_zero] at hrhs_tendsto
    have heq_seq : (fun M : ℕ => ∑ m ∈ Finset.range M, F σ m +
        sumQuadChar d (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-σ)) =
        fun M : ℕ => ∑ n ∈ Finset.Icc 1 (M + 1), (quadChar d n : ℝ) * (n : ℝ) ^ (-σ) := by
      ext M
      rw [sum_quadChar_mul_by_parts d (fun n => (n : ℝ) ^ (-σ)) (by omega : 1 ≤ M + 1)]
      congr 1
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m1 _ m2 _ h; omega
      · intro n hn; rw [Finset.mem_Ico] at hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; rfl
    exact tendsto_nhds_unique (hrhs_tendsto.congr (congr_fun heq_seq)) hL_tendsto_part
  let σseq : ℕ → ℝ := fun k => (1 : ℝ) + ((k : ℝ) + 1)⁻¹
  have hσ_gt1 : ∀ k : ℕ, 1 < σseq k := fun k => by
    dsimp [σseq]; have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity); linarith
  have hσ_le2 : ∀ k : ℕ, σseq k ≤ 2 := fun k => by
    dsimp [σseq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    linarith
  have hσ_lim : Tendsto σseq atTop (𝓝 1) := by
    simpa [σseq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hdom : Tendsto (fun k : ℕ => ∑' m : ℕ, F (σseq k) m) atTop (𝓝 (∑' m : ℕ, F 1 m)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_S (fun m => ?_) ?_
    · dsimp [F]
      refine tendsto_const_nhds.mul (Tendsto.sub ?_ ?_)
      · exact (ContinuousAt.tendsto (Real.continuousAt_const_rpow (by positivity))).comp hσ_lim.neg
      · exact (ContinuousAt.tendsto (Real.continuousAt_const_rpow (by positivity))).comp hσ_lim.neg
    · exact Eventually.of_forall fun k m => hF_le (hσ_gt1 k).le (hσ_le2 k) m
  have hL_cont : Tendsto (fun k : ℕ => ((quadComplexDirichletChar hd).LFunction (σseq k : ℂ)).re)
      atTop (𝓝 Lval) := by
    have hc : Continuous fun x : ℝ => ((quadComplexDirichletChar hd).LFunction (x : ℂ)).re :=
      Complex.continuous_re.comp
        ((DirichletCharacter.differentiable_LFunction
          (quadComplexDirichletChar_ne_one hd)).continuous.comp Complex.continuous_ofReal)
    simpa [Function.comp_def, Lval] using (hc.tendsto (1 : ℝ)).comp hσ_lim
  have hLval_eq_F1 : Lval = ∑' m : ℕ, F 1 m :=
    tendsto_nhds_unique (hL_cont.congr fun k => (hF_eq_L (hσ_gt1 k) (hσ_le2 k)).symm) hdom
  have htail_bound : ∀ {N : ℕ}, 1 ≤ N →
      |(∑ n ∈ Finset.Icc 1 N, (quadChar d n : ℝ) / (n : ℝ)) - Lval| ≤ (2 * Q) / (N : ℝ) := by
    intro N hN
    have hpart_N : ∑ n ∈ Finset.Icc 1 N, (quadChar d n : ℝ) / (n : ℝ) =
        (∑ m ∈ Finset.range (N - 1), F 1 m) + sumQuadChar d N / (N : ℝ) := by
      have h1 := sum_quadChar_mul_by_parts d (fun n => (n : ℝ)⁻¹) hN
      simp_rw [← div_eq_mul_inv] at h1
      rw [h1]; congr 1
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega)
      · intro n1 h1 n2 h2 h; rw [Finset.mem_Ico] at h1 h2; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; rw [Finset.mem_Ico] at hn
        have hn1 : n - 1 + 1 = n := by omega
        have hn2 : n - 1 + 2 = n + 1 := by omega
        dsimp [F]; rw [hn1, hn2, Real.rpow_neg_one, Real.rpow_neg_one]
    rw [hpart_N, hLval_eq_F1]
    have htsum_split : (∑' m : ℕ, F 1 m) =
        (∑ m ∈ Finset.range (N - 1), F 1 m) + ∑' k : ℕ, F 1 (k + (N - 1)) :=
      ((hF_summable le_rfl (by norm_num)).sum_add_tsum_nat_add (N - 1)).symm
    rw [htsum_split]
    have hdiff_eq : ((∑ m ∈ Finset.range (N - 1), F 1 m) + sumQuadChar d N / (N : ℝ)) -
        ((∑ m ∈ Finset.range (N - 1), F 1 m) + ∑' k : ℕ, F 1 (k + (N - 1))) =
        sumQuadChar d N / (N : ℝ) - ∑' k : ℕ, F 1 (k + (N - 1)) := by ring
    rw [hdiff_eq]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hterm1 : |sumQuadChar d N / (N : ℝ)| ≤ Q / (N : ℝ) := by
      rw [abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right (abs_sumQuadChar_le hd N) hN_pos.le
    have htel_hasSum : HasSum (fun k : ℕ => Q * (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹))
        (Q / (N : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have htel_fin : ∀ M : ℕ,
            ∑ k ∈ Finset.range M, Q * (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) =
              Q / (N : ℝ) - Q / ((M + N : ℕ) : ℝ) := by
          intro M
          induction M with
          | zero => simp [div_eq_mul_inv]
          | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [htel_fin]
        have h0 : Tendsto (fun M : ℕ => Q / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) := by
          simp_rw [div_eq_mul_inv]
          simpa [mul_zero] using
            (tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat N))).const_mul Q
        simpa using (tendsto_const_nhds (x := Q / (N : ℝ))).sub h0
      · intro k
        have hk_le : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
        have hinv_le : ((k + N + 1 : ℕ) : ℝ)⁻¹ ≤ ((k + N : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by exact_mod_cast (by omega : 0 < k + N)) hk_le
        exact mul_nonneg (by dsimp [Q]; positivity) (sub_nonneg.mpr hinv_le)
    have hF_shift_le : ∀ k : ℕ,
        ‖F 1 (k + (N - 1))‖ ≤ Q * (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) := by
      intro k
      rw [Real.norm_eq_abs]; dsimp [F]
      have hk1 : k + (N - 1) + 1 = k + N := by omega
      have hk2 : k + (N - 1) + 2 = k + N + 1 := by omega
      rw [hk1, hk2, Real.rpow_neg_one, Real.rpow_neg_one]
      have hinv_nn : 0 ≤ ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ (by exact_mod_cast (by omega : 0 < k + N))
          (by exact_mod_cast (Nat.le_succ _)))
      rw [abs_mul, abs_of_nonneg hinv_nn]
      exact mul_le_mul_of_nonneg_right (abs_sumQuadChar_le hd (k + N)) hinv_nn
    have hterm2 : |∑' k : ℕ, F 1 (k + (N - 1))| ≤ Q / (N : ℝ) := by
      rw [← Real.norm_eq_abs]
      calc ‖∑' k : ℕ, F 1 (k + (N - 1))‖
          ≤ ∑' k : ℕ, ‖F 1 (k + (N - 1))‖ :=
            norm_tsum_le_tsum_norm
              (((hF_summable le_rfl (by norm_num)).comp_injective
                (fun a b h => Nat.add_right_cancel h)).norm)
        _ ≤ ∑' k : ℕ, Q * (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) :=
            Summable.tsum_le_tsum hF_shift_le
              (((hF_summable le_rfl (by norm_num)).comp_injective
                (fun a b h => Nat.add_right_cancel h)).norm)
              htel_hasSum.summable
        _ = Q / (N : ℝ) := htel_hasSum.tsum_eq
    calc |sumQuadChar d N / (N : ℝ) - ∑' k : ℕ, F 1 (k + (N - 1))|
        ≤ |sumQuadChar d N / (N : ℝ)| + |∑' k : ℕ, F 1 (k + (N - 1))| := abs_sub _ _
      _ ≤ Q / (N : ℝ) + Q / (N : ℝ) := add_le_add hterm1 hterm2
      _ = (2 * Q) / (N : ℝ) := by ring
  have htendsto_L : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (quadChar d n : ℝ) / (n : ℝ))
      atTop (𝓝 Lval) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h0 : Tendsto (fun N : ℕ => (2 * Q) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      simpa [mul_zero] using
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul (2 * Q)
    rcases (Metric.tendsto_atTop.mp h0) ε hε with ⟨M0, hM0⟩
    refine ⟨M0 + 1, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hN1 : 1 ≤ N := by omega
    have hdist0 := hM0 (N - 1) (by omega)
    rw [Real.dist_eq, sub_zero, show N - 1 + 1 = N by omega,
      abs_of_nonneg (by dsimp [Q]; positivity)] at hdist0
    exact lt_of_le_of_lt (htail_bound hN1) hdist0
  have hdir_eq : dirichletLOne d = Lval := htendsto_L.limUnder_eq
  rw [hdir_eq]
  exact ⟨quadLFunction_one_re_pos hd, fun hN => by simpa [Q] using htail_bound hN⟩

theorem dirichletLOne_pos {d : ℤ} (hd : ¬ IsSquare d) : 0 < dirichletLOne d :=
  (dirichletLOne_pos_and_tail_bound hd).1

/-! ### Part 3: Non-Archimedean Densities `ω_p(S̃_d)`, Euler Product, and `0 < peyreConstant d` -/

/-- Identification of `quadRootCount d q` (`q ≠ 0`) with `# {r ∈ ZMod q : r² = d}`. -/
lemma quadRootCount_eq_card_zmod (d : ℤ) (q : ℕ) [NeZero q] :
    quadRootCount d q =
      ((Finset.univ : Finset (ZMod q)).filter fun r : ZMod q => r ^ 2 = (d : ZMod q)).card := by
  unfold quadRootCount
  refine Finset.card_bij (fun z _ => (z : ZMod q)) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdvd : (q : ℤ) ∣ ((z : ℤ) ^ 2 - d) := Int.dvd_of_emod_eq_zero hz.2
    have hz0 : ((((z : ℤ) ^ 2 - d : ℤ) : ZMod q)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    push_cast at hz0
    exact sub_eq_zero.mp hz0
  · intro z1 h1 z2 h2 heq
    have hz1_lt : z1 < q := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have hz2_lt : z2 < q := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
    have hval := congr_arg ZMod.val heq
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hz1_lt, Nat.mod_eq_of_lt hz2_lt] using hval
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt r), ?_⟩,
      ZMod.natCast_zmod_val r⟩
    apply Int.emod_eq_zero_of_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hr.2, sub_self]

lemma quadRootCount_one (d : ℤ) : quadRootCount d 1 = 1 := by
  rw [quadRootCount_eq_card_zmod d 1]
  have hfilter :
      ((Finset.univ : Finset (ZMod 1)).filter fun r : ZMod 1 => r ^ 2 = (d : ZMod 1)) =
        Finset.univ := by
    ext r
    simp [Subsingleton.elim (r ^ 2) (d : ZMod 1)]
  rw [hfilter, Finset.card_univ, ZMod.card]

/-- Uniform prime-power root bound `quadRootCount d (p^k) ≤ 4 |d|` for every `d ≠ 0`, every prime
`p`, and every `k ≥ 0`. -/
theorem quadRootCount_prime_pow_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    quadRootCount d (p ^ k) ≤ 4 * d.natAbs := by
  have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  let _ : NeZero (p ^ k) := ⟨hpk_ne⟩
  rw [quadRootCount_eq_card_zmod d (p ^ k)]
  by_cases hsmall : p ^ k ≤ 4 * d.natAbs
  · calc ((Finset.univ : Finset (ZMod (p ^ k))).filter
            fun r : ZMod (p ^ k) => r ^ 2 = (d : ZMod (p ^ k))).card
        ≤ (Finset.univ : Finset (ZMod (p ^ k))).card := Finset.card_filter_le _ _
      _ = p ^ k := by rw [Finset.card_univ, ZMod.card]
      _ ≤ 4 * d.natAbs := hsmall
  have hsmall : 4 * d.natAbs < p ^ k := lt_of_not_ge hsmall
  set S := (Finset.univ : Finset (ZMod (p ^ k))).filter
    fun r : ZMod (p ^ k) => r ^ 2 = (d : ZMod (p ^ k))
  by_cases hne : S.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have hr0_eq : r0 ^ 2 = (d : ZMod (p ^ k)) := (Finset.mem_filter.mp hr0).2
    have hr0_dvd : ((p ^ k : ℕ) : ℤ) ∣ (r0.val : ℤ) ^ 2 - d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hr0_eq, sub_self]
    set g : ℕ := Nat.gcd (2 * r0.val) (p ^ k)
    have hg_dvd_pk : g ∣ p ^ k := Nat.gcd_dvd_right (2 * r0.val) (p ^ k)
    obtain ⟨a, ha_le, hg_eq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd_pk
    have h4d_ndvd : ¬ (p ^ k ∣ 4 * d.natAbs) :=
      Nat.not_dvd_of_pos_of_lt (by omega) hsmall
    have h2a_lt : 2 * a < k := by
      by_contra hge
      have hge : k ≤ 2 * a := le_of_not_gt hge
      have hpk_dvd_g2 : p ^ k ∣ g ^ 2 := by
        rw [hg_eq, ← pow_mul, mul_comm a 2]
        exact pow_dvd_pow p hge
      have hg2_dvd_sq : g ^ 2 ∣ (2 * r0.val) ^ 2 :=
        pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2
      have hpk_dvd_4r : ((p ^ k : ℕ) : ℤ) ∣ 4 * (r0.val : ℤ) ^ 2 := by
        have hnat : p ^ k ∣ (2 * r0.val) ^ 2 := dvd_trans hpk_dvd_g2 hg2_dvd_sq
        have hint : ((p ^ k : ℕ) : ℤ) ∣ (((2 * r0.val) ^ 2 : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr hnat
        have hrew : (((2 * r0.val) ^ 2 : ℕ) : ℤ) = 4 * (r0.val : ℤ) ^ 2 := by push_cast; ring
        rwa [hrew] at hint
      have hpk_dvd_4d : ((p ^ k : ℕ) : ℤ) ∣ 4 * d := by
        have hdiff : 4 * d = 4 * (r0.val : ℤ) ^ 2 - 4 * ((r0.val : ℤ) ^ 2 - d) := by ring
        rw [hdiff]
        exact dvd_sub hpk_dvd_4r (dvd_mul_of_dvd_right hr0_dvd 4)
      have hnat_4d : p ^ k ∣ 4 * d.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hpk_dvd_4d
        simpa [Int.natAbs_mul] using this
      exact h4d_ndvd hnat_4d
    have hpa_le : p ^ a ≤ 2 * d.natAbs := by
      have hp2a_dvd_pk : p ^ (2 * a) ∣ p ^ k := pow_dvd_pow p h2a_lt.le
      have hp2a_dvd_4r : ((p ^ (2 * a) : ℕ) : ℤ) ∣ 4 * (r0.val : ℤ) ^ 2 := by
        have hg2 : p ^ (2 * a) = g ^ 2 := by rw [hg_eq, ← pow_mul, mul_comm a 2]
        have hnat : p ^ (2 * a) ∣ (2 * r0.val) ^ 2 :=
          hg2 ▸ pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2
        have hint := Int.natCast_dvd_natCast.mpr hnat
        have hrew : (((2 * r0.val) ^ 2 : ℕ) : ℤ) = 4 * (r0.val : ℤ) ^ 2 := by push_cast; ring
        rwa [hrew] at hint
      have hp2a_dvd_4d_int : ((p ^ (2 * a) : ℕ) : ℤ) ∣ 4 * d := by
        have h1 : ((p ^ (2 * a) : ℕ) : ℤ) ∣ (r0.val : ℤ) ^ 2 - d :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hp2a_dvd_pk) hr0_dvd
        have hdiff : 4 * d = 4 * (r0.val : ℤ) ^ 2 - 4 * ((r0.val : ℤ) ^ 2 - d) := by ring
        rw [hdiff]
        exact dvd_sub hp2a_dvd_4r (dvd_mul_of_dvd_right h1 4)
      have hp2a_dvd_4d : p ^ (2 * a) ∣ 4 * d.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hp2a_dvd_4d_int
        simpa [Int.natAbs_mul] using this
      have hp2a_le : (p ^ a) ^ 2 ≤ 4 * d.natAbs := by
        rw [← pow_mul, mul_comm a 2]
        exact Nat.le_of_dvd (by omega) hp2a_dvd_4d
      by_contra hgt
      have hgt : 2 * d.natAbs < p ^ a := lt_of_not_ge hgt
      have : (2 * d.natAbs + 1) ^ 2 ≤ (p ^ a) ^ 2 := Nat.pow_le_pow_left hgt 2
      nlinarith
    let T_minus : Finset (ZMod (p ^ k)) :=
      (Finset.range (p ^ a)).image fun t : ℕ => r0 + ((t * p ^ (k - a) : ℕ) : ZMod (p ^ k))
    let T_plus : Finset (ZMod (p ^ k)) :=
      (Finset.range (p ^ a)).image fun t : ℕ => -r0 + ((t * p ^ (k - a) : ℕ) : ZMod (p ^ k))
    have hsub : S ⊆ T_minus ∪ T_plus := by
      intro r hr
      have hr_eq : r ^ 2 = (d : ZMod (p ^ k)) := (Finset.mem_filter.mp hr).2
      have hdiff_zero : (r - r0) * (r + r0) = 0 := by
        calc (r - r0) * (r + r0) = r ^ 2 - r0 ^ 2 := by ring
          _ = 0 := by rw [hr_eq, hr0_eq, sub_self]
      set u : ℕ := (r - r0).val
      set v : ℕ := (r + r0).val
      have huv_dvd : p ^ k ∣ u * v := by
        have hint : ((p ^ k : ℕ) : ℤ) ∣ ((u * v : ℕ) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          dsimp [u, v]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact hdiff_zero
        exact Int.natCast_dvd_natCast.mp hint
      have hgu_dvd : Nat.gcd u (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right u (p ^ k)
      have hgv_dvd : Nat.gcd v (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right v (p ^ k)
      obtain ⟨b, hb_le, hb_eq⟩ := (Nat.dvd_prime_pow hp).mp hgu_dvd
      obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow hp).mp hgv_dvd
      have hbc_ge : k ≤ b + c := by
        by_contra hlt
        have hbc_lt : b + c < k := lt_of_not_ge hlt
        obtain ⟨u', hu'⟩ := hb_eq ▸ Nat.gcd_dvd_left u (p ^ k)
        obtain ⟨v', hv'⟩ := hc_eq ▸ Nat.gcd_dvd_left v (p ^ k)
        have hp_ndvd_u' : ¬ (p ∣ u') := by
          intro hpu'
          obtain ⟨u'', rfl⟩ := hpu'
          have hpb1_u : p ^ (b + 1) ∣ u := ⟨u'', by rw [hu']; ring⟩
          have hpb1_g : p ^ (b + 1) ∣ p ^ b :=
            hb_eq ▸ Nat.dvd_gcd hpb1_u (pow_dvd_pow p (by omega : b + 1 ≤ k))
          have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpb1_g
          omega
        have hp_ndvd_v' : ¬ (p ∣ v') := by
          intro hpv'
          obtain ⟨v'', rfl⟩ := hpv'
          have hpc1_v : p ^ (c + 1) ∣ v := ⟨v'', by rw [hv']; ring⟩
          have hpc1_g : p ^ (c + 1) ∣ p ^ c :=
            hc_eq ▸ Nat.dvd_gcd hpc1_v (pow_dvd_pow p (by omega : c + 1 ≤ k))
          have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpc1_g
          omega
        have hpk_split : p ^ (b + c) * p ∣ p ^ (b + c) * (u' * v') := by
          have h1 : p ^ (b + c + 1) ∣ p ^ k := pow_dvd_pow p (by omega)
          have h2 : u * v = p ^ (b + c) * (u' * v') := by rw [hu', hv', pow_add]; ring
          rw [← pow_succ, ← h2]
          exact dvd_trans h1 huv_dvd
        have hp_uv' : p ∣ u' * v' :=
          Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (b + c)) hpk_split
        rcases hp.dvd_mul.mp hp_uv' with h1 | h2
        · exact hp_ndvd_u' h1
        · exact hp_ndvd_v' h2
      have hmin_le_a : min b c ≤ a := by
        set m := min b c
        have hm_le_k : m ≤ k := le_trans (min_le_left b c) hb_le
        have hpm_u : p ^ m ∣ u :=
          dvd_trans (pow_dvd_pow p (min_le_left b c)) (hb_eq ▸ Nat.gcd_dvd_left u (p ^ k))
        have hpm_v : p ^ m ∣ v :=
          dvd_trans (pow_dvd_pow p (min_le_right b c)) (hc_eq ▸ Nat.gcd_dvd_left v (p ^ k))
        have h2r0_mod : ((v : ℤ) - (u : ℤ)) ≡ (2 * r0.val : ℕ) [ZMOD (p ^ k : ℕ)] := by
          rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          dsimp [u, v]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        have hpm_2r0_int : ((p ^ m : ℕ) : ℤ) ∣ ((2 * r0.val : ℕ) : ℤ) := by
          have hdiv_pk : ((p ^ k : ℕ) : ℤ) ∣ ((2 * r0.val : ℕ) : ℤ) - ((v : ℤ) - (u : ℤ)) :=
            Int.modEq_iff_dvd.mp h2r0_mod
          have hpm_diff : ((p ^ m : ℕ) : ℤ) ∣ ((2 * r0.val : ℕ) : ℤ) - ((v : ℤ) - (u : ℤ)) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hm_le_k)) hdiv_pk
          have hpm_vu : ((p ^ m : ℕ) : ℤ) ∣ (v : ℤ) - (u : ℤ) :=
            dvd_sub (Int.natCast_dvd_natCast.mpr hpm_v) (Int.natCast_dvd_natCast.mpr hpm_u)
          have hsum := dvd_add hpm_diff hpm_vu
          simpa using hsum
        have hpm_2r0 : p ^ m ∣ 2 * r0.val := Int.natCast_dvd_natCast.mp hpm_2r0_int
        have hpm_g : p ^ m ∣ p ^ a := hg_eq ▸ Nat.dvd_gcd hpm_2r0 (pow_dvd_pow p hm_le_k)
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpm_g
      rw [Finset.mem_union]
      by_cases hbc : b ≤ c
      · right
        have hb_le_a : b ≤ a := by simpa [min_eq_left hbc] using hmin_le_a
        have hka_le_c : k - a ≤ c := by omega
        have hdvd_v : p ^ (k - a) ∣ v :=
          dvd_trans (pow_dvd_pow p hka_le_c) (hc_eq ▸ Nat.gcd_dvd_left v (p ^ k))
        obtain ⟨t, ht_eq⟩ := hdvd_v
        have ht_lt : t < p ^ a := by
          have hv_lt : v < p ^ k := ZMod.val_lt (r + r0)
          have hpk_split : p ^ k = p ^ a * p ^ (k - a) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : a ≤ k)]
          rw [ht_eq, mul_comm (p ^ (k - a)) t, hpk_split] at hv_lt
          exact Nat.lt_of_mul_lt_mul_right hv_lt
        rw [Finset.mem_image]
        refine ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
        have hv_cast : ((t * p ^ (k - a) : ℕ) : ZMod (p ^ k)) = r + r0 := by
          rw [mul_comm, ← ht_eq]; exact ZMod.natCast_zmod_val (r + r0)
        rw [hv_cast]; ring
      · left
        have hc_le_a : c ≤ a := by
          have hcb : c ≤ b := le_of_not_ge hbc
          simpa [min_eq_right hcb] using hmin_le_a
        have hka_le_b : k - a ≤ b := by omega
        have hdvd_u : p ^ (k - a) ∣ u :=
          dvd_trans (pow_dvd_pow p hka_le_b) (hb_eq ▸ Nat.gcd_dvd_left u (p ^ k))
        obtain ⟨t, ht_eq⟩ := hdvd_u
        have ht_lt : t < p ^ a := by
          have hu_lt : u < p ^ k := ZMod.val_lt (r - r0)
          have hpk_split : p ^ k = p ^ a * p ^ (k - a) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : a ≤ k)]
          rw [ht_eq, mul_comm (p ^ (k - a)) t, hpk_split] at hu_lt
          exact Nat.lt_of_mul_lt_mul_right hu_lt
        rw [Finset.mem_image]
        refine ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
        have hu_cast : ((t * p ^ (k - a) : ℕ) : ZMod (p ^ k)) = r - r0 := by
          rw [mul_comm, ← ht_eq]; exact ZMod.natCast_zmod_val (r - r0)
        rw [hu_cast]; ring
    calc S.card ≤ (T_minus ∪ T_plus).card := Finset.card_le_card hsub
      _ ≤ T_minus.card + T_plus.card := Finset.card_union_le _ _
      _ ≤ (Finset.range (p ^ a)).card + (Finset.range (p ^ a)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * p ^ a := by rw [Finset.card_range]; ring
      _ ≤ 4 * d.natAbs := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- Summability of the `p`-adic valuation series in `omegaAdic d p` for every `d ≠ 0` and prime `p`. -/
theorem summable_omegaAdic_series {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    Summable fun k : ℕ => (quadRootCount d (p ^ (k + 1)) : ℝ) / ((p : ℝ) ^ ((k + 2) / 2)) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  set r : ℝ := (p : ℝ) ^ (-(1 : ℝ) / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by norm_num)
  have hgeom : Summable fun k : ℕ => (4 * d.natAbs : ℝ) * r ^ k :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
  refine hgeom.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hroot : (quadRootCount d (p ^ (k + 1)) : ℝ) ≤ (4 * d.natAbs : ℝ) := by
    exact_mod_cast quadRootCount_prime_pow_le hd hp (k + 1)
  have hexp_le : -(1 : ℝ) / 2 * (k : ℝ) ≥ -(((k + 2) / 2 : ℕ) : ℝ) := by
    have hnat : k ≤ 2 * ((k + 2) / 2) := by omega
    have hreal : (k : ℝ) ≤ 2 * (((k + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_le : ((p : ℝ) ^ ((k + 2) / 2))⁻¹ ≤ r ^ k := by
    rw [← Real.rpow_natCast (p : ℝ) ((k + 2) / 2), ← Real.rpow_neg hp_pos.le]
    dsimp [r]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hp_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hp_gt1.le hexp_le
  rw [div_eq_mul_inv]
  exact mul_le_mul hroot hpow_le (by positivity) (by positivity)

/-- Uniform lower bound `1 ≤ omegaAdic d p` for every `d : ℤ` and every prime `p`. -/
theorem one_le_omegaAdic (d : ℤ) {p : ℕ} (hp : p.Prime) :
    1 ≤ omegaAdic d p := by
  unfold omegaAdic
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have htsum_nn :
      0 ≤ ∑' k : ℕ, (quadRootCount d (p ^ (k + 1)) : ℝ) / ((p : ℝ) ^ ((k + 2) / 2)) :=
    tsum_nonneg fun _ => by positivity
  have hfac_nn : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := div_nonneg (by linarith) hp_pos.le
  have hmul_nn : 0 ≤ (((p : ℝ) - 1) / (p : ℝ)) *
      ∑' k : ℕ, (quadRootCount d (p ^ (k + 1)) : ℝ) / ((p : ℝ) ^ ((k + 2) / 2)) :=
    mul_nonneg hfac_nn htsum_nn
  have h2_nn : 0 ≤ 2 / (p : ℝ) + 1 / ((p : ℝ) ^ 2) := by positivity
  linarith

/-- Uniform strict positivity `(1 / 64 : ℝ) ≤ localEulerFactor d p` across **every** prime `p`
(including `p = 2` and all ramified primes `p ∣ d`). -/
theorem one_div_sixty_four_le_localEulerFactor (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (1 / 64 : ℝ) ≤ localEulerFactor d p := by
  unfold localEulerFactor
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_inv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge2
  have h1 : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
  have hchi_le : (quadChar d p : ℝ) * (p : ℝ)⁻¹ ≤ 1 / 2 := by
    calc (quadChar d p : ℝ) * (p : ℝ)⁻¹
        ≤ |(quadChar d p : ℝ) * (p : ℝ)⁻¹| := le_abs_self _
      _ = |(quadChar d p : ℝ)| * (p : ℝ)⁻¹ := by
          rw [abs_mul, abs_of_nonneg (a := (p : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg p))]
      _ ≤ 1 * (1 / 2) :=
          mul_le_mul (abs_quadChar_le_one d p) hp_inv_le (by positivity) zero_le_one
      _ = 1 / 2 := one_mul _
  have h2 : (1 / 2 : ℝ) ≤ 1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹ := by linarith
  have h1_pow : (1 / 16 : ℝ) ≤ (1 - (p : ℝ)⁻¹) ^ 4 := by
    calc (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (1 - (p : ℝ)⁻¹) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have h2_pow : (1 / 4 : ℝ) ≤ (1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹) ^ 2 := by
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  have h3 : (1 : ℝ) ≤ omegaAdic d p := one_le_omegaAdic d hp
  calc (1 / 64 : ℝ) = (1 / 16 : ℝ) * (1 / 4 : ℝ) * 1 := by norm_num
    _ ≤ (1 - (p : ℝ)⁻¹) ^ 4 * (1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹) ^ 2 * omegaAdic d p :=
        mul_le_mul (mul_le_mul h1_pow h2_pow (by norm_num) (by positivity))
          h3 zero_le_one (by positivity)

/-- At any odd prime `p` not dividing `d`, `quadRootCount d p = 1 + J(d | p)`. -/
lemma quadRootCount_prime_of_odd_not_dvd {d : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬ (p : ℤ) ∣ d) :
    (quadRootCount d p : ℝ) = 1 + (jacobiSym d p : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [quadRootCount_eq_card_zmod d p]
  have hd_ne0 : (d : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hgcd1 : d.gcd p = 1 := by
    by_contra hne
    have hdvd_p : d.gcd p ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right d p)
    rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp_eq
    · exact hne h1
    · apply hpd
      have hcast : ((d.gcd p : ℕ) : ℤ) ∣ d := Int.gcd_dvd_left d p
      rwa [hp_eq] at hcast
  by_cases hsq : IsSquare (d : ZMod p)
  · have hjac : jacobiSym d p = 1 := by
      rcases jacobiSym.eq_one_or_neg_one hgcd1 with h1 | hm1
      · exact h1
      · exfalso
        exact (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hm1) hsq
    obtain ⟨r0, hr0⟩ := hsq
    have hr0_sq : r0 ^ 2 = (d : ZMod p) := by rw [sq, ← hr0]
    have hr0_ne : r0 ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hr0_sq; exact hd_ne0 hr0_sq.symm
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2
    have hneg_ne : r0 ≠ -r0 := by
      intro heq
      have h2r : (2 : ZMod p) * r0 = 0 := by
        calc (2 : ZMod p) * r0 = r0 + r0 := two_mul r0
          _ = r0 + (-r0) := by conv_lhs => arg 2; rw [heq]
          _ = 0 := add_neg_cancel r0
      exact (mul_eq_zero.mp h2r).elim h2_ne hr0_ne
    have hset :
        ((Finset.univ : Finset (ZMod p)).filter fun r : ZMod p => r ^ 2 = (d : ZMod p)) =
          {r0, -r0} := by
      ext r
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [← hr0_sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hneg_ne, hjac]
    norm_num
  · have hjac : jacobiSym d p = -1 := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hsq
    have hset :
        ((Finset.univ : Finset (ZMod p)).filter fun r : ZMod p => r ^ 2 = (d : ZMod p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      exact hsq ⟨r, by rw [← sq, hr]⟩
    rw [hset, Finset.card_empty, hjac]
    norm_num

/-- Hensel lifting of quadratic root counts: at any odd prime `p ∤ 2 d`,
`quadRootCount d (p^k) = quadRootCount d p` for all `k ≥ 1`. -/
theorem quadRootCount_prime_pow_of_odd_not_dvd {d : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬ (p : ℤ) ∣ d) {k : ℕ} (hk : 1 ≤ k) :
    quadRootCount d (p ^ k) = quadRootCount d p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [← ih]
    set q1 : ℕ := p ^ (m + 1)
    set q0 : ℕ := p ^ m
    have hq1_ne : q1 ≠ 0 := pow_ne_zero (m + 1) hp.ne_zero
    have hq0_ne : q0 ≠ 0 := pow_ne_zero m hp.ne_zero
    let _ : NeZero q1 := ⟨hq1_ne⟩
    let _ : NeZero q0 := ⟨hq0_ne⟩
    have hq_dvd : q0 ∣ q1 := ⟨p, by dsimp [q1, q0]; rw [pow_succ]⟩
    let π := ZMod.castHom hq_dvd (ZMod q0)
    rw [quadRootCount_eq_card_zmod d q1, quadRootCount_eq_card_zmod d q0]
    refine Finset.card_bij (fun R _ => π R) ?_ ?_ ?_
    · intro R hR
      have hR_sq := (Finset.mem_filter.mp hR).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc (π R) ^ 2 = π (R ^ 2) := (map_pow π R 2).symm
        _ = π (d : ZMod q1) := by rw [hR_sq]
        _ = (d : ZMod q0) := map_intCast π d
    · intro R1 hR1 R2 hR2 hπ_eq
      have hR1_sq := (Finset.mem_filter.mp hR1).2
      have hR2_sq := (Finset.mem_filter.mp hR2).2
      have hmod_q0 : (R1.val : ℤ) ≡ (R2.val : ℤ) [ZMOD (q0 : ℤ)] := by
        rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hcast : (((R2.val : ℤ) - (R1.val : ℤ) : ℤ) : ZMod q0) = π R2 - π R1 := by
          dsimp [π]; simp only [ZMod.cast_eq_val]; push_cast; rfl
        rw [hcast, hπ_eq, sub_self]
      obtain ⟨t, ht_eq⟩ := Int.modEq_iff_dvd.mp hmod_q0
      have hdvd_diff : (q1 : ℤ) ∣ ((R2.val : ℤ) ^ 2 - (R1.val : ℤ) ^ 2) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hR1_sq, hR2_sq, sub_self]
      have hfac : (R2.val : ℤ) ^ 2 - (R1.val : ℤ) ^ 2 =
          (q0 : ℤ) * t * ((R2.val : ℤ) + (R1.val : ℤ)) := by
        calc (R2.val : ℤ) ^ 2 - (R1.val : ℤ) ^ 2
            = ((R2.val : ℤ) - (R1.val : ℤ)) * ((R2.val : ℤ) + (R1.val : ℤ)) := by ring
          _ = (q0 : ℤ) * t * ((R2.val : ℤ) + (R1.val : ℤ)) := by rw [ht_eq]
      rw [hfac] at hdvd_diff
      have hq1_split : (q1 : ℤ) = (q0 : ℤ) * (p : ℤ) := by
        dsimp [q1, q0]; exact_mod_cast pow_succ p m
      rw [hq1_split, mul_assoc] at hdvd_diff
      have hp_prod : (p : ℤ) ∣ t * ((R2.val : ℤ) + (R1.val : ℤ)) :=
        (mul_dvd_mul_iff_left (by exact_mod_cast hq0_ne)).mp hdvd_diff
      have hnot_p_sum : ¬ ((p : ℤ) ∣ ((R2.val : ℤ) + (R1.val : ℤ))) := by
        intro hp_sum
        have hp_q0 : (p : ℤ) ∣ (q0 : ℤ) := by
          dsimp [q0]; exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
        have hp_diff : (p : ℤ) ∣ ((R2.val : ℤ) - (R1.val : ℤ)) := by
          rw [ht_eq]; exact dvd_mul_of_dvd_left hp_q0 t
        have hp_2R1 : (p : ℤ) ∣ 2 * (R1.val : ℤ) := by
          have := dvd_sub hp_sum hp_diff
          have hrew : ((R2.val : ℤ) + (R1.val : ℤ)) - ((R2.val : ℤ) - (R1.val : ℤ)) =
              2 * (R1.val : ℤ) := by ring
          rwa [hrew] at this
        have hcast_0 : (2 : ZMod p) * (R1.val : ZMod p) = 0 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (R1.val : ℤ)) p).mpr hp_2R1
          simpa using h0
        have hR1_0 : (R1.val : ZMod p) = 0 :=
          (mul_eq_zero.mp hcast_0).resolve_left h2_ne
        have hp_R1 : (p : ℤ) ∣ (R1.val : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff R1.val p).mp hR1_0)
        have hp_q1 : (p : ℤ) ∣ (q1 : ℤ) := by
          dsimp [q1]; exact_mod_cast dvd_pow_self p (by omega : m + 1 ≠ 0)
        have hq1_R1d : (q1 : ℤ) ∣ ((R1.val : ℤ) ^ 2 - d) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, hR1_sq, sub_self]
        have hp_R1d : (p : ℤ) ∣ ((R1.val : ℤ) ^ 2 - d) := dvd_trans hp_q1 hq1_R1d
        have hp_R1sq : (p : ℤ) ∣ (R1.val : ℤ) ^ 2 := by
          rw [sq]; exact dvd_mul_of_dvd_left hp_R1 _
        have hp_d : (p : ℤ) ∣ d := by
          have := dvd_sub hp_R1sq hp_R1d
          simpa using this
        exact hpd hp_d
      have hp_t : (p : ℤ) ∣ t :=
        ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_prod).resolve_right hnot_p_sum
      obtain ⟨s, hs⟩ := hp_t
      have hq1_diff : (q1 : ℤ) ∣ ((R2.val : ℤ) - (R1.val : ℤ)) :=
        ⟨s, by rw [ht_eq, hs, hq1_split]; ring⟩
      have h0_zmod : (R2 : ZMod q1) - R1 = 0 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q1).mpr hq1_diff
        push_cast at hz
        rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
      exact (sub_eq_zero.mp h0_zmod).symm
    · intro r hr
      have hr_sq := (Finset.mem_filter.mp hr).2
      have hq0_rd : (q0 : ℤ) ∣ ((r.val : ℤ) ^ 2 - d) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [ZMod.natCast_zmod_val, hr_sq, sub_self]
      obtain ⟨c, hc_eq⟩ := hq0_rd
      have hr_ne0_modp : (r.val : ZMod p) ≠ 0 := by
        intro hr0
        have hp_r : (p : ℤ) ∣ (r.val : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff r.val p).mp hr0)
        have hp_q0 : (p : ℤ) ∣ (q0 : ℤ) := by
          dsimp [q0]; exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
        have hp_rd : (p : ℤ) ∣ ((r.val : ℤ) ^ 2 - d) := by
          rw [hc_eq]; exact dvd_mul_of_dvd_left hp_q0 c
        have hp_rsq : (p : ℤ) ∣ (r.val : ℤ) ^ 2 := by
          rw [sq]; exact dvd_mul_of_dvd_left hp_r _
        have hp_d : (p : ℤ) ∣ d := by
          have := dvd_sub hp_rsq hp_rd
          simpa using this
        exact hpd hp_d
      have h2r_ne : (2 : ZMod p) * (r.val : ZMod p) ≠ 0 :=
        mul_ne_zero h2_ne hr_ne0_modp
      set tbar : ZMod p := -((c : ZMod p)) * ((2 : ZMod p) * (r.val : ZMod p))⁻¹
      set R : ZMod q1 := ((r.val + q0 * tbar.val : ℕ) : ZMod q1)
      have hπR : π R = r := by
        change ZMod.cast ((r.val + q0 * tbar.val : ℕ) : ZMod q1) = r
        rw [ZMod.cast_natCast hq_dvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
      have hR_sq : R ^ 2 = (d : ZMod q1) := by
        apply sub_eq_zero.mp
        have hcast : R ^ 2 - (d : ZMod q1) =
            ((((r.val : ℤ) + (q0 : ℤ) * (tbar.val : ℤ)) ^ 2 - d : ℤ) : ZMod q1) := by
          dsimp [R]; push_cast; rfl
        rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hexpand : ((r.val : ℤ) + (q0 : ℤ) * (tbar.val : ℤ)) ^ 2 - d =
            (q0 : ℤ) * (c + 2 * (r.val : ℤ) * (tbar.val : ℤ) +
              (q0 : ℤ) * (tbar.val : ℤ) ^ 2) := by
          calc ((r.val : ℤ) + (q0 : ℤ) * (tbar.val : ℤ)) ^ 2 - d
              = ((r.val : ℤ) ^ 2 - d) +
                  (q0 : ℤ) * (2 * (r.val : ℤ) * (tbar.val : ℤ) +
                    (q0 : ℤ) * (tbar.val : ℤ) ^ 2) := by ring
            _ = (q0 : ℤ) * (c + 2 * (r.val : ℤ) * (tbar.val : ℤ) +
                  (q0 : ℤ) * (tbar.val : ℤ) ^ 2) := by rw [hc_eq]; ring
        rw [hexpand]
        have hq1_split : (q1 : ℤ) = (q0 : ℤ) * (p : ℤ) := by
          dsimp [q1, q0]; exact_mod_cast pow_succ p m
        rw [hq1_split]
        refine mul_dvd_mul_left (q0 : ℤ) ?_
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hq0_modp : (q0 : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff q0 p).mpr (dvd_pow_self p (by omega : m ≠ 0))
        push_cast
        rw [hq0_modp, zero_mul, add_zero, ZMod.natCast_zmod_val]
        dsimp [tbar]
        calc (c : ZMod p) + 2 * (r.val : ZMod p) *
                (-(c : ZMod p) * (2 * (r.val : ZMod p))⁻¹)
            = (c : ZMod p) - (c : ZMod p) *
                ((2 * (r.val : ZMod p)) * (2 * (r.val : ZMod p))⁻¹) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ h2r_ne, mul_one, sub_self]
      exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_sq⟩, hπR⟩

private lemma tsum_inv_pow_half_shift {x : ℝ} (hx : 1 < x) :
    (∑' k : ℕ, (1 : ℝ) / (x ^ ((k + 2) / 2))) = 2 / (x - 1) := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_pos : 0 < x - 1 := sub_pos.mpr hx
  have hx1_ne : x - 1 ≠ 0 := hx1_pos.ne'
  have hinv_lt1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hnn : ∀ k : ℕ, 0 ≤ (1 : ℝ) / (x ^ ((k + 2) / 2)) := fun _ => by positivity
  suffices hhas : HasSum (fun k : ℕ => (1 : ℝ) / (x ^ ((k + 2) / 2))) (2 / (x - 1)) from
    hhas.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have heven : ∀ M : ℕ,
      ∑ k ∈ Finset.range (2 * M), (1 : ℝ) / (x ^ ((k + 2) / 2)) =
        (2 / (x - 1)) * (1 - (x⁻¹) ^ M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h2M : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
      rw [h2M, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hd1 : (2 * M + 2) / 2 = M + 1 := by omega
      have hd2 : (2 * M + 1 + 2) / 2 = M + 1 := by omega
      rw [hd1, hd2]
      simp_rw [inv_pow]
      rw [pow_succ]
      field_simp [hx_ne, hx1_ne]
      ring
  have hdiv_tendsto : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.div_le_div_right h)
      fun m => ⟨2 * m, by omega⟩
  have hlow_t : Tendsto (fun N : ℕ => (2 / (x - 1)) * (1 - (x⁻¹) ^ (N / 2)))
      atTop (𝓝 (2 / (x - 1))) := by
    have h0 : Tendsto (fun N : ℕ => (x⁻¹) ^ (N / 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1).comp hdiv_tendsto
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (2 / (x - 1))
  have hhigh_t : Tendsto (fun N : ℕ => (2 / (x - 1)) * (1 - (x⁻¹) ^ (N / 2 + 1)))
      atTop (𝓝 (2 / (x - 1))) := by
    have h0 : Tendsto (fun N : ℕ => (x⁻¹) ^ (N / 2 + 1)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1).comp
        (tendsto_add_atTop_nat 1)).comp hdiv_tendsto
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (2 / (x - 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t hhigh_t (fun N => ?_) (fun N => ?_)
  · rw [← heven (N / 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : 2 * (N / 2) ≤ N)) fun _ _ _ => hnn _
  · rw [← heven (N / 2 + 1)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : N ≤ 2 * (N / 2 + 1))) fun _ _ _ => hnn _

lemma coprime_four_mul_of_odd_not_dvd {d : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬ (p : ℤ) ∣ d) :
    Nat.Coprime p (4 * d.natAbs) := by
  have hcop2 : Nat.Coprime p 2 :=
    hp.coprime_iff_not_dvd.mpr fun h => by
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2
  have hcop_d : Nat.Coprime p d.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun hdvd => by
      apply hpd
      have hcast : (p : ℤ) ∣ (d.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
      rcases Int.natAbs_eq d with hpos | hneg
      · rwa [hpos]
      · rw [hneg]; exact dvd_neg.mpr hcast
  exact ((show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ hcop2.pow_right 2).mul_right hcop_d

/-- Closed-form good-prime evaluation of `omegaAdic d p` at every odd prime `p ∤ 2 d`:
`ω_p(S̃_d) = 1 + (4 + 2 χ_{D_K}(p)) / p + 1 / p²`. -/
theorem omegaAdic_of_odd_not_dvd {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬ (p : ℤ) ∣ d) :
    omegaAdic d p = 1 + (4 + 2 * (quadChar d p : ℝ)) / (p : ℝ) + 1 / ((p : ℝ) ^ 2) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_ne : (p : ℝ) ≠ 0 := (lt_trans zero_lt_one hp_gt1).ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr hp_gt1).ne'
  have hcop4d := coprime_four_mul_of_odd_not_dvd hp hp2 hpd
  have hchi_eq : quadChar d p = jacobiSym d p := quadChar_eq_jacobiSym_of_coprime hd hcop4d
  have hroot_const : ∀ k : ℕ,
      (quadRootCount d (p ^ (k + 1)) : ℝ) = 1 + (quadChar d p : ℝ) := by
    intro k
    rw [quadRootCount_prime_pow_of_odd_not_dvd hp hp2 hpd (by omega : 1 ≤ k + 1),
      quadRootCount_prime_of_odd_not_dvd hp hp2 hpd, hchi_eq]
  unfold omegaAdic
  have htsum_eq :
      (∑' k : ℕ, (quadRootCount d (p ^ (k + 1)) : ℝ) / ((p : ℝ) ^ ((k + 2) / 2))) =
        (1 + (quadChar d p : ℝ)) * (2 / ((p : ℝ) - 1)) := by
    have hcongr :
        (fun k : ℕ => (quadRootCount d (p ^ (k + 1)) : ℝ) / ((p : ℝ) ^ ((k + 2) / 2))) =
          fun k : ℕ => (1 + (quadChar d p : ℝ)) * ((1 : ℝ) / ((p : ℝ) ^ ((k + 2) / 2))) := by
      ext k; rw [hroot_const k]; ring
    rw [hcongr, tsum_mul_left, tsum_inv_pow_half_shift hp_gt1]
  rw [htsum_eq]
  field_simp [hp_ne, hp1_ne]
  ring

/-- Quantitative good-prime Euler factor bound: for every non-square `d` and every odd prime
`p ∤ 2 d`, `0 ≤ 1 - localEulerFactor d p ≤ 20 / p²`, and hence
`|localEulerFactor d p - 1| ≤ 20 / p²`. -/
theorem abs_localEulerFactor_sub_one_le {d : ℤ} (hd : ¬ IsSquare d) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpd : ¬ (p : ℤ) ∣ d) :
    |localEulerFactor d p - 1| ≤ 20 / ((p : ℝ) ^ 2) := by
  have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set u : ℝ := (p : ℝ)⁻¹
  have hu_nn : 0 ≤ u := inv_nonneg.mpr hp_pos.le
  have hu_le1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1mu_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu_le1
  have hu2_le1 : u ^ 2 ≤ 1 := pow_le_one₀ hu_nn hu_le1
  have hu4_le1 : u ^ 4 ≤ 1 := pow_le_one₀ hu_nn hu_le1
  have hcop4d := coprime_four_mul_of_odd_not_dvd hp hp2 hpd
  have hcop_Q : Nat.Coprime p (fundamentalDisc d).natAbs :=
    hcop4d.coprime_dvd_right fundamentalDisc_natAbs_dvd_four_mul
  have hchi_sq : (quadChar d p) ^ 2 = 1 := quadChar_sq_eq_one_of_coprime hd hcop_Q
  have hchi_cases : quadChar d p = 1 ∨ quadChar d p = -1 := by
    have h1 : (quadChar d p - 1) * (quadChar d p + 1) = 0 := by linear_combination hchi_sq
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  unfold localEulerFactor
  rw [omegaAdic_of_odd_not_dvd hd0 hp hp2 hpd]
  have hdiv_u : 20 / ((p : ℝ) ^ 2) = 20 * u ^ 2 := by
    dsimp [u]; rw [inv_pow, div_eq_mul_inv]
  rw [hdiv_u]
  have hrew_omega :
      1 + (4 + 2 * (quadChar d p : ℝ)) / (p : ℝ) + 1 / ((p : ℝ) ^ 2) =
        1 + (4 + 2 * (quadChar d p : ℝ)) * u + u ^ 2 := by
    dsimp [u]; rw [inv_pow]; ring
  rw [hrew_omega]
  change |(1 - u) ^ 4 * (1 - (quadChar d p : ℝ) * u) ^ 2 *
      (1 + (4 + 2 * (quadChar d p : ℝ)) * u + u ^ 2) - 1| ≤ 20 * u ^ 2
  rcases hchi_cases with hchi | hchi
  · rw [hchi, Int.cast_one]
    have hpos1 :
        0 ≤ 1 - (1 - u) ^ 4 * (1 - 1 * u) ^ 2 * (1 + (4 + 2 * 1) * u + u ^ 2) := by
      have hid1 :
          1 - (1 - u) ^ 4 * (1 - 1 * u) ^ 2 * (1 + (4 + 2 * 1) * u + u ^ 2) =
            u ^ 2 * (20 * (1 - u) ^ 4 + 16 * u * (1 - u) ^ 2 + u ^ 2 * (2 - u ^ 4)) := by ring
      rw [hid1]
      have h2u4 : 0 ≤ 2 - u ^ 4 := by linarith
      positivity
    have hle20 :
        1 - (1 - u) ^ 4 * (1 - 1 * u) ^ 2 * (1 + (4 + 2 * 1) * u + u ^ 2) ≤ 20 * u ^ 2 := by
      have hid2 :
          20 * u ^ 2 - (1 - (1 - u) ^ 4 * (1 - 1 * u) ^ 2 * (1 + (4 + 2 * 1) * u + u ^ 2)) =
            u ^ 3 * (64 * (1 - u) ^ 2 + 38 * u * (1 - u) + 38 * u ^ 2 * (1 - u) +
              18 * u ^ 3 + u ^ 5) := by ring
      have hdiff_nn :
          0 ≤ 20 * u ^ 2 -
            (1 - (1 - u) ^ 4 * (1 - 1 * u) ^ 2 * (1 + (4 + 2 * 1) * u + u ^ 2)) := by
        rw [hid2]; positivity
      linarith
    rw [abs_le]
    constructor <;> linarith
  · rw [hchi, Int.cast_neg, Int.cast_one]
    have hid :
        1 - (1 - u) ^ 4 * (1 - (-1 : ℝ) * u) ^ 2 * (1 + (4 + 2 * (-1 : ℝ)) * u + u ^ 2) =
          u ^ 2 * ((1 - u ^ 2) ^ 3 + (1 - u ^ 2) ^ 2 + (1 - u ^ 2) + 1) := by ring
    have h1mu2_nn : 0 ≤ 1 - u ^ 2 := sub_nonneg.mpr hu2_le1
    have h1mu2_le1 : 1 - u ^ 2 ≤ 1 := by linarith [sq_nonneg u]
    have hinner_nn : 0 ≤ (1 - u ^ 2) ^ 3 + (1 - u ^ 2) ^ 2 + (1 - u ^ 2) + 1 := by positivity
    have hinner_le20 : (1 - u ^ 2) ^ 3 + (1 - u ^ 2) ^ 2 + (1 - u ^ 2) + 1 ≤ 20 := by
      have h3 : (1 - u ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h1mu2_nn h1mu2_le1
      have h2 : (1 - u ^ 2) ^ 2 ≤ 1 := pow_le_one₀ h1mu2_nn h1mu2_le1
      linarith
    have hpos1 :
        0 ≤ 1 - (1 - u) ^ 4 * (1 - (-1 : ℝ) * u) ^ 2 *
          (1 + (4 + 2 * (-1 : ℝ)) * u + u ^ 2) := by
      rw [hid]; exact mul_nonneg (sq_nonneg u) hinner_nn
    have hle20 :
        1 - (1 - u) ^ 4 * (1 - (-1 : ℝ) * u) ^ 2 *
          (1 + (4 + 2 * (-1 : ℝ)) * u + u ^ 2) ≤ 20 * u ^ 2 := by
      rw [hid]
      calc u ^ 2 * ((1 - u ^ 2) ^ 3 + (1 - u ^ 2) ^ 2 + (1 - u ^ 2) + 1)
          ≤ u ^ 2 * 20 := mul_le_mul_of_nonneg_left hinner_le20 (sq_nonneg u)
        _ = 20 * u ^ 2 := by ring
    rw [abs_le]
    constructor <;> linarith

private lemma abs_log_le_sixty_four_mul {x : ℝ} (hx : (1 / 64 : ℝ) ≤ x) :
    |Real.log x| ≤ 64 * |x - 1| := by
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt 1 x with hge1 | hlt1
  · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hge1
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (sub_nonneg.mpr hge1)]
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  · have hlog_neg : Real.log x < 0 := Real.log_neg hx_pos hlt1
    rw [abs_of_neg hlog_neg, abs_of_neg (sub_neg.mpr hlt1)]
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    have h2 : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
    rw [h2] at h1
    have h3 : (1 - x) / x ≤ 64 * (1 - x) := by
      rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      calc x⁻¹ ≤ (1 / 64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx
        _ = 64 := by norm_num
    linarith

/-- Convergence and strict positivity of the global non-archimedean Tamagawa Euler product
`eulerProductAdic d = ∏_p (1 - p⁻¹)⁴ (1 - χ_{D_K}(p) p⁻¹)² ω_p(S̃_d) > 0` for all non-square `d`. -/
theorem tendsto_eulerProductAdic_and_pos {d : ℤ} (hd : ¬ IsSquare d) :
    Tendsto
      (fun N : ℕ =>
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, localEulerFactor d p)
      atTop (𝓝 (eulerProductAdic d)) ∧
    0 < eulerProductAdic d := by
  have hd0 : d ≠ 0 := ne_zero_of_not_isSquare hd
  let g : ℕ → ℝ := fun n =>
    if n.Prime then Real.log (localEulerFactor d n) else 0
  have hg_summable : Summable g := by
    set M : ℕ := d.natAbs + 3
    have hpseries : Summable fun n : ℕ => (1280 : ℝ) * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 1280
    rw [← summable_nat_add_iff M] at hpseries ⊢
    refine Summable.of_norm_bounded hpseries fun k => ?_
    rw [Real.norm_eq_abs]
    dsimp [g]
    by_cases hp : (k + M).Prime
    · simp only [hp, ↓reduceIte]
      have hge := one_div_sixty_four_le_localEulerFactor d hp
      have hp2 : k + M ≠ 2 := by dsimp [M]; omega
      have hpd : ¬ ((k + M : ℕ) : ℤ) ∣ d := by
        intro hdvd
        have hnat : k + M ∣ d.natAbs := by
          have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
          rwa [Int.natAbs_natCast] at h1
        have hle : k + M ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) hnat
        dsimp [M] at hle; omega
      have habs := abs_localEulerFactor_sub_one_le hd hp hp2 hpd
      have hlog := abs_log_le_sixty_four_mul hge
      calc |Real.log (localEulerFactor d (k + M))|
          ≤ 64 * |localEulerFactor d (k + M) - 1| := hlog
        _ ≤ 64 * (20 / (((k + M : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left habs (by norm_num)
        _ = 1280 * (1 / (((k + M : ℕ) : ℝ) ^ 2)) := by ring
    · simp only [hp, ↓reduceIte, abs_zero]
      positivity
  have hsum_tendsto := hg_summable.hasSum.tendsto_sum_nat
  have hexp_tendsto :
      Tendsto (fun N : ℕ => Real.exp (∑ n ∈ Finset.range (N + 1), g n))
        atTop (𝓝 (Real.exp (∑' n : ℕ, g n))) :=
    (Real.continuous_exp.tendsto _).comp (hsum_tendsto.comp (tendsto_add_atTop_nat 1))
  have hprod_eq : ∀ N : ℕ,
      Real.exp (∑ n ∈ Finset.range (N + 1), g n) =
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, localEulerFactor d p := by
    intro N
    have hsum_filter : (∑ n ∈ Finset.range (N + 1), g n) =
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (localEulerFactor d p) := by
      dsimp [g]
      rw [← Finset.sum_filter]
    rw [hsum_filter, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpos : 0 < localEulerFactor d p :=
      lt_of_lt_of_le (by norm_num) (one_div_sixty_four_le_localEulerFactor d hp_prime)
    exact Real.exp_log hpos
  simp_rw [hprod_eq] at hexp_tendsto
  have hlim_eq : eulerProductAdic d = Real.exp (∑' n : ℕ, g n) := by
    unfold eulerProductAdic
    exact hexp_tendsto.limUnder_eq
  rw [← hlim_eq] at hexp_tendsto
  exact ⟨hexp_tendsto, by rw [hlim_eq]; exact Real.exp_pos _⟩

theorem eulerProductAdic_pos {d : ℤ} (hd : ¬ IsSquare d) :
    0 < eulerProductAdic d :=
  (tendsto_eulerProductAdic_and_pos hd).2

/-- **Strict Positivity of Peyre's Adelic Tamagawa Constant (`c_{\mathrm{Peyre}}(S_d) > 0`)**:
For every non-square integer `d : ℤ`, all four factors `alphaPeyre = 1 / 288`, `omegaInfty d`,
`(dirichletLOne d)²`, and `eulerProductAdic d` are strictly positive. -/
theorem peyreConstant_pos_impl {d : ℤ} (hd : ¬ IsSquare d) :
    0 < peyreConstant d := by
  unfold peyreConstant
  have h1 : 0 < alphaPeyre := by unfold alphaPeyre; norm_num
  have h2 : 0 < omegaInfty d := omegaInfty_pos (ne_zero_of_not_isSquare hd)
  have h3 : 0 < (dirichletLOne d) ^ 2 := sq_pos_of_pos (dirichletLOne_pos hd)
  have h4 : 0 < eulerProductAdic d := eulerProductAdic_pos hd
  exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4

end QuarticDelPezzoD4Manin

end
