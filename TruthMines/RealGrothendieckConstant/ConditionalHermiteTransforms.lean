import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.RealGrothendieckConstant.FourierTailBounds

/-!
# Conditional Hermite Sign Profiles, Closed-Form Gaussian Plane-Wave Transforms, and Bessel Bounds

This module establishes the analytic head-evaluation engine for multi-stream Gaussian sign
rounding `realSign (w + Φ x)`:

1. **Exact Conditional Hermite Sign Profiles** (`integral_realSign_add_mul_normHermite_zero`,
   `integral_realSign_add_mul_normHermite_succ`, `hermiteSignCoeff_eq_aux_integral`):
   Integrating out the primary Gaussian coordinate `w ~ N(0, 1)` yields the exact profile
   `condHermiteProfile j u`:
   - for `j = 0`: `2 * ∫ w in (0 : ℝ)..u, gaussianPDFReal 0 1 w`,
   - for `j + 1 ≥ 1`: `(2 * (-1)^j / √(j + 1)) * gaussianPDFReal 0 1 u * normHermite j u`.

2. **Closed-Form Orthonormal Hermite Transform of Gaussian Plane Waves**
   (`integral_normHermite_mul_cexp`):
   For every real frequency `α ∈ ℝ` and degree `k : ℕ`,
   `∫ x, (normHermite k x : ℂ) * Complex.exp (α * x * I) ∂(gaussianReal 0 1) =
     ((α * I)^k / √(k!)) * Complex.exp (-(α^2) / 2)`.

3. **Auxiliary-Space Factorization and Bessel `ℓ²` Propagation Bounds**
   (`integral_auxHermiteProd_mul_cexp_sum`, `sum_sq_hermiteSignCoeff_sub_le`,
   `sum_sq_normHermite_cexp_sub_le`):
   Uniform trigonometric approximations of `condHermiteProfile j ∘ Φ` and of oscillatory phases
   `exp(i t B_osc(x))` propagate with factor `1` into `ℓ²` Hermite coefficient bounds via
   Bessel's inequality, requiring zero Poisson summation or contour shifting.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Polynomial Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section

/-! ## Conditional Primary-Coordinate Hermite Sign Profiles -/

/-- Exact 1D conditional Hermite profile `q_j(u) = ∫ w, realSign (w + u) * ψ_j(w) dγ(w)`. -/
def condHermiteProfile : ℕ → ℝ → ℝ
  | 0, u => 2 * ∫ w in (0 : ℝ)..u, gaussianPDFReal 0 1 w
  | j + 1, u => (2 * (-1 : ℝ) ^ j / √((j + 1 : ℕ) : ℝ)) * gaussianPDFReal 0 1 u * normHermite j u

private lemma hasDerivAt_neg_gaussianPDFReal_mul_realHermite (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => -(gaussianPDFReal 0 1 y * (realHermite j).eval y))
      (gaussianPDFReal 0 1 x * (realHermite (j + 1)).eval x) x := by
  have hquad : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)) using 1
    ring
  have hpdf : HasDerivAt (gaussianPDFReal 0 1) (gaussianPDFReal 0 1 x * (-x)) x := by
    have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
      ext y; simp [gaussianPDFReal]
    rw [heq]
    convert (hquad.exp.const_mul (√(2 * π))⁻¹) using 1
    dsimp [gaussianPDFReal]; ring
  convert (hpdf.mul ((realHermite j).hasDerivAt x)).neg using 1
  rw [realHermite_succ]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  ring

private lemma continuous_gaussianPDFReal_std : Continuous (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
    ext y; simp [gaussianPDFReal]
  rw [heq]
  fun_prop

private lemma integrable_realSign_add_mul_pdf_eval (u : ℝ) (P : Polynomial ℝ) :
    Integrable (fun w : ℝ => realSign (w + u) * (gaussianPDFReal 0 1 w * P.eval w)) := by
  refine (integrable_eval_mul_gaussianPDFReal P).norm.mono'
    (measurable_realSign.comp (measurable_id.add_const u) |>.mul
      ((by fun_prop : Measurable (gaussianPDFReal 0 1)).mul P.continuous.measurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_realSign_le_one _)

private lemma integral_realSign_add_sub_mul {g : ℝ → ℝ} (u : ℝ) :
    (∫ w : ℝ, (realSign (w + u) - realSign w) * g w) =
      2 * ∫ w in (-u)..(0 : ℝ), g w := by
  have hnull : ∀ a b : ℝ, volume ({a, b} : Set ℝ) = 0 := fun a b =>
    measure_union_null (measure_singleton a) (measure_singleton b)
  rcases lt_trichotomy 0 u with hu_pos | rfl | hu_neg
  · rw [intervalIntegral.integral_of_le (by linarith : -u ≤ 0)]
    have hae :
        (fun w : ℝ => (realSign (w + u) - realSign w) * g w) =ᵐ[volume]
          Set.indicator (Set.Ioc (-u) 0) (fun w => 2 * g w) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun w hw => ?_) (hnull (-u) 0)
      change w = -u ∨ w = 0
      by_contra hne
      push Not at hne
      rcases hne with ⟨hne1, hne2⟩
      apply hw
      by_cases hw1 : w < -u
      · have hnot : w ∉ Set.Ioc (-u) 0 := fun h => (not_lt_of_ge (le_of_lt h.1)) hw1
        have hs1 : realSign (w + u) = -1 := by unfold realSign; split_ifs <;> linarith
        have hs2 : realSign w = -1 := by unfold realSign; split_ifs <;> linarith
        rw [Set.indicator_of_notMem hnot, hs1, hs2]; ring
      · have hgt : -u < w := lt_of_le_of_ne (not_lt.mp hw1) (Ne.symm hne1)
        by_cases hw2 : w < 0
        · have hmem : w ∈ Set.Ioc (-u) 0 := ⟨hgt, le_of_lt hw2⟩
          have hs1 : realSign (w + u) = 1 := by rw [realSign, ite_eq_left (by linarith)]
          have hs2 : realSign w = -1 := by unfold realSign; split_ifs <;> linarith
          rw [Set.indicator_of_mem hmem, hs1, hs2]; ring
        · have hpos : 0 < w := lt_of_le_of_ne (not_lt.mp hw2) (Ne.symm hne2)
          have hnot : w ∉ Set.Ioc (-u) 0 := fun h => (not_lt_of_ge h.2) hpos
          have hs1 : realSign (w + u) = 1 := by rw [realSign, ite_eq_left (by linarith)]
          have hs2 : realSign w = 1 := by rw [realSign, ite_eq_left hpos]
          rw [Set.indicator_of_notMem hnot, hs1, hs2]; ring
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, integral_const_mul]
  · simp
  · rw [intervalIntegral.integral_of_ge (by linarith : (0 : ℝ) ≤ -u)]
    have hae :
        (fun w : ℝ => (realSign (w + u) - realSign w) * g w) =ᵐ[volume]
          Set.indicator (Set.Ioc 0 (-u)) (fun w => -2 * g w) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun w hw => ?_) (hnull 0 (-u))
      change w = 0 ∨ w = -u
      by_contra hne
      push Not at hne
      rcases hne with ⟨hne1, hne2⟩
      apply hw
      by_cases hw1 : w < 0
      · have hnot : w ∉ Set.Ioc 0 (-u) := fun h => (not_lt_of_ge (le_of_lt h.1)) hw1
        have hs1 : realSign (w + u) = -1 := by unfold realSign; split_ifs <;> linarith
        have hs2 : realSign w = -1 := by unfold realSign; split_ifs <;> linarith
        rw [Set.indicator_of_notMem hnot, hs1, hs2]; ring
      · have hpos : 0 < w := lt_of_le_of_ne (not_lt.mp hw1) (Ne.symm hne1)
        by_cases hw2 : w < -u
        · have hmem : w ∈ Set.Ioc 0 (-u) := ⟨hpos, le_of_lt hw2⟩
          have hs1 : realSign (w + u) = -1 := by unfold realSign; split_ifs <;> linarith
          have hs2 : realSign w = 1 := by rw [realSign, ite_eq_left hpos]
          rw [Set.indicator_of_mem hmem, hs1, hs2]; ring
        · have hgt : -u < w := lt_of_le_of_ne (not_lt.mp hw2) (Ne.symm hne2)
          have hnot : w ∉ Set.Ioc 0 (-u) := fun h => (not_lt_of_ge h.2) hgt
          have hs1 : realSign (w + u) = 1 := by rw [realSign, ite_eq_left (by linarith)]
          have hs2 : realSign w = 1 := by rw [realSign, ite_eq_left hpos]
          rw [Set.indicator_of_notMem hnot, hs1, hs2]; ring
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, integral_const_mul]
    ring

private lemma tendsto_neg_gaussianPDFReal_mul_eval_atTop (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => -(gaussianPDFReal 0 1 x * P.eval x)) atTop (nhds 0) := by
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) =
      fun x : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (gaussianPDFReal 0 1 x * x ^ k) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hpos : Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) atTop (nhds 0) := by
    rw [heq]
    have hexp : Tendsto (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := by
        simpa [sq] using Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0) h1)
    have hterm : ∀ k : ℕ, Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k) atTop (nhds 0) := by
      intro k
      refine squeeze_zero_norm (fun x => ?_)
        ((hexp.const_mul ((√(2 * π))⁻¹ * ((k.factorial : ℝ) * Real.exp 1))).trans (by simp))
      rw [Real.norm_eq_abs]
      dsimp [gaussianPDFReal]
      simp only [mul_one, sub_zero]
      have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg x) (k + 1)
      have hsingle : |x| ^ k / (k.factorial : ℝ) ≤
          ∑ j ∈ Finset.range (k + 1), |x| ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg (abs_nonneg x) j) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hpow : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| :=
        ((div_le_iff₀ hfac).mp (hsingle.trans hsum)).trans_eq (mul_comm _ _)
      have hquad : |x| - x ^ 2 / 2 ≤ 1 - (1 / 4 : ℝ) * x ^ 2 := by
        have hsq : 0 ≤ (|x| / 2 - 1) ^ 2 := sq_nonneg (|x| / 2 - 1)
        have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
        linarith
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      calc
        (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * |x| ^ k
            ≤ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * ((k.factorial : ℝ) * Real.exp |x|) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (√(2 * π))⁻¹ * (k.factorial : ℝ) * Real.exp (|x| - x ^ 2 / 2) := by
              have : Real.exp (-x ^ 2 / 2) * Real.exp |x| = Real.exp (|x| - x ^ 2 / 2) := by
                rw [← Real.exp_add]; congr 1; ring
              calc
                (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * ((k.factorial : ℝ) * Real.exp |x|)
                    = (√(2 * π))⁻¹ * (k.factorial : ℝ) * (Real.exp (-x ^ 2 / 2) * Real.exp |x|) := by
                      ring
                _ = (√(2 * π))⁻¹ * (k.factorial : ℝ) * Real.exp (|x| - x ^ 2 / 2) := by rw [this]
        _ ≤ (√(2 * π))⁻¹ * (k.factorial : ℝ) * Real.exp (1 - (1 / 4 : ℝ) * x ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
        _ = ((√(2 * π))⁻¹ * ((k.factorial : ℝ) * Real.exp 1)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
              have h1 : 1 - (1 / 4 : ℝ) * x ^ 2 = 1 + (-(1 / 4 : ℝ) * x ^ 2) := by ring
              rw [h1, Real.exp_add]; ring
    simpa using tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun k _ =>
      (hterm k).const_mul (P.coeff k)
  simpa using hpos.neg

private lemma tendsto_neg_gaussianPDFReal_mul_eval_atBot (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => -(gaussianPDFReal 0 1 x * P.eval x)) atBot (nhds 0) := by
  let Q : Polynomial ℝ := P.comp (-Polynomial.X)
  have hcomp : (fun x : ℝ => -(gaussianPDFReal 0 1 x * P.eval x)) =
      (fun y : ℝ => -(gaussianPDFReal 0 1 y * Q.eval y)) ∘ Neg.neg := by
    ext x; dsimp [Q, gaussianPDFReal]; simp [Polynomial.eval_comp]
  rw [hcomp]
  exact (tendsto_neg_gaussianPDFReal_mul_eval_atTop Q).comp Filter.tendsto_neg_atBot_atTop

/-- Exact 1D primary Hermite projection of `realSign (w + u)`:
`∫ w, realSign (w + u) * normHermite j w ∂(gaussianReal 0 1) = condHermiteProfile j u`. -/
theorem integral_realSign_add_mul_normHermite (j : ℕ) (u : ℝ) :
    (∫ w : ℝ, realSign (w + u) * normHermite j w ∂(gaussianReal 0 1)) =
      condHermiteProfile j u := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  rcases j with _ | j
  · have hnorm0 : ∀ w : ℝ, normHermite 0 w = 1 := by simp [normHermite]
    simp_rw [hnorm0, mul_one]
    have hzero : (∫ w : ℝ, gaussianPDFReal 0 1 w * realSign w) = 0 := by
      have hneg : (∫ w : ℝ, gaussianPDFReal 0 1 (-w) * realSign (-w)) =
          ∫ w : ℝ, gaussianPDFReal 0 1 w * realSign w :=
        MeasureTheory.integral_neg_eq_self (fun w : ℝ => gaussianPDFReal 0 1 w * realSign w) volume
      have heven : ∀ w : ℝ,
          gaussianPDFReal 0 1 (-w) * realSign (-w) = -(gaussianPDFReal 0 1 w * realSign w) := by
        intro w
        have hp : gaussianPDFReal 0 1 (-w) = gaussianPDFReal 0 1 w := by simp [gaussianPDFReal]
        rw [hp, realSign_neg, mul_neg]
      simp_rw [heven] at hneg
      rw [integral_neg] at hneg
      linarith
    have hdiff := integral_realSign_add_sub_mul (g := gaussianPDFReal 0 1) u
    have hsub :
        (∫ w : ℝ, (realSign (w + u) - realSign w) * gaussianPDFReal 0 1 w) =
          (∫ w : ℝ, gaussianPDFReal 0 1 w * realSign (w + u)) -
            ∫ w : ℝ, gaussianPDFReal 0 1 w * realSign w := by
      have h1 : Integrable (fun w : ℝ => gaussianPDFReal 0 1 w * realSign (w + u)) := by
        simpa [mul_comm] using integrable_realSign_add_mul_pdf_eval u 1
      have h2 : Integrable (fun w : ℝ => gaussianPDFReal 0 1 w * realSign w) := by
        simpa [mul_comm] using integrable_realSign_add_mul_pdf_eval 0 1
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
    rw [hsub, hzero, sub_zero] at hdiff
    rw [hdiff]
    dsimp [condHermiteProfile]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (f := gaussianPDFReal 0 1) (a := -u) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp [gaussianPDFReal]
  · let F : ℝ → ℝ := fun y => -(gaussianPDFReal 0 1 y * (realHermite j).eval y)
    let g : ℝ → ℝ := fun y => gaussianPDFReal 0 1 y * (realHermite (j + 1)).eval y
    have hstep : ∀ v : ℝ,
        (∫ w : ℝ, realSign (w + v) * g w) - (∫ w : ℝ, realSign w * g w) =
          2 * (F 0 - F (-v)) := by
      intro v
      have hd := integral_realSign_add_sub_mul (g := g) v
      have hsub :
          (∫ w : ℝ, (realSign (w + v) - realSign w) * g w) =
            (∫ w : ℝ, realSign (w + v) * g w) - ∫ w : ℝ, realSign w * g w := by
        have h1 : Integrable (fun w : ℝ => realSign (w + v) * g w) :=
          integrable_realSign_add_mul_pdf_eval v (realHermite (j + 1))
        have h2 : Integrable (fun w : ℝ => realSign w * g w) := by
          simpa [add_zero] using integrable_realSign_add_mul_pdf_eval 0 (realHermite (j + 1))
        rw [← integral_sub h1 h2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => by dsimp [g]; ring)
      have hftc : (∫ w in (-v)..(0 : ℝ), g w) = F 0 - F (-v) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hasDerivAt_neg_gaussianPDFReal_mul_realHermite j x)
          (integrable_eval_mul_gaussianPDFReal (realHermite (j + 1))).intervalIntegrable
      rw [← hsub, hd, hftc]
    have htot_g : (∫ w : ℝ, g w) = 0 := by
      have h0 := integral_of_hasDerivAt_of_tendsto
        (hasDerivAt_neg_gaussianPDFReal_mul_realHermite j)
        (integrable_eval_mul_gaussianPDFReal (realHermite (j + 1)))
        (tendsto_neg_gaussianPDFReal_mul_eval_atBot (realHermite j))
        (tendsto_neg_gaussianPDFReal_mul_eval_atTop (realHermite j))
      simpa using h0
    have htend_lhs :
        Tendsto (fun n : ℕ => ∫ w : ℝ, realSign (w + (n : ℝ)) * g w) atTop (nhds 0) := by
      rw [← htot_g]
      refine tendsto_integral_of_dominated_convergence (fun w => |g w|)
        (fun n => (integrable_realSign_add_mul_pdf_eval (n : ℝ) (realHermite (j + 1))).aestronglyMeasurable)
        (integrable_eval_mul_gaussianPDFReal (realHermite (j + 1))).norm
        (fun n => Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_realSign_le_one _))
        (Filter.Eventually.of_forall fun w => ?_)
      refine tendsto_nhds_of_eventually_eq ?_
      rcases exists_nat_gt (-w) with ⟨N₀, hN₀⟩
      refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
      have hpos : 0 < w + (n : ℝ) := by
        have : (-w : ℝ) < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
        linarith
      have hs : realSign (w + (n : ℝ)) = 1 := by rw [realSign, ite_eq_left hpos]
      rw [hs, one_mul]
    have htend_diff :
        Tendsto (fun n : ℕ =>
          (∫ w : ℝ, realSign (w + (n : ℝ)) * g w) - ∫ w : ℝ, realSign w * g w)
          atTop (nhds (0 - ∫ w : ℝ, realSign w * g w)) :=
      htend_lhs.sub tendsto_const_nhds
    have htend_rhs :
        Tendsto (fun n : ℕ => 2 * (F 0 - F (-(n : ℝ)))) atTop (nhds (2 * (F 0 - 0))) := by
      have hF_bot : Tendsto (fun n : ℕ => F (-(n : ℝ))) atTop (nhds 0) :=
        (tendsto_neg_gaussianPDFReal_mul_eval_atBot (realHermite j)).comp
          (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hF_bot)
    simp_rw [hstep] at htend_diff
    have hbase_eq : (0 - ∫ w : ℝ, realSign w * g w) = 2 * (F 0 - 0) :=
      tendsto_nhds_unique htend_diff htend_rhs
    have hval_g : (∫ w : ℝ, realSign (w + u) * g w) = -2 * F (-u) := by
      have hu := hstep u
      linarith
    have hrew :
        (∫ w : ℝ, gaussianPDFReal 0 1 w * (realSign (w + u) * normHermite (j + 1) w)) =
          (1 / √(((j + 1).factorial : ℝ))) * ∫ w : ℝ, realSign (w + u) * g w := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp [g, normHermite]
      ring
    rw [hrew, hval_g]
    dsimp [F, condHermiteProfile, normHermite]
    have hpdf_even : gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u := by
      simp [gaussianPDFReal]
    rw [hpdf_even, eval_realHermite_neg]
    have hfac : (((j + 1).factorial : ℝ)) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hj_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    rw [hfac, Real.sqrt_mul (le_of_lt hj1_pos)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hj_pos), ne_of_gt (Real.sqrt_pos.mpr hj1_pos)]

/-! ## Closed-Form Orthonormal Hermite Transform of Gaussian Plane Waves -/

private lemma integral_cexp_gaussianReal (α : ℝ) :
    (∫ x : ℝ, Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I) ∂(gaussianReal 0 1)) =
      Complex.exp (-((α : ℂ) ^ 2) / 2) := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) α
  rw [MeasureTheory.charFun_apply_real] at hcf
  rw [hcf]
  congr 1
  simp
  ring

private lemma integral_realHermite_mul_cexp (α : ℝ) :
    ∀ k : ℕ,
      (∫ x : ℝ, (((realHermite k).eval x : ℝ) : ℂ) * Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)
        ∂(gaussianReal 0 1)) =
      ((α : ℂ) * Complex.I) ^ k * Complex.exp (-((α : ℂ) ^ 2) / 2)
  | 0 => by
      simp
      exact integral_cexp_gaussianReal α
  | k + 1 => by
      have ih := integral_realHermite_mul_cexp α k
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at ih ⊢
      simp only [Complex.real_smul] at ih ⊢
      let G : ℝ → ℂ := fun y =>
        ((-(gaussianPDFReal 0 1 y * (realHermite k).eval y) : ℝ) : ℂ) *
          Complex.exp ((α : ℂ) * (y : ℂ) * Complex.I)
      have hderiv : ∀ x : ℝ,
          HasDerivAt G
            (((gaussianPDFReal 0 1 x : ℂ) *
                ((((realHermite (k + 1)).eval x : ℝ) : ℂ) *
                  Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I))) -
              (((α : ℂ) * Complex.I) *
                ((gaussianPDFReal 0 1 x : ℂ) *
                  ((((realHermite k).eval x : ℝ) : ℂ) *
                    Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I))))) x := by
        intro x
        have h1 : HasDerivAt
            (fun y : ℝ => ((-(gaussianPDFReal 0 1 y * (realHermite k).eval y) : ℝ) : ℂ))
            (((gaussianPDFReal 0 1 x * (realHermite (k + 1)).eval x : ℝ) : ℂ)) x :=
          (hasDerivAt_neg_gaussianPDFReal_mul_realHermite k x).ofReal_comp
        have h2 : HasDerivAt (fun y : ℝ => Complex.exp ((α : ℂ) * (y : ℂ) * Complex.I))
            (Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I) * ((α : ℂ) * Complex.I)) x := by
          have lin : HasDerivAt (fun y : ℝ => (α : ℂ) * (y : ℂ) * Complex.I)
              ((α : ℂ) * Complex.I) x := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              (((hasDerivAt_id x).ofReal_comp.const_mul (α : ℂ)).mul_const Complex.I)
          exact lin.cexp
        convert h1.mul h2 using 1
        push_cast
        ring
      have hint_term : ∀ m : ℕ, Integrable
          (fun x : ℝ =>
            (gaussianPDFReal 0 1 x : ℂ) *
              ((((realHermite m).eval x : ℝ) : ℂ) *
                Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I))) := by
        intro m
        refine (integrable_eval_mul_gaussianPDFReal (realHermite m)).norm.mono'
          (((Complex.continuous_ofReal.comp continuous_gaussianPDFReal_std).mul
            ((Complex.continuous_ofReal.comp (realHermite m).continuous).mul
              (Complex.continuous_exp.comp
                (((continuous_const.mul Complex.continuous_ofReal).mul
                  continuous_const))))).measurable.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ?_)
        have hexp_norm : ‖Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
          have harg : (α : ℂ) * (x : ℂ) * Complex.I = ((α * x : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, hexp_norm, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have htend_top : Tendsto G atTop (nhds 0) := by
        refine squeeze_zero_norm (fun x => ?_)
          ((tendsto_neg_gaussianPDFReal_mul_eval_atTop (realHermite k)).norm.trans (by simp))
        dsimp [G]
        have hexp_norm : ‖Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
          have harg : (α : ℂ) * (x : ℂ) * Complex.I = ((α * x : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have htend_bot : Tendsto G atBot (nhds 0) := by
        refine squeeze_zero_norm (fun x => ?_)
          ((tendsto_neg_gaussianPDFReal_mul_eval_atBot (realHermite k)).norm.trans (by simp))
        dsimp [G]
        have hexp_norm : ‖Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
          have harg : (α : ℂ) * (x : ℂ) * Complex.I = ((α * x : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hftc := integral_of_hasDerivAt_of_tendsto hderiv
        ((hint_term (k + 1)).sub ((hint_term k).const_mul ((α : ℂ) * Complex.I)))
        htend_bot htend_top
      simp only [sub_zero] at hftc
      rw [integral_sub (hint_term (k + 1)) ((hint_term k).const_mul _),
        integral_const_mul, sub_eq_zero] at hftc
      rw [hftc, ih, pow_succ']
      ring

/-- **Closed-Form Orthonormal Hermite Transform of a Gaussian Plane Wave**:
`∫ x, (normHermite k x : ℂ) * exp(i α x) ∂(gaussianReal 0 1) = ((i α)^k / √(k!)) * exp(-α² / 2)`. -/
theorem integral_normHermite_mul_cexp (α : ℝ) (k : ℕ) :
    (∫ x : ℝ, (normHermite k x : ℂ) * Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)
      ∂(gaussianReal 0 1)) =
    (((α : ℂ) * Complex.I) ^ k / (√(k.factorial : ℝ) : ℂ)) *
      Complex.exp (-((α : ℂ) ^ 2) / 2) := by
  have hrew :
      (fun x : ℝ => (normHermite k x : ℂ) * Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)) =
      fun x : ℝ => ((1 / (√(k.factorial : ℝ) : ℂ))) *
        ((((realHermite k).eval x : ℝ) : ℂ) * Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)) := by
    ext x
    unfold normHermite
    push_cast
    ring
  rw [hrew, integral_const_mul, integral_realHermite_mul_cexp]
  ring

/-! ## Auxiliary-Space Conditional Projection, Plane-Wave Factorization, and Bessel Bounds -/

/-- Standard `mAux`-dimensional auxiliary Gaussian product measure. -/
def auxStdGaussian (mAux : ℕ) : Measure (Fin mAux → ℝ) :=
  Measure.pi fun _ : Fin mAux => gaussianReal 0 (1 : ℝ≥0)

instance isProbabilityMeasure_auxStdGaussian (mAux : ℕ) :
    IsProbabilityMeasure (auxStdGaussian mAux) := by
  unfold auxStdGaussian
  infer_instance

/-- Orthonormal auxiliary Hermite product `∏_{r : Fin mAux} ψ_{β_r}(x_r)`. -/
def auxHermiteProd {mAux : ℕ} (β : Fin mAux → ℕ) (x : Fin mAux → ℝ) : ℝ :=
  ∏ r : Fin mAux, normHermite (β r) (x r)

@[fun_prop]
lemma measurable_auxHermiteProd {mAux : ℕ} (β : Fin mAux → ℕ) :
    Measurable (auxHermiteProd β) :=
  Finset.measurable_prod Finset.univ fun r _ =>
    (measurable_normHermite (β r)).comp (measurable_pi_apply r)

lemma memLp_auxHermiteProd {mAux : ℕ} (β : Fin mAux → ℕ) :
    MemLp (auxHermiteProd β) 2 (auxStdGaussian mAux) := by
  refine (memLp_two_iff_integrable_sq (measurable_auxHermiteProd β).aestronglyMeasurable).mpr ?_
  have heq : (fun x : Fin mAux → ℝ => auxHermiteProd β x ^ 2) =
      fun x => ∏ r : Fin mAux, (normHermite (β r) (x r) ^ 2) := by
    ext x; unfold auxHermiteProd; rw [Finset.prod_pow]
  rw [heq]
  unfold auxStdGaussian
  exact Integrable.fintype_prod fun r => (memLp_normHermite (β r)).integrable_sq

lemma integral_auxHermiteProd_mul {mAux : ℕ} (β₁ β₂ : Fin mAux → ℕ) :
    (∫ x, auxHermiteProd β₁ x * auxHermiteProd β₂ x ∂(auxStdGaussian mAux)) =
      if β₁ = β₂ then 1 else 0 := by
  have heq : (fun x : Fin mAux → ℝ => auxHermiteProd β₁ x * auxHermiteProd β₂ x) =
      fun x => ∏ r : Fin mAux, (normHermite (β₁ r) (x r) * normHermite (β₂ r) (x r)) := by
    ext x; unfold auxHermiteProd; rw [Finset.prod_mul_distrib]
  rw [heq]
  unfold auxStdGaussian
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun r (y : ℝ) => normHermite (β₁ r) y * normHermite (β₂ r) y)]
  simp_rw [integral_normHermite_mul_normHermite]
  by_cases h : β₁ = β₂
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [h, ite_eq_left rfl]
  · rw [ite_eq_right h]
    rcases Function.ne_iff.mp h with ⟨r₀, hr₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [ite_eq_right hr₀])

/-- **Fubini Reduction of `hermiteSignCoeff` to Auxiliary Gaussian Space**:
`hermiteSignCoeff Φ (j, β) = ∫ x, condHermiteProfile j (Φ x) * auxHermiteProd β x ∂(auxStdGaussian mAux)`. -/
theorem hermiteSignCoeff_eq_aux_integral {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (j : ℕ) (β : Fin mAux → ℕ) :
    hermiteSignCoeff Φ (j, β) =
      ∫ x, condHermiteProfile j (Φ x) * auxHermiteProd β x ∂(auxStdGaussian mAux) := by
  unfold hermiteSignCoeff
  have hint : Integrable
      (fun wx : ℝ × (Fin mAux → ℝ) => shiftedSign Φ wx * tensorHermite (j, β) wx)
      ((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian mAux)) := by
    change Integrable _ (multiStreamStdGaussian mAux)
    exact (memLp_shiftedSign hΦ).integrable_mul (memLp_tensorHermite (j, β))
  change (∫ wx, shiftedSign Φ wx * tensorHermite (j, β) wx
      ∂((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian mAux))) = _
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hfactor :
      (fun w : ℝ => shiftedSign Φ (w, x) * tensorHermite (j, β) (w, x)) =
      fun w : ℝ => (realSign (w + Φ x) * normHermite j w) * auxHermiteProd β x := by
    ext w
    dsimp [shiftedSign, tensorHermite, auxHermiteProd]
    ring
  rw [hfactor, integral_mul_const, integral_realSign_add_mul_normHermite]

/-- **Auxiliary-Space Plane-Wave Factorization**:
For any measurable `B : ℝ → ℝ` and frequency `ω ∈ ℝ`,
`∫ x, (auxHermiteProd β x : ℂ) * exp(i ω ∑_r B(x_r)) ∂(auxStdGaussian mAux)`
factors into `∏_r ∫ y, (normHermite (β r) y : ℂ) * exp(i ω B(y)) ∂(gaussianReal 0 1)`. -/
theorem integral_auxHermiteProd_mul_cexp_sum {mAux : ℕ} {B : ℝ → ℝ}
    (β : Fin mAux → ℕ) (ω : ℝ) :
    (∫ x, (auxHermiteProd β x : ℂ) *
        Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I)
      ∂(auxStdGaussian mAux)) =
    ∏ r : Fin mAux,
      (∫ y : ℝ, (normHermite (β r) y : ℂ) *
        Complex.exp ((ω : ℂ) * (B y : ℂ) * Complex.I) ∂(gaussianReal 0 1)) := by
  have heq :
      (fun x : Fin mAux → ℝ =>
        (auxHermiteProd β x : ℂ) *
          Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I)) =
      fun x : Fin mAux → ℝ =>
        ∏ r : Fin mAux,
          ((normHermite (β r) (x r) : ℂ) *
            Complex.exp ((ω : ℂ) * (B (x r) : ℂ) * Complex.I)) := by
    ext x
    unfold auxHermiteProd
    have hexp :
        Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I) =
          ∏ r : Fin mAux, Complex.exp ((ω : ℂ) * (B (x r) : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hexp, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [heq]
  unfold auxStdGaussian
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (fun r (y : ℝ) =>
      (normHermite (β r) y : ℂ) * Complex.exp ((ω : ℂ) * (B y : ℂ) * Complex.I))

/-- Elementary `L²` Bessel inequality on any measure space: for a finite family of `L²` functions
orthonormal under integration, `∑_{i ∈ S} (∫ Δ * φ_i)^2 ≤ ∫ Δ^2`. -/
theorem bessel_sum_sq_le_integral_sq {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {φ : ι → Ω → ℝ}
    (hφ_mem : ∀ i, MemLp (φ i) 2 μ)
    (hortho : ∀ i₁ i₂, (∫ ω, φ i₁ ω * φ i₂ ω ∂μ) = if i₁ = i₂ then 1 else 0)
    {Δ : Ω → ℝ} (hΔ_mem : MemLp Δ 2 μ) (S : Finset ι) :
    (∑ i ∈ S, (∫ ω, Δ ω * φ i ω ∂μ) ^ 2) ≤ ∫ ω, (Δ ω) ^ 2 ∂μ := by
  let c : ι → ℝ := fun i => ∫ ω, Δ ω * φ i ω ∂μ
  let proj : Ω → ℝ := fun ω => ∑ i ∈ S, c i * φ i ω
  have hproj_mem : MemLp proj 2 μ :=
    memLp_finsetSum S fun i _ => (hφ_mem i).const_mul (c i)
  have hdiff_mem : MemLp (fun ω => Δ ω - proj ω) 2 μ := hΔ_mem.sub hproj_mem
  have hnn : 0 ≤ ∫ ω, (Δ ω - proj ω) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  have hcross : (∫ ω, Δ ω * proj ω ∂μ) = ∑ i ∈ S, (c i) ^ 2 := by
    have heq : (fun ω => Δ ω * proj ω) = fun ω => ∑ i ∈ S, c i * (Δ ω * φ i ω) := by
      ext ω; dsimp [proj]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hint_i : ∀ i ∈ S, Integrable (fun ω => c i * (Δ ω * φ i ω)) μ := fun i _ =>
      (hΔ_mem.integrable_mul (hφ_mem i)).const_mul (c i)
    rw [heq, integral_finsetSum S hint_i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    dsimp [c]; ring
  have hproj_sq : (∫ ω, (proj ω) ^ 2 ∂μ) = ∑ i ∈ S, (c i) ^ 2 := by
    have heq : (fun ω => (proj ω) ^ 2) =
        fun ω => ∑ i₁ ∈ S, ∑ i₂ ∈ S, (c i₁ * c i₂) * (φ i₁ ω * φ i₂ ω) := by
      ext ω; dsimp [proj]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => by ring
    have hint_pair : ∀ i₁ i₂, Integrable (fun ω => (c i₁ * c i₂) * (φ i₁ ω * φ i₂ ω)) μ :=
      fun i₁ i₂ => ((hφ_mem i₁).integrable_mul (hφ_mem i₂)).const_mul (c i₁ * c i₂)
    rw [heq, integral_finsetSum S fun i₁ _ => integrable_finsetSum S fun i₂ _ => hint_pair i₁ i₂]
    refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
    rw [integral_finsetSum S fun i₂ _ => hint_pair i₁ i₂]
    simp_rw [integral_const_mul, hortho]
    rw [Finset.sum_eq_single i₁]
    · rw [ite_eq_left rfl, mul_one, sq]
    · intro i₂ _ hne; rw [ite_eq_right hne.symm, mul_zero]
    · intro hnot; exact False.elim (hnot hi₁)
  have hexp :
      (∫ ω, (Δ ω - proj ω) ^ 2 ∂μ) =
        (∫ ω, (Δ ω) ^ 2 ∂μ) - (2 * ∫ ω, Δ ω * proj ω ∂μ) + ∫ ω, (proj ω) ^ 2 ∂μ := by
    have h1 : Integrable (fun ω => (Δ ω) ^ 2) μ := hΔ_mem.integrable_sq
    have h2 : Integrable (fun ω => 2 * (Δ ω * proj ω)) μ :=
      (hΔ_mem.integrable_mul hproj_mem).const_mul 2
    have h12 : Integrable (fun ω => (Δ ω) ^ 2 - 2 * (Δ ω * proj ω)) μ := h1.sub h2
    have h3 : Integrable (fun ω => (proj ω) ^ 2) μ := hproj_mem.integrable_sq
    have hcongr : (fun ω => (Δ ω - proj ω) ^ 2) =
        fun ω => ((Δ ω) ^ 2 - 2 * (Δ ω * proj ω)) + (proj ω) ^ 2 := by
      ext ω; ring
    rw [hcongr, integral_add h12 h3, integral_sub h1 h2, integral_const_mul]
  rw [hexp, hcross, hproj_sq] at hnn
  dsimp [c] at hnn
  linarith

/-- **Auxiliary-Space Bessel Propagation Bound**:
If `Qtilde` uniformly approximates `x ↦ condHermiteProfile j (Φ x)` within `ε ≥ 0`, then over any
finite multi-index set `S`,
`∑_{β ∈ S} (hermiteSignCoeff Φ (j, β) - ∫ x, Qtilde x * auxHermiteProd β x)^2 ≤ ε^2`. -/
theorem sum_sq_hermiteSignCoeff_sub_le {mAux : ℕ} {Φ Qtilde : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hQ : Measurable Qtilde) (j : ℕ) {ε : ℝ}
    (hunif : ∀ x, |condHermiteProfile j (Φ x) - Qtilde x| ≤ ε)
    (S : Finset (Fin mAux → ℕ)) :
    (∑ β ∈ S,
      (hermiteSignCoeff Φ (j, β) -
        ∫ x, Qtilde x * auxHermiteProd β x ∂(auxStdGaussian mAux)) ^ 2) ≤ ε ^ 2 := by
  have hcond_meas : Measurable (condHermiteProfile j) := by
    rcases j with _ | j
    · have hcont : Continuous (fun u : ℝ => 2 * ∫ w in (0 : ℝ)..u, gaussianPDFReal 0 1 w) :=
        continuous_const.mul
          (intervalIntegral.continuous_primitive
            (fun a b => continuous_gaussianPDFReal_std.intervalIntegrable a b) 0)
      exact hcont.measurable
    · unfold condHermiteProfile
      exact ((measurable_const.mul continuous_gaussianPDFReal_std.measurable).mul
        (measurable_normHermite j))
  let Δ : (Fin mAux → ℝ) → ℝ := fun x => condHermiteProfile j (Φ x) - Qtilde x
  have hΔ_meas : Measurable Δ := (hcond_meas.comp hΦ).sub hQ
  have hΔ_mem : MemLp Δ 2 (auxStdGaussian mAux) :=
    MemLp.of_bound hΔ_meas.aestronglyMeasurable ε (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hunif x)
  have hQ_mem : MemLp Qtilde 2 (auxStdGaussian mAux) := by
    have hcond_bd : ∀ u : ℝ, |condHermiteProfile j u| ≤ 1 := by
      intro u
      rw [← integral_realSign_add_mul_normHermite]
      have hb := bessel_sum_sq_le_integral_sq memLp_normHermite integral_normHermite_mul_normHermite
        (MemLp.of_bound (measurable_realSign.comp (measurable_id.add_const u)).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs]; exact abs_realSign_le_one _))
        ({j} : Finset ℕ)
      rw [Finset.sum_singleton] at hb
      have h1 : (∫ w, (realSign (w + u)) ^ 2 ∂(gaussianReal 0 1)) ≤ 1 := by
        calc
          (∫ w, (realSign (w + u)) ^ 2 ∂(gaussianReal 0 1))
              ≤ ∫ _w, (1 : ℝ) ∂(gaussianReal 0 1) := by
                refine integral_mono_of_nonneg
                  (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                  (integrable_const 1)
                  (Filter.Eventually.of_forall fun w => ?_)
                change (realSign (w + u)) ^ 2 ≤ 1
                rw [← sq_abs (realSign (w + u))]
                simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_realSign_le_one (w + u)) 2
          _ = 1 := by simp
      have hsq : |∫ w, realSign (w + u) * normHermite j w ∂(gaussianReal 0 1)| ^ 2 ≤ 1 := by
        rw [sq_abs]; exact hb.trans h1
      simpa using Real.sqrt_le_one.mpr hsq
    refine MemLp.of_bound hQ.aestronglyMeasurable (1 + ε) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have htri : |Qtilde x| ≤ |condHermiteProfile j (Φ x)| + |condHermiteProfile j (Φ x) - Qtilde x| := by
      have : Qtilde x = condHermiteProfile j (Φ x) - (condHermiteProfile j (Φ x) - Qtilde x) := by ring
      conv_lhs => rw [this]
      exact abs_sub _ _
    linarith [hcond_bd (Φ x), hunif x]
  have hcond_mem : MemLp (fun x => condHermiteProfile j (Φ x)) 2 (auxStdGaussian mAux) := by
    have heq : (fun x => condHermiteProfile j (Φ x)) = Δ + Qtilde := by
      ext x; dsimp [Δ]; ring
    rw [heq]
    exact hΔ_mem.add hQ_mem
  have hsub_eq : ∀ β : Fin mAux → ℕ,
      hermiteSignCoeff Φ (j, β) - (∫ x, Qtilde x * auxHermiteProd β x ∂(auxStdGaussian mAux)) =
        ∫ x, Δ x * auxHermiteProd β x ∂(auxStdGaussian mAux) := by
    intro β
    have hi1 : Integrable (fun x => condHermiteProfile j (Φ x) * auxHermiteProd β x)
        (auxStdGaussian mAux) := hcond_mem.integrable_mul (memLp_auxHermiteProd β)
    have hi2 : Integrable (fun x => Qtilde x * auxHermiteProd β x)
        (auxStdGaussian mAux) := hQ_mem.integrable_mul (memLp_auxHermiteProd β)
    rw [hermiteSignCoeff_eq_aux_integral hΦ j β, ← integral_sub hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp [Δ]; ring)
  simp_rw [hsub_eq]
  refine (bessel_sum_sq_le_integral_sq memLp_auxHermiteProd integral_auxHermiteProd_mul
    hΔ_mem S).trans ?_
  calc
    (∫ x, (Δ x) ^ 2 ∂(auxStdGaussian mAux))
        ≤ ∫ _x, ε ^ 2 ∂(auxStdGaussian mAux) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (integrable_const (ε ^ 2)) (Filter.Eventually.of_forall fun x => ?_)
          change (Δ x) ^ 2 ≤ ε ^ 2
          rw [← sq_abs (Δ x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hunif x) 2
    _ = ε ^ 2 := by simp

/-- **1D Spatial Hermite Transform Complex Bessel Bound**:
If `E : ℝ → ℂ` uniformly approximates `F : ℝ → ℂ` (`‖F x‖ ≤ M`, `‖F x - E x‖ ≤ η`), then for any
finite degree set `S : Finset ℕ`,
`∑_{k ∈ S} ‖∫ x, (normHermite k x : ℂ) * F x ∂γ - ∫ x, (normHermite k x : ℂ) * E x ∂γ‖² ≤ η²`. -/
theorem sum_sq_normHermite_complex_sub_le {F E : ℝ → ℂ}
    (hF_meas : Measurable F) (hE_meas : Measurable E)
    {M η : ℝ}
    (hF_bd : ∀ x, ‖F x‖ ≤ M) (hunif : ∀ x, ‖F x - E x‖ ≤ η)
    (S : Finset ℕ) :
    (∑ k ∈ S,
      ‖(∫ x, (normHermite k x : ℂ) * F x ∂(gaussianReal 0 1)) -
        (∫ x, (normHermite k x : ℂ) * E x ∂(gaussianReal 0 1))‖ ^ 2) ≤ η ^ 2 := by
  let Δ : ℝ → ℂ := fun x => F x - E x
  let Δre : ℝ → ℝ := fun x => (Δ x).re
  let Δim : ℝ → ℝ := fun x => (Δ x).im
  have hΔ_meas : Measurable Δ := hF_meas.sub hE_meas
  have hΔre_mem : MemLp Δre 2 (gaussianReal 0 1) :=
    MemLp.of_bound (Complex.continuous_re.measurable.comp hΔ_meas).aestronglyMeasurable η
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm (Δ x)).trans (hunif x))
  have hΔim_mem : MemLp Δim 2 (gaussianReal 0 1) :=
    MemLp.of_bound (Complex.continuous_im.measurable.comp hΔ_meas).aestronglyMeasurable η
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm (Δ x)).trans (hunif x))
  have hF_mem : MemLp F 2 (gaussianReal 0 1) :=
    MemLp.of_bound hF_meas.aestronglyMeasurable M (Filter.Eventually.of_forall hF_bd)
  have hE_mem : MemLp E 2 (gaussianReal 0 1) := by
    have heq : E = F - Δ := by ext x; dsimp [Δ]; ring
    rw [heq]
    exact hF_mem.sub (MemLp.of_bound hΔ_meas.aestronglyMeasurable η
      (Filter.Eventually.of_forall hunif))
  have hpsi_c : ∀ k : ℕ, MemLp (fun x : ℝ => (normHermite k x : ℂ)) 2 (gaussianReal 0 1) := by
    intro k
    have hmeas_c : AEStronglyMeasurable (fun x : ℝ => (normHermite k x : ℂ)) (gaussianReal 0 1) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_normHermite k)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas_c).mpr ?_
    simpa [Complex.norm_real, sq_abs] using (memLp_normHermite k).integrable_sq
  have hterm : ∀ k : ℕ,
      ‖(∫ x, (normHermite k x : ℂ) * F x ∂(gaussianReal 0 1)) -
        (∫ x, (normHermite k x : ℂ) * E x ∂(gaussianReal 0 1))‖ ^ 2 =
      (∫ x, Δre x * normHermite k x ∂(gaussianReal 0 1)) ^ 2 +
        (∫ x, Δim x * normHermite k x ∂(gaussianReal 0 1)) ^ 2 := by
    intro k
    have hsub :
        (∫ x, (normHermite k x : ℂ) * F x ∂(gaussianReal 0 1)) -
          (∫ x, (normHermite k x : ℂ) * E x ∂(gaussianReal 0 1)) =
        ∫ x, (normHermite k x : ℂ) * Δ x ∂(gaussianReal 0 1) := by
      have hi1 : Integrable (fun x : ℝ => (normHermite k x : ℂ) * F x) (gaussianReal 0 1) :=
        (hpsi_c k).integrable_mul hF_mem
      have hi2 : Integrable (fun x : ℝ => (normHermite k x : ℂ) * E x) (gaussianReal 0 1) :=
        (hpsi_c k).integrable_mul hE_mem
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp [Δ]; ring)
    rw [hsub]
    let z : ℂ := ∫ x, (normHermite k x : ℂ) * Δ x ∂(gaussianReal 0 1)
    have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hΔ_mem_c : MemLp Δ 2 (gaussianReal 0 1) :=
      MemLp.of_bound hΔ_meas.aestronglyMeasurable η (Filter.Eventually.of_forall hunif)
    have hint_k : Integrable (fun x => (normHermite k x : ℂ) * Δ x) (gaussianReal 0 1) :=
      (hpsi_c k).integrable_mul hΔ_mem_c
    have hre : z.re = ∫ x, Δre x * normHermite k x ∂(gaussianReal 0 1) := by
      dsimp [z, Δre]
      have := Complex.reCLM.integral_comp_comm hint_k
      dsimp at this
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
    have him : z.im = ∫ x, Δim x * normHermite k x ∂(gaussianReal 0 1) := by
      dsimp [z, Δim]
      have := Complex.imCLM.integral_comp_comm hint_k
      dsimp at this
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
    rw [hz_sq, hre, him]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hb_re := bessel_sum_sq_le_integral_sq memLp_normHermite integral_normHermite_mul_normHermite
    hΔre_mem S
  have hb_im := bessel_sum_sq_le_integral_sq memLp_normHermite integral_normHermite_mul_normHermite
    hΔim_mem S
  have hsum_int :
      (∫ x, (Δre x) ^ 2 ∂(gaussianReal 0 1)) + (∫ x, (Δim x) ^ 2 ∂(gaussianReal 0 1)) ≤ η ^ 2 := by
    have hd_re : Integrable (fun x => (Δre x) ^ 2) (gaussianReal 0 1) := hΔre_mem.integrable_sq
    have hd_im : Integrable (fun x => (Δim x) ^ 2) (gaussianReal 0 1) := hΔim_mem.integrable_sq
    rw [← integral_add hd_re hd_im]
    calc
      (∫ x, ((Δre x) ^ 2 + (Δim x) ^ 2) ∂(gaussianReal 0 1))
          ≤ ∫ _x, η ^ 2 ∂(gaussianReal 0 1) := by
            refine integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
              (integrable_const (η ^ 2))
              (Filter.Eventually.of_forall fun x => ?_)
            change (Δre x) ^ 2 + (Δim x) ^ 2 ≤ η ^ 2
            have hnsq : (Δre x) ^ 2 + (Δim x) ^ 2 = ‖Δ x‖ ^ 2 := by
              dsimp [Δre, Δim]
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              ring
            rw [hnsq]
            exact pow_le_pow_left₀ (norm_nonneg _) (hunif x) 2
      _ = η ^ 2 := by simp
  linarith

end

end TruthMines.RealGrothendieckConstant
