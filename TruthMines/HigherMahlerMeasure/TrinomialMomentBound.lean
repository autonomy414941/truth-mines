import TruthMines.HigherMahlerMeasure.FejerRieszAndSchurDeflation
import TruthMines.HigherMahlerMeasure.SchurOuterAndParityWindow

/-!
# Padé-(4,4) Rational Log Minorant and Complete Settlement of Unbalanced Unit Trinomials

This module settles all unbalanced unit trinomials (`∑ (P₀.coeff j)^2 ≤ 3`, `1 ≤ k`,
`2 * k < P₀.natDegree`) in the subgolden window of Remark 17 of M. N. Lalín and K. Sinha,
*Higher Mahler measure for cyclotomic polynomials and Lehmer's question*, Ramanujan J. **26**
(2011), 257–294:

1. **Padé-(4,4) rational minorant of `(Real.log x)^2` (`padeLog4_sq_le_log_sq`)**: for every
   `0 < x`, the reciprocal rational approximation
   `R₄(x) = 5 (x^2 - 1)(5 x^2 + 32 x + 5) / (6 (x^4 + 16 x^3 + 36 x^2 + 16 x + 1))`
   satisfies `d/dx (log x - R₄(x)) = (x - 1)^8 / (x (x^4 + 16 x^3 + 36 x^2 + 16 x + 1)^2) ≥ 0`
   and `R₄(x⁻¹) = -R₄(x)`, yielding `(R₄(x))^2 ≤ (Real.log x)^2` across `(0, ∞)`.
2. **Global half-line SOS degree-5 polynomial minorant (`trinomialTestPoly_le_quarter_log_sq`,
   `sum_trinomialTestCoeff_mul_pow_norm_coeff_sq_le_higherMahlerMeasure_two`)**: via an explicit
   half-line sum-of-squares decomposition `1000^2 * P₁₃(x) = A(x)^2 + x * B(x)^2 + R(x)` with all
   14 coefficients of `R` strictly positive, the degree-5 polynomial
   `Q₅(x) = (-1318913 x + 1466030 x^2 - 313988 x^3 + 30890 x^4 - 1171 x^5) / 10^7` satisfies
   `Q₅(x) ≤ ((1 / 2) * Real.log x)^2` for **all** `0 ≤ x` (including `x = 0`). Integrating over the
   unit circle bounds `higherMahlerMeasure 2 p` below by the weighted sum of `L^2` coefficient
   energies of `p, p^2, p^3, p^4, p^5`.
3. **Complete settlement of all unbalanced unit trinomials and reduction to `4 ≤ ‖P₀‖₂²`
   (`intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_trinomial`,
   `intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_sum_sq_coeff_le_three`,
   `intHigherMahlerMeasure_two_of_subgolden_four_le_sum_sq`)**: across all degrees `d ≥ 3`, all
   `1 ≤ k` with `2 * k < d`, and all endpoint/interior signs `c₀, c_k, c_d ∈ {-1, 1}`, every
   trinomial `C c₀ + C c_k * X^k + C c_d * X^d` either satisfies `d = 3 * k` (reducing via
   `intHigherMahlerMeasure_comp_X_pow` and sign symmetries to `X^3 + X + 1` or `X^3 - X - 1`) or
   takes one of 7 exact integer `L^2`-moment vectors on `(P₀^m)_{m=1}^5`, all scoring strictly
   above `309 / 1000 > intHigherMahlerMeasure 2 (X^2 - X - 1)`. Consequently, the remaining
   subgolden unbalanced obligation is reduced exclusively to polynomials with `4 ≤ ∑ (P₀.coeff j)^2`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset MeasureTheory

/-! ## Section 1: Padé-(4,4) rational log minorant and global half-line SOS degree-5 bound -/

/-- Numerator `5 (x^2 - 1)(5 x^2 + 32 x + 5)` of the Padé-(4,4) approximation to `Real.log x`. -/
def padeLog4Num (x : ℝ) : ℝ :=
  5 * (x ^ 2 - 1) * (5 * x ^ 2 + 32 * x + 5)

/-- Core positive quartic `x^4 + 16 x^3 + 36 x^2 + 16 x + 1` in the denominator of `padeLog4`. -/
def padeLog4Quartic (x : ℝ) : ℝ :=
  x ^ 4 + 16 * x ^ 3 + 36 * x ^ 2 + 16 * x + 1

/-- Denominator `6 (x^4 + 16 x^3 + 36 x^2 + 16 x + 1)` of the Padé-(4,4) approximation. -/
def padeLog4Den (x : ℝ) : ℝ :=
  6 * padeLog4Quartic x

/-- Padé-(4,4) rational approximation `R₄(x)` to `Real.log x` around `x = 1`. -/
noncomputable def padeLog4 (x : ℝ) : ℝ :=
  padeLog4Num x / padeLog4Den x

lemma padeLog4Quartic_pos {x : ℝ} (hx : 0 ≤ x) : 0 < padeLog4Quartic x := by
  dsimp [padeLog4Quartic]
  positivity

lemma padeLog4Den_pos {x : ℝ} (hx : 0 ≤ x) : 0 < padeLog4Den x := by
  dsimp [padeLog4Den]
  linarith [padeLog4Quartic_pos hx]

lemma hasDerivAt_log_sub_padeLog4 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log t - padeLog4 t)
      ((x - 1) ^ 8 / (x * (padeLog4Quartic x) ^ 2)) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hnum : HasDerivAt padeLog4Num (100 * x ^ 3 + 480 * x ^ 2 - 160) x := by
    have h1 : padeLog4Num = fun t : ℝ ↦ 25 * t ^ 4 + 160 * t ^ 3 - 160 * t - 25 := by
      ext t; dsimp [padeLog4Num]; ring
    rw [h1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 25 * t ^ 4) (25 * (4 * x ^ (4 - 1))) x :=
      (hasDerivAt_pow 4 x).const_mul 25
    have hd2 : HasDerivAt (fun t : ℝ ↦ 160 * t ^ 3) (160 * (3 * x ^ (3 - 1))) x :=
      (hasDerivAt_pow 3 x).const_mul 160
    have hd3 : HasDerivAt (fun t : ℝ ↦ 160 * t) (160 * 1) x :=
      (hasDerivAt_id x).const_mul 160
    have hd := ((hd1.add hd2).sub hd3).sub_const 25
    convert hd using 1
    norm_num; ring
  have hden : HasDerivAt padeLog4Den (24 * x ^ 3 + 288 * x ^ 2 + 432 * x + 96) x := by
    have h1 : padeLog4Den = fun t : ℝ ↦ 6 * t ^ 4 + 96 * t ^ 3 + 216 * t ^ 2 + 96 * t + 6 := by
      ext t; dsimp [padeLog4Den, padeLog4Quartic]; ring
    rw [h1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 4) (6 * (4 * x ^ (4 - 1))) x :=
      (hasDerivAt_pow 4 x).const_mul 6
    have hd2 : HasDerivAt (fun t : ℝ ↦ 96 * t ^ 3) (96 * (3 * x ^ (3 - 1))) x :=
      (hasDerivAt_pow 3 x).const_mul 96
    have hd3 : HasDerivAt (fun t : ℝ ↦ 216 * t ^ 2) (216 * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul 216
    have hd4 : HasDerivAt (fun t : ℝ ↦ 96 * t) (96 * 1) x :=
      (hasDerivAt_id x).const_mul 96
    have hd := (((hd1.add hd2).add hd3).add hd4).add_const 6
    convert hd using 1
    norm_num; ring
  have hden_ne : padeLog4Den x ≠ 0 := (padeLog4Den_pos hx.le).ne'
  have hq_ne : padeLog4Quartic x ≠ 0 := (padeLog4Quartic_pos hx.le).ne'
  have hdiv : HasDerivAt padeLog4
      (((100 * x ^ 3 + 480 * x ^ 2 - 160) * padeLog4Den x -
        padeLog4Num x * (24 * x ^ 3 + 288 * x ^ 2 + 432 * x + 96)) / (padeLog4Den x) ^ 2) x :=
    hnum.div hden hden_ne
  have hsub := hlog.sub hdiv
  convert hsub using 1
  have hx_ne : x ≠ 0 := hx.ne'
  have hden_eq : padeLog4Den x = 6 * padeLog4Quartic x := rfl
  rw [hden_eq]
  field_simp [hx_ne, hq_ne]
  dsimp [padeLog4Num, padeLog4Quartic]
  ring

lemma padeLog4_le_log_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ padeLog4 x ∧ padeLog4 x ≤ Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hnonneg : 0 ≤ padeLog4 x := by
    dsimp [padeLog4, padeLog4Num]
    refine div_nonneg ?_ (padeLog4Den_pos hx_pos.le).le
    have hsq : 1 ≤ x ^ 2 := by nlinarith
    have hp : 0 ≤ 5 * x ^ 2 + 32 * x + 5 := by positivity
    nlinarith
  refine ⟨hnonneg, ?_⟩
  let f : ℝ → ℝ := fun t ↦ Real.log t - padeLog4 t
  let f' : ℝ → ℝ := fun t ↦ (t - 1) ^ 8 / (t * (padeLog4Quartic t) ^ 2)
  have huIcc : Set.uIcc (1 : ℝ) x = Set.Icc 1 x := Set.uIcc_of_le hx
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt f (f' t) t := by
    rw [huIcc]
    intro t ht
    exact hasDerivAt_log_sub_padeLog4 (by linarith [ht.1])
  have hcont : ContinuousOn f' (Set.uIcc (1 : ℝ) x) := by
    rw [huIcc]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · dsimp [padeLog4Quartic]; fun_prop
    · intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      exact mul_ne_zero ht_pos.ne' (pow_ne_zero 2 (padeLog4Quartic_pos ht_pos.le).ne')
  have hint : IntervalIntegrable f' volume 1 x :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hf1 : f 1 = 0 := by
    dsimp [f, padeLog4, padeLog4Num]
    norm_num
  have h_int_nonneg : 0 ≤ ∫ t in (1 : ℝ)..x, f' t := by
    refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hq_pos : 0 < padeLog4Quartic t := padeLog4Quartic_pos ht_pos.le
    dsimp [f']
    positivity
  rw [hf1, sub_zero] at hftc
  dsimp [f] at hftc
  linarith

lemma padeLog4_inv {x : ℝ} (hx : 0 < x) :
    padeLog4 x⁻¹ = -padeLog4 x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hq_pos : 0 < padeLog4Quartic x := padeLog4Quartic_pos hx.le
  have hq_inv : 0 < padeLog4Quartic x⁻¹ := padeLog4Quartic_pos (inv_pos.mpr hx).le
  dsimp [padeLog4, padeLog4Num, padeLog4Den, padeLog4Quartic] at hq_pos hq_inv ⊢
  field_simp [hx_ne, hq_pos.ne', hq_inv.ne']
  ring

/-- **Padé-(4,4) square lower bound on `(Real.log x)^2`**: for every `0 < x`,
`(padeLog4 x)^2 ≤ (Real.log x)^2`. -/
theorem padeLog4_sq_le_log_sq {x : ℝ} (hx : 0 < x) :
    (padeLog4 x) ^ 2 ≤ (Real.log x) ^ 2 := by
  rcases le_total 1 x with h1x | hx1
  · obtain ⟨h0, hle⟩ := padeLog4_le_log_of_one_le h1x
    nlinarith
  · have h1_inv : 1 ≤ x⁻¹ := one_le_inv₀ hx |>.mpr hx1
    obtain ⟨h0, hle⟩ := padeLog4_le_log_of_one_le h1_inv
    rw [padeLog4_inv hx] at h0 hle
    rw [Real.log_inv] at hle
    nlinarith

/-- Exact integer numerator `-1318913 x + 1466030 x^2 - 313988 x^3 + 30890 x^4 - 1171 x^5`
of the degree-5 trinomial test minorant `trinomialTestPoly` (scaled by `10^7`). -/
def trinomialTestPolyNum (x : ℝ) : ℝ :=
  -1318913 * x + 1466030 * x ^ 2 - 313988 * x ^ 3 + 30890 * x ^ 4 - 1171 * x ^ 5

/-- Degree-5 test minorant `Q₅(x)` with `Q₅(0) = 0` and `Q₅(x) ≤ ((1 / 2) * Real.log x)^2`
for all `0 ≤ x`. -/
noncomputable def trinomialTestPoly (x : ℝ) : ℝ :=
  trinomialTestPolyNum x / 10000000

/-- Coefficients `a_1, ..., a_5` (indexed `0..4`) of `trinomialTestPolyNum`. -/
def trinomialTestIntCoeff : Fin 5 → ℤ
  | ⟨0, _⟩ => -1318913
  | ⟨1, _⟩ => 1466030
  | ⟨2, _⟩ => -313988
  | ⟨3, _⟩ => 30890
  | ⟨4, _⟩ => -1171

lemma trinomialTestPoly_eq_sum (x : ℝ) :
    trinomialTestPoly x =
      (∑ m : Fin 5, (trinomialTestIntCoeff m : ℝ) * x ^ (m.1 + 1)) / 10000000 := by
  rw [Fin.sum_univ_five]
  dsimp [trinomialTestPoly, trinomialTestPolyNum, trinomialTestIntCoeff]
  ring

/-- **Global half-line polynomial minorant below `(1 / 2 * padelog4 x)^2`**: for every `0 ≤ x`,
`trinomialTestPoly x ≤ (1 / 4) * (padeLog4 x)^2`. -/
theorem trinomialTestPoly_le_quarter_padeLog4_sq {x : ℝ} (hx : 0 ≤ x) :
    trinomialTestPoly x ≤ (1 / 4 : ℝ) * (padeLog4 x) ^ 2 := by
  have hden_pos : 0 < padeLog4Den x := padeLog4Den_pos hx
  have hden_ne : padeLog4Den x ≠ 0 := hden_pos.ne'
  let A : ℝ := -74343805 + 2108156202 * x - 4994308911 * x ^ 2 + 3792324610 * x ^ 3 -
    1109319746 * x ^ 4 + 130868242 * x ^ 5 - 5109646 * x ^ 6
  let B : ℝ := 626836208 - 3929073431 * x + 4912801249 * x ^ 2 - 2281099486 * x ^ 3 +
    434251074 * x ^ 4 - 30643050 * x ^ 5 + 410550 * x ^ 6
  let R : ℝ := 722998658121975 + 722998994237956 * x + 722996057821782 * x ^ 2 +
    361502958354799 * x ^ 3 + 144599250993393 * x ^ 4 + 36146516162707 * x ^ 5 +
    7232122729476 * x ^ 6 + 1447009311080 * x ^ 7 + 286047942160 * x ^ 8 +
    61361537208 * x ^ 9 + 9084315604 * x ^ 10 + 2532360764 * x ^ 11 +
    334109684 * x ^ 12 + 72697500 * x ^ 13
  have hsos_id :
      (1000 : ℝ) ^ 2 * (10000000 * (padeLog4Num x) ^ 2 -
        4 * (padeLog4Den x) ^ 2 * trinomialTestPolyNum x) =
        A ^ 2 + x * B ^ 2 + R := by
    dsimp [padeLog4Num, padeLog4Den, padeLog4Quartic, trinomialTestPolyNum, A, B, R]
    ring
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hrhs_nonneg : 0 ≤ A ^ 2 + x * B ^ 2 + R := by positivity
  have hp13_nonneg :
      0 ≤ 10000000 * (padeLog4Num x) ^ 2 - 4 * (padeLog4Den x) ^ 2 * trinomialTestPolyNum x := by
    nlinarith [hsos_id, hrhs_nonneg]
  dsimp [trinomialTestPoly, padeLog4]
  rw [div_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 10000000)]
  have hdiv_pos : (0 : ℝ) < 4 * (padeLog4Den x) ^ 2 := by positivity
  have hrew : (1 / 4 : ℝ) * ((padeLog4Num x) ^ 2 / (padeLog4Den x) ^ 2) * 10000000 =
      (10000000 * (padeLog4Num x) ^ 2) / (4 * (padeLog4Den x) ^ 2) := by
    field_simp [hden_ne]
  rw [hrew, le_div_iff₀ hdiv_pos]
  linarith

/-- **Global half-line minorant below `((1 / 2) * Real.log x)^2`**: for every `0 ≤ x`
(including `x = 0`, where `Real.log 0 = 0` and `trinomialTestPoly 0 = 0`),
`trinomialTestPoly x ≤ ((1 / 2 : ℝ) * Real.log x)^2`. -/
theorem trinomialTestPoly_le_quarter_log_sq {x : ℝ} (hx : 0 ≤ x) :
    trinomialTestPoly x ≤ ((1 / 2 : ℝ) * Real.log x) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [trinomialTestPoly, trinomialTestPolyNum]
  · calc
      trinomialTestPoly x
        ≤ (1 / 4 : ℝ) * (padeLog4 x) ^ 2 := trinomialTestPoly_le_quarter_padeLog4_sq hx
      _ ≤ (1 / 4 : ℝ) * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_left (padeLog4_sq_le_log_sq hx_pos) (by norm_num)
      _ = ((1 / 2 : ℝ) * Real.log x) ^ 2 := by ring

/-- Pointwise unit-circle bound `trinomialTestPoly (‖p.eval z‖^2) ≤ (Real.log ‖p.eval z‖)^2`
for every complex polynomial `p : ℂ[X]` and every `z : ℂ` (including zeros of `p`). -/
lemma trinomialTestPoly_norm_sq_le_log_norm_sq (p : ℂ[X]) (z : ℂ) :
    trinomialTestPoly (‖p.eval z‖ ^ 2) ≤ (Real.log ‖p.eval z‖) ^ 2 := by
  by_cases hz : p.eval z = 0
  · simp [hz, trinomialTestPoly, trinomialTestPolyNum]
  · have hpos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr hz
    have hlog_sq : ((1 / 2 : ℝ) * Real.log (‖p.eval z‖ ^ 2)) ^ 2 = (Real.log ‖p.eval z‖) ^ 2 := by
      rw [Real.log_pow]; push_cast; ring
    rw [← hlog_sq]
    exact trinomialTestPoly_le_quarter_log_sq (sq_nonneg _)

/-- **Universal 5-moment `L^2` coefficient lower bound on `higherMahlerMeasure 2 p`**:
for every complex polynomial `p : ℂ[X]` with `p.natDegree ≤ d`,
`(∑ m : Fin 5, trinomialTestIntCoeff m * ∑ j ∈ range ((m + 1) * d + 1), ‖(p^(m + 1)).coeff j‖^2) / 10^7
  ≤ higherMahlerMeasure 2 p`. -/
theorem sum_trinomialTestCoeff_mul_pow_norm_coeff_sq_le_higherMahlerMeasure_two
    {d : ℕ} (p : ℂ[X]) (hdeg : p.natDegree ≤ d) :
    (∑ m : Fin 5,
        (trinomialTestIntCoeff m : ℝ) *
          (∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ‖(p ^ (m.1 + 1)).coeff j‖ ^ 2)) / 10000000 ≤
      higherMahlerMeasure 2 p := by
  have hcont_test : Continuous (fun θ : ℝ ↦ trinomialTestPoly (‖p.eval (circleMap 0 1 θ)‖ ^ 2)) := by
    dsimp [trinomialTestPoly, trinomialTestPolyNum]
    have hp_cont : Continuous (fun θ : ℝ ↦ p.eval (circleMap 0 1 θ)) :=
      p.continuous.comp (continuous_circleMap 0 1)
    have hnorm_cont : Continuous (fun θ : ℝ ↦ ‖p.eval (circleMap 0 1 θ)‖ ^ 2) :=
      (continuous_norm.comp hp_cont).pow 2
    fun_prop
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ ↦ trinomialTestPoly (‖p.eval (circleMap 0 1 θ)‖ ^ 2)) volume 0 (2 * Real.pi) :=
    hcont_test.intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ ↦ (Real.log ‖p.eval (circleMap 0 1 θ)‖) ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_higherMahlerMeasure 2 p
  have hca_le : circleAverage (fun z ↦ trinomialTestPoly (‖p.eval z‖ ^ 2)) 0 1 ≤
      higherMahlerMeasure 2 p := by
    dsimp [higherMahlerMeasure]
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_lhs hint_rhs
      fun θ _ ↦ trinomialTestPoly_norm_sq_le_log_norm_sq p (circleMap 0 1 θ)
  refine le_trans ?_ hca_le
  have hpow_moment : ∀ m : Fin 5,
      circleAverage (fun z ↦ (‖p.eval z‖ ^ 2) ^ (m.1 + 1)) 0 1 =
        ∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ‖(p ^ (m.1 + 1)).coeff j‖ ^ 2 := by
    intro m
    have heq_fn : (fun z : ℂ ↦ (‖p.eval z‖ ^ 2) ^ (m.1 + 1)) =
        (fun z : ℂ ↦ ‖(p ^ (m.1 + 1)).eval z‖ ^ 2) := by
      ext z
      rw [Polynomial.eval_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm 2 (m.1 + 1)]
    rw [heq_fn]
    have hdeg_pow : (p ^ (m.1 + 1)).natDegree ≤ (m.1 + 1) * d :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (m.1 + 1) hdeg)
    exact circleAverage_norm_eval_sq_eq_sum_norm_coeff_sq hdeg_pow
  have hca_expand :
      circleAverage (fun z ↦ trinomialTestPoly (‖p.eval z‖ ^ 2)) 0 1 =
        (∑ m : Fin 5,
          (trinomialTestIntCoeff m : ℝ) *
            circleAverage (fun z ↦ (‖p.eval z‖ ^ 2) ^ (m.1 + 1)) 0 1) / 10000000 := by
    simp_rw [trinomialTestPoly_eq_sum, Real.circleAverage_def, smul_eq_mul]
    have hp_cont : Continuous (fun θ : ℝ ↦ p.eval (circleMap 0 1 θ)) :=
      p.continuous.comp (continuous_circleMap 0 1)
    have hsq_cont : Continuous (fun θ : ℝ ↦ ‖p.eval (circleMap 0 1 θ)‖ ^ 2) :=
      (continuous_norm.comp hp_cont).pow 2
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum fun m _ ↦
        (continuous_const.mul (hsq_cont.pow (m.1 + 1))).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 2
    ext m
    ring
  rw [hca_expand]
  simp_rw [hpow_moment]
  exact le_rfl

/-- **Integer polynomial 5-moment `L^2` coefficient lower bound on `intHigherMahlerMeasure 2 P`**:
for every integer polynomial `P : ℤ[X]` with `P.natDegree ≤ d`,
`((∑ m : Fin 5, trinomialTestIntCoeff m * ∑ j ∈ range ((m + 1) * d + 1), ((P^(m + 1)).coeff j)^2 : ℤ) : ℝ)
  / 10^7 ≤ intHigherMahlerMeasure 2 P`. -/
theorem sum_trinomialTestCoeff_mul_pow_coeff_sq_le_intHigherMahlerMeasure_two
    {d : ℕ} (P : ℤ[X]) (hdeg : P.natDegree ≤ d) :
    (((∑ m : Fin 5,
        trinomialTestIntCoeff m *
          (∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ((P ^ (m.1 + 1)).coeff j) ^ 2)) : ℤ) : ℝ) /
        10000000 ≤
      intHigherMahlerMeasure 2 P := by
  dsimp [intHigherMahlerMeasure]
  let p : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hp_deg : p.natDegree ≤ d :=
    (P.natDegree_map_eq_of_injective Int.cast_injective).le.trans hdeg
  have hle := sum_trinomialTestCoeff_mul_pow_norm_coeff_sq_le_higherMahlerMeasure_two p hp_deg
  convert hle using 2
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow_map : p ^ (m.1 + 1) = (P ^ (m.1 + 1)).map (Int.castRingHom ℂ) := by
    dsimp [p]; rw [Polynomial.map_pow]
  rw [hpow_map, Polynomial.coeff_map]
  change (((P ^ (m.1 + 1)).coeff j : ℝ) ^ 2) = ‖(((P ^ (m.1 + 1)).coeff j : ℤ) : ℂ)‖ ^ 2
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ## Section 2: Exact `L^2` moments of powers of trinomials and settlement of all trinomials -/

/-- General `L^2` coefficient-energy identity for any integer polynomial expressed as a finite sum
of monomials `∑ a ∈ S, C (w a) * X ^ (e a)` with exponents `e a ≤ D`. -/
lemma sum_sq_coeff_finset_C_mul_X_pow {α : Type*} [DecidableEq α] (S : Finset α)
    (w : α → ℤ) (e : α → ℕ) {D : ℕ} (he : ∀ a ∈ S, e a ≤ D) :
    (∑ j ∈ Finset.range (D + 1),
        ((∑ a ∈ S, (C (w a) * X ^ (e a) : ℤ[X])).coeff j) ^ 2) =
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, if e a₁ = e a₂ then w a₁ * w a₂ else 0 := by
  have hcoeff : ∀ j : ℕ,
      (∑ a ∈ S, (C (w a) * X ^ (e a) : ℤ[X])).coeff j =
        ∑ a ∈ S, if j = e a then w a else 0 := by
    intro j
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
  simp_rw [hcoeff, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [Finset.sum_eq_single (e a₁)]
  · simp
  · intro j _ hje
    simp [hje]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (he a₁ ha₁))) hnot

/-- Index pairs `(i, a)` with `a ≤ i ≤ n` for the trinomial expansion of `(A + B + D)^n`. -/
def trinPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p ↦ p.2 ≤ p.1

/-- Multinomial weight of pair `(i, a) ∈ trinPairs n` in `(c₀ + c_k X^k + c_d X^d)^n`. -/
def trinWeight (n : ℕ) (c₀ c_k c_d : ℤ) (p : ℕ × ℕ) : ℤ :=
  c₀ ^ (p.1 - p.2) * c_k ^ p.2 * c_d ^ (n - p.1) *
    (Nat.choose p.1 p.2 : ℤ) * (Nat.choose n p.1 : ℤ)

lemma trinomial_pow_eq_sum_trinPairs (n : ℕ) (c₀ c_k c_d : ℤ) (k d : ℕ) :
    ((C c₀ + C c_k * X ^ k + C c_d * X ^ d : ℤ[X]) ^ n) =
      ∑ p ∈ trinPairs n,
        C (trinWeight n c₀ c_k c_d p) * X ^ (p.2 * k + (n - p.1) * d) := by
  rw [add_pow]
  have hinner : ∀ i ∈ Finset.range (n + 1),
      (C c₀ + C c_k * X ^ k : ℤ[X]) ^ i * (C c_d * X ^ d) ^ (n - i) * (Nat.choose n i : ℤ[X]) =
        ∑ a ∈ Finset.range (i + 1),
          C (trinWeight n c₀ c_k c_d (i, a)) * X ^ (a * k + (n - i) * d) := by
    intro i _
    rw [add_comm (C c₀) (C c_k * X ^ k), add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : (C c_k * X ^ k : ℤ[X]) ^ a = C (c_k ^ a) * X ^ (a * k) := by
      rw [mul_pow, ← map_pow C, ← pow_mul, mul_comm k a]
    have h2 : (C c_d * X ^ d : ℤ[X]) ^ (n - i) = C (c_d ^ (n - i)) * X ^ ((n - i) * d) := by
      rw [mul_pow, ← map_pow C, ← pow_mul, mul_comm d (n - i)]
    have h3 : (C c₀ : ℤ[X]) ^ (i - a) = C (c₀ ^ (i - a)) := (map_pow C c₀ (i - a)).symm
    have h4 : (Nat.choose i a : ℤ[X]) = C ((Nat.choose i a : ℤ)) := by simp
    have h5 : (Nat.choose n i : ℤ[X]) = C ((Nat.choose n i : ℤ)) := by simp
    rw [h1, h2, h3, h4, h5]
    dsimp [trinWeight]
    simp only [map_mul]
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hsig :
      (∑ x ∈ Finset.range (n + 1),
        ∑ a ∈ Finset.range (x + 1),
          C (trinWeight n c₀ c_k c_d (x, a)) * (X : ℤ[X]) ^ (a * k + (n - x) * d)) =
      ∑ s ∈ (Finset.range (n + 1)).sigma (fun x ↦ Finset.range (x + 1)),
        C (trinWeight n c₀ c_k c_d (s.1, s.2)) * (X : ℤ[X]) ^ (s.2 * k + (n - s.1) * d) :=
    Finset.sum_sigma' (Finset.range (n + 1)) (fun x ↦ Finset.range (x + 1))
      (fun x a ↦ C (trinWeight n c₀ c_k c_d (x, a)) * (X : ℤ[X]) ^ (a * k + (n - x) * d))
  rw [hsig]
  refine Finset.sum_bij (fun s _ ↦ (s.1, s.2)) ?_ ?_ ?_ ?_
  · intro s hs
    rcases Finset.mem_sigma.mp hs with ⟨hi, ha⟩
    have hi' : s.1 < n + 1 := Finset.mem_range.mp hi
    have ha' : s.2 ≤ s.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi', Finset.mem_range.mpr (by omega)⟩, ha'⟩
  · intro s₁ _ s₂ _ heq
    rcases s₁ with ⟨i₁, a₁⟩
    rcases s₂ with ⟨i₂, a₂⟩
    cases heq
    rfl
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hle⟩
    rcases Finset.mem_product.mp hprod with ⟨hi, _⟩
    refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    rcases p with ⟨i, a⟩
    rfl
  · intros; rfl

lemma sum_sq_coeff_trinomial_pow (n : ℕ) (c₀ c_k c_d : ℤ) {k d : ℕ} (hkd : k ≤ d) :
    (∑ j ∈ Finset.range (n * d + 1),
        (((C c₀ + C c_k * X ^ k + C c_d * X ^ d : ℤ[X]) ^ n).coeff j) ^ 2) =
      ∑ p₁ ∈ trinPairs n, ∑ p₂ ∈ trinPairs n,
        if p₁.2 * k + (n - p₁.1) * d = p₂.2 * k + (n - p₂.1) * d then
          trinWeight n c₀ c_k c_d p₁ * trinWeight n c₀ c_k c_d p₂
        else 0 := by
  rw [trinomial_pow_eq_sum_trinPairs]
  refine sum_sq_coeff_finset_C_mul_X_pow (trinPairs n) (trinWeight n c₀ c_k c_d)
    (fun p ↦ p.2 * k + (n - p.1) * d) fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hprod, hle⟩
  rcases Finset.mem_product.mp hprod with ⟨hi, _⟩
  have hi_le : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : p.2 * k ≤ p.1 * d := Nat.mul_le_mul hle hkd
  have h2 : p.1 * d + (n - p.1) * d = n * d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hi_le]
  omega

/-- Decidable kernel evaluation of the 5-moment minorant for a given linear exponent map `L`. -/
def trinomialWeightedMomentByMap (c₀ c_k c_d : ℤ) (L : ℕ → ℕ × ℕ → ℕ) : ℤ :=
  ∑ m : Fin 5,
    trinomialTestIntCoeff m *
      (∑ p₁ ∈ trinPairs (m.1 + 1), ∑ p₂ ∈ trinPairs (m.1 + 1),
        if L (m.1 + 1) p₁ = L (m.1 + 1) p₂ then
          trinWeight (m.1 + 1) c₀ c_k c_d p₁ * trinWeight (m.1 + 1) c₀ c_k c_d p₂
        else 0)

/-- Generic-regime (no exponent collision) 5-moment minorant evaluation. -/
def trinomialWeightedMomentGeneric (c₀ c_k c_d : ℤ) : ℤ :=
  ∑ m : Fin 5,
    trinomialTestIntCoeff m *
      (∑ p₁ ∈ trinPairs (m.1 + 1), ∑ p₂ ∈ trinPairs (m.1 + 1),
        if p₁ = p₂ then
          trinWeight (m.1 + 1) c₀ c_k c_d p₁ * trinWeight (m.1 + 1) c₀ c_k c_d p₂
        else 0)

private lemma trinomial_moment_check_4k :
    ∀ c₀ ∈ ({-1, 1} : Finset ℤ), ∀ c_k ∈ ({-1, 1} : Finset ℤ), ∀ c_d ∈ ({-1, 1} : Finset ℤ),
      3098244 ≤ trinomialWeightedMomentByMap c₀ c_k c_d (fun n p ↦ p.2 + 4 * (n - p.1)) := by
  decide

private lemma trinomial_moment_check_5k :
    ∀ c₀ ∈ ({-1, 1} : Finset ℤ), ∀ c_k ∈ ({-1, 1} : Finset ℤ), ∀ c_d ∈ ({-1, 1} : Finset ℤ),
      3098244 ≤ trinomialWeightedMomentByMap c₀ c_k c_d (fun n p ↦ p.2 + 5 * (n - p.1)) := by
  decide

private lemma trinomial_moment_check_5k_div_2 :
    ∀ c₀ ∈ ({-1, 1} : Finset ℤ), ∀ c_k ∈ ({-1, 1} : Finset ℤ), ∀ c_d ∈ ({-1, 1} : Finset ℤ),
      3098244 ≤ trinomialWeightedMomentByMap c₀ c_k c_d (fun n p ↦ 2 * p.2 + 5 * (n - p.1)) := by
  decide

private lemma trinomial_moment_check_generic :
    ∀ c₀ ∈ ({-1, 1} : Finset ℤ), ∀ c_k ∈ ({-1, 1} : Finset ℤ), ∀ c_d ∈ ({-1, 1} : Finset ℤ),
      3098244 ≤ trinomialWeightedMomentGeneric c₀ c_k c_d := by
  decide

private lemma trinomial_moment_check_smyth_cubic :
    3269702 ≤ trinomialWeightedMomentByMap (-1) (-1) 1 (fun n p ↦ p.2 + 3 * (n - p.1)) := by
  decide

/-- Smyth's cubic `X^3 - X - 1 : ℤ[X]` satisfies
`intHigherMahlerMeasure 2 (X^2 - X - 1) < intHigherMahlerMeasure 2 (X^3 - X - 1)`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_sub_X_sub_one :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) <
      intHigherMahlerMeasure 2 (X ^ 3 - X - 1 : ℤ[X]) := by
  let P : ℤ[X] := C (-1 : ℤ) + C (-1 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 3
  have hP_eq : (X ^ 3 - X - 1 : ℤ[X]) = P := by
    dsimp [P]; simp; ring
  have hP_deg : P.natDegree ≤ 3 := by
    dsimp [P]
    compute_degree!
  have hbound := sum_trinomialTestCoeff_mul_pow_coeff_sq_le_intHigherMahlerMeasure_two P hP_deg
  have hsum_eq :
      (∑ m : Fin 5,
        trinomialTestIntCoeff m *
          (∑ j ∈ Finset.range ((m.1 + 1) * 3 + 1), ((P ^ (m.1 + 1)).coeff j) ^ 2)) =
        trinomialWeightedMomentByMap (-1) (-1) 1 (fun n p ↦ p.2 + 3 * (n - p.1)) := by
    dsimp [P, trinomialWeightedMomentByMap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sum_sq_coeff_trinomial_pow (m.1 + 1) (-1) (-1) 1 (by omega : 1 ≤ 3)]
    congr 1
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    have hiff : (p₁.2 * 1 + (m.1 + 1 - p₁.1) * 3 = p₂.2 * 1 + (m.1 + 1 - p₂.1) * 3) ↔
        (p₁.2 + 3 * (m.1 + 1 - p₁.1) = p₂.2 + 3 * (m.1 + 1 - p₂.1)) := by omega
    exact if_congr hiff rfl rfl
  rw [hsum_eq] at hbound
  have hge_int : (3269702 : ℝ) / 10000000 ≤ intHigherMahlerMeasure 2 P := by
    have h1 : (3269702 : ℝ) ≤
        ((trinomialWeightedMomentByMap (-1) (-1) 1 (fun n p ↦ p.2 + 3 * (n - p.1)) : ℤ) : ℝ) := by
      exact_mod_cast trinomial_moment_check_smyth_cubic
    linarith
  rw [hP_eq]
  exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational.trans
    ((by norm_num : (309 : ℝ) / 1000 < 3269702 / 10000000).trans_le hge_int)

/-- **Complete settlement of all unbalanced unit trinomials (`1 ≤ k`, `2 * k < d`)**:
for every `1 ≤ k`, `2 * k < d`, and `c₀, c_k, c_d : ℤ` with `|c₀| = 1`, `|c_k| = 1`, `|c_d| = 1`,
`intHigherMahlerMeasure 2 (X^2 - X - 1) < intHigherMahlerMeasure 2 (C c₀ + C c_k * X^k + C c_d * X^d)`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_trinomial
    {k d : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k < d)
    {c₀ c_k c_d : ℤ} (hc0 : |c₀| = 1) (hck : |c_k| = 1) (hcd : |c_d| = 1) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) <
      intHigherMahlerMeasure 2 (C c₀ + C c_k * X ^ k + C c_d * X ^ d : ℤ[X]) := by
  have hmem : ∀ z : ℤ, |z| = 1 → z ∈ ({-1, 1} : Finset ℤ) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hz with rfl | rfl <;> omega
  have hc0_mem := hmem c₀ hc0
  have hck_mem := hmem c_k hck
  have hcd_mem := hmem c_d hcd
  let P : ℤ[X] := C c₀ + C c_k * X ^ k + C c_d * X ^ d
  -- Case 1: `d = 3 * k`, reduce via `comp (X^k)` to degree 3 (`X^3 + X + 1` or `X^3 - X - 1`).
  by_cases hd3 : d = 3 * k
  · subst hd3
    let Q : ℤ[X] := C c₀ + C c_k * X + C c_d * X ^ 3
    have hcomp : P = Q.comp (X ^ k) := by
      dsimp [P, Q]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        Polynomial.X_pow_comp, ← pow_mul, mul_comm k 3]
    change intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P
    rw [hcomp, intHigherMahlerMeasure_comp_X_pow 2 Q hk1]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc0_mem hck_mem hcd_mem
    rcases hc0_mem with rfl | rfl <;> rcases hck_mem with rfl | rfl <;> rcases hcd_mem with rfl | rfl
    · -- `(-1, -1, -1)`: `-Q = X^3 + X + 1`
      rw [← intHigherMahlerMeasure_neg 2 Q]
      have hQ : -Q = X ^ 3 + X + 1 := by dsimp [Q]; simp; ring
      rw [hQ]; exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one
    · -- `(-1, -1, 1)`: `Q = X^3 - X - 1`
      have hQ : Q = X ^ 3 - X - 1 := by dsimp [Q]; simp; ring
      rw [hQ]; exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_sub_X_sub_one
    · -- `(-1, 1, -1)`: `Q.comp (-X) = X^3 - X - 1`
      rw [← intHigherMahlerMeasure_comp_neg_X 2 Q]
      have hQ : Q.comp (-X) = X ^ 3 - X - 1 := by
        dsimp [Q]; simp [Polynomial.add_comp]; ring
      rw [hQ]; exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_sub_X_sub_one
    · -- `(-1, 1, 1)`: `-(Q.comp (-X)) = X^3 + X + 1`
      rw [← intHigherMahlerMeasure_comp_neg_X 2 Q, ← intHigherMahlerMeasure_neg 2 (Q.comp (-X))]
      have hQ : -(Q.comp (-X)) = X ^ 3 + X + 1 := by
        dsimp [Q]; simp [Polynomial.add_comp]; ring
      rw [hQ]; exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one
    · -- `(1, -1, -1)`: `Q.comp (-X) = X^3 + X + 1`
      rw [← intHigherMahlerMeasure_comp_neg_X 2 Q]
      have hQ : Q.comp (-X) = X ^ 3 + X + 1 := by
        dsimp [Q]; simp [Polynomial.add_comp]; ring
      rw [hQ]; exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one
    · -- `(1, -1, 1)`: `-(Q.comp (-X)) = X^3 - X - 1`
      rw [← intHigherMahlerMeasure_comp_neg_X 2 Q, ← intHigherMahlerMeasure_neg 2 (Q.comp (-X))]
      have hQ : -(Q.comp (-X)) = X ^ 3 - X - 1 := by
        dsimp [Q]; simp [Polynomial.add_comp]; ring
      rw [hQ]; exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_sub_X_sub_one
    · -- `(1, 1, -1)`: `-Q = X^3 - X - 1`
      rw [← intHigherMahlerMeasure_neg 2 Q]
      have hQ : -Q = X ^ 3 - X - 1 := by dsimp [Q]; simp; ring
      rw [hQ]; exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_sub_X_sub_one
    · -- `(1, 1, 1)`: `Q = X^3 + X + 1`
      have hQ : Q = X ^ 3 + X + 1 := by dsimp [Q]; simp; ring
      rw [hQ]; exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one
  -- Remaining cases (`d ≠ 3 * k`): apply the universal 5-moment degree-5 minorant `Q₅`.
  have hP_deg : P.natDegree ≤ d := by
    dsimp [P]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · exact (Polynomial.natDegree_C_mul_X_pow_le c_k k).trans (by omega)
    · exact Polynomial.natDegree_C_mul_X_pow_le c_d d
  have hbound := sum_trinomialTestCoeff_mul_pow_coeff_sq_le_intHigherMahlerMeasure_two P hP_deg
  have hge_3098244 :
      (3098244 : ℤ) ≤
        ∑ m : Fin 5,
          trinomialTestIntCoeff m *
            (∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ((P ^ (m.1 + 1)).coeff j) ^ 2) := by
    by_cases hd4 : d = 4 * k
    · have heq :
          (∑ m : Fin 5, trinomialTestIntCoeff m *
            (∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ((P ^ (m.1 + 1)).coeff j) ^ 2)) =
            trinomialWeightedMomentByMap c₀ c_k c_d (fun n p ↦ p.2 + 4 * (n - p.1)) := by
        dsimp [P, trinomialWeightedMomentByMap]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sum_sq_coeff_trinomial_pow (m.1 + 1) c₀ c_k c_d (by omega : k ≤ d)]
        congr 1
        refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
        have hiff : (p₁.2 * k + (m.1 + 1 - p₁.1) * d = p₂.2 * k + (m.1 + 1 - p₂.1) * d) ↔
            (p₁.2 + 4 * (m.1 + 1 - p₁.1) = p₂.2 + 4 * (m.1 + 1 - p₂.1)) := by
          subst hd4
          have h1 : p₁.2 * k + (m.1 + 1 - p₁.1) * (4 * k) =
              (p₁.2 + 4 * (m.1 + 1 - p₁.1)) * k := by ring
          have h2 : p₂.2 * k + (m.1 + 1 - p₂.1) * (4 * k) =
              (p₂.2 + 4 * (m.1 + 1 - p₂.1)) * k := by ring
          rw [h1, h2]
          exact mul_right_cancel_iff_of_pos (by omega : 0 < k)
        exact if_congr hiff rfl rfl
      rw [heq]
      exact trinomial_moment_check_4k c₀ hc0_mem c_k hck_mem c_d hcd_mem
    by_cases hd5 : d = 5 * k
    · have heq :
          (∑ m : Fin 5, trinomialTestIntCoeff m *
            (∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ((P ^ (m.1 + 1)).coeff j) ^ 2)) =
            trinomialWeightedMomentByMap c₀ c_k c_d (fun n p ↦ p.2 + 5 * (n - p.1)) := by
        dsimp [P, trinomialWeightedMomentByMap]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sum_sq_coeff_trinomial_pow (m.1 + 1) c₀ c_k c_d (by omega : k ≤ d)]
        congr 1
        refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
        have hiff : (p₁.2 * k + (m.1 + 1 - p₁.1) * d = p₂.2 * k + (m.1 + 1 - p₂.1) * d) ↔
            (p₁.2 + 5 * (m.1 + 1 - p₁.1) = p₂.2 + 5 * (m.1 + 1 - p₂.1)) := by
          subst hd5
          have h1 : p₁.2 * k + (m.1 + 1 - p₁.1) * (5 * k) =
              (p₁.2 + 5 * (m.1 + 1 - p₁.1)) * k := by ring
          have h2 : p₂.2 * k + (m.1 + 1 - p₂.1) * (5 * k) =
              (p₂.2 + 5 * (m.1 + 1 - p₂.1)) * k := by ring
          rw [h1, h2]
          exact mul_right_cancel_iff_of_pos (by omega : 0 < k)
        exact if_congr hiff rfl rfl
      rw [heq]
      exact trinomial_moment_check_5k c₀ hc0_mem c_k hck_mem c_d hcd_mem
    by_cases hd52 : 2 * d = 5 * k
    · have heq :
          (∑ m : Fin 5, trinomialTestIntCoeff m *
            (∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ((P ^ (m.1 + 1)).coeff j) ^ 2)) =
            trinomialWeightedMomentByMap c₀ c_k c_d (fun n p ↦ 2 * p.2 + 5 * (n - p.1)) := by
        dsimp [P, trinomialWeightedMomentByMap]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sum_sq_coeff_trinomial_pow (m.1 + 1) c₀ c_k c_d (by omega : k ≤ d)]
        congr 1
        refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
        have hiff : (p₁.2 * k + (m.1 + 1 - p₁.1) * d = p₂.2 * k + (m.1 + 1 - p₂.1) * d) ↔
            (2 * p₁.2 + 5 * (m.1 + 1 - p₁.1) = 2 * p₂.2 + 5 * (m.1 + 1 - p₂.1)) := by
          have h1 : 2 * (p₁.2 * k + (m.1 + 1 - p₁.1) * d) =
              2 * p₁.2 * k + (m.1 + 1 - p₁.1) * (2 * d) := by ring
          have h2 : 2 * (p₂.2 * k + (m.1 + 1 - p₂.1) * d) =
              2 * p₂.2 * k + (m.1 + 1 - p₂.1) * (2 * d) := by ring
          constructor
          · intro he
            have he2 : 2 * (p₁.2 * k + (m.1 + 1 - p₁.1) * d) =
                2 * (p₂.2 * k + (m.1 + 1 - p₂.1) * d) := by rw [he]
            rw [h1, h2, hd52] at he2
            have he3 : (2 * p₁.2 + 5 * (m.1 + 1 - p₁.1)) * k =
                (2 * p₂.2 + 5 * (m.1 + 1 - p₂.1)) * k := by linarith
            exact (mul_right_cancel_iff_of_pos (by omega : 0 < k)).mp he3
          · intro he
            have he3 : (2 * p₁.2 + 5 * (m.1 + 1 - p₁.1)) * k =
                (2 * p₂.2 + 5 * (m.1 + 1 - p₂.1)) * k := by rw [he]
            have he2 : 2 * (p₁.2 * k + (m.1 + 1 - p₁.1) * d) =
                2 * (p₂.2 * k + (m.1 + 1 - p₂.1) * d) := by
              rw [h1, h2, hd52]; linarith
            omega
        exact if_congr hiff rfl rfl
      rw [heq]
      exact trinomial_moment_check_5k_div_2 c₀ hc0_mem c_k hck_mem c_d hcd_mem
    · -- Generic regime: no off-diagonal exponent collisions for total weight `≤ 5`.
      have heq :
          (∑ m : Fin 5, trinomialTestIntCoeff m *
            (∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ((P ^ (m.1 + 1)).coeff j) ^ 2)) =
            trinomialWeightedMomentGeneric c₀ c_k c_d := by
        dsimp [P, trinomialWeightedMomentGeneric]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm5 : m.1 + 1 ≤ 5 := by omega
        rw [sum_sq_coeff_trinomial_pow (m.1 + 1) c₀ c_k c_d (by omega : k ≤ d)]
        congr 1
        refine Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
        rcases Finset.mem_filter.mp hp₁ with ⟨hprod₁, hle₁⟩
        rcases Finset.mem_product.mp hprod₁ with ⟨hi₁, _⟩
        have hi₁_le : p₁.1 ≤ m.1 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
        rcases Finset.mem_filter.mp hp₂ with ⟨hprod₂, hle₂⟩
        rcases Finset.mem_product.mp hprod₂ with ⟨hi₂, _⟩
        have hi₂_le : p₂.1 ≤ m.1 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
        have hiff : (p₁.2 * k + (m.1 + 1 - p₁.1) * d = p₂.2 * k + (m.1 + 1 - p₂.1) * d) ↔
            p₁ = p₂ := by
          constructor
          · intro hcol
            set b₁ := m.1 + 1 - p₁.1
            set b₂ := m.1 + 1 - p₂.1
            have hab₁ : p₁.2 + b₁ ≤ 5 := by omega
            have hab₂ : p₂.2 + b₂ ≤ 5 := by omega
            have hb_eq : b₁ = b₂ := by
              by_contra hb_ne
              rcases lt_or_gt_of_ne hb_ne with hlt | hgt
              · have hdiff_d : (b₂ - b₁) * d = (p₁.2 - p₂.2) * k := by
                  have h1 : p₂.2 ≤ p₁.2 := by
                    by_contra hp_gt
                    have : p₁.2 * k + b₁ * d < p₂.2 * k + b₂ * d := by
                      have : b₁ * d < b₂ * d := Nat.mul_lt_mul_of_pos_right hlt (by omega)
                      have : p₁.2 * k < p₂.2 * k := Nat.mul_lt_mul_of_pos_right (by omega) hk1
                      omega
                    omega
                  zify [h1, hlt.le]
                  linarith [show (p₁.2 : ℤ) * k + b₁ * d = (p₂.2 : ℤ) * k + b₂ * d by
                    exact_mod_cast hcol]
                have hb_diff_le : b₂ - b₁ ≤ 2 := by
                  by_contra h3
                  have : 3 * d ≤ (b₂ - b₁) * d := Nat.mul_le_mul_right d (by omega)
                  have : 6 * k < 3 * d := by omega
                  have : (p₁.2 - p₂.2) * k ≤ 5 * k := Nat.mul_le_mul_right k (by omega)
                  omega
                rcases (show b₂ - b₁ = 1 ∨ b₂ - b₁ = 2 by omega) with h1 | h2
                · rw [h1, one_mul] at hdiff_d
                  have hcases : p₁.2 - p₂.2 = 3 ∨ p₁.2 - p₂.2 = 4 ∨ p₁.2 - p₂.2 = 5 := by
                    have : 2 * k < (p₁.2 - p₂.2) * k := by omega
                    have : 2 < p₁.2 - p₂.2 := (Nat.mul_lt_mul_right hk1).mp this
                    omega
                  rcases hcases with hc | hc | hc <;> rw [hc] at hdiff_d <;> omega
                · rw [h2] at hdiff_d
                  have : 4 * k < (p₁.2 - p₂.2) * k := by omega
                  have : 4 < p₁.2 - p₂.2 := (Nat.mul_lt_mul_right hk1).mp this
                  have hc5 : p₁.2 - p₂.2 = 5 := by omega
                  rw [hc5] at hdiff_d; omega
              · have hdiff_d : (b₁ - b₂) * d = (p₂.2 - p₁.2) * k := by
                  have h1 : p₁.2 ≤ p₂.2 := by
                    by_contra hp_gt
                    have : p₂.2 * k + b₂ * d < p₁.2 * k + b₁ * d := by
                      have : b₂ * d < b₁ * d := Nat.mul_lt_mul_of_pos_right hgt (by omega)
                      have : p₂.2 * k < p₁.2 * k := Nat.mul_lt_mul_of_pos_right (by omega) hk1
                      omega
                    omega
                  zify [h1, hgt.le]
                  linarith [show (p₁.2 : ℤ) * k + b₁ * d = (p₂.2 : ℤ) * k + b₂ * d by
                    exact_mod_cast hcol]
                have hb_diff_le : b₁ - b₂ ≤ 2 := by
                  by_contra h3
                  have : 3 * d ≤ (b₁ - b₂) * d := Nat.mul_le_mul_right d (by omega)
                  have : 6 * k < 3 * d := by omega
                  have : (p₂.2 - p₁.2) * k ≤ 5 * k := Nat.mul_le_mul_right k (by omega)
                  omega
                rcases (show b₁ - b₂ = 1 ∨ b₁ - b₂ = 2 by omega) with h1 | h2
                · rw [h1, one_mul] at hdiff_d
                  have hcases : p₂.2 - p₁.2 = 3 ∨ p₂.2 - p₁.2 = 4 ∨ p₂.2 - p₁.2 = 5 := by
                    have : 2 * k < (p₂.2 - p₁.2) * k := by omega
                    have : 2 < p₂.2 - p₁.2 := (Nat.mul_lt_mul_right hk1).mp this
                    omega
                  rcases hcases with hc | hc | hc <;> rw [hc] at hdiff_d <;> omega
                · rw [h2] at hdiff_d
                  have : 4 * k < (p₂.2 - p₁.2) * k := by omega
                  have : 4 < p₂.2 - p₁.2 := (Nat.mul_lt_mul_right hk1).mp this
                  have hc5 : p₂.2 - p₁.2 = 5 := by omega
                  rw [hc5] at hdiff_d; omega
            have ha_k : p₁.2 * k = p₂.2 * k := by
              change p₁.2 * k + b₁ * d = p₂.2 * k + b₂ * d at hcol
              rw [hb_eq] at hcol; omega
            have ha_eq : p₁.2 = p₂.2 := (mul_right_cancel_iff_of_pos (by omega : 0 < k)).mp ha_k
            have hp1_eq : p₁.1 = p₂.1 := by omega
            rcases p₁ with ⟨i₁, a₁⟩
            rcases p₂ with ⟨i₂, a₂⟩
            dsimp at hp1_eq ha_eq
            subst hp1_eq ha_eq
            rfl
          · rintro rfl; rfl
        by_cases h : p₁ = p₂
        · simp [h]
        · have h' : ¬ (p₁.2 * k + (m.1 + 1 - p₁.1) * d = p₂.2 * k + (m.1 + 1 - p₂.1) * d) :=
            fun hc ↦ h (hiff.mp hc)
          simp [h, h']
      rw [heq]
      exact trinomial_moment_check_generic c₀ hc0_mem c_k hck_mem c_d hcd_mem
  have hge_real : (3098244 : ℝ) / 10000000 ≤ intHigherMahlerMeasure 2 P := by
    have hcast : (3098244 : ℝ) ≤
        (((∑ m : Fin 5, trinomialTestIntCoeff m *
          (∑ j ∈ Finset.range ((m.1 + 1) * d + 1), ((P ^ (m.1 + 1)).coeff j) ^ 2)) : ℤ) : ℝ) := by
      exact_mod_cast hge_3098244
    linarith
  exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational.trans
    ((by norm_num : (309 : ℝ) / 1000 < 3098244 / 10000000).trans_le hge_real)

/-! ## Section 3: Classification of `∑ (P₀.coeff j)^2 ≤ 3` and reduction of Remark 17 to `4 ≤ ‖P₀‖₂²` -/

/-- Any integer polynomial `P₀ : ℤ[X]` of degree `d` with `|P₀.coeff 0| = |P₀.leadingCoeff| = 1`,
an interior nonzero coefficient `P₀.coeff r ≠ 0` (`1 ≤ r < d`), and
`∑ j ∈ Finset.range (d + 1), (P₀.coeff j)^2 ≤ 3` satisfies `|P₀.coeff r| = 1` and equals the exact
trinomial `C (P₀.coeff 0) + C (P₀.coeff r) * X ^ r + C P₀.leadingCoeff * X ^ d`. -/
lemma eq_trinomial_of_sum_sq_coeff_le_three {P₀ : ℤ[X]} {r : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hr1 : 1 ≤ r) (hrd : r < P₀.natDegree) (hcr_ne : P₀.coeff r ≠ 0)
    (hsum3 : ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j) ^ 2 ≤ 3) :
    |P₀.coeff r| = 1 ∧
      P₀ = C (P₀.coeff 0) + C (P₀.coeff r) * X ^ r + C P₀.leadingCoeff * X ^ P₀.natDegree := by
  set d := P₀.natDegree
  let S : Finset ℕ := {0, r, d}
  have hS_sub : S ⊆ Finset.range (d + 1) := by
    intro j hj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl | rfl | rfl <;> omega
  have h0_not : (0 : ℕ) ∉ ({r, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hr_not : r ∉ ({d} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hsum_S : ∑ j ∈ S, (P₀.coeff j) ^ 2 =
      (P₀.coeff 0) ^ 2 + (P₀.coeff r) ^ 2 + (P₀.coeff d) ^ 2 := by
    dsimp [S]
    rw [Finset.sum_insert h0_not, Finset.sum_insert hr_not, Finset.sum_singleton]
    ring
  have hsq0 : (P₀.coeff 0) ^ 2 = 1 := by rw [← sq_abs, hc0, one_pow]
  have hsqd : (P₀.coeff d) ^ 2 = 1 := by
    have hlc : P₀.coeff d = P₀.leadingCoeff := rfl
    rw [hlc, ← sq_abs, hcd, one_pow]
  have hcr_ge1 : 1 ≤ |P₀.coeff r| := Int.one_le_abs hcr_ne
  have hsqr_ge1 : 1 ≤ (P₀.coeff r) ^ 2 := by rw [← sq_abs]; nlinarith
  have hsplit :
      (∑ j ∈ Finset.range (d + 1) \ S, (P₀.coeff j) ^ 2) + ∑ j ∈ S, (P₀.coeff j) ^ 2 =
        ∑ j ∈ Finset.range (d + 1), (P₀.coeff j) ^ 2 :=
    Finset.sum_sdiff hS_sub
  have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.range (d + 1) \ S, (P₀.coeff j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqr_eq1 : (P₀.coeff r) ^ 2 = 1 := by omega
  have hcr_abs : |P₀.coeff r| = 1 := by
    rw [← sq_abs] at hsqr_eq1
    have hnn : 0 ≤ |P₀.coeff r| := abs_nonneg _
    nlinarith
  have hrest_zero : ∑ j ∈ Finset.range (d + 1) \ S, (P₀.coeff j) ^ 2 = 0 := by omega
  have hother_zero : ∀ j ∈ Finset.range (d + 1) \ S, P₀.coeff j = 0 := by
    intro j hj
    have hsq_zero : (P₀.coeff j) ^ 2 = 0 := by
      have hle : (P₀.coeff j) ^ 2 ≤ ∑ i ∈ Finset.range (d + 1) \ S, (P₀.coeff i) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hj
      nlinarith [sq_nonneg (P₀.coeff j)]
    exact sq_eq_zero_iff.mp hsq_zero
  refine ⟨hcr_abs, ?_⟩
  ext j
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  have hc0_j : (C (P₀.coeff 0) : ℤ[X]).coeff j = if j = 0 then P₀.coeff 0 else 0 := by
    rw [← mul_one (C (P₀.coeff 0)), ← pow_zero (X : ℤ[X]), Polynomial.coeff_C_mul_X_pow]
  rw [hc0_j]
  by_cases hj0 : j = 0
  · subst hj0
    have h1 : (0 : ℕ) ≠ r := by omega
    have h2 : (0 : ℕ) ≠ d := by omega
    simp [h1, h2]
  by_cases hjr : j = r
  · have h1 : r ≠ 0 := by omega
    have h2 : r ≠ d := by omega
    simp [hjr, h1, h2]
  by_cases hjd : j = d
  · have h1 : d ≠ 0 := by omega
    have h2 : d ≠ r := by omega
    simp [hjd, h1, h2]; rfl
  · simp only [hj0, hjr, hjd, ↓reduceIte, add_zero]
    by_cases hj_le : j ≤ d
    · refine hother_zero j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
      simp [S, hj0, hjr, hjd]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Every integer polynomial `P₀ : ℤ[X]` with `|P₀.coeff 0| = |P₀.leadingCoeff| = 1`, `1 ≤ k`,
`2 * k < P₀.natDegree`, `P₀.coeff k ≠ 0 ∨ P₀.coeff (P₀.natDegree - k) ≠ 0`, and
`∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j)^2 ≤ 3` satisfies
`intHigherMahlerMeasure 2 (X^2 - X - 1) < intHigherMahlerMeasure 2 P₀`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_sum_sq_coeff_le_three
    {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hne_k : P₀.coeff k ≠ 0 ∨ P₀.coeff (P₀.natDegree - k) ≠ 0)
    (hsum3 : ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j) ^ 2 ≤ 3) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ := by
  set d := P₀.natDegree
  rcases hne_k with hck_ne | hcdk_ne
  · obtain ⟨hck_abs, hP₀_eq⟩ :=
      eq_trinomial_of_sum_sq_coeff_le_three hc0 hcd hk1 (by omega) hck_ne hsum3
    rw [hP₀_eq]
    exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_trinomial hk1 h2k hc0 hck_abs hcd
  · obtain ⟨hcdk_abs, hP₀_eq⟩ :=
      eq_trinomial_of_sum_sq_coeff_le_three hc0 hcd (by omega : 1 ≤ d - k) (by omega : d - k < d)
        hcdk_ne hsum3
    rw [← intHigherMahlerMeasure_reverse 2 P₀]
    have hrev_eq :
        P₀.reverse = C P₀.leadingCoeff + C (P₀.coeff (d - k)) * X ^ k + C (P₀.coeff 0) * X ^ d := by
      ext j
      rw [Polynomial.coeff_reverse]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      have hlc_j : (C P₀.leadingCoeff : ℤ[X]).coeff j =
          if j = 0 then P₀.leadingCoeff else 0 := by
        rw [← mul_one (C P₀.leadingCoeff), ← pow_zero (X : ℤ[X]), Polynomial.coeff_C_mul_X_pow]
      rw [hlc_j]
      by_cases hj_le : j ≤ d
      · have hrevAt : Polynomial.revAt P₀.natDegree j = d - j := Polynomial.revAt_le hj_le
        rw [hrevAt]
        have hcoeff_sub := congr_arg (fun q : ℤ[X] ↦ q.coeff (d - j)) hP₀_eq
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] at hcoeff_sub
        have hc0_sub : (C (P₀.coeff 0) : ℤ[X]).coeff (d - j) =
            if d - j = 0 then P₀.coeff 0 else 0 := by
          rw [← mul_one (C (P₀.coeff 0)), ← pow_zero (X : ℤ[X]), Polynomial.coeff_C_mul_X_pow]
        have hdeg_d : P₀.natDegree = d := rfl
        rw [hc0_sub, hdeg_d] at hcoeff_sub
        rw [hcoeff_sub]
        by_cases hj0 : j = 0
        · have h1 : d ≠ 0 := by omega
          have h2 : d ≠ d - k := by omega
          have h3 : (0 : ℕ) ≠ k := by omega
          simp [hj0, h1, h2, h3]; omega
        by_cases hjk : j = k
        · have h1 : d - k ≠ 0 := by omega
          have h2 : d - k ≠ d := by omega
          have h3 : k ≠ 0 := by omega
          simp [hjk, h1, h2, h3]; omega
        by_cases hjd : j = d
        · have h1 : (0 : ℕ) ≠ d - k := by omega
          have h2 : d ≠ 0 := by omega
          have h3 : d ≠ k := by omega
          simp [hjd, h1, h2, h3]; omega
        · have h1 : d - j ≠ 0 := by omega
          have h2 : d - j ≠ d - k := by omega
          have h3 : d - j ≠ d := by omega
          simp [hj0, hjk, hjd, h1, h2, h3]
      · have hgt : P₀.natDegree < j := by omega
        have hrevAt : Polynomial.revAt P₀.natDegree j = j := Polynomial.revAt_eq_self_of_lt hgt
        rw [hrevAt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have h1 : j ≠ 0 := by omega
        have h2 : j ≠ k := by omega
        have h3 : j ≠ d := by omega
        simp [h1, h2, h3]
    rw [hrev_eq]
    exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_trinomial hk1 h2k hcd hcdk_abs hc0

/-- **Sharpened Master Reduction to Subgolden Non-Trinomials (`4 ≤ ∑ (P₀.coeff j)^2`)**:
because all unbalanced unit trinomials (`∑ (P₀.coeff j)^2 ≤ 3`) and the entire four-term edge branch
(`2 ≤ |a + b|`) satisfy either `intHigherMahlerMeasure 2 (X^2 - X - 1) < intHigherMahlerMeasure 2 P₀`
or `4 ≤ ∑ (P₀.coeff j)^2`, the unconditional Remark 17 minimum and golden-family equality
characterization follow once `intHigherMahlerMeasure 2 (X^2 - X - 1) < intHigherMahlerMeasure 2 P₀`
is established for subgolden unbalanced `P₀ : ℤ[X]` with **`4 ≤ ∑ (P₀.coeff j)^2`**. -/
theorem intHigherMahlerMeasure_two_of_subgolden_four_le_sum_sq
    (hsub4 : ∀ ⦃P₀ : ℤ[X]⦄ ⦃k : ℕ⦄,
      |P₀.coeff 0| = 1 → |P₀.leadingCoeff| = 1 →
      1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure →
      (P₀.map (Int.castRingHom ℂ)).mahlerMeasure < Real.goldenRatio →
      1 ≤ k → 2 * k < P₀.natDegree →
      (∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0) →
      |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| ≤ 1 →
      1 ≤ |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| →
      4 ≤ ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j) ^ 2 →
      intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀)
    {P : ℤ[X]} (hmono : ¬ IsMonomialPoly P) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ≤ intHigherMahlerMeasure 2 P ∧
      (intHigherMahlerMeasure 2 P = intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ↔
        ∃ (m k : ℕ) (ε₁ ε₂ : ℤ), 1 ≤ k ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
          P = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m) := by
  refine intHigherMahlerMeasure_two_of_subgolden_unbalanced_bound ?_ hmono
  intro P₀ k hc0 hcd hM1 hMφ hk1 h2k hgap hdiff hsum
  by_cases hsum4 : 4 ≤ ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j) ^ 2
  · exact hsub4 hc0 hcd hM1 hMφ hk1 h2k hgap hdiff hsum hsum4
  · have hsum3 : ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j) ^ 2 ≤ 3 := by omega
    have hne_k : P₀.coeff k ≠ 0 ∨ P₀.coeff (P₀.natDegree - k) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2, mul_zero, mul_zero, add_zero, abs_zero] at hsum
      omega
    exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_sum_sq_coeff_le_three
      hc0 hcd hk1 h2k hne_k hsum3

end TruthMines.HigherMahlerMeasure
