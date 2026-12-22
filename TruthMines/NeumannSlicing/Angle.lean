import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Angles of symmetric operators

The sum of the arctangents of the eigenvalues of a symmetric operator plays the role of
a Prüfer angle. Two estimates are needed. One is scalar and measures the angle swept in
a free step, including the passage through infinity. The other is a second order trace
inequality of Klein type for a small perturbation.
-/

open Finset ComplexConjugate Module
open scoped Real InnerProductSpace

noncomputable section
namespace TruthMines.NeumannSlicing

/-- Second order upper bound for the arctangent, uniform in the base point. -/
theorem arctan_taylor (x y : ℝ) :
    Real.arctan y ≤ Real.arctan x + (y - x) / (1 + x^2) + (y - x)^2 := by
  obtain ⟨s, hs, he⟩ : ∃ s, |s - x| ≤ |y - x| ∧
      Real.arctan y - Real.arctan x = (y - x) / (1 + s^2) := by
    rcases lt_trichotomy x y with h | h | h
    · obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t => 1 / (1 + t^2)) h
        Real.continuous_arctan.continuousOn fun t _ => Real.hasDerivAt_arctan t
      refine ⟨s, ?_, ?_⟩
      · rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_pos (sub_pos.mpr h)]
        linarith [hs.2]
      · have h' : y - x ≠ 0 := (sub_pos.mpr h).ne'
        rw [eq_div_iff h'] at he
        rw [← he]
        ring
    · exact ⟨x, by simp, by simp [h]⟩
    · obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t => 1 / (1 + t^2)) h
        Real.continuous_arctan.continuousOn fun t _ => Real.hasDerivAt_arctan t
      refine ⟨s, ?_, ?_⟩
      · rw [abs_of_neg (sub_neg.mpr hs.2), abs_of_neg (sub_neg.mpr h)]
        linarith [hs.1]
      · have h' : x - y ≠ 0 := (sub_pos.mpr h).ne'
        rw [eq_div_iff h'] at he
        linear_combination he
  have hd : |1 / (1 + s^2) - 1 / (1 + x^2)| ≤ |s - x| := by
    have h1 : 0 < 1 + s^2 := by positivity
    have h2 : 0 < 1 + x^2 := by positivity
    rw [show 1 / (1 + s^2) - 1 / (1 + x^2) = (s - x) * (-(s + x) / ((1 + s^2) * (1 + x^2))) by
      field_simp
      ring, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_div, abs_neg, abs_of_pos (mul_pos h1 h2), div_le_one (mul_pos h1 h2)]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg (s - 1), sq_nonneg (x - 1), sq_nonneg (s + 1), sq_nonneg (x + 1),
        mul_nonneg (sq_nonneg s) (sq_nonneg x)]
  have hm : (y - x) * (1 / (1 + s^2) - 1 / (1 + x^2)) ≤ (y - x)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← sq_abs (y - x), pow_two |y - x|]
    exact mul_le_mul_of_nonneg_left (hd.trans hs) (abs_nonneg _)
  have h3 : Real.arctan y = Real.arctan x + (y - x) / (1 + s^2) := by linarith
  rw [h3]
  have h4 : (y - x) * (1 / (1 + s^2) - 1 / (1 + x^2)) =
    (y - x) / (1 + s^2) - (y - x) / (1 + x^2) := by ring
  linarith

private lemma arctan_low {x : ℝ} (hx : 0 ≤ x) : x - 2 * x^2 ≤ Real.arctan x := by
  have h := arctan_taylor x 0
  rw [Real.arctan_zero] at h
  have h1 : 0 < 1 + x^2 := by positivity
  have h2 : x - x^2 ≤ x / (1 + x^2) := by
    rw [le_div_iff₀ h1]
    nlinarith [sq_nonneg (x * (x - 1)), sq_nonneg x, mul_nonneg hx (sq_nonneg (x - 1)),
      mul_nonneg hx (sq_nonneg x)]
  have h3 : (0 - x) / (1 + x^2) = -(x / (1 + x^2)) := by ring
  rw [h3] at h
  nlinarith

/-- Angle swept in a free step of length `h`. The boundary value `l` becomes
`l / (1 + h l)`, and a full half turn is recorded when the denominator is negative. -/
theorem free_step {h l : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hl : 1 + h * l ≠ 0) :
    Real.arctan (l / (1 + h * l)) ≤
      (if 1 + h * l < 0 then π else 0) + Real.arctan l -
        h * ((l / (1 + h * l))^2 / (1 + (l / (1 + h * l))^2)) + 9 * h^2 := by
  set a := l / (1 + h * l) with ha
  have hla : l = a * (1 + h * l) := by rw [ha, div_mul_cancel₀ _ hl]
  have hprod : (1 - h * a) * (1 + h * l) = 1 := by linear_combination h * hla
  have hne : 1 - h * a ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hden : 0 < 1 - h * a + a^2 := by nlinarith [sq_nonneg (a - h / 2), sq_nonneg (a + h)]
  let x := h * a^2 / (1 - h * a + a^2)
  have hx0 : 0 ≤ x := by positivity
  have hfrac : (l + -a) / (1 - l * -a) = x := by
    have hl' : l = a / (1 - h * a) := by
      rw [eq_div_iff hne]
      linear_combination (1 - h * a) * hla + a * hprod
    have hd' : 1 - l * -a = (1 - h * a + a^2) / (1 - h * a) := by
      rw [hl', eq_div_iff hne, sub_mul, mul_neg, neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne]
      ring
    have hn' : l + -a = h * a^2 / (1 - h * a) := by
      rw [hl', eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
      ring
    rw [hd', hn']
    simp only [x]
    field_simp
  have hturn : (if 1 + h * l < 0 then π else 0) + Real.arctan l - Real.arctan a =
      Real.arctan x := by
    have hs : l * -a = -(a^2 * (1 + h * l)) := by linear_combination (-a) * hla
    split_ifs with hc
    · have hl0 : l < 0 := by nlinarith
      have hb : 1 < l * -a := by
        have ht : 1 - h * a < 0 := by
          by_contra hcon
          push Not at hcon
          nlinarith [mul_nonneg hcon (neg_nonneg.mpr hc.le)]
        rw [hs]
        nlinarith [mul_pos hden (neg_pos.mpr hc)]
      have h := Real.arctan_add_eq_sub_pi hb hl0
      rw [Real.arctan_neg, hfrac] at h
      linarith
    · have hc' : 0 < 1 + h * l := lt_of_le_of_ne (not_lt.mp hc) hl.symm
      have hb : l * -a < 1 := by
        rw [hs]
        nlinarith [mul_nonneg (sq_nonneg a) hc'.le]
      have h := Real.arctan_add hb
      rw [Real.arctan_neg, hfrac] at h
      linarith
  have hx2 : x ≤ 2 * h := by
    simp only [x]
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (a - h), sq_nonneg a, mul_nonneg hh.le (sq_nonneg (a - h)),
      mul_nonneg hh.le (sq_nonneg a), mul_pos hh hh]
  have hxl : h * (a^2 / (1 + a^2)) - h^2 ≤ x := by
    have hp : 0 < 1 + a^2 := by positivity
    simp only [x]
    rw [← sub_nonneg]
    have he : h * a^2 / (1 - h * a + a^2) - (h * (a^2 / (1 + a^2)) - h^2) =
        h^2 * (a^3 + (1 + a^2) * (1 - h * a + a^2)) / ((1 - h * a + a^2) * (1 + a^2)) := by
      field_simp
      ring
    rw [he]
    refine div_nonneg (mul_nonneg (sq_nonneg _) ?_) (mul_pos hden hp).le
    rcases le_total 0 a with h0 | h0
    · have : 0 ≤ a^3 := by positivity
      have := mul_pos hp hden
      linarith
    · have hb : 1 + a^2 ≤ 1 - h * a + a^2 := by nlinarith
      have hc : (1 + a^2) * (1 + a^2) ≤ (1 + a^2) * (1 - h * a + a^2) :=
        mul_le_mul_of_nonneg_left hb hp.le
      nlinarith [sq_nonneg (a * (a + 1)), sq_nonneg a, sq_nonneg (a^2)]
  have := arctan_low hx0
  have hq : x^2 ≤ 4 * h^2 := by nlinarith
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Sum of the arctangents of the eigenvalues. -/
def angle {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) : ℝ :=
  ∑ i, Real.arctan (hT.eigenvalues rfl i)

theorem angle_le {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) :
    angle hT ≤ finrank ℂ E * (π / 2) := by
  refine (sum_le_card_nsmul _ _ (π / 2) fun i _ => (Real.arctan_lt_pi_div_two _).le).trans ?_
  simp

private lemma symm_inner {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (i : Fin (finrank ℂ E)) (v : E) :
    ⟪hT.eigenvectorBasis rfl i, T v⟫_ℂ =
      (hT.eigenvalues rfl i : ℂ) * ⟪hT.eigenvectorBasis rfl i, v⟫_ℂ := by
  rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left]
  simp

/-- Spectral average of the angle at a unit vector which is an approximate
eigenvector. -/
private lemma angle_vector {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {u p : E} (hu : ‖u‖ = 1)
    {a : ℝ} (hp : T u = (a : ℂ) • u - p) :
    ∑ j, ‖⟪hT.eigenvectorBasis rfl j, u⟫_ℂ‖^2 * Real.arctan (hT.eigenvalues rfl j) ≤
      Real.arctan a - (⟪u, p⟫_ℂ).re / (1 + a^2) + ‖p‖^2 := by
  let v := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  have hw : ∑ j, ‖⟪v j, u⟫_ℂ‖^2 = 1 := by
    rw [v.sum_sq_norm_inner_right, hu, one_pow]
  have hc (j) : ⟪v j, p⟫_ℂ = ((a - μ j : ℝ) : ℂ) * ⟪v j, u⟫_ℂ := by
    have h := symm_inner hT j u
    rw [hp, inner_sub_right, inner_smul_right] at h
    push_cast
    linear_combination -h
  have h1 : ∑ j, ‖⟪v j, u⟫_ℂ‖^2 * (μ j - a) = -(⟪u, p⟫_ℂ).re := by
    rw [← v.sum_inner_mul_inner u p, Complex.re_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hc, ← inner_conj_symm u (v j)]
    have : conj ⟪v j, u⟫_ℂ * (((a - μ j : ℝ) : ℂ) * ⟪v j, u⟫_ℂ) =
        (((a - μ j) * ‖⟪v j, u⟫_ℂ‖^2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.conj_mul']
      ring
    rw [this, Complex.ofReal_re]
    ring
  have h2 : ∑ j, ‖⟪v j, u⟫_ℂ‖^2 * (μ j - a)^2 = ‖p‖^2 := by
    rw [← v.sum_sq_norm_inner_right p]
    refine sum_congr rfl fun j _ => ?_
    rw [hc, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  calc _ ≤ ∑ j, ‖⟪v j, u⟫_ℂ‖^2 * (Real.arctan a + (μ j - a) / (1 + a^2) + (μ j - a)^2) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (arctan_taylor a (μ j)) (sq_nonneg _)
    _ = (∑ j, ‖⟪v j, u⟫_ℂ‖^2) * Real.arctan a +
        (∑ j, ‖⟪v j, u⟫_ℂ‖^2 * (μ j - a)) / (1 + a^2) +
        ∑ j, ‖⟪v j, u⟫_ℂ‖^2 * (μ j - a)^2 := by
      rw [sum_mul, sum_div, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hw, h1, h2]; ring

/-- Klein type inequality: subtracting `P` from an operator diagonal in the basis `u`
lowers the angle by the compressed trace of `P`, up to second order. -/
theorem angle_klein {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (u : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (a : Fin (finrank ℂ E) → ℝ) (P : E →ₗ[ℂ] E)
    (hp : ∀ i, T (u i) = (a i : ℂ) • u i - P (u i)) :
    angle hT ≤ ∑ i, (Real.arctan (a i) - (⟪u i, P (u i)⟫_ℂ).re / (1 + a i^2) +
      ‖P (u i)‖^2) := by
  have h := sum_le_sum fun i (_ : i ∈ univ) => angle_vector hT (u.norm_eq_one i) (hp i)
  refine le_trans (le_of_eq ?_) h
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  have : ∑ i, ‖⟪hT.eigenvectorBasis rfl j, u i⟫_ℂ‖^2 = 1 := by
    rw [u.sum_sq_norm_inner_left, (hT.eigenvectorBasis rfl).norm_eq_one, one_pow]
  rw [this, one_mul]

end TruthMines.NeumannSlicing
