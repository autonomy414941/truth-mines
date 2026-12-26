module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Angles of symmetric operators

A Prüfer angle is an increasing bounded function `Φ` of a boundary value. Its value at `t`
is tied to a second function `Ψ` at `1/t`, so that the passage through infinity is
controlled as well. The arctangent is the standard choice. Another choice gives a better
count when the second moment of the potential is known (`QuadraticAngle`).

Two estimates are needed. One is scalar and measures the angle swept in a free step. The
other is a second order trace inequality of Klein type for a small perturbation.
-/

open Finset ComplexConjugate Module
open scoped Real InnerProductSpace

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

/-- An angle `Φ` with density `f` and half turn `2 c`, together with the angle `Ψ` with
density `g` of the reciprocal boundary value. -/
structure Phase where
  Φ : ℝ → ℝ
  Ψ : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  c : ℝ
  K : ℝ
  K_nonneg : 0 ≤ K
  f_nonneg : ∀ t, 0 ≤ f t
  f_le_one : ∀ t, f t ≤ 1
  taylor : ∀ x y, Φ y ≤ Φ x + (y - x) * f x + K * (y - x)^2
  taylor_dual : ∀ x y, Ψ y ≤ Ψ x + (y - x) * g x + K * (y - x)^2
  lower : ∀ t, -c ≤ Φ t
  upper : ∀ t, Φ t ≤ c
  of_pos : ∀ {t}, 0 < t → Φ t = c - Ψ t⁻¹
  of_neg : ∀ {t}, t < 0 → Φ t = -c - Ψ t⁻¹
  dual : ∀ {t}, t ≠ 0 → g t⁻¹ = t^2 * f t

/-- Second order upper bound for a function with Lipschitz derivative. -/
theorem taylor_of_lipschitz {F f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ t, HasDerivAt F (f t) t) (hf : ∀ s t, |f s - f t| ≤ K * |s - t|) (x y : ℝ) :
    F y ≤ F x + (y - x) * f x + K * (y - x)^2 := by
  have hG (t : ℝ) : HasDerivAt (fun t => F t - t * f x) (f t - f x) t := by
    have h := (hF t).sub ((hasDerivAt_id t).mul_const (f x))
    rw [one_mul] at h
    exact h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc x y)
    (C := K * |y - x|) (fun t _ => (hG t).hasDerivWithinAt) (fun t ht => ?_)
    (convex_uIcc x y) Set.left_mem_uIcc Set.right_mem_uIcc
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] at h
    linarith [(le_abs_self _).trans h]
  · exact (hf t x).trans (mul_le_mul_of_nonneg_left
      (Set.abs_sub_left_of_mem_uIcc ht) hK)

private lemma arctan_lipschitz (s x : ℝ) :
    |1 / (1 + s^2) - 1 / (1 + x^2)| ≤ 1 * |s - x| := by
  have h1 : 0 < 1 + s^2 := by positivity
  have h2 : 0 < 1 + x^2 := by positivity
  rw [show 1 / (1 + s^2) - 1 / (1 + x^2) = (s - x) * (-(s + x) / ((1 + s^2) * (1 + x^2))) by
    field_simp
    ring, abs_mul, one_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_div, abs_neg, abs_of_pos (mul_pos h1 h2), div_le_one (mul_pos h1 h2)]
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg (s - 1), sq_nonneg (x - 1), sq_nonneg (s + 1), sq_nonneg (x + 1),
      mul_nonneg (sq_nonneg s) (sq_nonneg x)]

lemma arctan_taylor (x y : ℝ) :
    Real.arctan y ≤ Real.arctan x + (y - x) * (1 / (1 + x^2)) + 1 * (y - x)^2 :=
  taylor_of_lipschitz zero_le_one Real.hasDerivAt_arctan arctan_lipschitz x y

/-- The arctangent. -/
def arctanPhase : Phase where
  Φ := Real.arctan
  Ψ := Real.arctan
  f t := 1 / (1 + t^2)
  g t := 1 / (1 + t^2)
  c := π / 2
  K := 1
  K_nonneg := zero_le_one
  f_nonneg t := by positivity
  f_le_one t := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  taylor := arctan_taylor
  taylor_dual := arctan_taylor
  lower t := (Real.neg_pi_div_two_lt_arctan t).le
  upper t := (Real.arctan_lt_pi_div_two t).le
  of_pos ht := by rw [Real.arctan_inv_of_pos ht]; ring
  of_neg ht := by rw [Real.arctan_inv_of_neg ht]; ring
  dual ht := by
    field_simp
    ring

namespace Phase

variable (A : Phase)

theorem c_nonneg : 0 ≤ A.c := by linarith [A.lower 0, A.upper 0]

/-- Angle swept in a free step of length `h`. The boundary value `l` becomes
`l / (1 + h l)`, and a full half turn is recorded when the denominator is negative. -/
theorem free_step {h l : ℝ} (hh : 0 < h) (hl : 1 + h * l ≠ 0) :
    A.Φ (l / (1 + h * l)) ≤ (if 1 + h * l < 0 then 2 * A.c else 0) + A.Φ l -
      h * ((l / (1 + h * l))^2 * A.f (l / (1 + h * l))) + A.K * h^2 := by
  have hc := A.c_nonneg
  have hK := mul_nonneg A.K_nonneg (sq_nonneg h)
  rcases eq_or_ne l 0 with rfl | h0
  · have h1 : ¬ (1:ℝ) < 0 := by norm_num
    simpa [h1] using hK
  set a := l / (1 + h * l) with ha
  have ha0 : a ≠ 0 := div_ne_zero h0 hl
  have hinv : a⁻¹ = l⁻¹ + h := by
    rw [ha, inv_div]
    field_simp
  have ht := A.taylor_dual a⁻¹ l⁻¹
  rw [A.dual ha0, show l⁻¹ - a⁻¹ = -h by rw [hinv]; ring, neg_sq] at ht
  split_ifs with hn
  · have hl0 : l < 0 := by nlinarith
    rw [A.of_pos (div_pos_of_neg_of_neg hl0 hn), A.of_neg hl0]
    linarith
  · have hp : 0 < 1 + h * l := lt_of_le_of_ne (not_lt.mp hn) hl.symm
    rcases lt_or_gt_of_ne h0 with hl0 | hl0
    · rw [A.of_neg (div_neg_of_neg_of_pos hl0 hp), A.of_neg hl0]
      linarith
    · rw [A.of_pos (div_pos hl0 hp), A.of_pos hl0]
      linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Sum of the angles of the eigenvalues. -/
def angle {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) : ℝ :=
  ∑ i, A.Φ (hT.eigenvalues rfl i)

theorem angle_le {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) : A.angle hT ≤ finrank ℂ E * A.c := by
  refine (sum_le_card_nsmul _ _ A.c fun i _ => A.upper _).trans ?_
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
    ∑ j, ‖⟪hT.eigenvectorBasis rfl j, u⟫_ℂ‖^2 * A.Φ (hT.eigenvalues rfl j) ≤
      A.Φ a - (⟪u, p⟫_ℂ).re * A.f a + A.K * ‖p‖^2 := by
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
  calc _ ≤ ∑ j, ‖⟪v j, u⟫_ℂ‖^2 * (A.Φ a + (μ j - a) * A.f a + A.K * (μ j - a)^2) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (A.taylor a (μ j)) (sq_nonneg _)
    _ = (∑ j, ‖⟪v j, u⟫_ℂ‖^2) * A.Φ a +
        (∑ j, ‖⟪v j, u⟫_ℂ‖^2 * (μ j - a)) * A.f a +
        A.K * ∑ j, ‖⟪v j, u⟫_ℂ‖^2 * (μ j - a)^2 := by
      rw [sum_mul, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hw, h1, h2]; ring

/-- Klein type inequality: subtracting `P` from an operator diagonal in the basis `u`
lowers the angle by the weighted trace of `P`, up to second order. -/
theorem angle_klein {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (u : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (a : Fin (finrank ℂ E) → ℝ) (P : E →ₗ[ℂ] E)
    (hp : ∀ i, T (u i) = (a i : ℂ) • u i - P (u i)) :
    A.angle hT ≤ ∑ i, (A.Φ (a i) - (⟪u i, P (u i)⟫_ℂ).re * A.f (a i) +
      A.K * ‖P (u i)‖^2) := by
  have h := sum_le_sum fun i (_ : i ∈ univ) => A.angle_vector hT (u.norm_eq_one i) (hp i)
  refine le_trans (le_of_eq ?_) h
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  have : ∑ i, ‖⟪hT.eigenvectorBasis rfl j, u i⟫_ℂ‖^2 = 1 := by
    rw [u.sum_sq_norm_inner_left, (hT.eigenvectorBasis rfl).norm_eq_one, one_pow]
  rw [this, one_mul]

end Phase

end TruthMines.Results.NeumannSlicing
