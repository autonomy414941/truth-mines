module

public import TruthMines.Results.CirclePolarization.Statement
public import TruthMines.Results.CirclePolarization.ConcaveOrder
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quantitative stability for the reciprocal test

Write E for the imbalance, C for the total mass and m for a positive lower
bound on the individual masses. The ratio between the true potential and
the model value at a common level lies between 1/R and R, where
R = 1 + 2z + 2√(z + z²) and z = E/(m C²). The exact conditional variance
then controls both sides of the reciprocal Jensen gap with the same factor.
-/

@[expose] public section

open Filter MeasureTheory Set Real Finset

noncomputable section

namespace TruthMines.CirclePolarization

private lemma distortion_pos {z : ℝ} (hz : 0 ≤ z) : 0 < distortion z := by
  unfold distortion
  positivity

private lemma compare_ratio {p q z : ℝ} (hq : 0 < q) (hz : 0 ≤ z)
    (h : (p - q) ^ 2 ≤ 4 * z * p * q) : p ≤ distortion z * q := by
  have he : (p - (1 + 2 * z) * q) ^ 2 ≤ (2 * √(z + z ^ 2) * q) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linear_combination h
  have hs := le_of_sq_le_sq he (by positivity)
  unfold distortion
  linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι] {w a x : ι → ℝ} {t m : ℝ}

omit [Nonempty ι] in
lemma imbalance_nonneg (hw : ∀ i, 0 < w i) (a : ι → ℝ) : 0 ≤ imbalance w a :=
  sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)

private lemma Fiber.ratio (hw : ∀ i, 0 < w i) (hm : 0 < m) (hmw : ∀ i, m ≤ w i)
    (ha : Separated a) (h : Fiber w a t x) (i : ι) :
    let R := distortion (imbalance w a / (m * mass w ^ 2))
    let P := potential w a (x i)
    let M := mass w ^ 2 + t ^ 2
    P ≤ R * M ∧ M ≤ R * P := by
  let P := potential w a (x i)
  let M := mass w ^ 2 + t ^ 2
  let z := imbalance w a / (m * mass w ^ 2)
  have hc := mass_pos hw
  have he := imbalance_nonneg hw a
  have hz : 0 ≤ z := div_nonneg he (by positivity)
  have hp : 0 < P := potential_pos hw (h.regular i)
  have hs : m * slope w a (x i) ≤ P := by
    unfold P slope potential
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_div_assoc, sq (w j)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hmw j) (hw j).le) (sq_nonneg _)
  have hv : (P - M) ^ 2 / slope w a (x i) ≤ 4 * imbalance w a := by
    rw [← h.variance hw ha]
    exact single_le_sum (f := fun j => (potential w a (x j) - M) ^ 2 / slope w a (x j))
      (fun j _ => div_nonneg (sq_nonneg _) (slope_pos hw (h.regular j)).le)
      (mem_univ i)
  have hM : imbalance w a ≤ m * z * M := by
    calc
      _ = m * z * mass w ^ 2 := by unfold z; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hsq : (P - M) ^ 2 ≤ 4 * z * P * M := by
    apply (mul_le_mul_iff_right₀ hm).mp
    calc
      _ ≤ m * (4 * imbalance w a * slope w a (x i)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (slope_pos hw (h.regular i))).mp hv) hm.le
      _ = 4 * imbalance w a * (m * slope w a (x i)) := by ring
      _ ≤ 4 * (m * z * M) * P := mul_le_mul (by gcongr) hs
        (mul_pos hm (slope_pos hw (h.regular i))).le (by unfold M; positivity)
      _ = _ := by ring
  exact ⟨compare_ratio (model_pos hw t) hz hsq,
    compare_ratio hp hz (by rw [sub_sq_comm]; convert hsq using 1; ring)⟩

private lemma reciprocal_identity {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p⁻¹ / s - q⁻¹ * (1 / s) + (p - q) / s / q ^ 2 =
      (p - q) ^ 2 / s / (q ^ 2 * p) := by
  simp only [div_eq_mul_inv]
  field_simp
  ring

private lemma Fiber.reciprocal_bounds (hw : ∀ i, 0 < w i) (hm : 0 < m)
    (hmw : ∀ i, m ≤ w i) (ha : Separated a) (h : Fiber w a t x) :
    let R := distortion (imbalance w a / (m * mass w ^ 2))
    let M := mass w ^ 2 + t ^ 2
    let D := (∑ i, (potential w a (x i))⁻¹ / slope w a (x i)) - M⁻¹ * (mass w / M)
    4 * imbalance w a / M ^ 3 / R ≤ D ∧ D ≤ R * (4 * imbalance w a / M ^ 3) := by
  let R := distortion (imbalance w a / (m * mass w ^ 2))
  let M := mass w ^ 2 + t ^ 2
  let P (i : ι) := potential w a (x i)
  let B (i : ι) := (P i - M) ^ 2 / slope w a (x i)
  have hr : 0 < R := distortion_pos (div_nonneg (imbalance_nonneg hw a) (by positivity))
  have hM : 0 < M := model_pos hw t
  have hp (i : ι) : 0 < P i := potential_pos hw (h.regular i)
  have hn (i : ι) : 0 ≤ B i := div_nonneg (sq_nonneg _) (slope_pos hw (h.regular i)).le
  have hd : (∑ i, (P i)⁻¹ / slope w a (x i)) - M⁻¹ * (mass w / M) =
      ∑ i, B i / (M ^ 2 * P i) := by
    have H := h.density hw
    change (∑ i, 1 / slope w a (x i)) = mass w / M at H
    rw [← H, mul_sum, ← sum_sub_distrib]
    have hc : (∑ i, (P i - M) / slope w a (x i)) / M ^ 2 = 0 := by
      exact div_eq_zero_iff.mpr (.inl (h.centered hw ha))
    rw [← add_zero (∑ i, ((P i)⁻¹ / slope w a (x i) - M⁻¹ * (1 / slope w a (x i)))),
      ← hc, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => reciprocal_identity (hp i) hM
  have hv : 4 * imbalance w a = ∑ i, B i := (h.variance hw ha).symm
  dsimp only
  rw [hd, hv, sum_div, sum_div, mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    have h₁ : P i ≤ R * M := (h.ratio hw hm hmw ha i).1
    change B i / M ^ 3 / R ≤ _
    rw [div_div]
    exact div_le_div_of_nonneg_left (hn i) (by have := hp i; positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg M)])
  · refine sum_le_sum fun i _ => ?_
    have h₂ : M ≤ R * P i := (h.ratio hw hm hmw ha i).2
    change _ ≤ R * (B i / M ^ 3)
    rw [← mul_div_assoc, div_le_div_iff₀ (by have := hp i; positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left h₂ (mul_nonneg (hn i) (sq_nonneg M)) using 1 <;> ring


theorem neg_inv_strict : StrictConcaveOn ℝ (Ioi 0) (fun x : ℝ => -x⁻¹) := by
  refine strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ioi _) ?_
  intro x y z hx hz hxy hyz
  have hx' : 0 < x := hx
  have hz' : 0 < z := hz
  have hy := hx'.trans hxy
  have h₁ := sub_pos.mpr hxy
  have h₂ := sub_pos.mpr hyz
  calc
    _ = 1 / (y * z) := by field_simp; ring
    _ < 1 / (x * y) := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    _ = _ := by field_simp; ring

theorem neg_inv_admissible (c : ℝ) :
    IntervalIntegrable (fun y => -(c ^ 2 / sin y ^ 2)⁻¹) volume 0 π := by
  simp only [inv_div]
  exact (show Continuous (fun y => -(sin y ^ 2 / c ^ 2)) by fun_prop).intervalIntegrable _ _

private lemma integral_kernel {c : ℝ} (hc : 0 < c) (E : ℝ) :
    Integrable (fun t : ℝ => 4 * E / (c ^ 2 + t ^ 2) ^ 3) ∧
    (∫ t : ℝ, 4 * E / (c ^ 2 + t ^ 2) ^ 3) = 3 * π * E / (2 * c ^ 5) := by
  let ψ := fun x : ℝ => (x⁻¹) ^ 2
  obtain ⟨hi, he⟩ := model_change hc ψ
  have hψ : (fun y => ψ (c ^ 2 / sin y ^ 2)) = (fun y => sin y ^ 4 / c ^ 4) := by
    funext y
    dsimp only [ψ]
    rw [inv_div, div_pow]
    ring
  rw [hψ] at hi he
  have hk : (fun t : ℝ => 4 * E / (c ^ 2 + t ^ 2) ^ 3) =
      fun t => (4 * E / c) * model c ψ t := by
    funext t
    have hm : 0 < c ^ 2 + t ^ 2 := by positivity
    unfold model ψ
    field_simp
  rw [hk]
  constructor
  · have hh : Continuous (fun y => sin y ^ 4 / c ^ 4) := by fun_prop
    exact (hi.mp (hh.intervalIntegrable _ _)).const_mul _
  · rw [integral_const_mul, ← he, intervalIntegral.integral_div, integral_sin_pow 2,
      integral_sin_sq]
    norm_num
    ring

variable {n : ℕ} [NeZero n] {u v : Fin n → ℝ}

/-- The reciprocal integral deficit is asymptotic to 3π E/(2 C⁵) as E tends
to zero with the masses fixed. Here are explicit bounds valid for every E. -/
theorem Cyclic.reciprocal_stability (ha : Cyclic v) (hw : ∀ i, 0 < u i) (hm : 0 < m)
    (hmw : ∀ i, m ≤ u i) :
    let R := distortion (imbalance u v / (m * mass u ^ 2))
    let A := 3 * π * imbalance u v / (2 * mass u ^ 5)
    let D := (∫ y in v 0..v 0 + π, (potential u v y)⁻¹) - π / (2 * mass u ^ 2)
    A / R ≤ D ∧ D ≤ R * A := by
  let R := distortion (imbalance u v / (m * mass u ^ 2))
  let K := fun t : ℝ => 4 * imbalance u v / (mass u ^ 2 + t ^ 2) ^ 3
  let F (t : ℝ) := ∑ i, branch u v (fun y => (potential u v y)⁻¹) i t
  let G := model (mass u) (fun z => z⁻¹)
  have hc := mass_pos hw
  have hneg := ha.integrable hw neg_inv_strict.concaveOn (neg_inv_admissible _)
  have hpos : IntervalIntegrable (fun y => (potential u v y)⁻¹) volume (v 0) (v 0 + π) := by
    change IntervalIntegrable (-(fun y => (potential u v y)⁻¹)) volume (v 0) (v 0 + π) at hneg
    simpa only [neg_neg] using hneg.neg
  obtain ⟨hF, hfe⟩ := ha.transport hw hpos
  obtain ⟨hG, hge⟩ := model_change hc (fun z => z⁻¹)
  have hg : Integrable G := hG.mp (by
    simp only [inv_div]
    exact (show Continuous (fun y => sin y ^ 2 / mass u ^ 2) by fun_prop).intervalIntegrable _ _)
  have heg : (∫ t, G t) = π / (2 * mass u ^ 2) := by
    unfold G
    rw [← hge]
    simp only [inv_div, intervalIntegral.integral_div, integral_sin_sq, sin_zero, sin_pi]
    ring
  obtain ⟨hK, hke⟩ := integral_kernel hc (imbalance u v)
  have hd : Integrable (F - G) := hF.sub hg
  have hlow : (∫ t, K t / R) ≤ ∫ t, (F - G) t :=
    integral_mono (hK.div_const R) hd fun t => ((ha.fiber hw t).reciprocal_bounds hw hm hmw
      ha.separated).1
  have hupp : (∫ t, (F - G) t) ≤ ∫ t, R * K t :=
    integral_mono hd (hK.const_mul R) fun t => ((ha.fiber hw t).reciprocal_bounds hw hm hmw
      ha.separated).2
  rw [integral_div] at hlow
  rw [integral_const_mul] at hupp
  have he : (∫ t, (F - G) t) = (∫ y in v 0..v 0 + π, (potential u v y)⁻¹) -
      π / (2 * mass u ^ 2) := by
    rw [integral_sub' hF hg, heg, hfe]
  rw [he, show (∫ t, K t) = _ from hke] at hlow hupp
  exact ⟨hlow, hupp⟩

end TruthMines.CirclePolarization
