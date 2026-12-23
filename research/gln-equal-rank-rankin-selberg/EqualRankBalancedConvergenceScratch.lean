import EqualRankGroupTestScratch
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open scoped BigOperators

private theorem exists_balanced_radii {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (h : a * b * r < 1) :
    ∃ rx ry : ℝ, 0 ≤ rx ∧ 0 ≤ ry ∧ rx * ry = r ^ 2 ∧
      a ^ 2 * rx < 1 ∧ b ^ 2 * ry < 1 := by
  refine ⟨r * b / a, r * a / b, div_nonneg (mul_nonneg hr hb.le) ha.le,
    div_nonneg (mul_nonneg hr ha.le) hb.le, ?_, ?_, ?_⟩
  · field_simp [ha.ne', hb.ne']
  · calc
      a ^ 2 * (r * b / a) = a * b * r := by field_simp [ha.ne']
      _ < 1 := h
  · calc
      b ^ 2 * (r * a / b) = a * b * r := by field_simp [hb.ne']
      _ < 1 := h

/-- The actual cross-factor disk admits two potentially distinct square-series
radii. No same-radius bound on the two Satake alphabets is imposed. -/
theorem exists_squareRadii_of_crossDisk
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (a : ι → ℂˣ) (b : κ → ℂˣ) (t : ℂ)
    (h : ∀ i j, ‖(a i : ℂ) * (b j : ℂ) * t‖ < 1) :
    ∃ rx ry : ℝ, 0 ≤ rx ∧ 0 ≤ ry ∧ rx * ry = ‖t‖ ^ 2 ∧
      (∀ i i', ‖(a i : ℂ) * star (a i' : ℂ) * (rx : ℂ)‖ < 1) ∧
      (∀ j j', ‖(b j : ℂ) * star (b j' : ℂ) * (ry : ℂ)‖ < 1) := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(a i : ℂ)‖)
    Finset.univ_nonempty
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => ‖(b j : ℂ)‖)
    Finset.univ_nonempty
  have ha₀ : 0 < ‖(a i₀ : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have hb₀ : 0 < ‖(b j₀ : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have hc : ‖(a i₀ : ℂ)‖ * ‖(b j₀ : ℂ)‖ * ‖t‖ < 1 := by
    simpa only [norm_mul] using h i₀ j₀
  obtain ⟨rx, ry, hrx, hry, hrs, hax, hby⟩ :=
    exists_balanced_radii ha₀ hb₀ (norm_nonneg t) hc
  refine ⟨rx, ry, hrx, hry, hrs, ?_, ?_⟩
  · intro i j
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrx]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hrx) hax
    rw [pow_two]
    exact mul_le_mul (hi₀ i (Finset.mem_univ i)) (hi₀ j (Finset.mem_univ j))
      (norm_nonneg _) ha₀.le
  · intro i j
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hry]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hry) hby
    rw [pow_two]
    exact mul_le_mul (hj₀ i (Finset.mem_univ i)) (hj₀ j (Finset.mem_univ j))
      (norm_nonneg _) hb₀.le

private theorem pair_weight_norm_le (a b t : ℂ) (d : ℕ) {rx ry : ℝ}
    (hrx : 0 ≤ rx) (hry : 0 ≤ ry) (hrs : rx * ry = ‖t‖ ^ 2) :
    ‖a * b * t ^ d‖ ≤ (2 : ℝ)⁻¹ * (‖a‖ ^ 2 * rx ^ d + ‖b‖ ^ 2 * ry ^ d) := by
  let x := ‖a * b * t ^ d‖
  let u := ‖a‖ ^ 2 * rx ^ d
  let w := ‖b‖ ^ 2 * ry ^ d
  have hU : 0 ≤ u := mul_nonneg (sq_nonneg _) (pow_nonneg hrx _)
  have hW : 0 ≤ w := mul_nonneg (sq_nonneg _) (pow_nonneg hry _)
  have hx : 0 ≤ x := norm_nonneg _
  have he : x ^ 2 = u * w := by
    simp only [x, u, w, norm_mul, norm_pow]
    calc
      _ = (‖a‖ ^ 2 * ‖b‖ ^ 2) * (‖t‖ ^ 2) ^ d := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm d 2, pow_mul]
      _ = _ := by rw [← hrs, mul_pow]; ring
  change x ≤ (2 : ℝ)⁻¹ * (u + w)
  by_contra! h
  have hgap : 0 < 2 * x - (u + w) := by linarith
  have htotal : 0 < 2 * x + (u + w) := by linarith
  nlinarith [mul_pos hgap htotal, sq_nonneg (u - w)]

/-- Apply the two genuinely separate square radii to every finite
degree slice. This retains the whole cross-factor disk for same-rank data. -/
theorem summable_pairDegree_of_squareRadii {D : ℕ → Type*} [∀ d, Fintype (D d)]
    (A B : ∀ d, D d → ℂ) (t : ℂ) {rx ry : ℝ}
    (hrx : 0 ≤ rx) (hry : 0 ≤ ry) (hrs : rx * ry = ‖t‖ ^ 2)
    (hA : Summable (fun d : ℕ => (∑ i : D d, ‖A d i‖ ^ 2) * rx ^ d))
    (hB : Summable (fun d : ℕ => (∑ i : D d, ‖B d i‖ ^ 2) * ry ^ d)) :
    Summable (fun d : ℕ => ∑ i : D d, ‖A d i * B d i * t ^ d‖) := by
  refine ((hA.add hB).mul_left (2 : ℝ)⁻¹).of_nonneg_of_le
    (fun _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) ?_
  intro d
  calc
    _ ≤ ∑ i : D d, (2 : ℝ)⁻¹ * (‖A d i‖ ^ 2 * rx ^ d + ‖B d i‖ ^ 2 * ry ^ d) :=
      Finset.sum_le_sum fun i _ => pair_weight_norm_le (A d i) (B d i) t d hrx hry hrs
    _ = _ := by simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]

#print axioms exists_squareRadii_of_crossDisk
#print axioms summable_pairDegree_of_squareRadii

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
