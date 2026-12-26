module

public import TruthMines.Results.NeumannSlicing.Counting
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The slicing fraction in low dimensions and against Kröger's

The fraction is `8/(3π)` in the plane and `3/4` in dimension three. In every dimension it
exceeds Kröger's fraction `2/(d+2)`.
-/

open MeasureTheory Metric
open scoped Real

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

open NeumannCount

theorem ball_gamma (d : ℕ) : ballMass d 1 = √π^d / Real.Gamma (d/2 + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : ball (0 : Space 0) 1 = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0]
    have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage_equiv
      Set.univ
    simp only [Set.preimage_univ] at h1
    simp [ballMass, h, Measure.real, h1, volume_pi]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hg : 0 < Real.Gamma (d/2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [ballMass, Measure.real, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    exact ENNReal.toReal_ofReal (by positivity)

private lemma ball_recursion (d : ℕ) :
    ballMass (d+2) 1 = ballMass d 1 * (2 * π / (d + 2)) := by
  have hd : (0:ℝ) < (d:ℝ)/2 + 1 := by positivity
  have hg : Real.Gamma (d/2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos hd).ne'
  rw [ball_gamma, ball_gamma, show (((d + 2 : ℕ) : ℝ))/2 + 1 = ((d:ℝ)/2 + 1) + 1 by
    push_cast; ring, Real.Gamma_add_one hd.ne', pow_add, Real.sq_sqrt Real.pi_pos.le]
  field_simp

private lemma ball_zero : ballMass 0 1 = 1 := by
  rw [ball_gamma]
  simp

private lemma ball_one : ballMass 1 1 = 2 := by
  rw [ball_gamma, Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

private lemma ball_two : ballMass 2 1 = π := by
  rw [ball_recursion 0, ball_zero]
  norm_num

private lemma ball_three : ballMass 3 1 = 4 * π / 3 := by
  rw [ball_recursion 1, ball_one]
  norm_num
  ring

theorem slicingFraction_two_proof : slicingFraction 2 = 8 / (3 * π) := by
  rw [slicingFraction, ball_two, show 2 - 1 = 1 from rfl, ball_one]
  norm_num

theorem slicingFraction_three_proof : slicingFraction 3 = 3 / 4 := by
  rw [slicingFraction, ball_three, show 3 - 1 = 2 from rfl, ball_two]
  have := Real.pi_pos.ne'
  push_cast
  field_simp
  norm_num

private lemma ball_ratio : ∀ n : ℕ, ballMass (n+1) 1 ≤ 2 * ballMass n 1
  | 0 => by rw [ball_one, ball_zero]; norm_num
  | 1 => by rw [ball_two, ball_one]; linarith [Real.pi_le_four]
  | n+2 => by
    have hn : 0 < ballMass n 1 := by
      rw [ball_gamma]
      have := Real.Gamma_pos_of_pos (show (0:ℝ) < (n:ℝ)/2 + 1 by positivity)
      have := Real.pi_pos
      positivity
    rw [show n + 2 + 1 = (n+1) + 2 from rfl, ball_recursion (n+1), ball_recursion n]
    have h : 2 * π / (((n+1 : ℕ):ℝ) + 2) ≤ 2 * π / ((n:ℝ) + 2) := by
      have := Real.pi_pos
      gcongr
      linarith
    have h0 : 0 ≤ 2 * π / (((n+1 : ℕ):ℝ) + 2) := by have := Real.pi_pos; positivity
    calc _ ≤ 2 * ballMass n 1 * (2 * π / ((n:ℝ) + 2)) :=
          mul_le_mul (ball_ratio n) h h0 (by positivity)
      _ = _ := by ring

/-- The slicing fraction exceeds Kröger's fraction in every dimension. -/
theorem kroger_lt_slicingFraction_proof {d : ℕ} (hd : 1 ≤ d) : 2 / ((d:ℝ) + 2) < slicingFraction d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h := ball_ratio n
  have hb : 0 < ballMass (n+1) 1 := mass_pos (n+1) one_pos
  rw [slicingFraction, Nat.add_sub_cancel, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hn hb.le, mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n + 1 + 2 by positivity)]

/-- Planar form. By min-max, the eigenvalues `0 = μ₀ ≤ μ₁ ≤ …` of a bounded open set with
discrete Neumann spectrum satisfy `μ_k |Ω| ≤ (3π²/2) k`. Kröger's bound is `8πk`, and `4πk` is conjectured. -/
theorem neumann_planar_proof {k : ℕ} {Ω : Set (Space 2)} (hm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) {Λ : ℝ} (hΛ : 0 < Λ)
    (hk : (3 * π^2 / 2) * k < Λ * volume.real Ω) : ManyBelow Ω Λ k := by
  refine neumann_slicing_proof le_rfl hm hΩ hΛ ?_
  change _ < _ * (_ * ballMass 2 1 * _)
  have hp := Real.pi_pos
  rw [slicingFraction_two_proof, ball_two, div_pow, Real.sq_sqrt hΛ.le]
  have he : 8 / (3 * π) * (volume.real Ω * π * (Λ / (2 * π)^2)) =
      Λ * volume.real Ω / (3 * π^2 / 2) := by
    field_simp
    ring
  rw [he, lt_div_iff₀ (by positivity)]
  linarith

end TruthMines.Results.NeumannSlicing
