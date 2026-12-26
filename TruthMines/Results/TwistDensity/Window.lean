-- The Fourier normalization and window argument follow Core LargeSieve.Hybrid
-- (Apache-2.0). The conductor weight here selects the prescribed denominators.
module

public import TruthMines.Results.TwistDensity.Fractions

/-! # The cost of a height interval on a separated set of denominators -/

public section

namespace TruthMines.Results.TwistDensity

open MeasureTheory Set TruthMines.Core.NumberTheory.Analytic.LargeSieve
open TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid
open scoped SchwartzMap FourierTransform Classical

private theorem box_fourier :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Box) (N : ℕ), ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ,
      (∑ q ∈ B.D,
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * (Real.fourierChar (-(Real.log n * t)) : ℂ)‖ ^ 2) ≤
        C * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + B.L * T) * ‖a n‖ ^ 2 := by
  obtain ⟨c, W, hc, hW, hWlower⟩ := exists_window
  let K : ℝ := ∫ x : ℝ, ‖W x‖ ^ 2
  let D := 2 * Real.exp 2
  have hK : 0 ≤ K := integral_nonneg (fun _ => sq_nonneg _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(K + 1) * (D + 3) / c ^ 2, by positivity, ?_⟩
  intro B N T hT a
  have hTpos : 0 < T := by linarith
  have hh : 0 < T⁻¹ := inv_pos.mpr hTpos
  let Q := B.D.sup id
  let w (q : ℕ) : ℝ := if q ∈ B.D then 1 else 0
  have hw : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ w q := fun q _ => by unfold w; split <;> norm_num
  have he (f : ℕ → ℝ) : (∑ q ∈ Finset.Icc 1 Q, w q * f q) = ∑ q ∈ B.D, f q := by
    have hd : (Finset.Icc 1 Q).filter (· ∈ B.D) = B.D := by
      ext q
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h => h.2, fun h => ⟨⟨B.positive q h, Finset.le_sup (f := id) h⟩,h⟩⟩
    simp only [w, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hd]
  have hb := density_hybrid_window_of_bound N Q W c T⁻¹ T hc hh
    (by rw [inv_mul_cancel₀ hTpos.ne']) hWlower a w
    (fun n => D * n * T⁻¹ + B.L + 2) hw
    (density_integrated_localized_of_bound N Q W T⁻¹ hh a w _ hw (by
      intro x
      rw [he]
      exact localized B N x _ hh ((inv_le_one₀ hTpos).mpr hT) W hW a))
  rw [he] at hb
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hh 2) (pow_pos hc 2))
  apply hb.trans
  rw [← mul_assoc (T⁻¹ ^ 2 * c ^ 2), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hq2 := B.one_le
  have he : 0 ≤ ‖a n‖ ^ 2 := sq_nonneg _
  have ha : D * n + (B.L + 2) * T ≤ (D + 3) * (n + B.L * T) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) hTpos.le,
      mul_nonneg hD (mul_nonneg (by linarith : 0 ≤ B.L) hTpos.le), Nat.cast_nonneg (α := ℝ) n]
  have hbase : 0 ≤ (D + 3) * (n + B.L * T) := by positivity
  change T⁻¹ * K * ((D * n * T⁻¹ + B.L + 2) * ‖a n‖ ^ 2) ≤ _
  calc
    _ = T⁻¹ ^ 2 * ((K * (D * n + (B.L + 2) * T)) * ‖a n‖ ^ 2) := by
      field_simp
      ring
    _ ≤ T⁻¹ ^ 2 * (((K + 1) * ((D + 3) * (n + B.L * T))) * ‖a n‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ he
      exact (mul_le_mul_of_nonneg_left ha hK).trans
        (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hbase)
    _ = _ := by field_simp

theorem box_hybrid_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Box) (N : ℕ), ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℂ,
      (∑ q ∈ B.D,
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
            a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + B.L * T) * ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := box_fourier
  refine ⟨(2 * Real.pi) * C, by positivity, ?_⟩
  intro B N T hT a
  have hk : 0 ≤ 2 * Real.pi := by positivity
  have h' := mul_le_mul_of_nonneg_left (h B N T hT a) hk
  rw [← mul_assoc] at h'
  apply le_trans _ h'
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ _
  exact height_rescale (by linarith) N (fun n => a n * χ (n : ZMod q))

end TruthMines.Results.TwistDensity
