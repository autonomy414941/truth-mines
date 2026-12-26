module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.LineCoarse
public import TruthMines.Results.WilsonThinSlope.Summation


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma wire_concentration :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i j,
      ∑ a ∈ band n, speed n k i a^2 / span₃ n j^4 * powerWire n k i a ≤
        C * ‖k‖ * (π^2 / (n * span₃ n j^4)) := by
  obtain ⟨C,hC,H⟩ := concentration
  refine ⟨C^2*(2/π),by positivity,fun n hn k hk i j => ?_⟩
  have h := span_pos hn j
  have hn' := cast_pos hn
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((C*‖k‖/n)^2 / span₃ n j^4)
    (fun a _ => ?_)) ?_
  · rw [powerWire, div_mul_eq_mul_div, ← mul_pow]
    have h₁ := H i n hn _ (norm_range hk) _ (coord_abs k i) a
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
  rw [band_card hn, nsmul_eq_mul]
  have ht := norm_zone hk
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg k)]

lemma line_fine :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i j, j ∈ slab n → j ≠ 0 →
      ∑ a ∈ band n, lineError n k i j a ≤
        C * ‖k‖ * (π^2 / (n * span₃ n j^4)) := by
  obtain ⟨C,hC,H⟩ := fine_bound
  obtain ⟨D,hD,J⟩ := wire_concentration
  obtain ⟨E,hE,F⟩ := wireEnergy
  refine ⟨C*(D+12*E),by positivity,fun n hn k hk i j hj h0 => ?_⟩
  have := cutoff_nn n j
  refine le_trans (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
    (H n hn k hk i j hj h0 a ha) (show 0 ≤ powerWire n k i a from sq_nonneg _)) ?_
  simp only [mul_assoc C, add_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hcut : cutoff n j ≤ π^2 / (n * span₃ n j^4) := min_le_right _ _
  refine (mul_le_mul_of_nonneg_left (add_le_add (J n hn k hk i j)
    (mul_le_mul (mul_le_mul_of_nonneg_left hcut (by positivity)) (F n hn k hk i)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))) hC.le).trans ?_
  exact le_of_eq (by ring)

lemma line_error :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i j, j ∈ slab n →
      ∑ a ∈ band n, lineError n k i j a ≤ C * ‖k‖ * cutoff n j := by
  obtain ⟨C,hC,H⟩ := line_coarse
  obtain ⟨D,hD,J⟩ := line_fine
  refine ⟨C+D,by positivity,fun n hn k hk i j hj => ?_⟩
  by_cases h0 : j = 0
  · subst j
    rw [cutoff_zero hn]
    exact (H n hn k hk i 0 hj).trans (by gcongr; linarith)
  rw [cutoff, mul_min_of_nonneg _ _ (by positivity)]
  exact le_min ((H n hn k hk i j hj).trans (by gcongr; linarith))
    ((J n hn k hk i j hj h0).trans (by gcongr; linarith))

end

end TruthMines.Results.WilsonThinSlope
