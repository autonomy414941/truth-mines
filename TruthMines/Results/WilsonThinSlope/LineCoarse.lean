module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.InverseWaves


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def powerWire (n : ℕ) (k : X) (i : Axis) (a : ℤ) : ℝ :=
  ‖series i n ‖k‖ (k i) a‖^2

def lineError (n : ℕ) (k : X) (i : Axis) (j : L3) (a : ℤ) : ℝ :=
  |scaleGap n k i j a| * powerWire n k i a

lemma wireEnergy :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i, ∑ a ∈ band n, powerWire n k i a ≤ C := by
  obtain ⟨C,hC,H⟩ := energy_bound
  exact ⟨C,hC,fun n hn k hk i => H i n hn _ (norm_range hk) (k i)⟩

lemma line_main :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i j, j ∈ slab n →
      lineError n k i j 0 ≤ C * ‖k‖ * cutoff n j := by
  obtain ⟨C,hC,H⟩ := fine_bound
  obtain ⟨E,hE,h⟩ := wireEnergy
  refine ⟨14*C*E,by positivity,fun n hn k hk i j hj => ?_⟩
  have := cutoff_nn n j
  by_cases h0 : j = 0
  · have he := (combine_zero i j 0).mpr ⟨rfl,h0⟩
    rw [lineError, scaleGap, ite_eq_left he, h0, green_zero, sub_self, abs_zero, zero_mul]
    exact mul_nonneg (by positivity) (cutoff_nn _ _)
  have h₁ := (Finset.single_le_sum (f := powerWire n k i)
    (fun a _ => sq_nonneg _) (band_zero n)).trans (h n hn k hk i)
  have h₂ := H n hn k hk i j hj h0 0 (band_zero _)
  have h₃ := main_speed hn hk i hj
  refine (mul_le_mul h₂ h₁ (sq_nonneg _) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left h₃ _) hC.le) hE.le).trans
    (le_of_eq (by ring))

lemma line_rest :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i j, j ∈ slab n →
      ∑ a ∈ (band n).erase 0, lineError n k i j a ≤ C * ‖k‖ * ((span₃ n j)^2)⁻¹ := by
  obtain ⟨C,hC,H⟩ := coarse_bound
  obtain ⟨W,hW,F⟩ := wire_origin
  refine ⟨C*W^2*(2*π),by positivity,fun n hn k hk i j hj => ?_⟩
  have h₁ := (F i n hn _ (norm_range hk) _ (coord_abs k i)).2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ C/span₃ n j^2)).trans ?_)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
      (H n hn k hk i j hj a (Finset.mem_of_mem_erase ha)) (sq_nonneg _)
  · rw [show C/span₃ n j^2*(W^2*‖k‖^2) =
      C*W^2*‖k‖*‖k‖*((span₃ n j)^2)⁻¹ by ring]
    have := norm_zone hk
    gcongr

lemma line_coarse :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i j, j ∈ slab n →
      ∑ a ∈ band n, lineError n k i j a ≤ C * ‖k‖ * ((span₃ n j)^2)⁻¹ := by
  obtain ⟨C,hC,H⟩ := line_main
  obtain ⟨D,hD,J⟩ := line_rest
  refine ⟨D+C,by positivity,fun n hn k hk i j hj => ?_⟩
  rw [← Finset.sum_erase_add _ _ (band_zero n), add_mul, add_mul]
  exact add_le_add (J n hn k hk i j hj) ((H n hn k hk i j hj).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))

end

end TruthMines.Results.WilsonThinSlope
