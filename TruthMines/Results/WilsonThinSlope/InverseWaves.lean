module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Dispersion


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def scaleGap (n : ℕ) (k : X) (i : Axis) (j : L3) (a : ℤ) : ℝ :=
  (if combine i j a = 0 then 0 else (dispersion (fine n k (combine i j a)))⁻¹)
    - green₃ n j

def speed (n : ℕ) (k : X) (i : Axis) (a : ℤ) := ‖1-phase (sample n (k i) a)‖

lemma coarse_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i j, j ∈ slab n →
      ∀ a ∈ band n, |scaleGap n k i j a| ≤ C / span₃ n j^2 := by
  obtain ⟨c,hc,_,hs⟩ := sinc_floor
  refine ⟨((c/2)^2)⁻¹,by positivity,fun n hn k hk i j hj a ha => ?_⟩
  have h := span_pos hn j
  rw [scaleGap, div_eq_mul_inv, ← mul_inv]
  have h₁ : green₃ n j ∈ Icc 0 ((c/2)^2 * span₃ n j^2)⁻¹ := by
    by_cases h0 : j = 0
    · rw [h0, green_zero]
      exact ⟨le_rfl, by positivity⟩
    exact ⟨(inv_pos.mpr (green_strict hn hj h0)).le,
      inv_anti₀ (by positivity) (transverse_floor hc hs hn hj h0)⟩
  rw [abs_le]
  split
  · constructor <;> linarith [h₁.1,h₁.2]
  · rename_i hh
    have hrow := row_floor hc hs hn hk hj ha hh
    have h₂ := inv_anti₀ (by positivity) hrow
    have h₃ := inv_nonneg.mpr (le_trans (by positivity) hrow)
    constructor <;> linarith [h₁.1,h₁.2]

lemma fine_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i j, j ∈ slab n →
      j ≠ 0 → ∀ a ∈ band n, |scaleGap n k i j a| ≤
        C * (speed n k i a ^ 2 / span₃ n j ^ 4 + 12 * ‖k‖ * cutoff n j) := by
  obtain ⟨c,hc,_,hs⟩ := sinc_floor
  refine ⟨(((c/2)^2)^2)⁻¹,by positivity,fun n hn k hk i j hj h₀ a ha => ?_⟩
  have hh : combine i j a ≠ 0 := by simp [combine_zero, h₀]
  have h := span_pos hn j
  have hn' := cast_pos hn
  have hb := row_floor hc hs hn hk hj ha hh
  rw [scaleGap, ite_eq_right hh, green₃]
  refine (inv_gap h (by positivity) hb (transverse_floor hc hs hn hj h₀)).trans ?_
  refine (div_le_div_of_nonneg_right (dispersion_delta hn hk i j a) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (cutoff_lower hn hj) (by positivity)) _) (by positivity))
  rw [speed]
  exact le_of_eq (by field_simp)

lemma main_speed {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    (i : Axis) {j : L3} (hj : j ∈ slab n) :
    speed n k i 0 ^ 2 / span₃ n j ^ 4 ≤ 2 * ‖k‖ * cutoff n j := by
  have h := span_pos hn j
  have hn' := cast_pos hn
  have h₁ : speed n k i 0 ≤ ‖k‖/n := by
    refine (phase_move _).trans ?_
    rw [sample, Int.cast_zero, mul_zero, add_zero, abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (coord_abs k i) hn'.le
  rw [sq]
  refine (div_le_div_of_nonneg_right (mul_le_mul h₁ (h₁.trans (step_small hn hk j))
    (norm_nonneg _) (by positivity)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cutoff_lower hn hj) (by positivity))
  exact le_of_eq (by field_simp)

end

end TruthMines.Results.WilsonThinSlope
