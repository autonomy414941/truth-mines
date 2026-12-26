module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Slicing


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def foot (n : ℕ) (j : L3) : Y := fun t => sample n 0 (j t)

def span₃ (n : ℕ) (j : L3) : ℝ := max (π/n) ‖foot n j‖

def disp₃ (y : Y) : ℝ := ∑ t, (2 * Real.sin (y t / 2))^2

def green₃ (n : ℕ) (j : L3) := (disp₃ (foot n j))⁻¹

@[simp] lemma foot_zero (n : ℕ) : foot n 0 = 0 := by
  ext t
  simp [foot, sample]

@[simp] lemma disp₃_zero : disp₃ 0 = 0 := by simp [disp₃]

@[simp] lemma green_zero (n : ℕ) : green₃ n 0 = 0 := by simp [green₃]

lemma span_floor (n : ℕ) (j : L3) : π/n ≤ span₃ n j := le_max_left _ _

lemma span_pos {n : ℕ} (hn : 2 ≤ n) (j : L3) : 0 < span₃ n j :=
  (div_pos Real.pi_pos (cast_pos hn)).trans_le (span_floor _ _)

lemma span_inv {n : ℕ} (hn : 2 ≤ n) (j : L3) : (n:ℝ)⁻¹ ≤ span₃ n j := by
  rw [← one_div]
  exact (div_le_div_of_nonneg_right (by linarith [Real.two_le_pi] : 1 ≤ π)
    (cast_pos hn).le).trans (span_floor _ _)

lemma foot_le {n : ℕ} (hn : 2 ≤ n) {j : L3} (hj : j ∈ slab n) : ‖foot n j‖ ≤ π :=
  (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun t => by
    rw [Real.norm_eq_abs]
    exact sample_band hn (mem_slab.mp hj t)

lemma span_le {n : ℕ} (hn : 2 ≤ n) {j : L3} (hj : j ∈ slab n) : span₃ n j ≤ π :=
  max_le (div_le_self Real.pi_pos.le (show 1 ≤ (n:ℝ) by
    exact_mod_cast (by omega : 1 ≤ n))) (foot_le hn hj)

lemma span_eq {n : ℕ} (hn : 2 ≤ n) {j : L3} (hj : j ≠ 0) : span₃ n j = ‖foot n j‖ := by
  obtain ⟨t,ht⟩ : ∃ t, j t ≠ 0 := by
    by_contra! h'
    exact hj (funext h')
  apply max_eq_right
  exact (sample_high hn ht (x := 0) (by rw [abs_zero]; exact Real.pi_pos.le)).trans
    (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (foot n j) t)

lemma span_coord (n : ℕ) (j : L3) (t : Fin 3) : |foot n j t| ≤ span₃ n j := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (foot n j) t).trans (le_max_right _ _)

lemma span_fine {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    {i : Axis} {j : L3} {a : ℤ} (hh : combine i j a ≠ 0) :
    span₃ n j ≤ 2 * ‖fine n k (combine i j a)‖ := by
  have h := fine_large hn hk hh
  apply max_le (by linarith [norm_nonneg (fine n k (combine i j a))])
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro t
  rw [Real.norm_eq_abs]
  have h₁ := coord_abs (fine n k (combine i j a)) (i.succAbove t)
  rw [alias_coord, combine_other] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (sample n 0 (j t)) (sample n (k (i.succAbove t)) (j t))
  rw [abs_sub_comm _ (sample _ _ _), sample_shift, abs_div, abs_of_pos (cast_pos hn)] at h₂
  unfold foot
  linarith [div_le_div_of_nonneg_right (hk (i.succAbove t)) (cast_pos hn).le]

lemma disp₃_lower {c : ℝ} (hc : 0 < c)
    (hs : ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x) {y : Y} (hy : ‖y‖ ≤ π) :
    (c*‖y‖)^2 ≤ disp₃ y := by
  have hd : 0 ≤ disp₃ y := by unfold disp₃; positivity
  rw [← Real.le_sqrt (by positivity) hd, ← le_div_iff₀' hc]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro t
  rw [Real.norm_eq_abs, le_div_iff₀' hc, Real.le_sqrt (by positivity) hd]
  have ht : |y t| ≤ π := by simpa using (norm_le_pi_norm y t).trans hy
  have h := hs (y t/2) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
                           linarith [Real.pi_pos])
  calc
    _ ≤ (Real.sinc (y t/2)*|y t|)^2 := by gcongr
    _ = (2*Real.sin (y t/2))^2 := by rw [two_sin_half, mul_pow, sq_abs, mul_comm]; ring
    _ ≤ _ := Finset.single_le_sum (f := fun t => (2*Real.sin (y t/2))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ t)

lemma dispersion_lower {c : ℝ} (hc : 0 < c)
    (hs : ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x) {p : X} (he : extended p)
    (hp : p ≠ 0) : c^2 * ‖p‖^2 ≤ dispersion p := by
  have hh := radial_lower hc hs (direction_unit hp) (t := ‖p‖)
    (by rwa [radial_direction])
  conv_rhs => rw [← radial_direction p, dispersion_radial]
  rw [mul_comm (c^2)]
  gcongr
end

end TruthMines.Results.WilsonThinSlope
