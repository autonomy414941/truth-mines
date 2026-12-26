module
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
open Complex Metric Real

@[expose] public section
noncomputable section
namespace TruthMines.Results.AngularHecke

/-- No zero anywhere on the closed disc in the rescaled variable. -/
def Clear (f : ℂ → ℂ) (r : ℝ) : Prop := ∀ w : ℂ, ‖w‖ ≤ r → f w ≠ 0

private theorem center_of_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (hs : r ≤ 1 / 2) {w : ℂ} (hw : ‖w‖ ≤ r) (hz : f w = 0) :
    ‖f 0‖ ≤ 2 * r * circleAverage (fun x => ‖f x‖) 0 1 := by
  have h : DiffContOnCl ℂ f (ball 0 |(1 : ℝ)|) := hf.diffContOnCl
  have hi : w ∈ ball (0 : ℂ) |(1 : ℝ)| := by
    simp only [mem_ball, dist_zero_right, abs_one]
    linarith
  let g : ℂ → ℂ := fun x => ((x - 0) / (x - w)) • f x
  have hg : circleAverage g 0 1 = 0 := (h.circleAverage_smul_div hi).trans hz
  have hn (x : ℂ) (hx : x ∈ sphere (0 : ℂ) 1) : x - w ≠ 0 := by
    simp only [mem_sphere, dist_zero_right] at hx
    intro he
    rw [sub_eq_zero.mp he] at hx
    linarith
  have hc : ContinuousOn g (sphere 0 1) :=
    ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) hn).smul hf.continuous.continuousOn
  have hd : circleAverage (fun x => f x - g x) 0 1 = f 0 := by
    rw [circleAverage_fun_sub (hf.continuous.continuousOn.circleIntegrable zero_le_one)
      (hc.circleIntegrable zero_le_one), hg, sub_zero, h.circleAverage]
  calc
    ‖f 0‖ = ‖circleAverage (fun x => f x - g x) 0 1‖ := congrArg _ hd.symm
    _ ≤ circleAverage (fun x => ‖f x - g x‖) 0 1 := norm_circleAverage_le_circleAverage_norm
    _ ≤ circleAverage (fun x => (2 * r) • ‖f x‖) 0 1 := by
      refine circleAverage_mono (f₁ := fun x => ‖f x - g x‖) (f₂ := fun x => (2 * r) • ‖f x‖)
        ((hf.continuous.continuousOn.sub hc).norm.circleIntegrable zero_le_one)
        ((continuous_const.mul hf.continuous.norm).continuousOn.circleIntegrable zero_le_one) ?_
      intro x hx
      rw [abs_one] at hx
      have hne := hn x hx
      have hnx : ‖x‖ = 1 := by simpa using hx
      have he : f x - g x = (-w / (x - w)) * f x := by
        simp only [g, smul_eq_mul, sub_zero]
        field_simp
        ring
      rw [he, norm_mul, norm_div, norm_neg, smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hl : 1 / 2 ≤ ‖x - w‖ := by linarith [norm_sub_norm_le x w]
      apply (div_le_iff₀ (by linarith : 0 < ‖x - w‖)).mpr
      nlinarith
    _ = _ := circleAverage_fun_smul

open scoped Classical in
private theorem center_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (hs : r ≤ 1 / 2) :
    ‖f 0‖ ≤ 2 * r * circleAverage (fun x => 1 + ‖f x‖ ^ 2) 0 1 +
      (if Clear f r then 1 else 0) * (1 / r) := by
  have hi : CircleIntegrable (fun x => 1 + ‖f x‖ ^ 2) 0 1 :=
    (continuous_const.add (hf.continuous.norm.pow 2)).continuousOn.circleIntegrable zero_le_one
  have hj : CircleIntegrable (fun x => ‖f x‖) 0 1 :=
    hf.continuous.norm.continuousOn.circleIntegrable zero_le_one
  by_cases h : Clear f r
  · rw [ite_eq_left h, one_mul]
    have hmean : circleAverage f 0 1 = f 0 := hf.diffContOnCl.circleAverage
    calc
      ‖f 0‖ = ‖circleAverage f 0 1‖ := congrArg _ hmean.symm
      _ ≤ circleAverage (fun x => ‖f x‖) 0 1 := norm_circleAverage_le_circleAverage_norm
      _ ≤ circleAverage (fun x => (2 * r) • (1 + ‖f x‖ ^ 2) + 1 / r) 0 1 := by
        refine circleAverage_mono hj
          (ContinuousOn.circleIntegrable zero_le_one
            ((continuous_const.mul (continuous_const.add
              (hf.continuous.norm.pow 2))).add continuous_const).continuousOn) ?_
        intro x _
        rw [smul_eq_mul]
        apply le_of_mul_le_mul_left _ hr
        have h1 : r * (1 / r) = 1 := by field_simp
        rw [mul_add, h1]
        nlinarith [sq_nonneg (r * ‖f x‖ - 1), sq_nonneg (r * ‖f x‖)]
      _ = _ := by
        rw [circleAverage_fun_add (show CircleIntegrable (fun x => (2 * r) • (1 + ‖f x‖ ^ 2)) 0 1 from hi.const_smul) (continuous_const.continuousOn.circleIntegrable
          zero_le_one), circleAverage_fun_smul, circleAverage_const, smul_eq_mul]
  · rw [ite_eq_right h, zero_mul, add_zero]
    unfold Clear at h
    push Not at h
    obtain ⟨w, hw, hz⟩ := h
    refine (center_of_zero hf hr hs hw hz).trans (mul_le_mul_of_nonneg_left
      (circleAverage_mono hj hi ?_) (by positivity))
    intro x _
    nlinarith [sq_nonneg (‖f x‖ - 1)]

open scoped Classical in
/-- Finite family version of the central disc extraction. The smooth weight
and the (constant in the complex variable) mollifier may be absorbed in f. -/
theorem disc_count (s : Finset ℕ) (f : ℕ → ℂ → ℂ)
    (hf : ∀ k ∈ s, Differentiable ℂ (f k))
    {r A B : ℝ} (hr : 0 < r) (hs : r ≤ 1 / 2)
    (h₁ : A ≤ ∑ k ∈ s, ‖f k 0‖)
    (h₂ : ∀ x : ℂ, ‖x‖ = 1 → ∑ k ∈ s, ‖f k x‖ ^ 2 ≤ B) :
    r * (A - 2 * r * (s.card + B)) ≤
      ((s.filter fun k => Clear (f k) r).card : ℝ) := by
  let g : ℕ → ℂ → ℝ := fun k x => 1 + ‖f k x‖ ^ 2
  have hi (k) (hk : k ∈ s) : Continuous (g k) :=
    continuous_const.add ((hf k hk).continuous.norm.pow 2)
  have havg : ∑ k ∈ s, circleAverage (g k) 0 1 ≤ (s.card : ℝ) + B := by
    rw [← circleAverage_fun_sum (f := g)
      (fun k hk => (hi k hk).continuousOn.circleIntegrable zero_le_one)]
    refine circleAverage_mono_on_of_le_circle
      ((continuous_finsetSum s hi).continuousOn.circleIntegrable zero_le_one) ?_
    intro x hx
    have hx' : ‖x‖ = 1 := by simpa using hx
    simp only [g, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact add_le_add_right (h₂ x hx') _
  have hsum := h₁.trans (Finset.sum_le_sum fun k hk => center_bound (hf k hk) hr hs)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole] at hsum
  rw [mul_comm, ← le_div_iff₀ hr, div_eq_mul_one_div]
  apply sub_le_iff_le_add'.mpr
  exact hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left havg (by positivity)) _)

end TruthMines.Results.AngularHecke
