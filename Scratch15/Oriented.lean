module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

/-! Passing a power bound through a finite sum of characters, including
the imaginary part lost by the single-window tests. -/

namespace Projection.Oriented
noncomputable section
set_option autoImplicit false

/-- Each summand has nonnegative real residual after its own mesh
correction c. The regular representation uses positive integer weights. -/
theorem isolate {ι : Type*} [Fintype ι] (a c w : ι → ℝ) {R : ℝ}
    (hw : ∀ i, 1 ≤ w i) (ha : ∀ i, 0 ≤ a i + c i)
    (hs : ∑ i, w i * a i ≤ R) (i : ι) :
    a i + c i ≤ R + ∑ j, w j * c j := by
  calc
    _ ≤ w i * (a i + c i) := le_mul_of_one_le_left (ha i) (hw i)
    _ ≤ ∑ j, w j * (a j + c j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (zero_le_one.trans (hw j)) (ha j))
        (Finset.mem_univ _)
    _ ≤ _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      exact add_le_add_left hs _

theorem propagate {R : ℝ → ℝ} {C : ℝ}
    (hbase : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → R x ≤ C)
    (hstep : ∀ x : ℝ, 1 ≤ x → R x ≤ C → R (2*x) ≤ C) :
    ∀ x : ℝ, 1 ≤ x → R x ≤ C := by
  have aux (n : ℕ) (x : ℝ) (h : 1 ≤ x) (hu : x ≤ 2^n) : R x ≤ C := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero] at hu
      exact hbase x h (hu.trans (by norm_num))
    | succ n ih =>
      rcases le_or_gt x 2 with hx|hx
      · exact hbase _ h hx
      · rw [pow_succ] at hu
        have hlo : 1 ≤ x/2 := by linarith
        simpa only [show 2*(x/2)=x by ring] using hstep _ hlo (ih _ hlo (by linarith))
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x (show (1:ℝ) < 2 by norm_num)
  exact aux n x hx hn.le

/-- The signed lag estimate controls 2Q(2x)−Q(x), which is enough even
for a complex character. Only a bounded initial interval is required. -/
theorem power (Q : ℝ → ℂ) {δ B C : ℝ} (hδ : δ < 1)
    (hbase : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → ‖Q x‖ * x^δ ≤ C)
    (hinc : ∀ x : ℝ, 1 ≤ x → ‖2*Q (2*x) - Q x‖ * x^δ ≤ B) :
    ∃ M : ℝ, ∀ x : ℝ, 1 ≤ x → ‖Q x‖ * x^δ ≤ M := by
  let r : ℝ := 2^δ
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r < 2 := by
    simpa [r] using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) hδ
  let M := max C (B*r/(2-r))
  have hc : B*r ≤ M*(2-r) := (div_le_iff₀ (by linarith : 0 < 2-r)).mp (le_max_right _ _)
  refine ⟨M, propagate (R:=fun x => ‖Q x‖*x^δ)
    (fun x h g => (hbase x h g).trans (le_max_left _ _)) ?_⟩
  intro x hx h
  have hp : 0 ≤ x := zero_le_one.trans hx
  have hn := norm_sub_le_norm_sub_add_norm_sub (2*Q (2*x)) (Q x) 0
  simp at hn
  have h1 := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hp δ)
  have h2 : 2 * ‖Q (2*x)‖ * x^δ ≤ B+M := by linarith only [h1,h,hinc x hx]
  rw [Real.mul_rpow (by norm_num) hp]
  change ‖Q (2*x)‖ * (r*x^δ) ≤ M
  linarith only [mul_le_mul_of_nonneg_right h2 hr.le, hc]

end
end Projection.Oriented
