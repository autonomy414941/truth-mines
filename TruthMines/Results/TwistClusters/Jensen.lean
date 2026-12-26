module

public import TruthMines.Results.TwistClusters.Statement
public import TruthMines.Results.HybridDensity.Completion
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LocalCount

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # From multiplicities to a large mollified deviation -/

open Metric MeromorphicOn TruthMines.Core.NumberTheory.Analytic

variable {g f : ℂ → ℂ} {z : ℂ} {r R : ℝ}

structure Multiple (f g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  factor : ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ g = f * h

theorem Multiple.diff (h : Multiple f g) : Differentiable ℂ g := by
  obtain ⟨a,ha,rfl⟩ := h.factor
  exact h.entire.mul ha

theorem Multiple.zero (h : Multiple f g) (hz : f z = 0) : g z = 0 := by
  obtain ⟨a,_,rfl⟩ := h.factor
  simp [hz]

theorem Multiple.order (h : Multiple f g) {c : ℂ} (hc : g c ≠ 0) (w : ℂ) :
    analyticOrderNatAt f w ≤ analyticOrderNatAt g w := by
  have finite {u : ℂ → ℂ} (hu : Differentiable ℂ u) (hn : u c ≠ 0) :
      analyticOrderAt u w ≠ ⊤ := by
    have hh : AnalyticOnNhd ℂ u Set.univ := fun v _ => hu.analyticAt v
    refine hh.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ c) (Set.mem_univ w) ?_
    rw [(hu.analyticAt c).analyticOrderAt_eq_zero.mpr hn]
    simp
  obtain ⟨a,ha,rfl⟩ := h.factor
  rw [Pi.mul_apply] at hc
  rw [analyticOrderNatAt_mul (h.entire.analyticAt w) (ha.analyticAt w)
    (finite h.entire (left_ne_zero_of_mul hc)) (finite ha (right_ne_zero_of_mul hc))]
  exact Nat.le_add_right _ _

theorem Multiple.jensen (h : Multiple f g) {Z : Finset ℂ} {m : ℕ}
    (hm : m ≤ ∑ w ∈ Z, analyticOrderNatAt f w)
    (hr : 0 < r) (hR : r < R) (hz : ∀ w ∈ Z, dist w z ≤ r)
    {B M : ℝ} (hB : 1 ≤ ‖g z‖ * B) (hM : 1 ≤ M)
    (hhigh : ∀ w ∈ closedBall z R, ‖g w‖ ≤ M) :
    (m : ℝ) * Real.log (R / r) ≤ Real.log (M * B) := by
  have hg := h.diff
  have hn : g z ≠ 0 := by intro he; norm_num [he] at hB
  have hn' := norm_pos_iff.mpr hn
  have hR' : 0 < R := by linarith
  have ha : AnalyticOnNhd ℂ g (closedBall z |R|) := fun w _ => hg.analyticAt w
  have hj := ha.sum_divisor_le (r := r) (R := R) (by positivity)
    (by simpa only [abs_of_pos hr,abs_of_pos hR']) hM hn (fun w hw => hhigh w
      (by simpa only [abs_of_pos hR'] using sphere_subset_closedBall hw))
  rw [abs_of_pos hr] at hj
  have he : (m : ℤ) ≤ ∑ᶠ w, divisor g (closedBall z r) w := by
    refine le_trans ?_ (sum_analyticOrderNat_le_disc hg _ _ Z (fun w hw => mem_closedBall.mpr (hz w hw)))
    exact_mod_cast hm.trans (sum_le_sum fun w _ => h.order hn w)
  have hl := (le_div_iff₀ (Real.log_pos ((one_lt_div hr).mpr hR))).mp
    (le_trans (by exact_mod_cast he : (m : ℝ) ≤ (↑(∑ᶠ w, divisor g (closedBall z r) w) : ℝ)) hj)
  refine hl.trans (Real.log_le_log (by positivity) ((div_le_iff₀ hn').mpr ?_))
  rw [mul_assoc, mul_comm B]
  exact le_mul_of_one_le_right (by linarith) hB

theorem Multiple.large (h : Multiple f g) {Z : Finset ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hcount : m ≤ ∑ w ∈ Z, analyticOrderNatAt f w)
    (hr : 0 < r) (hz : ∀ w ∈ Z, f w = 0 ∧ dist w z ≤ r)
    (hgood : 1 / 2 ≤ ‖g z‖) :
    ∃ w : ℂ, dist w z ≤ 2*r ∧ Real.exp (m * Real.log 2) / 4 ≤ ‖g w - 1‖ := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall z (2*r)).exists_isMaxOn
    (nonempty_closedBall.mpr (by linarith)) (h.diff.continuous.sub (continuous_const : Continuous fun _ : ℂ => (1:ℂ))).norm.continuousOn
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr (show Z ≠ ∅ by
    intro he; rw [he,sum_empty] at hcount; omega)
  have hw1 : 1 ≤ ‖g w - 1‖ := by
    have hi : v ∈ closedBall z (2*r) := mem_closedBall.mpr (by linarith [(hz v hv).2])
    simpa [h.zero (hz v hv).1] using hmax hi
  have hj := h.jensen hcount hr (by linarith : r < 2*r) (fun u hu => (hz u hu).2)
    (by linarith : 1 ≤ ‖g z‖ * 2) (by linarith : 1 ≤ 2 * ‖g w - 1‖) (by
      intro u hu
      have hm : ‖g u - 1‖ ≤ ‖g w - 1‖ := hmax hu
      linarith [norm_le_norm_sub_add (g u) 1,norm_one (α := ℂ)])
  rw [mul_div_cancel_right₀ _ hr.ne'] at hj
  refine ⟨w,mem_closedBall.mp hw,?_⟩
  have he := Real.exp_le_exp.mpr hj
  rw [Real.exp_log (by positivity)] at he
  linarith

end TruthMines.Results.TwistClusters
