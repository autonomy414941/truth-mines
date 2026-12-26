module

public import TruthMines.Results.AdderCorner.Slope
public import TruthMines.Core.InformationTheory.DyadicLog
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certifying the query cost at a single point

On the left half, a positive derivative at r forces all earlier
derivatives to be positive, and bounds all later ones from above.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Real TruthMines.Core.InformationTheory

private theorem sandwich {a b l u : ℕ} (h : Grid.lower a b l = true)
    (h' : Grid.upper a b u = true) :
    Grid.val l ≤ log (a / (b : ℝ)) ∧ log (a / (b : ℝ)) ≤ Grid.val u :=
  ⟨Grid.log_lower h,Grid.log_upper h'⟩

private theorem check :
    0 < slope 0.21545 ∧ slope 0.21545 ≤ 0.00001 ∧ cost 0.21545 ≤ 0.76133 := by
  obtain ⟨h₁,h₂⟩ := sandwich (a := 100000) (b := 21545) (l := 1535026410) (u := 1535026420)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨h₃,h₄⟩ := sandwich (a := 100000) (b := 78455) (l := 242644970) (u := 242644980)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨h₅,h₆⟩ := sandwich (a := 178455) (b := 100000) (l := 579166280) (u := 579166290)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨h₇,h₈⟩ := sandwich (a := 121545) (b := 100000) (l := 195114370) (u := 195114380)
    (by decide +kernel) (by decide +kernel)
  rw [← neg_le_neg_iff,← log_inv,inv_div] at h₁ h₂ h₃ h₄
  have ha := log_two_lt_d9
  have hb := log_two_gt_d9
  unfold cost slope rate loss
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  norm_num [negMulLog_def,Grid.val,Grid.scale] at *
  refine ⟨?_,?_,?_⟩ <;> linarith

private theorem half {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : cost x ≤ 0.76134 := by
  obtain ⟨h₀,h₁,h₂⟩ := check
  have hm : (1:ℝ)/2 ∈ Set.Ioc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  have hr : (0.21545:ℝ) ∈ Set.Ioc (0:ℝ) (1/2) := ⟨by norm_num,by norm_num⟩
  rcases le_total x 0.21545 with h|h
  · have hs : MonotoneOn cost (Set.Icc 0 0.21545) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope)
        (convex_Icc ..) cost_continuous.continuousOn
      · rw [interior_Icc]
        exact fun z hz ↦ (cost_deriv hz.1 (by linarith [hz.2])).hasDerivWithinAt
      rw [interior_Icc]
      intro z hz
      have hh := convex_slope.le_max_of_mem_Icc (x := z) ⟨hz.1,by linarith [hz.2]⟩
        hm (z := 0.21545) ⟨hz.2.le,hr.2⟩
      rw [slope_half] at hh
      exact h₀.le.trans ((le_max_iff.mp hh).resolve_right h₀.not_ge)
    linarith only [hs ⟨hx,h⟩ ⟨hr.1.le,le_rfl⟩ h,h₂]
  · have hs : AntitoneOn (fun z ↦ cost z - z * 0.00001) (Set.Icc 0.21545 (1/2)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z ↦ slope z - 0.00001)
        (convex_Icc ..) (cost_continuous.sub (by fun_prop)).continuousOn
      · rw [interior_Icc]
        intro z hz
        have hd := (cost_deriv (x := z) (by linarith [hz.1]) (by linarith [hz.2])).sub
          ((hasDerivAt_id' z).mul_const 0.00001)
        simpa using hd.hasDerivWithinAt
      rw [interior_Icc]
      intro z hz
      exact sub_nonpos.mpr ((convex_slope.le_max_of_mem_Icc hr hm ⟨hz.1.le,hz.2.le⟩).trans
        (max_le h₁ (by rw [slope_half]; norm_num)))
    linarith only [hs ⟨le_rfl,hr.2⟩ ⟨h,hu⟩ h,h₂,hu]

theorem cost_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    loss x + 2 * log 2 * (1/2 - x*(1-x)) + 0.4 * binEntropy x ≤ 0.76134 := by
  change cost x ≤ _
  rcases le_total x (1/2) with h|h
  · exact half hx h
  · rw [← cost_flip]
    exact half (by linarith) (by linarith)

end TruthMines.AdderCorner
