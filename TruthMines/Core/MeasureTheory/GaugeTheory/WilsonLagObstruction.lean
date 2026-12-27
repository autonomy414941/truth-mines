module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourWindow
public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagCriterion

/-!
# Necessary lag inequalities for the matched Wilson boxes

The period used for a probe may differ from both partition periods.
These are obstructions only. A small lag statistic does not give a
bound on the short partition ratio.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect

open WilsonShapeTwo WilsonThermal WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

variable {s N : ℕ} [NeZero s] {β x : ℝ}

abbrev ProbeSpace (N s : ℕ) [NeZero s] :=
  gaugeFixed (N := N) (S := axes (4*s) (4*s) (4*s))

def ProbeBudget (N : ℕ) (hβ : 0 ≤ β) (s : ℕ) [NeZero s] (x : ℝ) : Prop :=
  let T := transfer N (axes (4*s) (4*s) (4*s)) hβ
  ∀ {K : Type} [Fintype K] {A : K → ProbeSpace N s →L[ℂ] ProbeSpace N s}
    {B r : K → ℝ} {ρ : ℝ} {i d p : ℕ},
    0 < d → d ≤ 3*s → i+3*s < p → 0 ≤ ρ → ρ^(3*s) = x →
    (∀ a m, 0 < m → T.mean (3*s*m) 0 (A a) = 0) →
    T.LagData p i d A B r ρ → ∑ a, r a^(3*s) ≤ x

theorem ProbeBudget.of_ratio (hβ : 0 ≤ β) (hx : x < 1)
    (h : ratio N β (3*s) (4*s) (4*s) (4*s) ≤ 1+twoMode x) : ProbeBudget N hβ s x := by
  let T := transfer N (axes (4*s) (4*s) (4*s)) hβ
  have hu : T.defect (3*s) ≤ twoMode x := by
    unfold T
    rw [to_ratio]
    linarith only [h]
  intro K _ A B r ρ i d p hd ht hp hρ he hm hg
  rw [← he] at hx hu ⊢
  exact T.lag_criterion hd ht hp hρ hx hu hm hg

theorem Test.probe_budget (h : Test N β s) (hβ : 0 ≤ β) :
    ProbeBudget N hβ s 0.0049875 :=
  ProbeBudget.of_ratio hβ (by norm_num) (h.trans (by norm_num [twoMode]))

theorem Node.probe_budget (h : Node s β 0.004) (hβ : 0 ≤ β) :
    ProbeBudget 2 hβ s 0.00297149 := by
  apply ProbeBudget.of_ratio hβ (by norm_num)
  have he := Real.exp_le_exp.mpr (le_sub_iff_add_le.mp h)
  unfold logRatio at he
  rw [Real.exp_add,Real.exp_log (ratio_pos _ _ _ _ _ _),
    Real.exp_log (by norm_num : (0:ℝ) < 1.004975^2)] at he
  apply le_of_mul_le_mul_right _ (Real.exp_pos 0.004)
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.004) 4) (by norm_num [twoMode])))
  norm_num [twoMode,Finset.sum_range_succ,Nat.factorial]

end TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect
