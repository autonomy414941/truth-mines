module

public import TruthMines.Results.AbcDensity.Critical
public import TruthMines.Results.AbcDensity.Results
public import TruthMines.Results.AbcDensity.SignedUpper

/-!
# Sharp secondary terms for two counts of abc triples

These limits concern the logarithm of the count divided by its main
power of X. The normalization is √(log X / log log X). The lower
bounds in Results apply also for smaller positive main exponents.
-/

@[expose] public section

open Filter Real TruthMines.Core.NumberTheory.AbcCounting
open scoped Topology

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c t D R : ℝ} {f : ℝ → ℝ}

lemma log_count_limit (hl : ∀ r < R, ∀ᶠ X in atTop, estimate D r X < f X)
    (hu : ∀ r > R, ∀ᶠ X in atTop, f X < estimate D r X) :
    Tendsto (fun X => log (f X / X^D) / scale (log X)) atTop (𝓝 R) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [hl r hr,eventually_gt_atTop (0:ℝ),
      tendsto_log_atTop.eventually_gt_atTop 1] with X he hx hh
    have hp := estimate_pos D r hx
    have hq : 0 < X^D := by positivity
    rw [lt_div_iff₀ (scale_pos hh),lt_log_iff_exp_lt (div_pos (hp.trans he) hq),lt_div_iff₀ hq,mul_comm]
    exact he
  · intro r hr
    filter_upwards [hu r hr,hl (R-1) (by linarith),eventually_gt_atTop (0:ℝ),
      tendsto_log_atTop.eventually_gt_atTop 1] with X he hl' hx hh
    have hp := (estimate_pos D (R-1) hx).trans hl'
    have hq : 0 < X^D := by positivity
    rw [div_lt_iff₀ (scale_pos hh),log_lt_iff_lt_exp (div_pos hp hq),div_lt_iff₀ hq,mul_comm]
    exact he

/-- Sharp secondary term in Kane's individual-radical formulation. -/
theorem mazur_limit_aux (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 2 ≤ a+b+c) :
    Tendsto (fun X : ℝ => log (((mazur a b c X).ncard:ℝ) / X^(a+b+c-1)) /
      √(log X / log (log X))) atTop
      (𝓝 (2*(√(2*(1-a)) + √(2*(1-b)) + √(2*(1-c))))) :=
  log_count_limit (f := fun X => ((mazur a b c X).ncard:ℝ))
    (D := a+b+c-1) (R := exponent a b c)
    (fun _ hr => mazur_lower_aux ha ha' hb hb' hc hc' (by linarith) hr)
    (fun _ hr => signed_bound (coverage (by linarith)) ha ha' hb hb' hc hc'
      (by linarith) hr)

/-- Sharp secondary term for positive primitive triples with
rad(abc) strictly less than c^t. -/
theorem product_limit_aux (ht : 2 ≤ t) (ht' : t ≤ 3) :
    Tendsto (fun X : ℝ => log (((box t X).ncard:ℝ) / X^(t-1)) /
      √(log X / log (log X))) atTop (𝓝 (2*√(6*(3-t)))) :=
  log_count_limit (f := fun X => ((box t X).ncard:ℝ)) (D := t-1)
    (fun _ hr => product_lower_aux (by linarith) ht' hr)
    (fun _ hr => product_bound (coverage (by linarith)) (by linarith) ht' hr)

end TruthMines.Results.AbcDensity
