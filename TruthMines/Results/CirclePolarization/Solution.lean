module

public import TruthMines.Results.CirclePolarization.Statement
import TruthMines.Results.CirclePolarization.Equilibrium
import TruthMines.Results.CirclePolarization.Stability

/-!
# Simultaneous optimization on the circle

The bound for a single direction and the entire family of concave integral
bounds have exactly the same extremizers. The weight order is fixed. We fix
the first angle at zero to remove rotations in the uniqueness assertion.
-/

open MeasureTheory Set Real

noncomputable section

namespace TruthMines.Results.CirclePolarization

open TruthMines.CirclePolarization

public theorem integrable : Claim.integrable :=
  fun ha hw hφ hi => ha.integrable hw hφ hi

public theorem concave_order : Claim.concave_order :=
  fun ha hw hφ hi => ha.concave_order hw hφ hi

public theorem balanced_eq : Claim.balanced_eq :=
  fun ha hw hb hφ hi => ha.balanced_eq hw hb hφ hi

public theorem eq_iff_balanced : Claim.eq_iff_balanced :=
  fun ha hw hφ hi => ha.eq_iff_balanced hw hφ hi

public theorem exists_balanced : Claim.exists_balanced :=
  fun hw => TruthMines.CirclePolarization.exists_balanced hw

public theorem balanced_unique : Claim.balanced_unique :=
  fun hw ha hb hfa hfb => TruthMines.CirclePolarization.balanced_unique hw ha hb hfa hfb

public theorem simultaneous_iff : Claim.simultaneous_iff := by
  intro n _ a w ha hw
  constructor
  · intro h
    exact (ha.eq_iff_balanced hw neg_inv_strict (neg_inv_admissible _)).mp
      (h _ neg_inv_strict.concaveOn (neg_inv_admissible _))
  · exact fun hb _ hφ hi => ha.balanced_eq hw hb hφ hi

/-- The worst-direction and distributional extremal problems agree.
The first conjunct records attainment of the strong polarization bound. -/
public theorem polarization : Claim.polarization := by
  intro n _ a w ha hw
  have H := ha.fiber hw 0
  rw [simultaneous_iff ha hw]
  by_cases hb : Balanced w a
  · refine ⟨⟨_, H.regular 0, ?_⟩, fun _ => hb, fun _ y hy => ?_⟩
    · rw [hb.potential_eq ha.separated (H.regular 0), H.level]
      simp
    · rw [hb.potential_eq ha.separated hy]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · obtain ⟨i, hi⟩ := H.exists_below hw ha.separated hb
    rw [zero_pow (by decide : 2 ≠ 0), add_zero] at hi
    exact ⟨⟨_, H.regular i, hi.le⟩, fun h => (hi.not_ge (h _ (H.regular i))).elim,
      fun h => (hb h).elim⟩

public theorem simultaneousCirclePolarization_proved : Claim.simultaneousCirclePolarization_proved := by
  intro n hn w hw
  obtain ⟨a, ha, ha0, hfa⟩ := TruthMines.CirclePolarization.exists_balanced hw
  refine ⟨a, ⟨ha, ha0, (simultaneous_iff ha hw).mpr hfa⟩, ?_⟩
  rintro b ⟨hb, hb0, hfb⟩
  funext j
  simpa only [ha0, hb0, sub_zero] using TruthMines.CirclePolarization.balanced_unique hw hb ha
    ((simultaneous_iff hb hw).mp hfb) hfa j

public theorem reciprocal_stability : Claim.reciprocal_stability :=
  fun ha hw hm hmw => ha.reciprocal_stability hw hm hmw

end TruthMines.Results.CirclePolarization
