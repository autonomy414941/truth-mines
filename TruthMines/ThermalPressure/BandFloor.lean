module

public import TruthMines.ThermalPressure.Fluctuation
public import TruthMines.ThermalPressure.Step
public import TruthMines.ThermalPressure.StepEstimates

/-!
# Uniformly positive magnetic weight at finite positive energy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem dress_loop (β : ℝ) {L : ℕ} [NeZero L] (f : Face L) :
    dress β (loop f).M = (loop f).M := by
  rw [dress, mul_assoc, (observable_commute (loop f) (wall Finset.univ β)).eq,
    ← mul_assoc, wall_add, neg_add_cancel, wall_zero, one_mul]

/-- Uniform tightness at the large-energy end. This uses a single step,
without iterating or sending the period to infinity. -/
theorem magnetic_tail {β ε : ℝ} (hβ : 0 < β) (he : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (L : ℕ) [NeZero L] (f : Face L) (p : ℕ), 3 ≤ p → ∀ r : ℝ,
      below (transfer 2 (cube L) hβ.le) p r (loop f).M ≤ 2*r^2*M^2 + 2*ε := by
  obtain ⟨M,hm,h⟩ := local_step hβ 4 8 he
  refine ⟨M,hm,?_⟩
  intro L inst f p hp r
  obtain ⟨Y,Z,_,_,hy,_,ht,hz⟩ :=
    h L (sides f) (loop f).M (sides_card f) (Inside.loop_mem f) (Tame.plaquette f)
  have hi := step_below _ (by omega : 0 < p) ht (hz p hp).2 hy r
  rwa [dress_loop, loop_star] at hi

/-- Positive mass in one compact band of strictly positive energies.
The parameters do not involve the spatial side or the thermal period. -/
theorem magnetic_floor {β : ℝ} (hβ : 0 < β) :
    ∃ r q : ℝ, 0 < r ∧ r ≤ q ∧ q < 1 ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ p : ℕ, 4 ≤ p → ∀ f : Face L,
        fluctuation β / 8 ≤ intervalMass (transfer 2 (cube L) hβ.le) p r q (loop f).M := by
  let d := fluctuation β
  have hd : 0 < d := fluctuation_pos _
  obtain ⟨M,_,hM⟩ := magnetic_tail hβ (show 0 < d/16 by positivity)
  let q := 1 - min (1/2) (d/8)
  have hq : q < 1 := sub_lt_self _ (lt_min (by norm_num) (by positivity))
  have hqp : 0 < q := sub_pos.mpr ((min_le_left ..).trans_lt (by norm_num))
  have hq1 : 1-q ≤ d/8 := by rw [show 1-q = min (1/2) (d/8) from sub_sub_cancel ..]; exact min_le_right ..
  obtain ⟨a,ha,ha'⟩ := choose_small (f := fun u : ℝ => 2*u^2*M^2) (by fun_prop)
    (b := d/8) (by simpa using (show 0 < d/8 by positivity))
  let r := min q a
  have hr : 0 < r := lt_min hqp ha
  have hrr : 2*r^2*M^2 ≤ d/8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (min_le_right q a) 2) (by norm_num)) (sq_nonneg M)).trans ha'.le
  refine ⟨r,q,hr,min_le_left ..,hq,?_⟩
  intro L inst hL p hp f
  let T := transfer 2 (cube L) hβ.le
  have hi := interval_lower T r q (by omega : 1 < p) hq.le _ (loop_bound f)
  have hg := thermal_oscillation hβ.le hL hp f
  have ht := hM L f p (by omega) r
  change d ≤ 2 * (thermalSq T p (loop f).M - (T.pair p 0 1 (loop f).M).re) at hg
  change d/8 ≤ intervalMass T p r q (loop f).M
  linarith

end TruthMines.ThermalPressure
