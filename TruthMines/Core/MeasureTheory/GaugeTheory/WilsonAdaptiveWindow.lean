module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPressureSlope
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMatchedLimit
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.Duality

/-!
# An adaptive endpoint criterion for matched Wilson boxes

The grid size is justified on the original theory. Bounds on the ratio
at its nodes remain explicit hypotheses, including at scale changes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect

open WilsonShapeTwo WilsonThermal WilsonTransfer AdaptiveSecant

def longShape (s : ℕ) : Fin 4 → ℕ := Fin.cons (2*(3*s)) (axes (4*s) (4*s) (4*s))

variable {s : ℕ} [NeZero s]

theorem long_min (s : ℕ) [NeZero s] (i : Fin 4) : 2 ≤ longShape s i := by
  have h := NeZero.ne s
  fin_cases i
  · change 2 ≤ 2 * (3 * s)
    omega
  all_goals change 2 ≤ 4*s; omega

scoped instance long_pos (s : ℕ) [NeZero s] (i : Fin 4) : NeZero (longShape s i) :=
  ⟨by have := long_min s i; omega⟩

theorem long_count (s : ℕ) [NeZero s] :
    Fintype.card (Plaquette4D (longShape s)) = 2304*s^4 := by
  rw [Wegner.card_plaquette4D]
  unfold Site4D
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [ZMod.card]
  change 6*(2*(3*s)*(4*s)*(4*s)*(4*s)) = 2304*s^4
  ring

def longSlope (s : ℕ) [NeZero s] := slope 2 (longShape s)

abbrev Schedule (s : ℕ) [NeZero s] (a b δ : ℝ) (n : ℕ) :=
  Grid (longSlope s) a b δ n

variable {a b B δ x : ℝ} {n : ℕ}

theorem schedule_of_span (hab : a < b) (hB : 0 < B) (hn : 0 < n)
    (hb : longSlope s b - longSlope s a ≤ B)
    (hsize : B*(b-a) ≤ 4*δ*(n:ℝ)^2) :
    Nonempty (Schedule s a b δ n) :=
  grid_exists (supported 2 (longShape s)).mono (slope_continuous _ _) hab hB hb hn hsize

theorem schedule (ha : 0 ≤ a) (hab : a < b) (hn : 0 < n)
    (hsize : 2304*(s:ℝ)^4*(b-a) ≤ 4*δ*(n:ℝ)^2) :
    Nonempty (Schedule s a b δ n) := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  apply schedule_of_span hab (by positivity) hn _ hsize
  have h := slope_span (longShape s) (long_min s) ha b
  rw [long_count] at h
  push_cast at h
  exact h

def logRatio (s : ℕ) [NeZero s] (x : ℝ) :=
  Real.log (ratio 2 x (3*s) (4*s) (4*s) (4*s))

private theorem logRatio_eq (x : ℝ) :
    logRatio s x = 2 * pressure 2 (Fin.cons (3*s) (axes (4*s) (4*s) (4*s))) x -
      pressure 2 (longShape s) x := by
  rw [logRatio, ratio, Real.log_div (pow_pos (box_pos _ _ _ _ _ _) 2).ne'
    (box_pos _ _ _ _ _ _).ne', Real.log_pow]
  push_cast
  rfl

theorem test_of_schedule (g : Schedule s a b δ n)
    (he : ∀ i, i ≤ n → logRatio s (g.node i) ≤ Real.log (1.004975^2)-δ)
    (h₁ : a ≤ x) (h₂ : x ≤ b) : Test 2 x s := by
  have hh : logRatio s x ≤ Real.log (1.004975^2) := by
    rw [logRatio_eq]
    apply g.cover (supported 2 _) (supported 2 _) _ h₁ h₂
    intro i hi
    rw [← logRatio_eq]
    exact he i hi
  exact (Real.log_le_log_iff (ratio_pos _ _ _ _ _ _) (by norm_num : (0:ℝ) < 1.004975^2)).mp hh

/-- The three grids exist independently of any fit of the heat capacity.
These counts leave 0.003, 0.004, 0.004 respectively for interpolation. -/
theorem three_grids :
    Nonempty (Schedule 1 1.08 1.55 0.003 301) ∧
    Nonempty (Schedule 2 1.55 2.20 0.004 1224) ∧
    Nonempty (Schedule 4 2.20 2.48 0.004 3213) := by
  refine ⟨?_,?_,?_⟩ <;> apply schedule <;> norm_num

/-- Smaller grids use three bounds on changes of actual plaquette means.
They require no uniform heat-capacity upper bound. -/
theorem small_grids
    (h₁ : longSlope 1 1.55 - longSlope 1 1.08 ≤ 0.276 * 2304)
    (h₂ : longSlope 2 2.20 - longSlope 2 1.55 ≤ 0.624 * 36864)
    (h₃ : longSlope 4 2.48 - longSlope 4 2.20 ≤ 0.291 * 589824) :
    Nonempty (Schedule 1 1.08 1.55 0.003 158) ∧
    Nonempty (Schedule 2 1.55 2.20 0.004 967) ∧
    Nonempty (Schedule 4 2.20 2.48 0.004 1734) := by
  exact ⟨schedule_of_span (by norm_num) (by norm_num) (by decide) h₁ (by norm_num),
    schedule_of_span (by norm_num) (by norm_num) (by decide) h₂ (by norm_num),
    schedule_of_span (by norm_num) (by norm_num) (by decide) h₃ (by norm_num)⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect
