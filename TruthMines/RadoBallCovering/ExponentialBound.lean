import TruthMines.RadoBallCovering.DirectedSelection
import TruthMines.RadoBallCovering.ReflectedPairs

/-!
# An exponential lower bound in Radó's covering problem

For Euclidean balls of arbitrary radii, the fraction retained by a disjoint
subfamily can always be taken to be `1 / (2 * √(27/4)^d)`. This gives the
same lower bound on both `F(B^d)` and `f(B^d)` in the notation of
[Dall'Ara and Dumitrescu](https://arxiv.org/abs/2609.25288v3).

The argument applies the weighted selection theorem to the reflected pairs
relation. It needs no partition into radius classes.
-/

set_option autoImplicit false

namespace TruthMines.RadoBallCovering

open MeasureTheory Set Filter

/-- A valid covering ratio for finite indexed families of closed balls with
arbitrary nonnegative radii. Centers may repeat. -/
def BallCoveringRatio (d : ℕ) (c : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ (x : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ), (∀ i, 0 ≤ r i) →
    ∀ S : Finset ι, ∃ Y ⊆ S,
      (Y : Set ι).PairwiseDisjoint (fun i => Metric.closedBall (x i) (r i)) ∧
      ENNReal.ofReal c * volume (⋃ i ∈ S, Metric.closedBall (x i) (r i)) ≤
        volume (⋃ i ∈ Y, Metric.closedBall (x i) (r i))

/-- Radó's problem for balls of arbitrary radii in every positive dimension. -/
theorem ballCoveringRatio_reflected (d : ℕ) [NeZero d] :
    BallCoveringRatio d (1 / (2 * Real.sqrt (27 / 4) ^ d)) := by
  intro ι x r hr S
  refine disjoint_selection_of_directed_pairs volume
    (fun i => Metric.closedBall (x i) (r i)) (fun _ => measurableSet_closedBall)
    (fun _ => measure_closedBall_lt_top.ne) (fun i => reflectedPairs (x i) (r i))
    (pow_pos reflectedDilation_pos d) (fun i _ hP _ => measurableSet_reflectedPairs _ _ hP)
    (fun i _ hP _ => (volume_reflectedPairs _ (hr i) hP).le) ?_ S
  intro i j hij P hPi Q hQj p hp q hq
  rcases reflected_pair (hPi hp) (hQj hq) hij with h | h
  · exact Or.inl ⟨hp, h⟩
  · exact Or.inr ⟨hq, h⟩

theorem BallCoveringRatio.unit {d : ℕ} {c : ℝ} (h : BallCoveringRatio d c) :
    UnitBallCoveringRatio d c :=
  fun S => h id (fun _ => 1) (fun _ => zero_le_one) S

/-- Specialization to the existing unit-ball constant. -/
theorem reflected_le_radoUnitBallConstant (d : ℕ) [NeZero d] :
    1 / (2 * Real.sqrt (27 / 4) ^ d) ≤ radoUnitBallConstant d :=
  le_radoUnitBallConstant (ballCoveringRatio_reflected d).unit

/-- In particular, every exponential base strictly greater than `√(27/4)`
works in sufficiently high dimension, including for noncongruent balls. -/
theorem eventually_ballCoveringRatio {b : ℝ} (hb : Real.sqrt (27 / 4) < b) :
    ∀ᶠ d : ℕ in atTop, BallCoveringRatio d (1 / b ^ d) := by
  have hp : 0 < Real.sqrt (27 / 4) := reflectedDilation_pos
  have hg := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp).mpr hb)
  filter_upwards [eventually_gt_atTop 0, hg.eventually (eventually_ge_atTop 2)] with d hd h
  let : NeZero d := ⟨hd.ne'⟩
  have hpow : 2 * Real.sqrt (27 / 4) ^ d ≤ b ^ d := by
    rw [div_pow] at h
    exact (le_div_iff₀ (pow_pos hp d)).mp h
  intro ι x r hr S
  obtain ⟨Y, hY, hdY, hvol⟩ := ballCoveringRatio_reflected d x r hr S
  refine ⟨Y, hY, hdY, le_trans ?_ hvol⟩
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le
    (by positivity) hpow)) _

/-- Comparison with the two-neighbor bound in Theorem 1.1 of Dall'Ara and
Dumitrescu, arXiv:2609.25288v3. This compares the two formulas, independently
of other dimension-specific bounds. -/
theorem two_neighbor_bound_lt_reflected {d : ℕ} (hd : 5 ≤ d) :
    1 / (2 ^ d + Real.sqrt (5 + 2 * Real.sqrt 3) ^ d) <
      1 / (2 * Real.sqrt (27 / 4) ^ d) := by
  have hr : Real.sqrt (27 / 4) < 2599 / 1000 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hs : (2909 : ℝ) / 1000 < Real.sqrt (5 + 2 * Real.sqrt 3) := by
    have h : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  apply one_div_lt_one_div_of_lt (by positivity)
  have hpow : 2 * ((2599 : ℝ) / 1000) ^ d < 2 ^ d + ((2909 : ℝ) / 1000) ^ d := by
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h : 2 * (2 : ℝ) ^ k ≤ (2909 / 1000 : ℝ) ^ k := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
        rw [hm, pow_add, pow_add, ← mul_assoc]
        exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity) (by positivity)
      rw [pow_succ, pow_succ, pow_succ]
      linarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr.le _) (by norm_num))
      (lt_of_lt_of_le hpow (add_le_add le_rfl (pow_le_pow_left₀ (by norm_num) hs.le _)))

end TruthMines.RadoBallCovering
