import TruthMines.CirclePolarization.Equilibrium
import TruthMines.CirclePolarization.Stability
import TruthMines.Frontier

/-!
# Simultaneous optimization on the circle

The bound for a single direction and the entire family of concave integral
bounds have exactly the same extremizers. The weight order is fixed. We fix
the first angle at zero to remove rotations in the uniqueness assertion.
-/

open MeasureTheory Set Real

noncomputable section

namespace TruthMines.CirclePolarization

variable {n : ℕ} [NeZero n] {a w : Fin n → ℝ}

/-- Attainment of the one-pole upper bound for every concave test integrable
under the one-pole law. See `Cyclic.concave_order` for the bound. -/
def Simultaneous (w a : Fin n → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) φ →
    IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π →
    (∫ y in a 0..a 0 + π, φ (potential w a y)) = ∫ y in (0 : ℝ)..π, φ (mass w ^ 2 / sin y ^ 2)

theorem Cyclic.simultaneous_iff (ha : Cyclic a) (hw : ∀ i, 0 < w i) :
    Simultaneous w a ↔ Balanced w a := by
  constructor
  · intro h
    exact (ha.eq_iff_balanced hw neg_inv_strict (neg_inv_admissible _)).mp
      (h _ neg_inv_strict.concaveOn (neg_inv_admissible _))
  · exact fun hb _ hφ hi => ha.balanced_eq hw hb hφ hi

/-- The worst-direction and distributional extremal problems agree.
The first conjunct records attainment of the strong polarization bound. -/
theorem Cyclic.polarization (ha : Cyclic a) (hw : ∀ i, 0 < w i) :
    (∃ y, Regular a y ∧ potential w a y ≤ mass w ^ 2) ∧
    ((∀ y, Regular a y → mass w ^ 2 ≤ potential w a y) ↔ Simultaneous w a) := by
  have H := ha.fiber hw 0
  rw [ha.simultaneous_iff hw]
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

/-- For every positive weight sequence there is a unique configuration with
the given cyclic order and first angle zero that realizes the upper bound
for all admissible concave averages of the inverse-square potential. -/
@[open_question, search_keys "weighted strong polarization" "circle" "inverse square" "concave order"]
def SimultaneousCirclePolarization : Prop :=
  ∀ (n : ℕ) [NeZero n] (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∃! a : Fin n → ℝ, Cyclic a ∧ a 0 = 0 ∧ Simultaneous w a

theorem simultaneousCirclePolarization_proved : SimultaneousCirclePolarization := by
  intro n hn w hw
  obtain ⟨a, ha, ha0, hfa⟩ := exists_balanced hw
  refine ⟨a, ⟨ha, ha0, (ha.simultaneous_iff hw).mpr hfa⟩, ?_⟩
  rintro b ⟨hb, hb0, hfb⟩
  funext j
  simpa only [ha0, hb0, sub_zero] using balanced_unique hw hb ha
    ((hb.simultaneous_iff hw).mp hfb) hfa j

end TruthMines.CirclePolarization
