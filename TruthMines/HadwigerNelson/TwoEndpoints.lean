import TruthMines.HadwigerNelson.TriangleCredit
import TruthMines.HadwigerNelson.ChargeTree

/-!
# Combining the counts at the two endpoints

In an uncolourable graph, obstructions to both choices cover placement
space. Registrations of default obstructions at their other endpoints
also cover placement space. These two covers may use different column
widths. A weighted sum allows overlap in either count to be used in the
other one.
-/

noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.HadwigerNelson

theorem six_of_both {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) {w C α : ℝ} (W : Wave)
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hs : ∀ S : Finset ℝ, 2 * sector S w + α * W.anchor S ≤ 2 * S.card * C)
    (hsize : 8 * E.card * C < π * (w + α * W.w)) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  by_contra hn
  have h (θ u y : ℝ) : ∃ p ∈ endpoints E, marked E w p θ u y := by
    by_contra! h
    exact hn (colour_of_unmarked hE hw hw' h)
  let observed (p : Plane) (θ u y : ℝ) :=
    W.seen (star E p) (u + horizontal p θ) (y + vertical p θ) θ
  have hm (p : Plane) : Measurable fun z : ℝ × ℝ × ℝ => observed p z.1 z.2.1 z.2.2 := by
    unfold observed horizontal vertical
    fun_prop
  have he := mass_cover (endpoints E) (by linarith : 0 < w) (marked E w) (marked_meas E w) h
  have hf := mass_cover (endpoints E) W.pos observed hm (W.cover hE hn)
  have hd : (∑ p ∈ endpoints E, ((star E p).card : ℝ)) ≤ 2 * E.card := by
    exact_mod_cast total_directions E
  have hi := add_le_add he (mul_le_mul_of_nonneg_left hf hα)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib] at hi
  refine (not_le_of_gt hsize) ?_
  rw [show π * (w + α * W.w) = π * w + α * (π * W.w) by ring]
  refine hi.trans ?_
  calc
    _ ≤ ∑ p ∈ endpoints E, (star E p).card * (4 * C) := by
      apply Finset.sum_le_sum
      intro p _
      rw [marked_mass E hw hw']
      have h' := hs (reflected (star E p))
      rw [card_reflected] at h'
      have ha := W.seen_mass (star E p) (horizontal p) (vertical p)
      unfold observed
      linarith [hs (star E p), mul_le_mul_of_nonneg_left ha hα]
    _ ≤ 8 * E.card * C := by
      rw [← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right hd hC]

open Grid

theorem six_with_credit {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) {w v C B : ℝ} {a : ℕ} {D F A : List ArcWeight}
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20)
    (hc : ∀ S : Finset ℝ, sector S w ≤ S.card * C + ArcWeight.value (overlap S) D -
      ArcWeight.value (overlap S) F)
    (ha : ∃ W : Wave, W.w = v ∧ ∀ S : Finset ℝ,
      W.anchor S ≤ 2 * (S.card * B - ArcWeight.value (overlap S) A))
    (hd : ArcWeight.balanced D (F ++ ArcWeight.scaled a A) = true)
    (hn : 0 ≤ C + val a * B)
    (hsize : 8 * E.card * (C + val a * B) < π * (w + val a * v)) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  obtain ⟨W, rfl, hh⟩ := ha
  refine six_of_both hE W hw hw' hn (val_nonneg _) ?_ hsize
  intro S
  have he := ArcWeight.covers_sound (ArcWeight.covers_of_balanced hd) S
  rw [ArcWeight.value_append] at he
  have ha := ArcWeight.value_scaled S a A
  linarith [hc S, mul_le_mul_of_nonneg_left (hh S) (val_nonneg a)]

end TruthMines.HadwigerNelson
