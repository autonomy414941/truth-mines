module

public import TruthMines.Results.HadwigerNelson.AngularSweep

/-!
# Counting missed rotations against consecutive targets

When several directions land in one window, keeping just the union of
the corresponding arcs discards some of the rotations for which the
other choice is available. Compare two positions separated by the
width of the second arc. In the common part of their first windows,
each duplicate counts for at least one of the positions, except when
*both* consecutive target arcs are hit. The latter event is controlled
by the overlap at twice their length.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

namespace Consecutive

variable {S : Finset ℝ} {a b c d B r L : ℝ}

/-- The count with multiplicity minus the union, restricted to rotations
that miss the target starting at `r`. -/
def duplicates (S : Finset ℝ) (r B a b : ℝ) :=
  (∫ u in (a-r)..(b-r), misses S B u) -
    sweep (fun θ => Hit S a b θ ∧ ¬ Hit S r (r+B) θ)

theorem nonneg (S : Finset ℝ) (r B : ℝ) (hab : a ≤ b) (ht : b-a ≤ turn) :
    0 ≤ duplicates S r B a b :=
  sub_nonneg.mpr (avoiding_le S r B hab ht)

theorem union_eq (S : Finset ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (fun θ => Hit S a b θ ∨ Hit S b c θ) = Hit S a c := by
  ext θ
  exact ⟨fun h => h.elim (fun h => h.sub le_rfl hbc) (fun h => h.sub hab le_rfl),
    fun h => h.split b⟩

theorem join (S : Finset ℝ) (r B : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    duplicates S r B a c = duplicates S r B a b + duplicates S r B b c +
      sweep (fun θ => (Hit S a b θ ∧ Hit S b c θ) ∧ ¬ Hit S r (r+B) θ) := by
  have hi : ∀ a b, IntervalIntegrable (misses S B) volume a b :=
    ii_of_bound (measurable_misses S measurable_const measurable_id) (abs_misses S B)
  have he := sweep_union_inter ((hit_meas S a b).and (hit_meas S r (r+B)).not)
    ((hit_meas S b c).and (hit_meas S r (r+B)).not)
  have h₁ := union_eq S hab hbc
  have h₂ : (fun θ => (Hit S a b θ ∧ ¬ Hit S r (r+B) θ) ∧
      (Hit S b c θ ∧ ¬ Hit S r (r+B) θ)) =
      (fun θ => (Hit S a b θ ∧ Hit S b c θ) ∧ ¬ Hit S r (r+B) θ) := by
    ext; tauto
  rw [h₂] at he
  simp_rw [← or_and_right, show ∀ θ, Hit S a b θ ∨ Hit S b c θ ↔ Hit S a c θ from
    fun θ => Iff.of_eq (congrFun h₁ θ)] at he
  unfold duplicates
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (b-r)) (hi _ _)]
  linarith

theorem mono (S : Finset ℝ) (r B : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (ht : d-a ≤ turn) :
    duplicates S r B b c ≤ duplicates S r B a d := by
  rw [join S r B hab (hbc.trans hcd), join S r B hbc hcd]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (nonneg S r B hab (by linarith))
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (nonneg S r B hcd (by linarith)))
      (sweep_nonneg _))) (sweep_nonneg _)

theorem contribution (S : Finset ℝ) (r B a b : ℝ) :
    S.card * (b-a-B) - overlap S (b-a) + overlap S B + duplicates S r B a b ≤
      ∫ u in (a-r)..(b-r), misses S B u := by
  have hc := sweep_split (hit_meas S a b) (hit_meas S r (r+B))
  have hu := sweep_mono ((hit_meas S a b).and (hit_meas S r (r+B)))
    (hit_meas ..) (fun _ h => h.2)
  rw [sweep_hit_eq S r (r+B), add_sub_cancel_left] at hu
  rw [sweep_hit_eq S a b] at hc
  unfold overlap duplicates
  linarith


theorem collision (S : Finset ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    sweep (fun θ => Hit S a b θ ∧ Hit S b c θ) =
      overlap S (c-a) - overlap S (b-a) - overlap S (c-b) := by
  have he := sweep_union_inter (hit_meas S a b) (hit_meas S b c)
  rw [union_eq S hab hbc, sweep_hit_eq S a c, sweep_hit_eq S a b,
    sweep_hit_eq S b c] at he
  unfold overlap
  linarith

theorem missed_twice {p q t : ℝ → Prop} (hp : Measurable p) (hq : Measurable q)
    (ht : Measurable t) :
    sweep p - sweep (fun θ => q θ ∧ t θ) ≤
      sweep (fun θ => p θ ∧ ¬ q θ) + sweep (fun θ => p θ ∧ ¬ t θ) := by
  have h := sweep_mono (hp.and hq) ((hq.and ht).or (hp.and ht.not))
    (fun θ h => (em (t θ)).elim (fun h' => Or.inl ⟨h.2, h'⟩) (fun h' => Or.inr ⟨h.1, h'⟩))
  have hi := h.trans (sweep_or (hq.and ht) (hp.and ht.not))
  linarith [sweep_split hp hq]

def both (S : Finset ℝ) (r B a b : ℝ) :=
  duplicates S r B a b + duplicates S (r+B) B a b

theorem both_nonneg (S : Finset ℝ) (r B : ℝ) (hab : a ≤ b) (ht : b-a ≤ turn) :
    0 ≤ both S r B a b :=
  add_nonneg (nonneg S r B hab ht) (nonneg S (r+B) B hab ht)

theorem split_gain (S : Finset ℝ) (r : ℝ) (hB : 0 ≤ B) (hab : a ≤ b) (hbc : b ≤ c) :
    both S r B a b + both S r B b c +
      (overlap S (c-a) - overlap S (b-a) - overlap S (c-b)) -
      (overlap S (2*B) - 2*overlap S B) ≤ both S r B a c := by
  have he := missed_twice ((hit_meas S a b).and (hit_meas S b c))
    (hit_meas S r (r+B)) (hit_meas S (r+B) (r+B+B))
  rw [collision S hab hbc, collision S (le_add_of_nonneg_right hB) (le_add_of_nonneg_right hB),
    show r+B+B-r = 2*B by ring, add_sub_cancel_left, add_sub_cancel_left] at he
  unfold both
  rw [join S r B hab hbc, join S (r+B) B hab hbc]
  linarith

/-- Subdivide the common interval into `n+1` pieces. Each join of
adjacent pieces contributes the angular measure of the collision
minus the rotations hitting both targets. -/
theorem partition (S : Finset ℝ) (r a : ℝ) (n : ℕ) (hB : 0 ≤ B) (hl : 0 ≤ L)
    (ht : (n+1:ℝ)*L ≤ turn) :
    overlap S ((n+1:ℝ)*L) - (n+1:ℝ)*overlap S L -
        n * (overlap S (2*B) - 2*overlap S B) ≤
      both S r B a (a + (n+1:ℝ)*L) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, sub_self, zero_mul] at ht ⊢
    simpa using both_nonneg S r B (le_add_of_nonneg_right (a := a) hl) (by linarith)
  | succ n ih =>
    push_cast at ht ⊢
    have hab : a ≤ a + (n+1:ℝ)*L := le_add_of_nonneg_right (by positivity)
    have hbc : a + (n+1:ℝ)*L ≤ a + ((n:ℝ)+1+1)*L := by linarith
    have he := split_gain S r hB hab hbc
    rw [add_sub_cancel_left, add_sub_cancel_left, show
      a + ((n:ℝ)+1+1)*L - (a+((n:ℝ)+1)*L) = L by ring] at he
    linarith only [he, ih (by linarith), both_nonneg S r B hbc (by linarith)]

end Consecutive

open Consecutive in
/-- Additional credit for first directions sharing a common interval
of length `(n+1)*L` in the two positions. With `n=0` no length is needed. -/
theorem misses_interval (S : Finset ℝ) (r : ℝ) {h B L : ℝ} (n : ℕ)
    (hh : 0 ≤ h) (ht : h ≤ turn) (hB : 0 ≤ B) (hl : 0 ≤ L)
    (hfit : n = 0 ∨ B + (n+1:ℝ)*L ≤ h) :
    S.card * (h-B) - overlap S h + (n+1:ℝ)*overlap S B +
      (overlap S ((n+1:ℝ)*L) - (n+1:ℝ)*overlap S L - n*overlap S (2*B)) / 2 ≤
        ∫ u in r..r+h, misses S B u := by
  have h₀ := contribution S 0 B r (r+h)
  rw [sub_zero, sub_zero, add_sub_cancel_left] at h₀
  rcases hfit with rfl | hf
  · simpa using (le_trans (le_add_of_nonneg_right
      (nonneg S 0 B (le_add_of_nonneg_right (a := r) hh) (by linarith))) h₀)
  have h₁ := contribution S B B (r+B) (r+h+B)
  rw [add_sub_cancel_right, add_sub_cancel_right, show r+h+B-(r+B) = h by ring] at h₁
  have hp := partition S 0 (r+B) n hB hl (by linarith)
  rw [both, zero_add] at hp
  have hcommon : r + B ≤ r + B + (n+1:ℝ)*L := le_add_of_nonneg_right (by positivity)
  have hl₀ := Consecutive.mono S 0 B (le_add_of_nonneg_right hB) hcommon
    (by linarith : r+B+(n+1:ℝ)*L ≤ r+h) (by linarith)
  have hl₁ := Consecutive.mono S B B le_rfl hcommon
    (by linarith : r+B+(n+1:ℝ)*L ≤ r+h+B) (by linarith)
  linarith only [h₀, h₁, hp, hl₀, hl₁]

end TruthMines.Results.HadwigerNelson
