import TruthMines.SpinTransport.HalfTurn
import TruthMines.SpinTransport.Blocks

/-!
# Parity of a localized spin transfer

The support of a trapezoid can cross the cut used for the half turn.
Its *rate* is a difference of two fluxes. It suffices that each of those
two short intervals individually stay away from the cut.
-/

open Matrix Real Finset
noncomputable section
namespace TruthMines.SpinTransport

/-- Leave room for the light cone on both sides of the short interval. -/
def Buffer (n l p : ℕ) := 64*l ≤ p ∧ p+65*l < n

/-- The two alternatives give opposite signs for a transverse spin. -/
def Side (c l p : ℕ) (u : ℝ) :=
  (p+65*l ≤ c ∧ u = -1) ∨ (c+64*l ≤ p ∧ u = 1)

def leakage (l : ℕ) := 2 * exp (-16 * l)

variable {n l p k c i : ℕ} {a b : Axis} {s t u : ℝ}

private lemma cone_short (hs : s ≤ l) : cone (64*l) s ≤ leakage l := by
  unfold cone leakage
  push_cast
  gcongr
  linarith

private lemma before_cut (a b : Axis) (hl : 64*l ≤ i) (hr : i+64*l < n)
    (hi : i+64*l ≤ c) (hs : 0 ≤ s) (ht : s ≤ l) :
    size (bracket (back n a c) (flow (generator n) s (spin n b i))) ≤ leakage l := by
  refine (bracket_bound (V := back n a c) (mask_adj ..) (mask_sq ..) b hl hr ?_ hs).trans
    (cone_short ht)
  intro d j hj _
  exact mask_comm _ _ _ (by simp [show ¬c ≤ j by omega])

private lemma after_cut (a b : Axis) (hl : 64*l ≤ i) (hr : i+64*l < n)
    (hi : c+64*l ≤ i) (hs : 0 ≤ s) (ht : s ≤ l) :
    size (bracket (front n a c) (flow (generator n) s (spin n b i))) ≤ leakage l := by
  refine (bracket_bound (V := front n a c) (mask_adj ..) (mask_sq ..) b hl hr ?_ hs).trans
    (cone_short ht)
  intro d j _ hj
  exact mask_comm _ _ _ (by simp [show c ≤ j by omega])

theorem block_parity (hab : b ≠ a) (hp : Buffer n l p) (h : Side c l p u)
    (hs : 0 ≤ s) (ht : s ≤ l) :
    size (flipPrefix a c (flow (generator n) s (block n b p l)) -
      u • flow (generator n) s (block n b p l)) ≤ l * leakage l := by
  unfold flipPrefix block
  rw [flow_sum, flip_sum, Finset.smul_sum, ← sum_sub_distrib]
  refine (size_sum_le _ _ (c := leakage l) ?_).trans_eq (by rw [card_range])
  intro j hj
  have := mem_range.mp hj
  unfold Buffer at hp
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · rw [neg_one_smul]
    exact (flip_odd a hab (by omega : p+j+1 < n) c s).le.trans
      (before_cut a b (by omega) (by omega) (by omega) hs ht)
  · rw [one_smul, flip_error]
    exact after_cut a b (by omega) (by omega) (by omega) hs ht

private lemma flux_parity (a : Axis) (hp : Buffer n l p) (h : Side c l p u)
    (hs : 0 ≤ s) (ht : s ≤ l) :
    size (flipPrefix a c (flow (generator n) s (flux n a p l)) -
      flow (generator n) s (flux n a p l)) ≤ l * (4 * leakage l) := by
  unfold flipPrefix flux
  rw [flow_sum, flip_sum, ← sum_sub_distrib]
  refine (size_sum_le _ _ (c := 4 * leakage l) ?_).trans_eq (by rw [card_range])
  intro j hj
  have := mem_range.mp hj
  unfold Buffer at hp
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · refine (flip_current a c (by omega : p+j+1 < n) s).le.trans (current_comm a ?_)
    intro d r hr
    exact before_cut a d (by omega) (by omega) (by omega) hs ht
  · rw [flip_error]
    refine current_comm a ?_
    intro d r hr
    exact after_cut a d (by omega) (by omega) (by omega) hs ht

private lemma difference (a : Axis) (c : ℕ) (X Y : Chain n) :
    size (flipPrefix a c (X-Y) - (X-Y)) ≤
      size (flipPrefix a c X - X) + size (flipPrefix a c Y - Y) := by
  unfold flipPrefix
  rw [flip_sub, sub_sub_sub_comm]
  exact size_sub ..

theorem transfer_parity (a : Axis) {v : ℝ} (hp : Buffer n l p) (hq : Buffer n l (p+k))
    (h : Side c l p u) (h' : Side c l (p+k) v) (ht : 0 < t) (ht' : t ≤ l) :
    size (flipPrefix a c (step (generator n) t (box n a p k l)) -
      step (generator n) t (box n a p k l)) ≤ 8*(l:ℝ)^2*leakage l := by
  let G := generator n
  let X := box n a p k l
  let Y := flipPrefix a c (step G t X) - step G t X
  have hn : 0 ≤ leakage l := by unfold leakage; positivity
  change size Y ≤ _
  rcases (size_nn Y).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  obtain ⟨s,hs,he⟩ := pair_step_mvt G X (flipPrefix a c Y - Y) ht
  have hh (A : Chain n) : pair A (flipPrefix a c Y - Y) = pair (flipPrefix a c A - A) Y := by
    unfold flipPrefix
    rw [pair_sub_r, pair_sub_l, flip_pair]
  rw [hh, hh] at he
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [← pow_two, size_sq]
  change pair Y Y = _ at he
  rw [he, mul_assoc]
  have hu : size (flipPrefix a c (flow G s (rate G X)) - flow G s (rate G X)) ≤
      8*l*leakage l := by
    unfold G X
    rw [box_rate a (by unfold Buffer at hq; omega), flow_sub]
    exact (difference ..).trans ((add_le_add (flux_parity a hp h hs.1.le (hs.2.le.trans ht'))
      (flux_parity a hq h' hs.1.le (hs.2.le.trans ht'))).trans_eq (by ring))
  have hb := ((le_abs_self _).trans (pair_le _ Y)).trans (mul_le_mul_of_nonneg_right hu hz.le)
  exact (mul_le_mul ht' hb (by
    apply nonneg_of_mul_nonneg_right _ ht
    rw [← he]
    exact pair_nn _) (by positivity)).trans_eq (by ring)

end TruthMines.SpinTransport
