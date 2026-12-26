module

public import TruthMines.Results.StanleyPowers.Double

/-!
# Exactness by successive elimination of layers

For a cycle vanishing below layer n, the part on each n-set of the
second group is a cycle in the first group. Solve it there and extend
the primitive by zero. No earlier layer changes.
-/

@[expose] public section

namespace TruthMines.Results.StanleyPowers

open Finset StanleyIdeal MaximumDualVC.Parity

variable {W : Type} [DecidableEq W] {D : Finset Bool → Set (Finset W)}
  {T : Finset W} {E : Finset Bool} {k n : ℕ} {f : Chain W}

private def Below (T : Finset W) (E : Finset Bool) (k n : ℕ) (f : Chain W) : Prop :=
  ∀ y ⊆ E, y.card < n → ∀ s ⊆ T, s.card + y.card = k → f y s = 0

private theorem next_cycle (hc : ClosedAt T E k f) (hz : Below T E k n f)
    {y : Finset Bool} (hy : y ⊆ E) (hn : y.card = n) (hl : n ≤ k) :
    ∀ s ⊆ T, s.card = k - n + 1 → faces (f y) s = 0 := by
  intro s hs he
  have h := hc _ hy _ hs (by omega)
  change faces (f y) s + faces (fun z => f z s) y = 0 at h
  have hv : faces (fun z => f z s) y = 0 := by
    refine sum_eq_zero fun j hj => hz _ ((erase_subset j y).trans hy) ?_ _ hs ?_
    · have := card_erase_lt_of_mem hj
      omega
    rw [card_erase_of_mem hj]
    have := card_pos.mpr (show y.Nonempty from ⟨_, hj⟩)
    omega
  rwa [hv, add_zero] at h

private theorem layer
    (hs : ∀ y ⊆ E, ∀ j, j + y.card = k → Vanishes (D y) T j)
    (hf : Supported D T E k 0 f) (hc : ClosedAt T E k f) (hz : Below T E k n f) :
    ∃ g : Chain W, Supported D T E k 1 g ∧ Below T E k (n + 1) (f + total g) := by
  classical
  have aux (y : Finset Bool) : ∃ v : Cochain W, (y.card ≠ n → v = 0) ∧
      (y ⊆ E → ∀ s ⊆ T, s.card + y.card + 1 = k → s ∉ D y → v s = 0) ∧
      (y ⊆ E → y.card = n → ∀ s ⊆ T, s.card + y.card = k → faces v s = f y s) := by
    by_cases h : y ⊆ E ∧ y.card = n ∧ n ≤ k
    · obtain ⟨hy, hn, hl⟩ := h
      obtain ⟨v, hv, he⟩ := hs y hy (k - n) (by omega) (f y)
        (fun s ht hn => hf y hy s ht (by omega)) (next_cycle hc hz hy hn hl)
      exact ⟨v, fun h => (h hn).elim, fun _ s ht h => hv s ht (by omega),
        fun _ _ s ht h => he s ht (by omega)⟩
    refine ⟨0, fun _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
    exact fun hy hn _ _ he => (h ⟨hy,hn,by omega⟩).elim
  choose g hzero hg he using aux
  refine ⟨g, fun y hy => hg y hy, ?_⟩
  intro y hy hn s ht hl
  have hv : faces (fun z => g z s) y = 0 := by
    apply sum_eq_zero
    intro j hj
    have := card_erase_lt_of_mem hj
    change g (y.erase j) s = 0
    rw [hzero (y.erase j) (by omega)]
    rfl
  change f y s + (faces (g y) s + faces (fun z => g z s) y) = 0
  rw [hv, add_zero]
  rcases Nat.lt_succ_iff.mp hn |>.eq_or_lt with h | h
  · rw [he y hy h s ht hl, twice]
  rw [hz y hy h s ht hl, hzero y h.ne]
  simp [faces]

theorem from_layers (hd : Rising D)
    (hs : ∀ y ⊆ E, ∀ j, j + y.card = k → Vanishes (D y) T j) :
    PairExact D T E k := by
  intro f hf hc
  have step (n : ℕ) :
      ∃ g : Chain W, Supported D T E k 1 g ∧ Below T E k n (f + total g) := by
    induction n with
    | zero => exact ⟨0, fun _ _ _ _ _ _ => rfl, fun _ _ hn => (Nat.not_lt_zero _ hn).elim⟩
    | succ n ih =>
      obtain ⟨g, hg, hz⟩ := ih
      have hr : Supported D T E k 0 (f + total g) := by
        intro y hy s ht hl hn
        rw [Pi.add_apply, Pi.add_apply, hf y hy s ht hl hn, total_supported hd hg y hy s ht hl hn,
          zero_add]
      have hclosed : ClosedAt T E k (f + total g) := by
        intro y hy s ht hl
        rw [total_add, total_total, hc y hy s ht hl, zero_add]
      obtain ⟨v, hv, he⟩ := layer hs hr hclosed hz
      refine ⟨g + v, ?_, ?_⟩
      · intro y hy s ht hl hn
        rw [Pi.add_apply, Pi.add_apply, hg y hy s ht hl hn, hv y hy s ht hl hn, zero_add]
      intro y hy hn s ht hl
      change f y s + total (g + v) y s = 0
      rw [total_add, ← add_assoc]
      exact he y hy hn s ht hl
  obtain ⟨g, hg, hz⟩ := step (E.card + 1)
  refine ⟨g, hg, fun y hy s ht hl => ?_⟩
  have h := hz y hy (Nat.lt_succ_of_le (card_le_card hy)) s ht hl
  exact add_left_cancel (h.trans (twice (f y s)).symm)

end TruthMines.Results.StanleyPowers
