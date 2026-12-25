module

public import TruthMines.Results.EulerianBinary.Timing

/-!
# Attaining the bound

Use the second letter to reach a two-point fiber at position 2.
Walk to the right end at this length and to the left end at each
subsequent length. Always take the growth option at the end.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.EulerianBinary

variable {n : ℕ} {d k : ℤ} {z : ZMod n} {w : List Bool}

private lemma seek (h : Order n) (hd : 2 ≤ d) (hn : d < n)
    (hp : onPath n d k) (H : Fiber z w (pos d k) d) (r : ℕ)
    (ht : (k < (n:ℤ)-1 ∧ k-r = lo n d) ∨ (lo n d < k ∧ k+r = (n:ℤ)-1)) :
    ∃ v, v.length = w.length+r+1 ∧ Fiber z v (pos (d+1) 0) (d+1) := by
  induction r generalizing w k with
  | zero =>
    have he : atEnd n d k := by unfold atEnd; omega
    obtain ⟨b,hb⟩ := (ends h hd hn hp he H).1
    exact ⟨b::w,by simp,hb⟩
  | succ r ih =>
    have he : ¬ atEnd n d k := by unfold atEnd; omega
    have hh : ∃ b, (move k b < (n:ℤ)-1 ∧ move k b-r = lo n d) ∨
        (lo n d < move k b ∧ move k b+r = (n:ℤ)-1) := by
      rcases ht with ht|ht
      · obtain ⟨b,hb⟩ := left k
        exact ⟨b,.inl (by omega)⟩
      obtain ⟨b,hb⟩ := right k
      exact ⟨b,.inr (by omega)⟩
    obtain ⟨b,hb⟩ := hh
    obtain ⟨hp',H'⟩ := travel h hd hn hp he H b
    obtain ⟨v,hv,hu⟩ := ih hp' H' hb
    exact ⟨v,by rw [List.length_cons] at hv; omega,hu⟩

private def entry (d : ℤ) := if d = 2 then (2:ℤ) else 0

private lemma improve (h : Order n) (hd : 2 ≤ d) (hn : d < n)
    (H : Fiber z w (pos d (entry d)) d)
    (hl : 2*(w.length:ℤ) = arrival n d) :
    ∃ v, 2*(v.length:ℤ) = arrival n (d+1) ∧
      Fiber z v (pos (d+1) (entry (d+1))) (d+1) := by
  let k := entry d
  let r := (price n d-1).toNat
  have hh : (r:ℤ) = price n d-1 := Int.toNat_of_nonneg (by have := price_pos h hd hn; omega)
  have hc := h.size
  have hp : onPath n d k ∧ ((k < (n:ℤ)-1 ∧ k-r = lo n d) ∨
      (lo n d < k ∧ k+r = (n:ℤ)-1)) := by
    unfold onPath k entry
    unfold price lo at hh
    unfold lo
    split_ifs at hh ⊢ <;> omega
  obtain ⟨v,hv,hv'⟩ := seek h hd hn hp.1 H r hp.2
  rw [show entry (d+1) = 0 by unfold entry; split <;> omega]
  exact ⟨v,by rw [arrival_step n hd]; omega,hv'⟩

private lemma initial (h : Order n) : Fiber (1 : ZMod n) [true] (pos 2 (entry 2)) 2 := by
  have he : Fiber (1 : ZMod n) [] 1 1 := by
    intro x
    constructor
    · intro hx
      exact ⟨1,by simpa using hx.symm,le_rfl,by omega⟩
    rintro ⟨v,rfl,hv,hv'⟩
    rw [show v=1 by omega,Int.cast_one]
    rfl
  have hr : (↑(1+1:ℤ) : ZMod n) ≠ 1 := by
    intro hx
    have hh : ((1:ℤ) : ZMod n) = 0 := by
      rw [Int.cast_add,Int.cast_one] at hx
      rw [Int.cast_one]
      exact add_left_cancel (hx.trans (add_zero _).symm)
    have := h.size
    have := small_zero (by omega) (by omega) hh
    omega
  rw [show pos 2 (entry 2) = -2 by decide]
  exact start_cut he Int.cast_one hr true

private lemma obtain_length (h : Order n) (a : ℕ) (ha : a+2 ≤ n) :
    ∃ w, 2*(w.length:ℤ) = arrival n ((a:ℤ)+2) ∧
      Fiber (1 : ZMod n) w (pos (a+2) (entry (a+2))) (a+2) := by
  induction a with
  | zero =>
    refine ⟨[true],?_,?_⟩
    · norm_num [arrival]
    simpa using initial h
  | succ a ih =>
    obtain ⟨w,hw,H⟩ := ih (by omega)
    rw [show ((↑(a+1:ℕ)):ℤ)+2 = a+2+1 by omega]
    exact improve h (by omega) (by omega) H hw

theorem upper [NeZero n] (h : Order n) :
    ∃ w, (machine n).IsResetWord w ∧ 2*(w.length:ℤ) = (n:ℤ)^2-5 := by
  have := h.size
  obtain ⟨w,hw,H⟩ := obtain_length h (n-2) (by omega)
  have he : ((↑(n-2:ℕ)):ℤ)+2 = n := by omega
  rw [he,arrival_full h] at hw
  rw [he] at H
  exact ⟨w,⟨1,fun x => (H x).mpr (full _ x)⟩,hw⟩

end TruthMines.Results.EulerianBinary
