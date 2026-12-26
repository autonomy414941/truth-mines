module

public import TruthMines.Results.EulerianBinary.Track

/-!
# Changing the length of an inverse interval

At an end of the path we may add or remove a state. Both choices
put us at the reference position for the new length. The first
growth out of a singleton has an extra option at position 2.
-/

@[expose] public section

namespace TruthMines.Results.EulerianBinary

variable {n : ℕ} {d k l : ℤ} {z : ZMod n} {w : List Bool}

lemma start_cut (H : Fiber z w l d) (hl : (l : ZMod n) = 1)
    (hr : (↑(l+d) : ZMod n) ≠ 1) (b : Bool) :
    Fiber z (b::w) (-(if b then d+1 else d-1)) (if b then d+1 else d-1) := by
  apply H.next
  · rw [cut,ite_eq_right hr,add_zero]
    cases b <;> simp [normal,hl] <;> ring
  rw [cut,cut,ite_eq_left hl,ite_eq_right hr]
  cases b <;> simp [normal] <;> ring

lemma end_cut (H : Fiber z w l d) (hl : (l : ZMod n) ≠ 1)
    (hr : (↑(l+d) : ZMod n) = 1) (b : Bool) :
    Fiber z (b::w) 0 (if b then d-1 else d+1) := by
  apply H.next
  · rw [cut,ite_eq_left hr]
    cases b <;> simp only [normal,Bool.false_eq_true,ite_true,ite_false,Int.cast_add,
      Int.cast_sub,Int.cast_neg,Int.cast_zero,Int.cast_one,Int.cast_ofNat] <;>
      rw [Int.cast_add] at hr <;> rw [hr] <;> ring
  rw [cut,cut,ite_eq_right hl,ite_eq_left hr]
  cases b <;> simp [normal] <;> ring

lemma ends (h : Order n) (hd : 2 ≤ d) (hn : d < n) (hp : onPath n d k)
    (he : atEnd n d k) (H : Fiber z w (pos d k) d) :
    (∃ b, Fiber z (b::w) (pos (d+1) 0) (d+1)) ∧
    ∀ b, Fiber z (b::w) (pos (d+1) 0) (d+1) ∨
      Fiber z (b::w) (pos (d-1) 0) (d-1) := by
  obtain ⟨hl,hr⟩ := contact h hd hn hp
  by_cases hv : d%2 = 0
  · have hh := start_cut H (hl.mpr ⟨he,hv⟩) (fun h => (hr.mp h).2 hv)
    rw [reference,reference,ite_eq_right (by omega : (d+1)%2 ≠ 0),
      ite_eq_right (by omega : (d-1)%2 ≠ 0)]
    exact ⟨⟨true,hh true⟩,fun b => by cases b; exact .inr (hh false); exact .inl (hh true)⟩
  have hh := end_cut H (fun h => hv (hl.mp h).2) (hr.mpr ⟨he,hv⟩)
  rw [reference,reference,ite_eq_left (by omega : (d+1)%2 = 0),
    ite_eq_left (by omega : (d-1)%2 = 0)]
  exact ⟨⟨false,hh false⟩,fun b => by cases b; exact .inl (hh false); exact .inr (hh true)⟩

lemma one_step (h : Order n) (H : Fiber z w l 1) (b : Bool) :
    (∃ i d, d ≤ 1 ∧ Fiber z (b::w) i d) ∨
    ∃ k, (k=0 ∨ k=2) ∧ Fiber z (b::w) (pos 2 k) 2 := by
  by_cases hl : (l : ZMod n) = 1
  · have hr : (↑(l+1:ℤ) : ZMod n) ≠ 1 := by
      intro hx
      have hh : ((1:ℤ) : ZMod n) = 0 := by
        rw [Int.cast_add,hl] at hx
        exact add_left_cancel (hx.trans (add_zero _).symm)
      have := h.size
      have := small_zero (by omega) (by omega) hh
      omega
    cases b
    · exact .inl ⟨_,0,by decide,start_cut H hl hr false⟩
    exact .inr ⟨2,.inr rfl,by rw [show pos 2 2 = -2 by decide]; exact start_cut H hl hr true⟩
  by_cases hr : (↑(l+1:ℤ) : ZMod n) = 1
  · cases b
    · exact .inr ⟨0,.inl rfl,by rw [show pos 2 0 = 0 by decide]; exact end_cut H hl hr false⟩
    exact .inl ⟨_,0,by decide,end_cut H hl hr true⟩
  exact .inl ⟨_,1,le_rfl,ordinary H hl hr b⟩

end TruthMines.Results.EulerianBinary
