module

public import TruthMines.Results.EulerianRotation.Sum
public import TruthMines.Results.EulerianRotation.Growth

/-!
Reach a two-point fiber with the second letter. At each subsequent
length choose the nearer end, walk straight to it and take the growing
letter. Each such segment costs exactly the corresponding price.
-/

@[expose] public section

open TruthMines.Results.EulerianBinary (move left right)

namespace TruthMines.Results.EulerianRotation

variable {n u d : ℕ} [NeZero n] {s z : ZMod n} {w : List Bool} {k : ℤ}

private lemma seek (h : Parameters s u) (hd : 2 ≤ d) (hn : d < n)
    (hp : onPath n u (residue n u d) k) (H : PathFiber s u z w k d) (r : ℕ)
    (ht : (k < hi n u (residue n u d) ∧ k-r = lo u (residue n u d)) ∨
      (lo u (residue n u d) < k ∧ k+r = hi n u (residue n u d))) :
    ∃ v, v.length = w.length+r+1 ∧ Canonical s u z v (d+1) := by
  induction r generalizing w k with
  | zero =>
    have he : atEnd n u (residue n u d) k := by unfold atEnd; omega
    obtain ⟨b,hb⟩ := (ends h hd hn hp he H).1
    exact ⟨b::w,by simp,hb⟩
  | succ r ih =>
    have he : ¬ atEnd n u (residue n u d) k := by unfold atEnd; omega
    have hh : ∃ b, (move k b < hi n u (residue n u d) ∧ move k b-r = lo u (residue n u d)) ∨
        (lo u (residue n u d) < move k b ∧ move k b+r = hi n u (residue n u d)) := by
      rcases ht with ht|ht
      · obtain ⟨b,hb⟩ := left k
        exact ⟨b,.inl (by omega)⟩
      obtain ⟨b,hb⟩ := right k
      exact ⟨b,.inr (by omega)⟩
    obtain ⟨b,hb⟩ := hh
    have hs := travel h (by omega) hn hp he H (!b)
    rw [Bool.not_not] at hs
    obtain ⟨v,hv,hu⟩ := ih hs.1 hs.2 hb
    exact ⟨v,by rw [List.length_cons] at hv; omega,hu⟩

private lemma improve (h : Parameters s u) (hd : 2 ≤ d) (hn : d < n)
    (H : Canonical s u z w d) (hl : (w.length:ℤ) = arrival n u d) :
    ∃ v, Canonical s u z v (d+1) ∧ (v.length:ℤ) = arrival n u (d+1) := by
  let r := (price u (residue n u d)-1).toNat
  have hh : (r:ℤ) = price u (residue n u d)-1 :=
    Int.toNat_of_nonneg (by have := price_pos h.pos (residue n u d); omega)
  have he := seek_end h.pos h.size (h.positive (by omega) hn) (h.ne_one hd hn) hh
  obtain ⟨v,hv,hu⟩ := seek h hd hn (entry_path h.size (entry_lands ..)) H r he
  exact ⟨v,hu,by rw [arrival_step n u (by omega)]; omega⟩

private lemma obtain_length (h : Parameters s u) (a : ℕ) (ha : a+2 ≤ n) :
    ∃ w, Canonical s u 1 w (a+2) ∧ (w.length:ℤ) = arrival n u (a+2) := by
  induction a with
  | zero =>
    exact ⟨[true],initial h,by rw [zero_add,arrival_two h]; rfl⟩
  | succ a ih =>
    obtain ⟨w,H,hw⟩ := ih (by omega)
    rw [show (a+1)+2 = a+2+1 by omega]
    exact improve h (by omega) (by omega) H hw

theorem upper (h : Parameters s u) :
    ∃ w, (rot s).IsResetWord w ∧ (w.length:ℤ) = arrival n u n := by
  have := h.size
  obtain ⟨w,H,hw⟩ := obtain_length h (n-2) (by omega)
  rw [show n-2+2 = n by omega] at H hw
  exact ⟨w,Fiber.full H,hw⟩

end TruthMines.Results.EulerianRotation
