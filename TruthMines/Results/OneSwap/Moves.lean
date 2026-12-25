module

public import TruthMines.Results.OneSwap.Select

/-!
# How marks can move

Ordinary swaps send the old private rank into the slot. The new
private rank is one above the maximum. Its value comes from the
higher rank, breaking ties in favor of the slot.

A marked return combines three consecutive swaps by one actor.
It removes the winning mark and leaves an unmarked slot two ranks
above the winning rank. This is the only way to remove a mark.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap.Ranks.Good

variable {s u : ℕ} {a b : Ranks}

theorem plain (h : Good false s a (u ::ₘ b)) :
    Good false u a ((max u s + 1) ::ₘ b) := by
  obtain ⟨rfl,q⟩ := h.private_plain
  rcases q with ⟨x,y,z,rfl,p⟩ | ⟨x,y,rfl,p⟩ | ⟨x,rfl,p⟩
  · apply three
    unfold Three Median at *
    omega
  · apply two
    unfold Two at *
    omega
  exact one (by omega)

theorem keep (h : Good false s (u ::ₘ a) b) (gt : s < u) :
    Good false u ((u+1) ::ₘ a) b := by
  rcases h.private_mark with ⟨r,y,z,rfl,rfl,p⟩ | ⟨r,y,rfl,rfl,p⟩ | ⟨r,_,_,le,_⟩
  · apply three
    unfold Three Median at *
    omega
  · apply two
    unfold Two at *
    omega
  exact (gt.not_ge le).elim

theorem send (h : Good false s (u ::ₘ a) b) :
    Good true u a ((max u s + 1) ::ₘ b) := by
  rcases h.private_mark with ⟨r,y,z,rfl,rfl,p⟩ | ⟨r,y,rfl,rfl,p⟩ | ⟨r,rfl,rfl,_,lt⟩
  · by_cases hi : u < r
    · exact blocked (by omega)
    rw [show (max u s + 1) ::ₘ ({r} : Ranks) = r ::ₘ {max u s + 1} from
      Multiset.cons_swap _ _ 0]
    apply third
    unfold Three Third Median at *
    omega
  · by_cases hi : u < r
    · exact blocked (by omega)
    rw [show (max u s + 1) ::ₘ ({r} : Ranks) = r ::ₘ {max u s + 1} from
      Multiset.cons_swap _ _ 0]
    apply second
    unfold Two Second at *
    omega
  exact blocked (by omega)

theorem receive (h : Good true s a (u ::ₘ b)) (le : u ≤ s) :
    Good false u ((s+1) ::ₘ a) b := by
  rcases h.shared_mark le with ⟨t,x,y,rfl,rfl,p⟩ | ⟨t,x,rfl,rfl,p⟩
  · apply three
    unfold Three Third Median at *
    omega
  apply two
  unfold Two Second at *
  omega

theorem exchange (h : Good true s (u ::ₘ a) b) (le : u ≤ s) :
    Good true u ((s+1) ::ₘ a) b := by
  rcases h.both with ⟨r,t,y,rfl,rfl,p⟩ | ⟨r,t,rfl,rfl,p⟩ | ⟨r,t,rfl,_,_⟩
  · unfold Third at p
    by_cases hi : u < r
    · exact blocked (by omega)
    apply third
    unfold Third
    omega
  · unfold Second at p
    by_cases hi : u < r
    · exact blocked (by omega)
    apply second
    unfold Second
    omega
  exact blocked (by omega)

theorem return_private (h : Good false s (u ::ₘ a) b) (gt : s < u) :
    Good false (u+2) a b := by
  rcases h.private_mark with ⟨r,y,z,rfl,rfl,p⟩ | ⟨r,y,rfl,rfl,p⟩ | ⟨r,_,_,le,_⟩
  · apply two
    unfold Three Two Median at *
    omega
  · apply one
    unfold Two at *
    omega
  exact (gt.not_ge le).elim

theorem return_shared (h : Good true s a (u ::ₘ b)) (le : u ≤ s) :
    Good false (s+2) a b := by
  rcases h.shared_mark le with ⟨t,x,y,rfl,rfl,p⟩ | ⟨t,x,rfl,rfl,p⟩
  · apply two
    unfold Third Two at *
    omega
  apply one
  unfold Second at *
  omega

end TruthMines.Results.OneSwap.Ranks.Good
