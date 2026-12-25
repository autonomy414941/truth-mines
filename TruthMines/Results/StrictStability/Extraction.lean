module

public import TruthMines.Results.StrictStability.Lower

/-!
Any uniformly high-scoring language contains arbitrarily long intervals
legal to each prescribed depth, provided its lengths are unbounded.
This assertion is local to one wire. It will be applied successively to
the wires of a finite controller.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

theorem clean_interval (N m : ℕ) (w : Word) (hw : (m+1)*N ≤ w.length) (hh : hits w ≤ m) :
    ∃ v : Word, v <:+: w ∧ N ≤ v.length ∧ Clean v := by
  induction m generalizing w with
  | zero =>
    rw [Nat.cast_zero] at hh
    exact ⟨w,⟨[],[],by simp⟩,by simpa using hw,le_antisymm hh (tally_nonneg _ _)⟩
  | succ m ih =>
    by_cases h : Clean w
    · exact ⟨w,⟨[],[],by simp⟩,(Nat.le_mul_of_pos_left N (by omega)).trans hw,h⟩
    obtain ⟨v,t,rfl,hv,_,he⟩ := first_cut w h
    by_cases hlen : N ≤ v.length
    · exact ⟨v,List.infix_append_left,hlen,hv⟩
    rw [List.length_append,Nat.succ_mul] at hw
    rw [he,Nat.cast_succ] at hh
    obtain ⟨u,hu,hl,hc⟩ := ih t (by omega) (by linarith)
    exact ⟨u,hu.trans List.infix_append_right,hl,hc⟩

theorem Legal.interval {k : ℕ} {u w : Word} (h : Legal k w) (hi : u <:+: w) :
    Legal k u := by
  obtain ⟨p,t,rfl⟩ := hi
  exact h.sub.1.sub.2

theorem pad_sub {u v : Word} (h : u <:+: v) (a : Bool) :
    ∃ b, pad b u <:+: pad a v := by
  obtain ⟨p,t,rfl⟩ := h
  rw [pad_append,pad_append a p]
  exact ⟨_,List.infix_append _ _ _⟩

namespace Fine

variable {C B δ s : ℝ} (h : Fine C B δ s)
include h

theorem infix_bound {u w : Word} (hi : u <:+: w) :
    energy s w ≤ energy s u + 4*(budget C B*s) := by
  obtain ⟨p,t,rfl⟩ := hi
  exact h.sub_bound p u t

theorem bounded_hits (L : ℝ) :
    ∃ m : ℕ, ∀ w, L ≤ energy s w → hits w ≤ m := by
  have hs := h.pos
  obtain ⟨m,hm⟩ := exists_nat_gt ((budget C B*s-L)/(s^8/2))
  rw [div_lt_iff₀ (by positivity)] at hm
  refine ⟨m,fun w hw => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < s^8/2 by positivity)
  linarith only [hm,hw,h.loss w]

theorem extract (k N : ℕ) (L : ℝ) :
    ∃ M : ℕ, ∀ w : Word, M ≤ w.length → L ≤ energy s w →
      ∃ u : Word, u <:+: w ∧ N ≤ u.length ∧ Legal k u := by
  induction k generalizing L s with
  | zero => exact ⟨N,fun w hw _ => ⟨w,⟨[],[],by simp⟩,hw,legal_zero w⟩⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := h.bounded_hits L
    obtain ⟨r,hr⟩ := ih h.square (L-9*(budget C B*s))
    refine ⟨(m+1)*(2*r+15),fun w hw hl => ?_⟩
    obtain ⟨u,hu,hlen,hc⟩ := clean_interval _ m w hw (hm w hl)
    obtain ⟨p,v,t,rfl,hp,hv,ht,_⟩ := hc.decompose u
    rw [List.length_append,List.length_append,length_pad] at hlen
    have hg : L - 9*(budget C B*s) ≤ energy (s^2) v := by
      linarith only [hl,h.infix_bound hu,h.sub_bound p (pad false v) t,
        (abs_le.mp (h.scale_cost v hv)).2]
    obtain ⟨z,hz,hN,hL⟩ := hr v (by omega) hg
    obtain ⟨a,ha⟩ := pad_sub hz false
    exact ⟨pad a z,ha.trans ((List.infix_append _ _ _).trans hu),
      by rw [length_pad]; omega,hL.pad a⟩

end Fine

end TruthMines.Results.StrictStability
