module

public import TruthMines.Results.EulerianRotation.Paths

/-!
A left contact grows under the second letter, a right contact under
the first. Either contact shrinks under the other letter. We also
record the possible landing sites without assuming a path position.
-/

@[expose] public section

namespace TruthMines.Results.EulerianRotation

variable {n u d : ℕ} [NeZero n] {s z t : ZMod n} {w : List Bool} {k : ℤ}

private lemma left_contact (h : Parameters s u) (hd : 1 ≤ d) (hn : d < n)
    (H : Fiber s z w t d) (hl : t = 0) :
    PathFiber s u z (true::w) (2*(u:ℤ)+1) (d+1) ∧
    ∃ a, Fiber s z (false::w) a (d-1) := by
  subst t
  have he := h.nonzero hd hn
  constructor
  · apply Fiber.next h H
    · rw [right_index,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
        Int.cast_natCast,residue_add]
      simp [slip,he,turn]
      ring
    simp [slip,he]
  refine ⟨_,Fiber.next h H false rfl ?_⟩
  simp [slip,he]
  omega

private lemma right_contact (h : Parameters s u) (hd : 1 ≤ d) (hn : d < n)
    (H : Fiber s z w t d) (hr : t+(residue n u d : ZMod n) = 0) :
    PathFiber s u z (false::w) (2*(u:ℤ)) (d+1) ∧
    ∃ a, Fiber s z (true::w) a (d-1) := by
  have he : t ≠ 0 := by
    intro ht
    rw [ht,zero_add] at hr
    exact h.nonzero hd hn hr
  constructor
  · apply Fiber.next h H
    · simp [turn,slip,left_index,hr]
    simp [slip,he,hr]
  refine ⟨_,Fiber.next h H true rfl ?_⟩
  simp [slip,he,hr]
  omega

lemma free_step (h : Parameters s u) (hn : d < n) (H : Fiber s z w t d) (b : Bool) :
    (∃ i a, i ≤ d ∧ Fiber s z (b::w) a i) ∨
    (∃ j, lands u j ∧ PathFiber s u z (b::w) j (d+1)) := by
  by_cases hd : d = 0
  · subst d
    left
    refine ⟨0,t,le_rfl,?_⟩
    intro x
    rw [Core.Automata.Automaton.eval_cons,H]
    have he (y : ZMod n) : ¬ EulerianBinary.arc n 0 (↑(0:ℕ)) y := by
      rintro ⟨_,_,_,_⟩
      omega
    exact iff_of_false (he _) (he _)
  have hd' : 1 ≤ d := by omega
  by_cases hl : t = 0
  · obtain ⟨hg,a,ha⟩ := left_contact h hd' hn H hl
    cases b
    · exact .inl ⟨d-1,_,by omega,ha⟩
    exact .inr ⟨_,.inr rfl,hg⟩
  by_cases hr : t+(residue n u d : ZMod n) = 0
  · obtain ⟨hg,a,ha⟩ := right_contact h hd' hn H hr
    cases b
    · exact .inr ⟨_,.inl rfl,hg⟩
    exact .inl ⟨d-1,_,by omega,ha⟩
  exact .inl ⟨d,_,le_rfl,Fiber.next h H b rfl (by simp [slip,hl,hr])⟩

def Canonical (s : ZMod n) (u : ℕ) (z : ZMod n) (w : List Bool) (d : ℕ) :=
  PathFiber s u z w (entry u (residue n u d)) d

lemma ends (h : Parameters s u) (hd : 2 ≤ d) (hn : d < n)
    (hp : onPath n u (residue n u d) k) (he : atEnd n u (residue n u d) k)
    (H : PathFiber s u z w k d) :
    (∃ b, Canonical s u z (b::w) (d+1)) ∧
    (∀ b, Canonical s u z (b::w) (d+1) ∨ ∃ a, Fiber s z (b::w) a (d-1)) := by
  obtain ⟨hl,hr⟩ := contact (h.positive (by omega) hn) (residue_lt ..) hp
  unfold Canonical
  rw [h.entry_next hd hn]
  by_cases ht : u < residue n u d
  · rw [ite_eq_left ht]
    obtain ⟨hg,hs⟩ := left_contact h (by omega) hn H (hl.mpr ⟨he,ht⟩)
    exact ⟨⟨true,hg⟩,fun b => by cases b; exact .inr hs; exact .inl hg⟩
  rw [ite_eq_right ht]
  obtain ⟨hg,hs⟩ := right_contact h (by omega) hn H (hr.mpr ⟨he,ht⟩)
  exact ⟨⟨false,hg⟩,fun b => by cases b; exact .inl hg; exact .inr hs⟩

lemma initial (h : Parameters s u) : Canonical s u 1 [true] 2 := by
  have := h.size
  have hs : Fiber s 1 [] 0 1 := by simpa using start s 0
  unfold Canonical
  rw [h.two,show entry u (2*u) = 2*(u:ℤ)+1 by simp [entry]]
  exact (left_contact h le_rfl (by omega) hs rfl).1

end TruthMines.Results.EulerianRotation
