module

public import TruthMines.Results.EqualPower.Linear

/-!
# Possible returns of a reveal
-/

@[expose] public section

namespace TruthMines.Results.EqualPower.Client

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Role Phase

namespace Library

variable {I K V S : Type} (M : Library I K V S)

/-- Some continuation using only released clients finishes a reveal
and returns this letter. Other clients can have finished earlier. -/
inductive Possible : Scene I K V S → Letter → Prop
  | here {x d} : Finished x d → Possible x d
  | next {x d p} : ready (board x) p → Possible (M.machine.step x p) d → Possible x d

variable {M} {x y : Scene I K V S} {p q : Role} {d e : Letter} {l : List Role} {n : ℕ}

theorem Possible.extend (h : M.Possible x d) (u : M.Legal l) (f : x = M.play l) :
    ∃ r, M.Legal (l ++ r) ∧ Finished (M.play (l ++ r)) d := by
  induction h generalizing l with
  | here hf => exact ⟨[],by simpa using u,by simpa [f] using hf⟩
  | @next x d p en _ ih =>
    subst x
    obtain ⟨r,h,hf⟩ := ih (u.next en) (M.snoc l p).symm
    exact ⟨p :: r,by simpa using h,by simpa using hf⟩

theorem Finished.keep (M : Library I K V S) (h : Finished x d) (en : ready (board x) p) :
    Finished (M.machine.step x p) d := by
  obtain ⟨q,hq,e⟩ := h
  have ne : q ≠ p := by rintro rfl; exact en.1 hq
  refine ⟨q,?_,?_⟩
  · unfold board; rw [M.machine.other x ne]; exact hq
  · rw [M.machine.other x ne]; exact e

theorem fixed (hl : M.Linearizable) (w : M.Possible x d) (u : M.Legal l)
    (f : x = M.play l) (v : Finished x e) : d = e := by
  induction w generalizing l with
  | @here x d hf =>
    subst x
    obtain ⟨y,h⟩ := hl l u
    exact Option.some.inj ((h.answer hf).symm.trans (h.answer v))
  | @next x d p en _ ih =>
    subst x
    exact ih (u.next en) (M.snoc l p).symm (Finished.keep M v en)

theorem forced (hl : M.Linearizable) (u : M.Legal l) (hp : Solo (M.play l) p)
    (w : M.Possible (M.play l) d) : d = if p = a then 0 else 1 := by
  obtain ⟨r,hr,hf⟩ := w.extend u rfl
  obtain ⟨y,h⟩ := hl _ hr
  exact Option.some.inj ((h.answer hf).symm.trans (h.serial.2 l r rfl p hp))

theorem open_or_done (x : Scene I K V S) :
    (∃ d, Finished x d) ∨ ∃ p q, p ≠ q ∧ ready (board x) p ∧ ready (board x) q := by
  by_cases h : ∀ p, board x p ≠ over
  · exact .inr (available _ h)
  push Not at h
  obtain ⟨p,hp⟩ := h
  exact .inl ⟨_,p,hp,rfl⟩

theorem live (h : M.machine.Depth x n) : ∃ d, M.Possible x d := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases open_or_done x with ⟨d,hd⟩ | ⟨p,q,_,en,_⟩
    · exact ⟨d,.here hd⟩
    obtain ⟨k,hk,h'⟩ := h.next (M.active en)
    obtain ⟨d,hd⟩ := ih k hk h'
    exact ⟨d,.next en hd⟩

/-- Run one leader up through its first return. From this prefix
all reveals are forced, regardless of how later calls overlap. -/
theorem solo (hl : M.Linearizable) (u : M.Legal l) (hp : p ≠ c)
    (hf : M.machine.Depth (M.play l) n) (hv : board (M.play l) p = one)
    (ho : ∀ q, q ≠ p → board (M.play l) q = one ∧ ((M.play l).pc q).busy = false) :
    M.Possible (M.play l) (if p = a then 0 else 1) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    have en := leader hp hv
    obtain ⟨k,hk,h'⟩ := hf.next (M.active en)
    have h₁ := M.moves (M.play l) p
    have h₂ (q : Role) (ne : q ≠ p) :
        board (M.play (l ++ [p])) q = one ∧ ((M.play (l ++ [p])).pc q).busy = false := by
      rw [snoc]; unfold board; rw [M.machine.other _ ne]; exact ho q ne
    apply Possible.next en
    rw [← snoc] at h' h₁ ⊢
    rcases h₁ with e | ⟨e,b⟩
    · exact ih k hk (u.next en) h' (e.trans hv) h₂
    · obtain ⟨d,hd⟩ := live h'
      have hs : Solo (M.play (l ++ [p])) p := ⟨hp,by rw [e,hv]; rfl,b,h₂⟩
      exact (forced hl (u.next en) hs hd) ▸ hd

end Library

end TruthMines.Results.EqualPower.Client
