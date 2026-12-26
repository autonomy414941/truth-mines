module

public import TruthMines.Results.EqualPower.Shadow
public import TruthMines.Results.EqualPower.Race

/-!
# A library on pulse cells serving three clients
-/

@[expose] public section

namespace TruthMines.Results.EqualPower.Client

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Role Phase

variable {I K V S : Type}

def Finished (x : Scene I K V S) (d : Letter) :=
  ∃ p, board x p = over ∧ (x.pc p).last = d

def Solo (x : Scene I K V S) (p : Role) :=
  p ≠ c ∧ board x p = two ∧ (x.pc p).busy = false ∧
  ∀ q, q ≠ p → board x q = one ∧ (x.pc q).busy = false

namespace Library

variable (M : Library I K V S)

theorem snoc (l : List Role) (p : Role) :
    M.play (l ++ [p]) = M.machine.step (M.play l) p := by
  simp only [play,System.run,List.foldl_append,List.foldl_cons,List.foldl_nil]

variable {M} {x : Scene I K V S} {p q : Role}

theorem can_step (M : Library I K V S) (h : ready (board x) p) :
    ∃ c f, M.machine.next p (x.pc p) = .ask c f ∧ ∀ j v, c ≠ .post j v := by
  have e : (x.pc p).phase ≠ over := h.1
  simp only [machine,ite_eq_right e]
  split
  · exact ⟨_,_,rfl,M.ordinary _ _⟩
  · exact ⟨_,_,rfl,by intro j v a; cases a⟩

theorem active (M : Library I K V S) (h : ready (board x) p) : M.machine.Active x p := by
  obtain ⟨c,f,e,_⟩ := M.can_step h
  intro d hd
  unfold System.Decided at hd
  rw [e] at hd
  contradiction

theorem moves (M : Library I K V S) (x : Scene I K V S) (p : Role) :
    board (M.machine.step x p) p = board x p ∨
      (board (M.machine.step x p) p = later (board x p) ∧
       ((M.machine.step x p).pc p).busy = false) := by
  by_cases e : (x.pc p).phase = over
  · exact .inl (by simp [board,System.step,machine,e])
  cases h : (x.pc p).busy with
  | false => exact .inl (by simp [board,System.step,machine,e,h])
  | true =>
    simp only [board,System.step,machine,e,h,↓reduceIte,update_self,result]
    split <;> simp

theorem advances (M : Library I K V S) (x : Scene I K V S) (p : Role) :
    ahead (board x) (board (M.machine.step x p)) := by
  intro j
  by_cases e : j = p
  · subst j
    rcases M.moves x p with h | ⟨h,_⟩ <;> rw [h]
    exact dist_later _
  · simp only [board,M.machine.other x e,le_refl]

theorem remains (M : Library I K V S) (ne : q ≠ p) (h : ready (board x) q) :
    ready (board (M.machine.step x p)) q :=
  h.mono (by unfold board; rw [M.machine.other x ne]) (M.advances x p)

theorem Legal.busy {l : List Role} (h : M.Legal l) (p : Role)
    (e : ((M.play l).pc p).busy = true) : ready (board (M.play l)) p := by
  induction h generalizing p with
  | nil => cases e
  | @next l q _ en ih =>
    rw [snoc] at e ⊢
    by_cases ne : p = q
    · subst q
      rcases M.moves (M.play l) p with f | ⟨_,f⟩
      · exact en.mono f.symm (M.advances _ _)
      · rw [e] at f; contradiction
    · rw [M.machine.other _ ne] at e
      exact M.remains ne (ih _ e)

end Library

end TruthMines.Results.EqualPower.Client
