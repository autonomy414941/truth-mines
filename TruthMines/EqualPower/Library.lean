module

public import TruthMines.EqualPower.Shadow
public import TruthMines.EqualPower.Race

/-!
# A library on pulse cells serving three clients
-/

@[expose] public section

namespace TruthMines.EqualPower.Client

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Role Phase

/-- Arbitrary private state persists across high-level calls. An invocation
passes the command to the code for this process. Each active step chooses
one base operation, then changes private state and may return an answer.
Private steps, including local returns, can use a read and ignore its reply. -/
structure Library (I K V S : Type) where
  mem : Mem Role device I K V
  start : Role → S
  enter : Role → S → Command → S
  request : Role → S → Request Role device I K V
  ordinary : ∀ p s q v, request p s ≠ .post q v
  resume : ∀ p s, (request p s).Result → S × Option Letter

/-- Only the private state is visible to the library. The other fields
track the history of the client for the specification. -/
structure Local (S : Type) where
  privateState : S
  phase : Phase
  busy : Bool
  last : Letter

variable {I K V S : Type}

abbrev Scene (I K V S : Type) := World Role (bank I K V) (Local S)

def board (x : Scene I K V S) : Board := fun p => (x.pc p).phase

def Finished (x : Scene I K V S) (d : Letter) :=
  ∃ p, board x p = over ∧ (x.pc p).last = d

def Solo (x : Scene I K V S) (p : Role) :=
  p ≠ c ∧ board x p = two ∧ (x.pc p).busy = false ∧
  ∀ q, q ≠ p → board x q = one ∧ (x.pc q).busy = false

namespace Library

def result (z : Local S) (r : S × Option Letter) : Local S :=
  match r.2 with
  | none => {z with privateState := r.1}
  | some d => ⟨r.1,later z.phase,false,d⟩

variable (M : Library I K V S)

/-- The script always requests the three prescribed operations, independent
of past returns. A scheduled idle client invokes its next operation.
The invocation itself is local and ignores the register array. -/
def machine : System Role (bank I K V) (Local S) Unit where
  mem := M.mem
  start p _ := ⟨M.start p,one,false,0⟩
  next p z :=
    if z.phase = over then .done ()
    else if z.busy then
      .ask (M.request p z.privateState) fun r => result z (M.resume p z.privateState r)
    else
      .ask .read fun _ => ⟨M.enter p z.privateState (job p z.phase),z.phase,true,z.last⟩

noncomputable def play (l : List Role) := M.machine.run (fun _ => ()) l

theorem snoc (l : List Role) (p : Role) :
    M.play (l ++ [p]) = M.machine.step (M.play l) p := by
  simp only [play,System.run,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- We only need linearizability on this subset of the schedules.
Readiness is a restriction on timing, invisible to the library. -/
inductive Legal : List Role → Prop
  | nil : Legal []
  | next {l p} : Legal l → ready (board (M.play l)) p → Legal (l ++ [p])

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

end TruthMines.EqualPower.Client
