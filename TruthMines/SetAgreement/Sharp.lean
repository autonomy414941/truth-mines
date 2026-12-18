module

public import TruthMines.SetAgreement.Space.Output

/-!
# Sharp space lower bound for obstruction-free set agreement

At most n − k registers would give a labeling of the product of the
private input simplices through dimension k. The diagonal then forces
at least k + 1 distinct decisions in a single execution.

For the execution cells we want distinct initial states for distinct
proposals and distinct endpoints for every write instruction. We first
add a copy of the input and a step counter to the private state.
Erasing both commutes with every schedule.
-/

@[expose] public section

namespace TruthMines.SetAgreement

open Function

namespace Protocol

variable {P A V S D : Type} (M : Protocol P A V S D)

/-- Bookkeeping local to a process. Neither field affects the shared bank. -/
def tracked : Protocol P A V (D × ℕ × S) D where
  initial := M.initial
  start i d := (d,0,M.start i d)
  next c := match M.next c.2.2 with
    | .inspect f => .inspect (fun m => (c.1,c.2.1 + 1,f m))
    | .write a v t => .write a v (c.1,c.2.1 + 1,t)
    | .decided d => .decided d

def erase (c : State P A V (D × ℕ × S)) : State P A V S :=
  ⟨c.mem, fun i => (c.pc i).2.2⟩

theorem tracked_decided (s : D × ℕ × S) (d : D) :
    M.tracked.next s = .decided d ↔ M.next s.2.2 = .decided d := by
  simp only [tracked]
  cases M.next s.2.2 <;> simp

variable [DecidableEq P] [DecidableEq A]

private theorem erase_update (c : P → D × ℕ × S) (i : P) (t : D × ℕ × S) :
    (fun j => (update c i t j).2.2) = update (fun j => (c j).2.2) i t.2.2 := by
  funext j
  by_cases e : j = i <;> simp [e]

theorem erase_tick (c : State P A V (D × ℕ × S)) (i : P) :
    erase (M.tracked.tick c i) = M.tick (erase c) i := by
  simp only [erase,tick,tracked]
  cases M.next (c.pc i).2.2 <;> simp [erase_update]

theorem erase_run (c : State P A V (D × ℕ × S)) (w : List P) :
    erase (M.tracked.run c w) = M.run (erase c) w := by
  induction w generalizing c with
  | nil => rfl
  | cons i w ih => rw [run,run,ih,erase_tick]

variable {M}

theorem Safe.tracked {k : ℕ} (h : M.Safe k) : M.tracked.Safe k := by
  intro d w
  obtain ⟨O,hO,ho⟩ := h d w
  refine ⟨O,hO,fun v hv => ho v ?_⟩
  obtain ⟨i,hi⟩ := hv
  refine ⟨i,?_⟩
  change M.next ((M.run (erase (M.tracked.init d)) w).pc i) = _
  rw [← erase_run]
  exact (M.tracked_decided _ _).mp hi

theorem ObstructionFree.regular (h : M.ObstructionFree) : Space.Regular M.tracked := by
  refine ⟨?_,fun i _ _ e => congrArg Prod.fst e,?_⟩
  · intro s a v t he
    simp only [tracked] at he
    cases hnext : M.next s.2.2 <;> simp [hnext] at he
    rintro rfl
    have := congrArg (fun c : D × ℕ × S => c.2.1) he.2.2
    simp at this
  intro c hc i
  have hr : M.Reachable (erase c) := by
    obtain ⟨d,w,rfl⟩ := hc
    exact ⟨d,w,(M.erase_run (M.tracked.init d) w).symm⟩
  obtain ⟨n,d,hd⟩ := h _ hr i
  refine ⟨n,d,(M.tracked_decided _ _).mpr ?_⟩
  rw [← erase_run] at hd
  exact hd

end Protocol

/-- Obstruction-free one-shot k-set agreement needs at least n − k + 1
registers, even allowing full-bank read-only inspections. -/
theorem sharp : Sharp := by
  classical
  intro n k r hk hn V S M hs ho
  by_contra ht
  let i : Fin n := ⟨0,by omega⟩
  let : Nonempty (Fin n × ℕ × S) := ⟨M.tracked.start i i⟩
  obtain ⟨_,h⟩ := ho.regular.labeling hs.tracked (by simp; omega) (by simpa)
  have := h.bound
  simp only [Fintype.card_fin] at this
  omega

end TruthMines.SetAgreement
