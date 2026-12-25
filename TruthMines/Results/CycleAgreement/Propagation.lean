module

public import TruthMines.Results.CycleAgreement.Doorway

/-!
# Real-time bounds along oriented paths
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

namespace Schedule

variable {k : ℕ} {s : Schedule k} {a : Port k → Port k} {i j : Port k}

theorem posted (s : Schedule k) (i : Port k) : s.post i < s.judge i :=
  s.ordered i (by omega : 0 < 5+3*(k+1))

/-- If the port takes the next input, that input was already posted at the
head read in the very first edge test of its own walk. -/
theorem saw_next (h : ¬s.Own a i) : s.post (succ i) < s.head i 0 := by
  by_contra e
  apply h
  right
  refine ⟨i,0,by omega,turn_zero _,?_,s.ordered i (by omega : 7+3*0 < 5+3*(k+1))⟩
  rw [Warn,turn_zero]
  exact ⟨s.ordered i (by decide : 0 < 5+3*0),e⟩

theorem fetches (h : ¬s.Own a i) : s.post (succ i) < s.fetch i :=
  (saw_next h).trans (s.ordered i (by omega : 6+3*0 < 6+3*(k+1)))

/-- Even if the walker stalls between its two reads or before its write,
an edge whose tail chose its successor advances the visibility bound. -/
theorem advance {r : ℕ} (hr : r < k+1)
    (visible : s.post (turn i r) < s.tail i r) (next : ¬s.Own a (turn i r)) :
    s.post (turn i (r+1)) < s.tail i (r+1) := by
  rw [turn_succ]
  by_cases seen : s.post (succ (turn i r)) < s.head i r
  · exact seen.trans (s.ordered i (by omega : 6+3*r < 5+3*(r+1)))
  have posted := (saw_next next).trans (s.ordered (turn i r)
    (by omega : 6+3*0 < 5+3*(k+1)))
  have wait : s.judge (turn i r) ≤ s.set i r := by
    exact le_of_not_gt (fun e => next (.inr ⟨i,r,hr,rfl,⟨visible,seen⟩,e⟩))
  exact (posted.trans_le wait).trans (s.ordered i (by omega : 7+3*r < 5+3*(r+1)))

theorem backward (h : s.Legal a) (arc : Arc (fun i => ¬s.Own a i) i j) :
    s.post j < s.judge i := by
  obtain ⟨q,hq⟩ := h.mixed.1
  obtain ⟨r,_,hr,rfl,path⟩ := arc.short ⟨q,not_not.mpr hq⟩
  have aux (m : ℕ) (hm : m ≤ r) : s.post (turn i m) < s.tail i m := by
    induction m with
    | zero => rw [turn_zero]; exact s.ordered i (by decide : 0 < 5+3*0)
    | succ m ih => exact advance (by omega) (ih (by omega)) (path m hm)
  exact (aux r le_rfl).trans (s.ordered i (by omega : 5+3*r < 5+3*(k+1)))

theorem forward (arc : Arc (s.Own a) i j) : s.post i < s.judge j := by
  obtain ⟨r,_,rfl,path⟩ := arc
  by_cases h : s.post i < s.close (turn i r)
  · exact h.trans (s.ordered _ (by omega : 2 < 5+3*(k+1)))
  have aux (m : ℕ) (hm : m ≤ r) : s.post i ≤ s.post (turn i m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [turn_succ]
      have prev := ih (by omega)
      rcases path m hm with e|w
      · exact (h (prev.trans_lt (e.1.le _))).elim
      · exact prev.trans w.edge.1.le
  exact (aux r le_rfl).trans_lt (s.posted _)

end Schedule

end TruthMines.Results.CycleAgreement
