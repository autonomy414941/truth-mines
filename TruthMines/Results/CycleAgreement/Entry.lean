module

public import TruthMines.Results.CycleAgreement.Window

/-!
# The expected state of each port after any initial segment
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

namespace Schedule

variable {k : ℕ} {V : Type} {s : Schedule k} {a : Port k → Port k}
    {H : s.History} {w : Window} {i j : Port k} {c : Call k} {r : ℕ}

def entry (a : Port k → Port k) (H : s.History) (w : Window) (x : Call k → V)
    (r : ℕ) (i : Port k) : Option (V × V) :=
  if H.keep a w (.first i) ∧ s.stamp a i < r then
    some (x (.first i),s.returns a x (.first i)) else none

theorem absent (x : Call k → V) :
    entry a H w x (s.stamp a i) i = none := by simp [entry]

theorem already (h : s.Legal a) {t : ℕ} (ht : H.keep a w (.again i t)) (x : Call k → V) :
    entry a H w x (s.place a (.again i t)) i = some (x (.first i),s.returns a x (.first i)) := by
  have he : s.finish (.first i) < s.start (.again i t) := (H.valid i t ht.1).2
  have hi : H.keep a w (.first i) := (initial h ht).1
  have lt : s.stamp a i < s.place a (.again i t) := real_time h he
  simp [entry,hi,lt]

theorem entry_reply (h : s.Legal a) (hc : H.keep a w c) (x : Call k → V) :
    reply (entry a H w x (s.place a c)) c.port (x c) = s.returns a x c := by
  cases c with
  | again i t =>
    rw [show (Call.again i t).port = i from rfl,reply,already h hc]
    rfl
  | first i =>
    change reply (entry a H w x (s.stamp a i)) i _ = _
    rw [reply,absent]
    by_cases own : s.Own a i
    · have lt := (ordered_iff h).mpr own
      have hn : entry a H w x (s.stamp a i) (succ i) = none := by
        simp [entry,lt.not_gt]
      rw [hn]
      simp [returns,result,Call.port,own]
    · have lt : s.stamp a (succ i) < s.stamp a i := edge_stamp h (.inr ⟨own,rfl⟩)
      have hn := before h hc lt
      simp [entry,hn,lt,returns,result,Call.port,own,fetches own]

theorem entry_constant (x : Call k → V) (ne : H.keep a w (.first i) → s.stamp a i ≠ r) :
    entry a H w x (r+1) i = entry a H w x r i := by
  by_cases hi : H.keep a w (.first i)
  · have := ne hi
    have e : s.stamp a i < r+1 ↔ s.stamp a i < r := by omega
    simp [entry,e]
  · simp [entry,hi]

theorem entry_put (h : s.Legal a) (hc : H.keep a w c) (he : s.place a c = r) (x : Call k → V) :
    put (entry a H w x r) c.port (x c) = entry a H w x (r+1) := by
  subst r
  funext i
  have same (ne : Call.first i ≠ c) :
      entry a H w x (s.place a c + 1) i = entry a H w x (s.place a c) i :=
    entry_constant x (fun _ e => ne (s.place_inj a e))
  cases c with
  | again j t =>
    rw [same (by simp)]
    simp [put,Call.port,already h hc]
  | first j =>
    have empty : entry a H w x (s.place a (.first j)) (Call.first j).port = none := absent _
    rw [put,ite_eq_left empty,entry_reply h hc]
    by_cases eq : i = j
    · subst i
      rw [show (Call.first j).port = j from rfl,update_self]
      change _ = entry a H w x (s.stamp a j+1) j
      simp [entry,hc]
    · rw [same (by simp [eq]),update_of_ne (show i ≠ (Call.first j).port from eq)]

end Schedule

end TruthMines.Results.CycleAgreement
