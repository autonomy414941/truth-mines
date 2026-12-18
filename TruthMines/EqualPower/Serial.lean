module

public import TruthMines.EqualPower.Client

/-!
# The winner in serial executions of the three-client test
-/

@[expose] public section

namespace TruthMines.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Client


open Role Phase

def tally : Phase → Phase
  | over => peek
  | t => t

/-- If the left leader enrolled first, all enrollments take effect.
The subscripts are recovered from the numbers of calls so far. -/
def row : Phase → Phase → Phase → Option Dor
  | one,one,one => some .fresh
  | two,one,one => some .n0
  | two,two,one => some .n01
  | two,one,two => some .n02
  | two,two,two => some .n012
  | peek,two,one => some .n013
  | two,peek,one => some .n014
  | peek,one,two => some .n023
  | peek,two,two => some .n0123
  | two,peek,two => some .n0124
  | peek,peek,one => some .n0134
  | peek,one,peek => some .n0235
  | peek,peek,two => some .n01234
  | peek,two,peek => some .n01235
  | two,peek,peek => some .n01245
  | peek,peek,peek => some .n012345
  | _,_,_ => none

def Good (s : Board) (d : Dor) :=
  row (tally (s a)) (tally (s b)) (tally (s c)) = some d ∨ (d = .dead ∧ s b ≠ one)

instance (s : Board) (d : Dor) : Decidable (Good s d) := by unfold Good; infer_instance

def winner : Dor → Option Letter
  | .fresh => none
  | .dead => some 1
  | _ => some 0

def stays (u v : Option Letter) := u = none ∨ v = u
instance (u v : Option Letter) : Decidable (stays u v) := by unfold stays; infer_instance

theorem stays.keep {u v : Option Letter} {d : Letter}
    (h : stays u v) (e : u = some d) : v = some d := by
  rcases h with j | j
  · rw [e] at j; contradiction
  · exact j.trans e

def heighten (s : Board) (p : Role) : Board := update s p (later (s p))

def perform (s : Board) (d : Dor) (p : Role) : Dor × Letter :=
  let v := product.run (job p (s p)) (.empty,d)
  (v.1.2,v.2)

set_option maxHeartbeats 800000 in
private theorem table : ∀ (x y z : Phase) (d : Dor),
    let s := layout x y z
    Good s d → ∀ p : Role, ready s p →
    let v := perform s d p
    Good (heighten s p) v.1 ∧ stays (winner d) (winner v.1) ∧
    (s p = peek → winner v.1 = some v.2) := by
  decide +kernel

theorem rule {s : Board} {d : Dor} {p : Role} (h : Good s d) (e : ready s p) :
    let v := perform s d p
    Good (heighten s p) v.1 ∧ stays (winner d) (winner v.1) ∧
    (s p = peek → winner v.1 = some v.2) := by
  have v := table (s a) (s b) (s c) d
  dsimp only at v
  rw [show layout (s a) (s b) (s c) = s by funext j; cases j <;> rfl] at v
  exact v h p e

theorem goes_first {s : Board} {d : Dor} {p : Role} (h : Good s d) (u : p ≠ c)
    (e : s p = two) (f : ∀ q, q ≠ p → s q = one) :
    winner d = some (if p = a then 0 else 1) := by
  cases p with
  | c => contradiction
  | a =>
    have v := f b (by decide)
    have w := f c (by decide)
    simp [Good,e,v,w,tally,row] at h
    subst d; rfl
  | b =>
    have v := f a (by decide)
    have w := f c (by decide)
    simp [Good,e,v,w,tally,row] at h
    subst d; rfl

end Client

end TruthMines.EqualPower
