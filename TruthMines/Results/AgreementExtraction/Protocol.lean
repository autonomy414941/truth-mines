module

public import TruthMines.Results.AgreementExtraction.Objects
public import TruthMines.Core.Distributed.WaitFreeSystems

/-!
# One call, followed on a changed reply by withdrawing and collecting an input
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.LinearizableObjects

variable {P V I D : Type} [Fintype I] {f : Table P V} {t : Test P V I}

/-- Write the local continuation alone. -/
def advance (w : W f I D) (p : I) (l : Local I D) : W f I D :=
  { w with pc := update w.pc p l }

def write (w : W f I D) (p : I) (x : Option D) (l : Local I D) : W f I D :=
  ⟨{ w.mem with regs := update w.mem.regs p x },update w.pc p l⟩

def issue (w : W f I D) (p : I) (a : P × V) (l : Local I D) : W f I D :=
  ⟨{ w.mem with cells := fun _ => a :: w.mem.cells () },update w.pc p l⟩

variable (f t) {w : W f I D} {p q : I} {d e : D} {qs : List I}

theorem publish (h : w.pc p = .start d) :
    (algorithm f t D).step w p =
      write w p (some d) (if p ∈ t.active then .ready d else .win d) := by
  simp [System.step,algorithm,h,Call.eval,write]

theorem query (h : w.pc p = .ready d) :
    (algorithm f t D).step w p = issue w p (t.call p)
      (if f (w.mem.cells ()) (t.call p) = f t.init (t.call p) then .win d else .withdraw d) := by
  simp [System.step, algorithm, h, Call.eval, issue, kit, singleObjectKit, sharedObject]
  refine ⟨?_,rfl⟩
  funext a
  cases a
  exact @update_self Unit (fun _ => History P V) (fun a b => Classical.propDecidable (a = b)) _ _ _

theorem clear (h : w.pc p = .withdraw d) :
    (algorithm f t D).step w p = write w p none (.seek d univ.toList) := by
  simp [System.step,algorithm,h,Call.eval,write]

theorem success (h : w.pc p = .seek d (q :: qs)) (r : w.mem.regs q = some e) :
    (algorithm f t D).step w p = advance w p (.copy q e) := by
  simp [System.step,algorithm,h,Call.eval,advance,r]

theorem skip (h : w.pc p = .seek d (q :: qs)) (r : w.mem.regs q = none) :
    (algorithm f t D).step w p = advance w p (.seek d qs) := by
  simp [System.step,algorithm,h,Call.eval,advance,r]

theorem halt (h : w.pc p = .win d ∨ (∃ i, w.pc p = .copy i d) ∨ w.pc p = .seek d []) :
    (algorithm f t D).step w p = w := by
  apply System.stopped (d := d)
  rcases h with h|⟨i,h⟩|h <;> simp [System.Decided,algorithm,h]

end TruthMines.Results.AgreementExtraction
