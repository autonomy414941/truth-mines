module

public import TruthMines.Results.TwoShotSeparation.Observer

/-!
# Opposite first marks force opposite solo probes
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

/-- This check considers every initialization and every ordered pair of
operations. The premise is exactly the single-observer obstruction in
both directions. -/
theorem only_marks (s : Stage) (a b : Op)
    (h : (gateStep a s).2 ≠ (gateStep a (gateStep b s).1).2 ∨
      ((gateStep a s).1 ≠ (gateStep a (gateStep b s).1).1 ∧
       (gateStep b (gateStep a s).1).1 ≠ (gateStep a (gateStep b s).1).1))
    (h' : (gateStep b s).2 ≠ (gateStep b (gateStep a s).1).2 ∨
      ((gateStep b s).1 ≠ (gateStep b (gateStep a s).1).1 ∧
       (gateStep a (gateStep b s).1).1 ≠ (gateStep b (gateStep a s).1).1)) :
    s = .empty ∧ ∃ c : Bool, a = .mark c ∧ b = .mark (!c) := by
  cases s <;> cases a <;> cases b <;> simp [gateStep] at h h' ⊢ <;> try grind [gateStep]
  rename_i a b
  cases a <;> cases b <;> simp_all

variable {x : Contest Bool gate} {f : Rule Bool gate}

theorem opposed (x : Contest Bool gate) (p : Bool) : x.team p ≠ x.team (!p) := by
  obtain ⟨i,hi⟩ := x.onto true
  obtain ⟨j,hj⟩ := x.onto false
  cases i <;> cases j <;> cases p <;> simp_all

structure Marks (x : Contest Bool gate) (w : Bool → Bool) : Prop where
  start : x.start = Stage.empty
  first : ∀ i, x.first i = Op.mark (w i)
  opp : ∀ i, w (!i) = !(w i)

theorem forced (h : Passes x f) : ∃ w, Marks x w := by
  obtain ⟨hs,c,hf,ht⟩ := only_marks x.start (x.first false) (x.first true)
    (separated h (opposed x false)) (separated h (opposed x false).symm)
  exact ⟨fun i => if i then !c else c,hs,by rintro (_|_) <;> assumption,
    by rintro (_|_) <;> simp⟩

def silent : Replies Bool gate := fun _ => false

theorem probe_forced (c : Bool) (z : Option Op)
    (hne : (gate.probe (Stage.one c) z).2 ≠ (gate.probe (Stage.two (!c) false) z).2) :
    z = some (.probe c) := by
  cases z with
  | none => exact (hne rfl).elim
  | some a =>
    cases a with
    | mark => exact (hne rfl).elim
    | probe b =>
      cases b <;> cases c <;> first | rfl | exact (hne rfl).elim

theorem solo_probe (h : Passes x f) {w : Bool → Bool} (m : Marks x w) (i : Bool) :
    f.pick [i] silent i = some (Op.probe (w i)) := by
  have he : View x i (x.team i) (Stage.one (w i)) (silent i) := by
    have hh := View.alone x i
    rw [nextState,returned,m.first,m.start] at hh
    exact hh
  have hl : View x i (x.team (!i)) (Stage.two (!(w i)) false) (silent i) := by
    have hh := View.late (p := i) (q := !i) x (by simp)
    simp only [nextState,returned,m.first,m.start,m.opp] at hh
    exact hh
  exact probe_forced _ _ (distinguish h (opposed x i) he hl)

end TruthMines.Results.TwoShotSeparation
