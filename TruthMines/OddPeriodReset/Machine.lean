import TruthMines.OddPeriodReset.Positions
import Mathlib.Data.Fintype.Sum

/-!
# Replacing the zero position by a path to a sink

At a nonzero position there is a single state of progress zero.
At zero there is one state of each progress from 0 to k. The last
one is absorbing. A advances progress at zero. B sends every live
state to progress zero at its translated position.
-/

open Function TruthMines.CernyCubicResetBound

namespace TruthMines.OddPeriodReset

abbrev State (d k : ℕ) :=
  {p : Posn d × Fin (k+1) // p.1 = 0 ∨ p.2.val = 0}

variable {d k : ℕ}

def loc (x : State d k) := x.val.1
def level (x : State d k) := x.val.2.val

def home (u : Posn d) : State d k := ⟨(u,0),.inr rfl⟩
def path (d : ℕ) (i : ℕ) (hi : i ≤ k) : State d k := ⟨(0,⟨i,by omega⟩),.inl rfl⟩
def sink (d k : ℕ) : State d k := path d k le_rfl

@[simp] lemma loc_home (u : Posn d) : loc (home (k := k) u) = u := rfl
@[simp] lemma level_home (u : Posn d) : level (home (k := k) u) = 0 := rfl
@[simp] lemma loc_path (i : ℕ) (h : i ≤ k) : loc (path d i h) = 0 := rfl
@[simp] lemma level_path (i : ℕ) (h : i ≤ k) : level (path d i h) = i := rfl
@[simp] lemma loc_sink : loc (sink d k) = 0 := rfl
@[simp] lemma level_sink : level (sink d k) = k := rfl

lemma state_ext {x y : State d k} (h : loc x = loc y) (e : level x = level y) : x = y :=
  Subtype.ext (Prod.ext h (Fin.ext e))

lemma level_le (x : State d k) : level x ≤ k := Nat.le_of_lt_succ x.val.2.isLt

lemma off_path {x : State d k} (h : loc x ≠ 0) : level x = 0 := x.prop.resolve_left h

private def encode (d k : ℕ) : Posn d ⊕ Fin k → State d k
  | .inl x => home x
  | .inr i => path d (i.val+1) i.isLt

private lemma bijective (d k : ℕ) : Bijective (encode d k) := by
  constructor
  · intro x y he
    have hl := congrArg loc he
    have hp := congrArg level he
    cases x <;> cases y <;> simp only [encode,loc_home,level_home,loc_path,level_path] at hl hp
    · exact congrArg Sum.inl hl
    · omega
    · omega
    exact congrArg Sum.inr (Fin.ext (by omega))
  intro x
  by_cases he : level x = 0
  · exact ⟨.inl (loc x),state_ext rfl he.symm⟩
  have := level_le x
  have hl : loc x = 0 := x.prop.resolve_right he
  refine ⟨.inr ⟨level x-1,by omega⟩,state_ext hl.symm ?_⟩
  simp only [encode,level_path]
  omega

variable [NeZero d]

theorem states_card (d k : ℕ) [NeZero d] : Fintype.card (State d k) = 3^d+k := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (bijective d k)),Fintype.card_sum,
    positions_card,Fintype.card_fin]

def machine (d k : ℕ) [NeZero d] : Automaton (State d k) Bool :=
  ⟨fun x b =>
    if x = sink d k then sink d k
    else if b then home (loc x + unitVec d)
    else if loc x = 0 then path d (min k (level x+1)) (min_le_left ..)
    else home (rotate (loc x))⟩

@[simp] lemma sink_step (b : Bool) : (machine d k).step (sink d k) b = sink d k := by
  simp [machine]

@[simp] lemma sink_eval (w : List Bool) : (machine d k).eval (sink d k) w = sink d k := by
  induction w <;> simp_all

lemma slot_step {x : State d k} (hx : x ≠ sink d k) (b : Bool) :
    loc ((machine d k).step x b) = (slots d).step (loc x) b := by
  cases b <;> by_cases he : loc x = 0 <;> simp [slots,machine,hx,he]

lemma slot_eval {x : State d k} {w : List Bool} (hx : (machine d k).eval x w ≠ sink d k) :
    loc ((machine d k).eval x w) = (slots d).eval (loc x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    have hn : x ≠ sink d k := fun h => hx (by simp [h])
    rw [Automaton.eval_cons,ih hx,slot_step hn,Automaton.eval_cons]

end TruthMines.OddPeriodReset
