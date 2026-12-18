module

public import TruthMines.CycleAgreement.Keys
public import TruthMines.CycleAgreement.Agreement

/-!
# First operations, subsequent reads and arbitrary observation windows
-/

@[expose] public noncomputable section

namespace TruthMines.CycleAgreement

open scoped Classical
open Finset Function

/-- Later calls are identified by their port and the time of the
cache read. They have completely arbitrary proposals. -/
inductive Call (k : ℕ)
  | first (p : Port k)
  | again (p : Port k) (time : ℕ)
deriving DecidableEq

variable {k : ℕ} {V : Type}

namespace Call

def port : Call k → Port k
  | .first i | .again i _ => i

def request (x : Call k → V) (c : Call k) := (c.port,x c)

end Call

namespace Schedule

variable (s : Schedule k) (a : Port k → Port k)

/-- Times of the first shared action and the final cache action. -/
def start : Call k → ℕ
  | .first i => s.post i
  | .again _ t => t

def finish : Call k → ℕ
  | .first i => s.store i
  | .again _ t => t

def point : Call k → ℕ
  | .first i => s.deadline a i
  | .again _ t => t

def depth : Call k → ℕ
  | .first i => (s.ancestors a i).card
  | .again _ _ => 0

def place (c : Call k) := key (s.point a c) (s.depth a c) c.port

/-- All first calls at used ports, including possible completions of
pending first calls. At unused ports pad with calls after all real first
calls. Repetitions, even infinitely many, can be interleaved freely once
the cache entry at their own port is stored. -/
structure History (s : Schedule k) where
  used : Port k → Prop
  repeats : Port k → ℕ → Prop
  late : ∀ i j, used i → ¬used j → s.store i < s.post j
  valid : ∀ i t, repeats i t → used i ∧ s.store i < t

variable {s} in
def History.has (H : s.History) : Call k → Prop
  | .first i => H.used i
  | .again i t => H.repeats i t

/-- A lower set of times is either a time cutoff or the whole run. -/
structure Window where
  seen : ℕ → Prop
  down : ∀ {i j}, i ≤ j → seen j → seen i

variable {s} in
def History.keep (H : s.History) (w : Window) (c : Call k) : Prop :=
  H.has c ∧ w.seen (s.point a c)

def returns (arg : Call k → V) (c : Call k) : V :=
  s.result a (fun i => arg (.first i)) c.port

variable {s a} {c d : Call k}

theorem point_in (h : s.Legal a) (c : Call k) :
    s.start c ≤ s.point a c ∧ s.point a c ≤ s.finish c := by
  cases c with
  | first i =>
    have h₁ : s.deadline a i ≤ s.judge i := before_end .refl
    exact ⟨(after_post h i).le,h₁.trans ((s.ordered i).monotone (by omega : 5+3*(k+1) ≤ 7+3*(k+1)))⟩
  | again => exact ⟨le_rfl,le_rfl⟩

theorem point_lt (e : s.point a c < s.point a d) : s.place a c < s.place a d := by
  apply key_time e
  cases c with
  | first i => exact depth_le _ _ _
  | again => exact Nat.zero_le _

theorem real_time (h : s.Legal a) (e : s.finish c < s.start d) :
    s.place a c < s.place a d :=
  point_lt (((point_in h c).2.trans_lt e).trans_le (point_in h d).1)

theorem place_inj (s : Schedule k) (a : Port k → Port k) : Injective (s.place a) := by
  intro c d e
  have hp := key_port e
  have ht : s.point a c = s.point a d :=
    le_antisymm (le_of_not_gt (fun h => (point_lt h).ne e.symm))
      (le_of_not_gt (fun h => (point_lt h).ne e))
  cases c <;> cases d <;> simp only [Call.port,point] at hp ht
  · rw [hp]
  · exact ((key_depth ht.ge (positive s a _)).ne e.symm).elim
  · exact ((key_depth ht.le (positive s a _)).ne e).elim
  · rw [hp,ht]

end Schedule

end TruthMines.CycleAgreement
