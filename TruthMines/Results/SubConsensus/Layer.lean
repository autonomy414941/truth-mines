module

public import TruthMines.Results.SubConsensus.Trace

/-!
# All outputs of a layer and their sources
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory

variable {P D : Type}

namespace Reduce

variable {L : Log P D} {p : P} {g : Triple P} {a b k : ℕ}

variable {A B : P → ℕ} {u w : P → P}

/-- Every outgoing candidate is the incoming candidate of a process
that had already entered by the time this process left. -/
def From (A B : P → ℕ) (u w : P → P) :=
  ∀ p, ∃ q, u q = w p ∧ A q ≤ B p

/-- At most two members of a given triple can survive. -/
def Limits (w : P → P) (g : Triple P) :=
  ∃ x y, ∀ p, w p ∈ Set.range g → w p = x ∨ w p = y

def provided (A : P → ℕ) (u : P → P) (g : Triple P) (k : ℕ) (v : Letter) :=
  ∃ p, u p = g v ∧ A p ≤ k

def valid (R : Letter → Prop) : State → Prop
  | .empty => True
  | .one v => R v
  | .full v w | .sealed v w | .live v w => R v ∧ R w

theorem valid_mono (h : valid (provided A u g k) (atTime L g k)) :
    valid (provided A u g (k+1)) (atTime L g k) := by
  have sm (v : Letter) (hv : provided A u g k v) : provided A u g (k+1) v := by
    obtain ⟨p,hp,e⟩ := hv
    exact ⟨p,hp,by omega⟩
  cases e : atTime L g k <;> rw [e] at h
  · exact trivial
  · exact sm _ h
  all_goals exact ⟨sm _ h.1,sm _ h.2⟩

theorem valid_step {R : Letter → Prop} {s : State} {z : Op} (h : valid R s)
    (hz : match z with
      | .mark v => R v
      | .pulse v => R v ∧ 1 ≤ phase s
      | .read => True) : valid R (State.step z s).1 := by
  cases z with
  | read => exact h
  | mark v =>
    cases s with
    | empty => exact hz
    | one a =>
      refine ⟨h,?_⟩
      rcases min_choice a v with e | e
      · rw [e]; exact h
      · rw [e]; exact hz
    | _ => exact h
  | pulse v =>
    cases s with
    | empty => exact (Nat.not_succ_le_zero _ hz.2).elim
    | one => exact ⟨h,hz.1⟩
    | full | sealed => exact h
    | live => exact ⟨h.2,h.1⟩

def Fresh (L : Log P D) := ∀ g, atTime L g 0 = .empty

theorem sound (hf : Fresh L) (hp : ∀ p, Player L g p (A p) (B p) (u p) (w p))
    (hk : k ≤ L.len) : valid (provided A u g k) (atTime L g k) := by
  induction k with
  | zero => rw [hf g]; exact trivial
  | succ k ih =>
    have prev := valid_mono (ih (by omega))
    by_cases h : ∃ p z, L.At p k (act g z)
    · obtain ⟨p,z,hz⟩ := h
      obtain ⟨ha,he⟩ := action (hp p) hz
      rw [effect hz]
      apply valid_step prev
      cases z with
      | read => exact trivial
      | mark => exact ⟨p,Eq.symm he,by omega⟩
      | pulse => exact ⟨⟨p,he.1.symm,by omega⟩,he.2⟩
    · push Not at h
      rwa [unchanged hk h]

theorem origin (hf : Fresh L) (hp : ∀ p, Player L g p (A p) (B p) (u p) (w p)) :
    From A B u w := by
  intro p
  rcases result (hp p) with ⟨e,_⟩ | ⟨t,_,ht,hl,hr,e⟩
  · exact ⟨p,e,(hp p).did.le⟩
  have h := sound hf hp hl.le
  have src : provided A u g t (atTime L g t).read := by
    cases hs : atTime L g t <;> rw [hs] at h hr <;> simp [phase] at hr
    exact h.1
  obtain ⟨q,hq,ha⟩ := src
  exact ⟨q,hq.trans e.symm,by omega⟩

theorem two (hp : ∀ p, Player L g p (A p) (B p) (u p) (w p)) : Limits w g := by
  obtain ⟨x,y,h⟩ : ∃ x y, ∀ v, among (atTime L g L.len) v → v = x ∨ v = y := by
    cases atTime L g L.len with
    | live x y => exact ⟨x,y,fun _ => id⟩
    | _ => exact ⟨0,0,fun _ h => False.elim h⟩
  refine ⟨g x,g y,fun p he => ?_⟩
  rcases result (hp p) with ⟨_,hn⟩ | ⟨t,_,_,hl,hr,e⟩
  · exact (hn he).elim
  have h' : among (atTime L g t) (atTime L g t).read := by
    cases hs : atTime L g t <;> rw [hs] at hr <;> simp [phase] at hr
    exact .inl rfl
  rw [e]
  exact (h _ (persists h' hl.le le_rfl)).imp (congrArg g) (congrArg g)

end Reduce

end TruthMines.Results.SubConsensus
