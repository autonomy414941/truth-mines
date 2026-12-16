module

public import TruthMines.TwoShot.Parts

/-!
# One instance, publication slots, and helper channels
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

open scoped Classical

inductive Tag (P : Type)
  | object
  | nomination
  | proposal
  | reply
  | order (w : P)
  | ready
  | vote (w : P)
  | notice (w : P)
  | side (j : ℕ)
  | edge (j : ℕ)
  | plan

inductive Data (P : Type) (T : Object)
  | blank
  | bit (b : Bool)
  | name (p : P)
  | answer (r : T.Reply)
  | orders (l : P → List P)
  | action (a : Option T.Op) (need : Set P)

def device (P : Type) (T : Object) : Kit :=
  ⟨Unit,fun _ => T,P × Tag P,Tag P × Data P T⟩

abbrev Program (P : Type) (T : Object) := Tree P (device P T)
abbrev Log (P : Type) (T : Object) := Tape P (device P T)
abbrev Board (P : Type) (T : Object) := P × Tag P → Tag P × Data P T

variable {P : Type} {T : Object} {D : Type}

namespace Wire

def tag : Call P (device P T) → Option (Tag P)
  | .read => none
  | .write k _ => some k.2
  | .post _ v => some v.1
  | .use .. => some .object

def send (p : P) (j : Tag P) (v : Data P T) : Call P (device P T) :=
  .write (p,j) (j,v)

def submit (e : P) (j : Tag P) (v : Data P T) : Call P (device P T) :=
  .post e (j,v)

noncomputable def select (j : Tag P) (l : List (P × Tag P × Data P T)) :
    List (P × Data P T) :=
  l.filterMap fun v => if v.2.1 = j then some (v.1,v.2.2) else none

/-- A helper returns the first value sent on this channel, including the
current submission. An excluded process keeps its own argument. -/
noncomputable def elect (j : Tag P) (v : Data P T) (l : List (P × Tag P × Data P T)) :
    Data P T :=
  ((select j l).head?.map Prod.snd).getD v

def publish (p : P) (j : Tag P) (v : Data P T) : Program P T Unit :=
  .ask (send p j v) fun _ => .done ()

def look : Program P T (Board P T) :=
  .ask .read fun r => .done r

noncomputable def choose (e : P) (j : Tag P) (v : Data P T) : Program P T (Data P T) :=
  .ask (submit e j v) fun r => .done (elect j v r)

def Start (L : Log P T) : Prop :=
  (∀ k, ((L.mem 0).regs k).2 = Data.blank) ∧ (∀ e, (L.mem 0).logs e = [])

abbrev Budget (R : Tag P → Prop) (n k : ℕ) (x : Program P T D) :=
  Tree.Cost tag R n k x

abbrev Running (L : Log P T) (p : P) (R : Tag P → Prop)
    (x : Program P T D) (a b : ℕ) (d : D) := L.Part p tag R x a b d

variable {L : Log P T} {p q : P} {t a b : ℕ}
    {R : Tag P → Prop} {j : Tag P} {v : Data P T}

theorem send_cost {f : (send p j v).Result → Program P T D}
    {n k m : ℕ} (hj : R j) (hn : m < n)
    (h : ∀ u, Budget R m k (f u)) : Budget R n k (.ask (send p j v) f) :=
  Tree.Cost.ask (by simp [tag,send]; exact hj)
    (by intro i; simp [send,Call.cost]) hn h

theorem submit_cost {f : (submit q j v).Result → Program P T D}
    {n k m : ℕ} (hj : R j) (hn : m < n)
    (h : ∀ u, Budget R m k (f u)) : Budget R n k (.ask (submit q j v) f) :=
  Tree.Cost.ask (by simp [tag,submit]; exact hj)
    (by intro i; simp [submit,Call.cost]) hn h

theorem read_cost {f : Board P T → Program P T D}
    {n k m : ℕ} (hn : m < n)
    (h : ∀ u, Budget R m k (f u)) : Budget R n k (.ask .read f) :=
  Tree.Cost.ask (by simp [tag]) (by intro i; simp [Call.cost]) hn h

theorem seen {f : (Call.read (P := P) (K := device P T)).Result → Program P T D}
    {d : D} (h : L.Did p (.ask .read f) a b d) :
    ∃ t, a ≤ t ∧ t < b ∧ L.At p t .read ∧ L.Quiet p a t ∧
      L.Did p (f (L.mem t).regs) (t+1) b d := h.step

theorem seenLog {f : (submit q j v).Result → Program P T D}
    {d : D} (h : L.Did p (.ask (submit q j v) f) a b d) :
    ∃ t, a ≤ t ∧ t < b ∧ L.At p t (submit q j v) ∧ L.Quiet p a t ∧
      L.Did p (f (if p = q then [] else (L.mem t).logs q)) (t+1) b d := by
  obtain ⟨s,u,w,e,g,r⟩ := h.step
  refine ⟨s,u,w,e,g,?_⟩
  have he : L.answer p s (submit q j v) = (if p = q then [] else (L.mem s).logs q) := by
    by_cases h : p = q <;> simp [Tape.answer,submit,Call.eval,h] <;> rfl
  rw [he] at r
  exact r

end Wire

end TruthMines.TwoShot
