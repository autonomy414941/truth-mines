module

public import TruthMines.EqualPower.Objects

/-!
# One or two indistinguishable steps at a time
-/

@[expose] public section

namespace TruthMines.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

variable {T : Object} {P I K V : Type} {i : I}

/-- A relation on a single instance. For any two requested operations,
one of the two, or the two in succession, gives the same respective
replies and restores the relation. -/
structure Pairing (T : Object) where
  rel : T.State → T.State → Prop
  advance : ∀ s t, rel s t → ∀ a b,
    let same := fun r u c => (T.run c r).2 = (T.run c u).2
    let ok := fun r u c => same r u c ∧ rel (T.run c r).1 (T.run c u).1
    ok s t a ∨ ok s t b ∨ (same s t a ∧ ok (T.run a s).1 (T.run a t).1 b)

def paired : Pairing device where
  rel s t := State.Link s t ∨ s = t
  advance := by
    intro s t h a b
    change State at s t
    change Op at a b
    rcases h with l | rfl
    case inr => exact .inl ⟨rfl,.inr rfl⟩
    have stays {z : Op} (h : ∀ v, z ≠ .pulse v) :
        (State.step z s).2 = (State.step z t).2 ∧
        (State.Link (State.step z s).1 (State.step z t).1 ∨
          (State.step z s).1 = (State.step z t).1) := by
      cases z with
      | pulse v => exact (h v rfl).elim
      | read => exact ⟨l.still.1,.inl l⟩
      | mark v =>
        exact ⟨rfl,.inl (by simp only [State.step,(l.still.2 v).1,(l.still.2 v).2]; exact l)⟩
    by_cases ha : ∃ v, a = .pulse v
    case neg => push Not at ha; exact .inl (stays ha)
    by_cases hb : ∃ v, b = .pulse v
    case neg => push Not at hb; exact .inr (.inl (stays hb))
    obtain ⟨v,rfl⟩ := ha
    obtain ⟨w,rfl⟩ := hb
    rcases l.advance with h | h
    · exact .inl ⟨rfl,.inl (h v)⟩
    · exact .inr (.inr ⟨rfl,rfl,.inl (h v w)⟩)

def pairedProduct : Pairing product where
  rel x y := paired.rel x.1 y.1 ∧ x.2 = y.2
  advance := by
    rintro ⟨s,u⟩ ⟨t,v⟩ ⟨h,he⟩ a b
    change u = v at he
    subst v
    change Command at a b
    cases a with
    | reveal | enroll => exact .inl ⟨rfl,h,rfl⟩
    | base a =>
      cases b with
      | reveal | enroll => exact .inr (.inl ⟨rfl,h,rfl⟩)
      | base b =>
        rcases paired.advance s t h a b with ⟨ha,la⟩ | ⟨hb,lb⟩ | ⟨ha,hb,lb⟩
        · exact .inl ⟨ha,la,rfl⟩
        · exact .inr (.inl ⟨hb,lb,rfl⟩)
        · exact .inr (.inr ⟨ha,hb,lb,rfl⟩)

abbrev Mem (P : Type) (T : Object) (I K V : Type) := Memory P (kit T I K V)
abbrev Request (P : Type) (T : Object) (I K V : Type) := Call P (kit T I K V)

/-- Memory can differ only at the critical instance. -/
structure Close (R : Pairing T) (i : I) (x y : Mem P T I K V) : Prop where
  regs : x.regs = y.regs
  logs : x.logs = y.logs
  rest : ∀ j : I, j ≠ i → x.cells j = y.cells j
  here : R.rel (x.cells i) (y.cells i)

variable {R : Pairing T} {x y : Mem P T I K V} {p q : P}
  {c d : Request P T I K V}

def Same (R : Pairing T) (i : I) (x y : Mem P T I K V) (p : P)
    (c : Request P T I K V) :=
  (c.eval p x).2 = (c.eval p y).2 ∧ Close R i (c.eval p x).1 (c.eval p y).1

theorem Close.other (h : Close R i x y) (p : P) (c : Request P T I K V)
    (e : ∀ a, c ≠ .use i a) : Same R i x y p c := by
  cases c with
  | read => exact ⟨h.regs,h⟩
  | write => exact ⟨rfl,by simp [Call.eval,h.regs],h.logs,h.rest,h.here⟩
  | post j v =>
    unfold Same
    simp only [Call.eval]
    split
    · exact ⟨rfl,h⟩
    · exact ⟨congrFun h.logs _,h.regs,by simp [h.logs],h.rest,h.here⟩
  | use j a =>
    have ne : j ≠ i := by rintro rfl; exact e _ rfl
    refine ⟨by simp only [Call.eval,h.rest j ne]; rfl,h.regs,h.logs,?_,?_⟩
    · intro k nk
      by_cases ek : k = j
      · subst k; simp only [Call.eval,update_self,h.rest j ne]
      · simp only [Call.eval,update_of_ne ek,h.rest k nk]
    · simpa only [Call.eval,update_of_ne ne.symm] using h.here

theorem Close.after (h : Close R i x y) (p : P) (a : T.Op)
    (e : R.rel (T.run a (x.cells i)).1 (T.run a (y.cells i)).1) :
    Close R i ((Call.use i a).eval p x).1 ((Call.use i a).eval p y).1 := by
  refine ⟨h.regs,h.logs,fun j ne => ?_,?_⟩
  · simpa only [Call.eval,update_of_ne ne] using h.rest j ne
  · simpa only [Call.eval,update_self] using e

theorem Close.advance (h : Close R i x y) (p q : P) (c d : Request P T I K V) :
    Same R i x y p c ∨ Same R i x y q d ∨
    ((c.eval p x).2 = (c.eval p y).2 ∧ Same R i (c.eval p x).1 (c.eval p y).1 q d) := by
  by_cases ha : ∃ a, c = .use i a
  case neg => push Not at ha; exact .inl (h.other p c ha)
  by_cases hb : ∃ b, d = .use i b
  case neg => push Not at hb; exact .inr (.inl (h.other q d hb))
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  rcases R.advance _ _ h.here a b with ⟨r,l⟩ | ⟨r,l⟩ | ⟨r,r',l⟩
  · exact .inl ⟨r,h.after p a l⟩
  · exact .inr (.inl ⟨r,h.after q b l⟩)
  · refine .inr (.inr ⟨r,?_,h.regs,h.logs,fun j ne => ?_,?_⟩)
    · simp only [Call.eval,update_self]; exact r'
    · simpa only [Call.eval,update_of_ne ne] using h.rest j ne
    · simpa only [Call.eval,update_self] using l

end TruthMines.EqualPower
