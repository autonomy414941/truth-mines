module

public import TruthMines.Results.ReadableSwap.Protocol
public import TruthMines.Core.Distributed.ExecutionCells.Edges
public import TruthMines.Core.Distributed.ExecutionCells.Homotopy

/-!
# Execution cells with retirement

Use the product cells and priority-ordered cuts from the register
argument. The extra private input and parity bit make the initial
assignment injective and keep the endpoints of every step distinct.
The symbol none releases a worker from all future state constraints.

Each selection of the vertical states with the active swaps at
their sources has its own execution witness for the live states.
In particular, when a higher swap hides a lower one we can retire the
higher worker and make no claim about the response it received.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk Post bind)

abbrev Tag (D S : Type) := D × Bool × S
abbrev Local (D S : Type) := Option (Tag D S)
abbrev Cell (P A V S D : Type) := Disk P A V (Local D S)
abbrev Cut (P D S : Type) := Disk.Place P (Local D S)

def advance {D S : Type} (b : Tag D S) (u : S) : Tag D S := (b.1,!b.2.1,u)

theorem advance_ne {D S : Type} (b : Tag D S) (u : S) : b ≠ advance b u := by
  intro h
  have := congrArg (fun z : Tag D S => z.2.1) h
  cases e : b.2.1 <;> simp [advance,e] at this

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

def Fixed (x : Cell P A V S D) (i : P) (b : Tag D S) := x.box i = {some b}

def Ready (M : Model P A V S D) (x : Cell P A V S D) (i : P) (a : A) :=
  ∃ b, Fixed x i b ∧ ∃ v f, M.next b.2.2 = .swap a v f

def Has (M : Model P A V S D) (x : Cell P A V S D) (d : D) : Prop :=
  ∃ i b, Fixed x i b ∧ M.next b.2.2 = .decided d

def Done (M : Model P A V S D) (x : Cell P A V S D) : Prop := ∃ d, Has M x d

def Witness (M : Model P A V S D) (B : Box P D) (x : Cell P A V S D) : Prop :=
  ∃ (d : P → D) (w : List P), (∀ i, d i ∈ B i) ∧ (M.run (M.init d) w).mem = x.mem ∧
    ∀ i b, Fixed x i b → (M.run (M.init d) w).pc i = b.2.2

structure Shape (x : Cell P A V S D) : Prop where
  dist : x.Distinct univ
  pair : ∀ i u, x.act i = some u → (x.box i).card = 2

def Possible (M : Model P A V S D) (B : Box P D) (m : A → V) (f : P → Local D S) : Prop :=
  ∃ (d : P → D) (w : List P), (∀ i, d i ∈ B i) ∧ (M.run (M.init d) w).mem = m ∧
    ∀ i b, f i = some b → (M.run (M.init d) w).pc i = b.2.2

abbrev Write (A V S D : Type) := Post A V (Local D S)

/-- A live return has no lower competitor and so reads the starting
value. All other swaps to that slot retire on commitment. -/
def Valid (M : Model P A V S D) (x : Cell P A V S D) (i : P) (u : Write A V S D) :=
  x.box i = {u.src,u.dst} ∧ u.src ≠ u.dst ∧
    ∃ b f, u.src = some b ∧ M.next b.2.2 = .swap u.slot u.val f ∧
      (u.dst = none ∨ (u.dst = some (advance b (f (x.mem u.slot))) ∧
        ∀ j v, x.act j = some v → ¬ v.Below u))

structure Fits (M : Model P A V S D) (B : Box P D) (x : Cell P A V S D) : Prop where
  shape : Shape x
  full : ∀ i, (x.box i).Nonempty
  valid : ∀ i u, x.act i = some u → Valid M x i u
  joint : ∀ f, (∀ i, x.select i (f i)) → Possible M B x.mem f

/-- All input restrictions must be preserved by the same correction. -/
def Carries (M : Model P A V S D) (x y : Cell P A V S D) :=
  ∀ B, Fits M B x → Fits M B y

variable {b b' : Tag D S}

omit [Fintype P] [LinearOrder P] [DecidableEq A] [DecidableEq D] [DecidableEq S] in
theorem Fixed.unique (h : Fixed x i b) (g : Fixed x i b') : b = b' :=
  Option.some.inj (singleton_inj.mp (h.symm.trans g))

theorem Fixed.cut (h : Fixed x i b) (hc : c ∈ x.cuts univ) : Fixed (x.cut c) i b :=
  Disk.fixed_away hc h

theorem Ready.cut (h : Ready M x i a) (hc : c ∈ x.cuts univ) : Ready M (x.cut c) i a := by
  obtain ⟨b,hb,hm⟩ := h
  exact ⟨b,hb.cut hc,hm⟩

theorem Has.cut {d : D} (h : Has M x d) (hc : c ∈ x.cuts univ) : Has M (x.cut c) d := by
  obtain ⟨i,b,hb,hd⟩ := h
  exact ⟨i,b,hb.cut hc,hd⟩

theorem Done.cut (h : Done M x) (hc : c ∈ x.cuts univ) : Done M (x.cut c) :=
  h.imp fun _ he => he.cut hc

theorem Shape.cut (h : Shape x) (_hc : c ∈ x.cuts univ) : Shape (x.cut c) where
  dist i hi j hj e u v hu hv :=
    h.dist i hi j hj e u v (Disk.act_cut.mp hu).2.1 (Disk.act_cut.mp hv).2.1
  pair i u hu := by
    obtain ⟨hi,he,_⟩ := Disk.act_cut.mp hu
    rw [Disk.cut_away hi,h.pair _ _ he]

omit [LinearOrder P] [DecidableEq A] [DecidableEq S] [DecidableEq D] in
theorem Shape.inactive (h : Shape x) (hs : x.box i = {s}) : x.act i = none := by
  cases e : x.act i with
  | none => rfl
  | some u => have := h.pair _ _ e; simp [hs] at this

theorem Shape.square (h : Shape x) : bind (Disk.bd univ x) (Disk.bd univ) = 0 :=
  Disk.bd_bd h.dist fun _ _ _ e => h.pair _ _ e

theorem Fits.witness (h : Fits M B x) : Witness M B x := by
  have he (j) : ∃ t, x.select j t := by
    cases e : x.act j with
    | none => simpa [Disk.select,e,Finset.Nonempty] using h.full j
    | some u => exact ⟨u.src,by simp [Disk.select,e]⟩
  choose f hf using he
  obtain ⟨d,w,hd,hm,hw⟩ := h.joint f hf
  refine ⟨d,w,hd,hm,fun i b hb => hw i b ?_⟩
  unfold Fixed at hb
  simpa only [Disk.select,h.shape.inactive hb,hb,mem_singleton] using hf i

theorem Fits.safe (h : Fits M B x) (g : M.Safe k) (O : Finset D)
    (hd : ∀ d ∈ O, Has M x d) : O.card ≤ k ∧ ∀ d ∈ O, ∃ i, d ∈ B i := by
  obtain ⟨d,w,hdw,_,hw⟩ := h.witness
  obtain ⟨Q,hq,hs⟩ := g d w
  have hu (v) (hv : v ∈ O) : v ∈ Q ∧ ∃ i, d i = v := by
    obtain ⟨i,b,hi,hv⟩ := hd v hv
    exact hs v ⟨i,by rw [hw _ _ hi,hv]⟩
  refine ⟨le_trans (card_le_card fun v hv => (hu v hv).1) hq,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := (hu v hv).2
  exact ⟨i,hi ▸ hdw i⟩

end TruthMines.Results.ReadableSwap
