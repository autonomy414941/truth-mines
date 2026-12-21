module

public import TruthMines.ReadNext.Copies
public import TruthMines.ReadNext.Seats

/-!
# Only one flag is set and one neighbor is tested
-/

@[expose] public noncomputable section

namespace TruthMines.ReadNext

open scoped Classical
open Finset Function

open Interference

/-- A signal raises a bit and returns just one specified out-neighbor's
bit. The other instructions are ordinary register operations. -/
inductive Instruction (L J : Type) {A : Type} (E : A → A → Prop) (D S : Type)
  | done (v : D)
  | write (i : J) (v : D) (s : S)
  | load (i : J) (f : Option D → S)
  | signal (l : L) (a b : A) (edge : E a b) (f : Bool → S)

structure Flags (P D S L J : Type) {A : Type} (E : A → A → Prop) where
  start : P → D → S
  op : P → S → Instruction L J E D S

/-- All locations start empty. A raised flag contains `some none` and
a published proposal contains `some (some v)`. -/
abbrev Word (D : Type) := Option (Option D)

variable {A P D S L J : Type} {E : A → A → Prop}

def Instruction.expand : Instruction L J E D S → Op (Bank L J E) (Word D) D S
  | .done v => .done v
  | .write i v s => .post (.inr i) (some (some v)) (fun _ => s)
  | .load i f => .inspect (fun m => f (m (.inr i)).join)
  | .signal l a b h f =>
    .post (.inl (l,a)) (some none) (fun read => f (read (.inl (l,b)) ⟨rfl,h⟩).isSome)

def Flags.expand (M : Flags P D S L J E) : Program P D S (Bank L J E) (Word D) where
  initial _ := none
  start := M.start
  op i s := (M.op i s).expand

inductive Phase (P D : Type) (g d : ℕ)
  | publish (v : D)
  | ring (a : Seat g d) (v : D)
  | fetch (j : P) (fallback : D)
  | result (v : D)

variable {g d : ℕ}

def address (P : Type) (C : Ring E d) (a : Seat g d) : Place (Fin g) A P :=
  .inl (a.1,C.vertex a.2)

theorem address_inj (P : Type) (C : Ring E d) :
    Injective (address (g := g) P C) := by
  intro a b eq
  have he := Prod.mk.inj (Sum.inl.inj eq)
  exact Prod.ext he.1 (C.vertex.injective he.2)

def waiting (F : Assignment P g d) (i : P) (v : D) : Phase P D g d :=
  match seat F i with
  | none => .result v
  | some a => .ring a v

def algorithm (D : Type) (C : Ring E d) (F : Assignment P g d) :
    Flags P D (Phase P D g d) (Fin g) P E where
  start _ v := .publish v
  op i s := match s with
    | .publish v => .write i v (waiting F i v)
    | .ring a v => .signal a.1 (C.vertex a.2) (C.vertex (advance a.2)) (C.edge a.2)
        (fun b => if b then .fetch (F (after a)) v else .fetch i v)
    | .fetch j v => .load j fun d => .result (d.getD v)
    | .result v => .done v

end TruthMines.ReadNext
