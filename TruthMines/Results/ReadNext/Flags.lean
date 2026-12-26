module

public import TruthMines.Results.ReadNext.Copies
public import TruthMines.Results.ReadNext.Seats

/-!
# Only one flag is set and one neighbor is tested
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference

variable {A P D S L J : Type} {E : A → A → Prop}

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

end TruthMines.Results.ReadNext
