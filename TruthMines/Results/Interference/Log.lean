module

public import TruthMines.Results.Interference.Differential
public import TruthMines.Core.Distributed.ExecutionCells.BoxFaces

/-!
# Execution logs as a chain complex

The construction is syntactic. An event will later include the name
of a process and the update to shared memory that it proposes.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt bind pt_bind sum_bind sum_eval)

open TruthMines.Core.Distributed.ExecutionCells (Box)
open Batch

inductive Log (P D E : Type)
  | start (input : Box P D)
  | commit (past : Log P D E) (batch : Finset E)

structure Cell (P D E : Type) where
  past : Log P D E
  pending : Finset E

variable {P D E : Type} [Fintype P] [DecidableEq P] [DecidableEq D] [DecidableEq E]
  {r : E → E → Prop} {x y : Log P D E} {s : Finset E}

namespace Log

def dim : Log P D E → ℕ
  | start B => B.dim
  | commit l a => l.dim + (a.card - 1)

def length : Log P D E → ℕ
  | start _ => 0
  | commit l _ => l.length + 1

noncomputable def bd (r : E → E → Prop) : Log P D E → Ch (Log P D E)
  | start B => ∑ a ∈ B.cuts, pt (start (B.cut a))
  | commit l s => extend r False commit commit l (bd r l) s

inductive Face (r : E → E → Prop) : Log P D E → Log P D E → Prop
  | input {B : Box P D} {a} : a ∈ B.cuts → Face r (start B) (start (B.cut a))
  | past {x y : Log P D E} {s : Finset E} : Face r x y → Face r (commit x s) (commit y s)
  | drop {x : Log P D E} {s : Finset E} {i : E} : i ∈ loose r False s → Face r (commit x s) (commit x (s.erase i))
  | split {x : Log P D E} {s a : Finset E} : a ∈ cuts r False s →
      Face r (commit x s) (commit (commit x a) (s \ a))

theorem faces (r : E → E → Prop) (x : Log P D E) : On (Face r x) (bd r x) := by
  induction x with
  | start B => exact .sum fun _ h => .atom (.input h)
  | commit l s ih =>
    rw [bd,extend,tip]
    exact .add (ih.subst fun _ h => .atom (.past h))
      (.add (.sum fun _ h => .atom (.drop h)) (.sum fun _ h => .atom (.split h)))

theorem square (r : E → E → Prop) [IsStrictOrder E r] (x : Log P D E) :
    bind (bd r x) (bd r) = 0 := by
  induction x with
  | start B =>
    simp only [bd,sum_bind,pt_bind]
    funext f
    simp only [sum_eval,pt,Pi.zero_apply]
    exact Box.cuts_twice B (fun C => f (start C))
  | commit l s ih =>
    rw [bd]
    exact Batch.square r False commit commit (bd r) (bd r)
      (fun _ _ => rfl) (fun _ _ => rfl) (faces r l) ih s

theorem Face.degree [IsStrictOrder E r] (h : Face r x y) :
    y.dim + 1 = x.dim ∧ x.length ≤ y.length := by
  induction h with
  | input ha => exact ⟨Box.dim_cut ha,le_rfl⟩
  | past _ ih => simp only [dim,length]; omega
  | @drop l a i hi =>
    have := card_pos.mpr (remains hi)
    have he := card_erase_of_mem (mem_loose.mp hi).1
    simp only [dim,length]; omega
  | @split l a b h =>
    obtain ⟨sub,ne,_,rest⟩ := mem_cuts.mp h
    have := card_pos.mpr ne
    have := card_pos.mpr (rest.resolve_left id)
    have := card_sdiff_of_subset sub
    simp only [dim,length]; omega

end Log

namespace Cell

variable {c e : Cell P D E}

def dim (c : Cell P D E) := c.past.dim + c.pending.card

noncomputable def bd (r : E → E → Prop) (c : Cell P D E) : Ch (Cell P D E) :=
  extend r True Log.commit mk c.past (Log.bd r c.past) c.pending

inductive Face (r : E → E → Prop) : Cell P D E → Cell P D E → Prop
  | past {x y : Log P D E} {s : Finset E} : Log.Face r x y → Face r ⟨x,s⟩ ⟨y,s⟩
  | drop {x : Log P D E} {s : Finset E} {i : E} : i ∈ s → Face r ⟨x,s⟩ ⟨x,s.erase i⟩
  | split {x : Log P D E} {s a : Finset E} : a ∈ cuts r True s → Face r ⟨x,s⟩ ⟨x.commit a,s \ a⟩

theorem faces (r : E → E → Prop) (c : Cell P D E) : On (Face r c) (bd r c) := by
  rw [bd,extend,tip,loose_pending]
  exact .add ((Log.faces r c.past).subst fun _ h => .atom (.past h))
    (.add (.sum fun _ h => .atom (.drop h)) (.sum fun _ h => .atom (.split h)))

theorem square (r : E → E → Prop) [IsStrictOrder E r] (c : Cell P D E) :
    bind (bd r c) (bd r) = 0 :=
  Batch.square r True Log.commit mk (Log.bd r) (bd r)
    (fun _ _ => rfl) (fun _ _ => rfl) (Log.faces r c.past) (Log.square r c.past) c.pending

theorem Face.degree [IsStrictOrder E r] (h : Face r c e) : e.dim + 1 = c.dim := by
  cases h with
  | past h => have := h.degree; simp only [dim]; omega
  | drop hi =>
    have := card_pos.mpr (Finset.nonempty_of_ne_empty (ne_empty_of_mem hi))
    simp only [dim,card_erase_of_mem hi]; omega
  | split h =>
    obtain ⟨sub,ne,_⟩ := mem_cuts.mp h
    have := card_pos.mpr ne
    have := card_le_card sub
    simp only [dim,Log.dim,card_sdiff_of_subset sub]; omega

def start (B : Box P D) : Cell P D E := ⟨.start B,∅⟩

theorem start_bd (r : E → E → Prop) (B : Box P D) :
    bd r (start B) = ∑ a ∈ B.cuts, pt (start (B.cut a)) := by
  have he : cuts r True ∅ = ∅ := by
    ext a
    exact iff_of_false (fun h => (mem_cuts.mp h).2.1.ne_empty
      (subset_empty.mp (mem_cuts.mp h).1)) (notMem_empty _)
  simp only [bd,start,extend,tip,Log.bd,loose_pending,he,sum_empty,sum_bind,pt_bind,add_zero]

end Cell

end TruthMines.Results.Interference
