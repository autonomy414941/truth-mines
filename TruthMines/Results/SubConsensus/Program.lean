module

public import TruthMines.Results.SubConsensus.Statement
public import TruthMines.Core.Distributed.SharedMemory

/-!
# Eliminating triples of candidates with a fixed finite type
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory

variable {P D : Type}

namespace Reduce

abbrev Log (P D : Type) := Tape P (kit P D)

inductive Stage (P : Type)
  | pub
  | race (g : Triple P)
  | fetch

def tag : Cmd P D → Option (Stage P)
  | .read => some .fetch
  | .write .. => some .pub
  | .use g _ => some (.race g)
  | .post .. => none

noncomputable def start (l : List (Triple P)) (u : P → D) : Config P (kit P D) D :=
  ⟨init P D,fun p => run l p (u p)⟩

def rounds : List (Triple P) → Stage P → Prop
  | [] => fun _ => False
  | g :: l => fun t => t = .race g ∨ rounds l t

structure Cost {E : Type} (x : Code P D E) (R : Stage P → Prop) (n : ℕ) : Prop where
  ordinary : x.Ordinary
  short : x.Short n
  uses : x.Uses tag R

variable {E F : Type} {x : Code P D E} {R S : Stage P → Prop} {n m : ℕ}

theorem Cost.bind {f : E → Code P D F} (h : Cost x R n) (hg : ∀ i, Cost (f i) S m) :
    Cost (x.bind f) (fun t => R t ∨ S t) (n+m) :=
  ⟨h.ordinary.bind (fun i => (hg i).ordinary), h.short.bind (fun i => (hg i).short),
    (h.uses.weaken (S := fun t => R t ∨ S t) (fun t => Or.inl)).bind
      fun i => (hg i).uses.weaken fun t => Or.inr⟩

theorem play_cost (g : Triple P) (p : P) : Cost (D := D) (play g p) (· = .race g) 4 := by
  unfold play
  split
  · refine ⟨?_,?_,?_⟩
    · simp [test,act,Tree.Ordinary,OrdinaryCall]
    · exact ⟨3,by decide,fun _ => ⟨2,by decide,fun _ => ⟨1,by decide,fun _ =>
        ⟨0,by decide,fun _ => trivial⟩⟩⟩⟩
    · simp [test,act,Tree.Uses,tag]
  · exact ⟨trivial,trivial,trivial⟩

theorem reduce_cost (l : List (Triple P)) (p : P) :
    Cost (D := D) (reduce l p) (rounds l) (4*l.length) := by
  induction l generalizing p with
  | nil => exact ⟨trivial,trivial,trivial⟩
  | cons g l ih =>
    rw [reduce,List.length_cons,show 4*(l.length+1) = 4+4*l.length by omega]
    exact (play_cost g p).bind ih

theorem get_cost (d : D) (p : P) : Cost (get d p) (· = Stage.fetch) 1 :=
  ⟨⟨trivial,fun _ => trivial⟩,⟨0,by decide,fun _ => trivial⟩,by simp [get,Tree.Uses,tag]⟩

theorem put_cost (p : P) (d : D) : Cost (put p d) (· = Stage.pub) 1 :=
  ⟨⟨trivial,fun _ => trivial⟩,⟨0,by decide,fun _ => trivial⟩,by simp [put,Tree.Uses,tag]⟩

theorem run_cost (l : List (Triple P)) (p : P) (d : D) :
    Cost (run l p d) (fun t => t = .pub ∨ rounds l t ∨ t = .fetch) (1+(4*l.length+1)) :=
  (put_cost p d).bind fun q => (reduce_cost l q).bind (get_cost d)

end Reduce

end TruthMines.Results.SubConsensus
