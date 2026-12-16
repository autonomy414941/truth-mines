module

public import TruthMines.SubConsensus.Pulse
public import TruthMines.TwoShot.Parts

/-!
# Eliminating triples of candidates with a fixed finite type
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open TwoShot

variable {P D : Type}

namespace Reduce

abbrev Triple (P : Type) := Letter → P
abbrev kit (P D : Type) := bank (Triple P) P (Option D)
abbrev Code (P D E : Type) := Tree P (kit P D) E
abbrev Log (P D : Type) := Tape P (kit P D)
abbrev Cmd (P D : Type) := Call P (kit P D)

inductive Stage (P : Type)
  | pub
  | race (g : Triple P)
  | fetch

def tag : Cmd P D → Option (Stage P)
  | .read => some .fetch
  | .write .. => some .pub
  | .use g _ => some (.race g)
  | .post .. => none

def act (g : Triple P) (o : Op) : Cmd P D := .use g o

def test (g : Triple P) (v : Letter) : Code P D P :=
  .ask (act g (.mark v)) fun _ =>
    .ask (act g (.pulse v)) fun _ =>
      .ask (act g (.pulse v)) fun _ =>
        .ask (act g .read) fun z => .done (g z)

/-- A process participates only if its current candidate belongs to the triple. -/
noncomputable def play (g : Triple P) (p : P) : Code P D P :=
  if h : ∃ v, g v = p then test g (Classical.choose h) else .done p

noncomputable def reduce : List (Triple P) → P → Code P D P
  | [], p => .done p
  | g :: l, p => (play g p).bind (reduce l)

def put (p : P) (v : D) : Code P D P := .ask (.write p (some v)) fun _ => .done p

def get (d : D) (p : P) : Code P D D :=
  .ask .read fun arr => .done ((arr p).getD d)

noncomputable def run (l : List (Triple P)) (p : P) (d : D) : Code P D D :=
  (put p d).bind fun i => (reduce l i).bind (get d)

def init (P D : Type) : Memory P (kit P D) :=
  ⟨fun _ => State.empty,fun _ => none,fun _ => []⟩

noncomputable def start (l : List (Triple P)) (u : P → D) : Config P (kit P D) D :=
  ⟨init P D,fun p => run l p (u p)⟩

def rounds : List (Triple P) → Stage P → Prop
  | [] => fun _ => False
  | g :: l => fun t => t = .race g ∨ rounds l t

open TwoShot.Separation (Ordinary)

structure Cost {E : Type} (x : Code P D E) (R : Stage P → Prop) (n : ℕ) : Prop where
  ordinary : Ordinary x
  short : x.Short n
  uses : x.Uses tag R

variable {E F : Type} {x : Code P D E} {R S : Stage P → Prop} {n m : ℕ}

theorem Cost.bind {f : E → Code P D F} (h : Cost x R n) (hg : ∀ i, Cost (f i) S m) :
    Cost (x.bind f) (fun t => R t ∨ S t) (n+m) := by
  refine ⟨?_,h.short.bind (fun i => (hg i).short),
    (h.uses.weaken (S := fun t => R t ∨ S t) (fun t => Or.inl)).bind
      fun i => (hg i).uses.weaken fun t => Or.inr⟩
  have ho := h.ordinary
  clear h
  induction x with
  | done i => exact (hg i).ordinary
  | ask c k ih => exact ⟨ho.1,fun v => ih v (ho.2 v)⟩

theorem play_cost (g : Triple P) (p : P) : Cost (D := D) (play g p) (· = .race g) 4 := by
  unfold play
  split
  · refine ⟨?_,?_,?_⟩
    · simp [test,act,Ordinary,Separation.OrdinaryCall]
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

end TruthMines.SubConsensus
