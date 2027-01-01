module

public import TruthMines.Results.SetAgreement.Space.Inputs

/-!
# The initial chain map

An injective private encoding preserves the dimension and all cuts
of the proposal box. Every tuple of source states in the resulting
cell comes from an allowed assignment with an empty schedule.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [Fintype P] [Fintype A] [DecidableEq P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Protocol P A V S D} {B : Box P D} {x : Disk P A V S} {k : ℕ}

namespace Regular

def enc (g : Regular M) (i : P) : D ↪ S := ⟨M.start i,g.injective i⟩

def start (g : Regular M) (B : Box P D) : Disk P A V S :=
  ⟨M.initial,fun i => (B i).map (g.enc i),fun _ => none⟩

omit [DecidableEq S] [DecidableEq D] [Fintype A] in
theorem dim (g : Regular M) (B : Box P D) : (g.start B).dim univ = Box.dim B :=
  sum_congr rfl fun _ _ => by simp [start]

omit [DecidableEq D] in
theorem initial (g : Regular M) (hb : Box.full B) : InputCell M B (g.start B) := by
  refine ⟨fun i hi => (hi (mem_univ i)).elim,?_,by simp [start],?_,?_⟩
  · intro j hj
    exact (hb j hj).map
  · intro i _ j _ _ u v hu
    contradiction
  intro f hf
  have he (j) : ∃ d ∈ B j, M.start j d = f j := by
    have hh := hf j (mem_univ j)
    exact mem_map.mp (show f j ∈ (B j).map (g.enc j) from hh)
  choose d hd he using he
  exact ⟨d,[],hd,by simp [Protocol.run,Protocol.init,start,funext he]⟩

omit [Fintype P] [Fintype A] in
theorem start_cut (g : Regular M) (B : Box P D) (i : P) (d : D) :
    (g.start B).cut ⟨i,g.enc i d⟩ = g.start (Box.cut B ⟨i,d⟩) := by
  apply Disk.ext_same
  · simp [Disk.cut,Disk.hit,start]
  intro j
  by_cases e : j = i
  · subst j
    simp [Disk.Same,Disk.cut,Disk.hit,start,Box.cut,map_erase]
  simp [Disk.Same,Disk.cut,Disk.hit,start,Box.cut,e]

omit [Fintype A] in
theorem start_bd (g : Regular M) (B : Box P D) :
    Disk.bd univ (g.start B) = ∑ a ∈ Box.cuts B, pt (g.start (Box.cut B a)) := by
  funext f
  rw [Disk.bd_sum,sum_eval,sum_eval,Box.cuts_sum B (fun C => pt (g.start C) f)]
  refine sum_congr rfl fun i _ => ?_
  have eq : (g.start B).box i = (B i).map (g.enc i) := rfl
  rw [eq,card_map]
  split
  · rw [sum_eval,sum_map]
    exact sum_congr rfl fun d _ => by rw [start_cut]; rfl
  rfl

end Regular

end TruthMines.Results.SetAgreement.Space
