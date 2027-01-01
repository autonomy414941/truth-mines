module

public import TruthMines.Core.Distributed.ExecutionCells.Product
public import TruthMines.Results.ReadableSwap.Stages

/-!
# Initial cells

A fixed input factor fixes a live worker, so at most the dimension
of the input box is charged initially. All operations are still
pending in the protocol and no active edges are needed.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk pt sum_eval)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

open TruthMines.Core.Distributed.ExecutionCells (weight)

variable (M)

def encode (i : P) : D ↪ Local D S :=
  ⟨fun d => some (d,false,M.start i d),fun _ _ h => congrArg Prod.fst (Option.some.inj h)⟩

def initial (B : Box P D) : Cell P A V S D :=
  ⟨M.initial,fun i => (B i).map (encode M i),fun _ => none⟩

omit [LinearOrder P] [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem initial_dim (B : Box P D) : (initial M B).dim univ = Box.dim B :=
  sum_congr rfl fun _ _ => by simp [initial]

omit [Fintype P] in
theorem initial_cut (B : Box P D) (i : P) (d : D) :
    (initial M B).cut ⟨i,encode M i d⟩ = initial M (Box.cut B ⟨i,d⟩) := by
  apply Disk.ext_same
  · simp [Disk.cut,Disk.hit,initial]
  intro j
  by_cases e : j = i
  · subst j
    simp [Disk.Same,Disk.cut,Disk.hit,initial,Box.cut,map_erase]
  simp [Disk.Same,Disk.cut,Disk.hit,initial,Box.cut,e]

theorem initial_bd (B : Box P D) :
    Disk.bd univ (initial M B) = ∑ a ∈ Box.cuts B, pt (initial M (Box.cut B a)) := by
  funext f
  rw [Disk.bd_sum,sum_eval,sum_eval,Box.cuts_sum B (fun C => pt (initial M C) f)]
  refine sum_congr rfl fun i _ => ?_
  have eq : (initial M B).box i = (B i).map (encode M i) := rfl
  rw [eq,card_map]
  split
  · rw [sum_eval,sum_map]
    exact sum_congr rfl fun d _ => by rw [initial_cut]; rfl
  rfl

theorem initial_fits (hb : Box.full B) : Fits M B (initial M B) := by
  refine ⟨⟨?_,?_⟩,fun i => (hb i (mem_univ i)).map,?_,?_⟩
  · intro i _ j _ _ u v hu; contradiction
  · intro i u hu; contradiction
  · intro i u hu; contradiction
  intro f hf
  have he (j) : ∃ d ∈ B j, encode M j d = f j :=
    mem_map.mp (show f j ∈ (B j).map (encode M j) from hf j)
  choose d hd he using he
  refine ⟨d,[],hd,rfl,fun i b hi => ?_⟩
  cases Option.some.inj ((he i).trans hi)
  rfl

omit [LinearOrder P] [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem initial_cost (hb : Box.full B) : (unavailable (initial M B)).card ≤ Box.dim B := by
  classical
  have he := sum_filter (s := univ) (fun i => ¬ ∃ b, Fixed (initial M B) i b) (fun _ => (1 : ℕ))
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at he
  rw [unavailable,he]
  apply sum_le_sum
  intro i hi
  split
  · rename_i hn
    have hc := card_pos.mpr (hb _ hi)
    by_contra ht
    obtain ⟨d,hd⟩ := card_eq_one.mp (show (B i).card = 1 by omega)
    exact hn ⟨(d,false,M.start i d),by simp [Fixed,initial,hd,encode]; rfl⟩
  exact Nat.zero_le _

variable [Fintype A]

theorem initial_input (hb : Box.full B) (hd : Box.dim B ≤ k) :
    Input M k (Fintype.card A+1) (initial M B) := by
  refine ⟨⟨B,initial_fits M hb⟩,(initial_dim ..).le.trans hd,?_,.inr ⟨by omega,?_⟩⟩
  · exact (initial_cost M hb).trans (hd.trans (Nat.le_add_right ..))
  intro i u hu
  contradiction

end TruthMines.Results.ReadableSwap
