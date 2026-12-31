module

public import TruthMines.Results.Interference.Refine
public import TruthMines.Results.Interference.Homology
public import TruthMines.Core.Distributed.ExecutionCells.Filtration

/-!
# Separating the pending boundary

The primary measure is the number of further batches possible and the
secondary measure is completed dimension. At unchanged rank only
the simplicial boundary on pending events survives.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt bind pt_bind sum_bind)

open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [DecidableEq U] [Nonempty D]
  {M : Protocol P D S U V} {R : Plan M}
  {l w : Log P D (P × U)} {c f : Cell P D (P × U)} {s a b : Finset (P × U)}
  {d : D} {B : Box P D} {e : P × U} {i : P}

variable [DecidableEq D]

open TruthMines.Core.Distributed.ExecutionCells.Space (Move)
open Batch

variable {N k n : ℕ}

namespace Cell

def rank (N k : ℕ) (c : Cell P D (P × U)) :=
  (N - c.past.length) * (k+2) + c.past.dim

def includeAt (l : Log P D (P × U)) (s : Finset (P × U)) : Ch (Cell P D (P × U)) :=
  pt ⟨l,s⟩

def same (c : Cell P D (P × U)) := bind (del c.pending) (includeAt c.past)

noncomputable def lower (R : Plan M) (c : Cell P D (P × U)) :
    Ch (Cell P D (P × U)) :=
  bind (Log.bd R.prior c.past) (fun w => pt ⟨w,c.pending⟩) +
    ∑ a ∈ cuts R.prior True c.pending, pt ⟨c.past.commit a,c.pending \ a⟩

omit [Nonempty D] in
theorem decompose (R : Plan M) (c : Cell P D (P × U)) :
    bd R.prior c = lower R c + same c := by
  simp only [bd,Batch.extend,tip,lower,same,del,includeAt,loose_pending,sum_bind,pt_bind]
  rw [add_comm (∑ i ∈ c.pending, pt _),add_assoc]

omit [Fintype P] [Nonempty D] [DecidableEq D] in
theorem same_on (c : Cell P D (P × U)) : On (fun f => f.past = c.past) (same c) := by
  unfold same
  apply (del_on (s := c.pending) (Q := fun _ => True) (fun _ _ => trivial)).subst
  exact fun _ _ => .atom rfl

omit [Nonempty D] [DecidableEq D] [DecidableEq P] [DecidableEq U] in
theorem rank_eq (h : c.past = f.past) : rank N k c = rank N k f := by
  rw [rank,rank,h]

omit [Nonempty D] in
private theorem past_less (N k : ℕ) (h : Log.Face R.prior l w) (s : Finset (P × U)) :
    rank N k ⟨w,s⟩ < rank N k ⟨l,s⟩ := by
  obtain ⟨he,hl⟩ := h.degree
  have hm := Nat.mul_le_mul_right (k+2) (Nat.sub_le_sub_left hl N)
  simp only [rank]; omega

omit [DecidableEq D] in
private theorem split_less (cap : ∀ x, M.Reach x → x.time ≤ N)
    (h : c.Valid M R B) (size : c.dim ≤ k+1) (ha : a ∈ cuts R.prior True c.pending) :
    rank N k ⟨c.past.commit a,c.pending \ a⟩ < rank N k c := by
  obtain ⟨sub,ne,_⟩ := mem_cuts.mp ha
  have legal : (c.past.commit a).Legal M R := ⟨h.legal,ne,h.allowed.sub sub⟩
  obtain ⟨hr,ht,_⟩ := legal.history
  have hn := le_trans ht (cap _ hr)
  rw [Log.length] at hn
  have hs := card_le_card sub
  unfold dim at size
  simp only [rank,Log.length,Log.dim]
  rw [show N - c.past.length = (N - (c.past.length + 1)) + 1 by omega,Nat.succ_mul]
  omega

theorem lower_on (cap : ∀ x, M.Reach x → x.time ≤ N)
    (h : c.Valid M R B) (size : c.dim ≤ k + 1) :
    On (fun f => rank N k f < rank N k c) (lower R c) :=
  .add ((Log.faces R.prior c.past).subst fun _ hf => .atom (past_less N k hf _))
    (.sum fun _ ha => .atom (split_less cap h size ha))

theorem face_rank (cap : ∀ x, M.Reach x → x.time ≤ N) (h : c.Valid M R B)
    (size : c.dim ≤ k + 1) (hf : Face R.prior c f) :
    rank N k f < rank N k c ∨ c.past = f.past := by
  cases hf with
  | past hh => exact .inl (past_less N k hh _)
  | drop => exact .inr rfl
  | split ha => exact .inl (split_less cap h size ha)

end Cell

end TruthMines.Results.Interference
