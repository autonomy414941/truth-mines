module

public import TruthMines.Results.Interference.Frozen
public import TruthMines.Core.Distributed.ExecutionCells.BoxFaces

/-!
# Validity of refinements

Refining a completed log preserves the memory and all previously
unfrozen private states. A split of the pending set can advance the
memory but preserves previous fixed decisions.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (On)

open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [DecidableEq U] [Nonempty D]
  {M : Protocol P D S U V} {R : Plan M}
  {l w : Log P D (P × U)} {c f : Cell P D (P × U)} {s a b : Finset (P × U)}
  {d : D} {B : Box P D} {e : P × U} {i : P}

namespace Log

structure Refines (M : Protocol P D S U V) (R : Plan M)
    (l w : Log P D (P × U)) : Prop where
  legal : w.Legal M R
  sub : ∀ i, w.box i ⊆ l.box i
  fixed : w.frozen M R ⊆ l.frozen M R
  agree : Protocol.Agree (l.frozen M R) (l.eval M R) (w.eval M R)

theorem Refines.allowed (h : Refines M R l w) (g : l.Allowed M R s) : w.Allowed M R s := by
  refine ⟨?_,fun e he k => g.fresh e he (h.fixed k),?_⟩
  · intro e he
    unfold Protocol.Poised
    rw [← h.agree.2 _ (g.fresh _ he),← h.agree.1]
    exact g.poised e he
  rw [← h.agree.1]; exact g.fits

theorem Refines.has (h : Refines M R l w) (g : l.Has M R d) : w.Has M R d := by
  obtain ⟨i,hi,e⟩ := g
  exact ⟨i,fun k => hi (h.fixed k),by rwa [← h.agree.2 _ hi]⟩

private theorem Refines.later (h : Refines M R l w) (ne : s.Nonempty)
    (g : l.Allowed M R s) : Refines M R (l.commit s) (w.commit s) := by
  refine ⟨⟨h.legal,ne,h.allowed g⟩,h.sub,union_subset_union h.fixed (Subset.refl _),?_⟩
  have he := h.agree.batch R g.fresh
  exact ⟨he.1,fun i hi => he.2 i (fun k => hi (mem_union_left _ k))⟩

private theorem deletion (h : (l.commit s).Legal M R)
    (he : e ∈ Batch.loose R.prior False s) :
    Refines M R (l.commit s) (l.commit (s.erase e)) := by
  obtain ⟨hl,_,g⟩ := (show _ ∧ _ ∧ _ from h)
  have sub := erase_subset e s
  refine ⟨⟨hl,Batch.remains he,g.sub sub⟩,fun _ => Subset.refl _,
    union_subset_union (Subset.refl _) (block_mono sub),?_,?_⟩
  · rw [eval,eval,(g.poised.execute g.fits).mem,((g.poised.sub sub).execute (g.fits.sub sub)).mem]
    exact Rule.forget g.fits he
  intro i hi
  exact g.poised.erase_pc g.fits he (outside_block (fun k => hi (mem_union_right _ k)))

private theorem splitting (h : (l.commit s).Legal M R)
    (ha : a ∈ Batch.cuts R.prior False s) :
    Refines M R (l.commit s) ((l.commit a).commit (s \ a)) := by
  obtain ⟨hl,_,g⟩ := (show _ ∧ _ ∧ _ from h)
  obtain ⟨sub,na,lo,rest⟩ := Batch.mem_cuts.mp ha
  have nb := rest.resolve_left id
  have ga := g.sub sub
  have gb := g.after sub lo
  refine ⟨⟨⟨hl,na,ga⟩,nb,gb⟩,fun _ => Subset.refl _,?_,?_,?_⟩
  · simp only [frozen]
    exact union_subset (union_subset_union (Subset.refl _) (block_mono sub))
      ((block_mono sdiff_subset).trans subset_union_right)
  · rw [eval,eval,(g.poised.execute g.fits).mem,(gb.poised.execute gb.fits).mem,eval,
      (ga.poised.execute ga.fits).mem]
    exact Rule.divide g.fits sub lo
  intro i hi
  exact g.poised.split_pc g.fits sub lo (outside_block (fun k => hi (mem_union_right _ k)))

variable [DecidableEq D]

theorem Face.refines (h : Face R.prior l w) (g : l.Legal M R) : Refines M R l w := by
  induction h with
  | @input B a ha =>
    have sub := TruthMines.Core.Distributed.ExecutionCells.Space.box_sub B a
    refine ⟨Box.full.cut g ha,sub,?_,rfl,?_⟩
    · intro i hi
      obtain ⟨hu,hc⟩ := mem_filter.mp (show i ∈ univ.filter (fun j => 1 < (B.cut a j).card) from hi)
      exact mem_filter.mpr ⟨hu,lt_of_lt_of_le hc (card_le_card (sub _))⟩
    intro i hi
    have ne : i ≠ a.1 := by
      rintro rfl
      exact hi (mem_filter.mpr ⟨mem_univ _,(Box.mem_cuts.mp ha).1⟩)
    simp [eval,Protocol.init,pick,Box.cut,ne]
  | past _ ih =>
    obtain ⟨hl,ne,g⟩ := (show _ ∧ _ ∧ _ from g)
    exact (ih hl).later ne g
  | drop hi => exact deletion g hi
  | split ha => exact splitting g ha

end Log

namespace Cell

/-- The box B restricts the allowed inputs throughout a correction. -/
structure Valid (M : Protocol P D S U V) (R : Plan M)
    (B : Box P D) (c : Cell P D (P × U)) : Prop where
  legal : c.past.Legal M R
  sub : ∀ i, c.past.box i ⊆ B i
  allowed : c.past.Allowed M R c.pending

def Level (M : Protocol P D S U V) (R : Plan M) (B : Box P D) (n : ℕ)
    (c : Cell P D (P × U)) := c.Valid M R B ∧ c.dim = n

def Terminal (M : Protocol P D S U V) (R : Plan M) (c : Cell P D (P × U)) :=
  c.past.Terminal M R

theorem Valid.mono {C : Box P D} (h : c.Valid M R B) (sub : ∀ i, B i ⊆ C i) :
    c.Valid M R C := ⟨h.legal,fun i => (h.sub i).trans (sub i),h.allowed⟩

theorem initial (M : Protocol P D S U V) (R : Plan M) (h : B.full) :
    Level M R B B.dim (start B) :=
  ⟨⟨h,fun _ => Subset.refl _,
    ⟨fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩⟩,rfl⟩

variable [DecidableEq D]

theorem Valid.face (h : c.Valid M R B) (g : Face R.prior c f) : f.Valid M R B := by
  cases g with
  | past g =>
    have hh := g.refines h.legal
    exact ⟨hh.legal,fun i => (hh.sub i).trans (h.sub i),hh.allowed h.allowed⟩
  | drop hi => exact ⟨h.legal,h.sub,h.allowed.sub (erase_subset ..)⟩
  | split ha =>
    obtain ⟨sub,ne,lo,_⟩ := Batch.mem_cuts.mp ha
    exact ⟨⟨h.legal,ne,h.allowed.sub sub⟩,h.sub,h.allowed.after sub lo⟩

theorem Valid.preserve (h : c.Valid M R B) (g : Face R.prior c f)
    (hd : c.past.Has M R d) : f.past.Has M R d := by
  cases g with
  | past g => exact (g.refines h.legal).has hd
  | drop => exact hd
  | split ha => exact hd.after (h.allowed.sub (Batch.mem_cuts.mp ha).1)

theorem Valid.terminal (h : c.Valid M R B) (g : Face R.prior c f)
    (hd : c.Terminal M R) : f.Terminal M R :=
  Exists.imp (fun _ => h.preserve g) hd

theorem Level.faces {n : ℕ} (h : c.Level M R B (n+1)) :
    On (Level M R B n) (bd R.prior c) :=
  (Cell.faces R.prior c).mono fun _ g =>
    ⟨h.1.face g,Nat.succ.inj (g.degree.trans h.2)⟩

end Cell

end TruthMines.Results.Interference
