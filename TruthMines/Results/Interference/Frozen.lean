module

public import TruthMines.Results.Interference.Invariant
public import TruthMines.Results.Interference.Log

/-!
# Frozen processes and the meaning of a log

A process is frozen if its input is unresolved or its private reply
or participation in a batch could be affected by refinement. No later
batch uses it. The representative execution picks
one input from each coordinate and one linear extension in each batch.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [DecidableEq U] [Nonempty D]
  {M : Protocol P D S U V} {R : Plan M}
  {l w : Log P D (P × U)} {c f : Cell P D (P × U)} {s a b : Finset (P × U)}
  {d : D} {B : Box P D} {e : P × U} {i : P}

namespace Log

def box : Log P D (P × U) → Box P D
  | start B => B
  | commit t _ => t.box

noncomputable def block (M : Protocol P D S U V) (R : Plan M)
    (s : Finset (P × U)) : Finset P := by
  classical
  exact (s.filter fun e => ¬ M.Stable R s e).image Prod.fst

noncomputable def frozen (M : Protocol P D S U V) (R : Plan M) :
    Log P D (P × U) → Finset P
  | start B => univ.filter fun i => 1 < (B i).card
  | commit t s => t.frozen M R ∪ block M R s

omit [Fintype P] [DecidableEq U] [Nonempty D] in
theorem block_mono (sub : a ⊆ s) : block M R a ⊆ block M R s := by
  classical
  apply image_mono
  intro b hb
  obtain ⟨hb,f⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨sub hb,fun e => f (e.sub sub)⟩

omit [Fintype P] [DecidableEq U] [Nonempty D] in
theorem outside_block (h : i ∉ block M R s) :
    ∀ b ∈ s, b.1 = i → M.Stable R s b := by
  classical
  intro b hb eq
  by_contra f
  exact h (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,f⟩,eq⟩)

omit [Fintype P] [DecidableEq U] [Nonempty D] in
theorem block_sub (h : i ∈ block M R s) : ∃ e ∈ s, e.1 = i := by
  classical
  obtain ⟨e,he,h⟩ := mem_image.mp h
  exact ⟨e,(mem_filter.mp he).1,h⟩

noncomputable def pick (B : Box P D) (i : P) : D := by
  classical
  exact if h : (B i).Nonempty then h.choose else Classical.arbitrary _

noncomputable def eval (M : Protocol P D S U V) (R : Plan M) :
    Log P D (P × U) → State P D S V
  | start B => M.init (pick B)
  | commit t s => M.batch R s (t.eval M R)

structure Allowed (M : Protocol P D S U V) (R : Plan M) (l : Log P D (P × U))
    (s : Finset (P × U)) : Prop where
  poised : M.Team (l.eval M R) s
  fresh : ∀ e ∈ s, e.1 ∉ l.frozen M R
  fits : R.Fits (l.eval M R).mem s

def Legal (M : Protocol P D S U V) (R : Plan M) : Log P D (P × U) → Prop
  | start B => B.full
  | commit t s => t.Legal M R ∧ s.Nonempty ∧ t.Allowed M R s

def Has (M : Protocol P D S U V) (R : Plan M) (l : Log P D (P × U)) (d : D) : Prop :=
  ∃ i ∉ l.frozen M R, M.next i ((l.eval M R).pc i) = .done d

def Terminal (M : Protocol P D S U V) (R : Plan M) (l : Log P D (P × U)) :=
  ∃ d, l.Has M R d

theorem Allowed.sub (h : l.Allowed M R s) (sub : a ⊆ s) : l.Allowed M R a :=
  ⟨h.poised.sub sub,fun e he => h.fresh e (sub he),h.fits.sub sub⟩

theorem Allowed.after (h : l.Allowed M R s) (sub : a ⊆ s) (lo : Batch.Lower R.prior s a) :
    (l.commit a).Allowed M R (s \ a) := by
  refine ⟨h.poised.finish h.fits sub lo,?_,?_⟩
  · intro e he hf
    rw [frozen] at hf
    rcases mem_union.mp hf with hf | hf
    · exact h.fresh e (mem_sdiff.mp he).1 hf
    obtain ⟨b,hb,eq⟩ := block_sub hf
    exact h.poised.separate sub he b hb eq.symm
  rw [eval,((h.poised.sub sub).execute (h.fits.sub sub)).mem]
  exact h.fits.finish sub

theorem Has.after (h : l.Has M R d) (ha : l.Allowed M R a) : (l.commit a).Has M R d := by
  obtain ⟨i,hi,hd⟩ := h
  have out : ∀ e ∈ a, i ≠ e.1 := by
    intro e he eq
    obtain ⟨u,f,hf,_⟩ := ha.poised e he
    rw [← eq,hd] at hf
    contradiction
  refine ⟨i,?_,?_⟩
  · rw [frozen]
    intro hf
    rcases mem_union.mp hf with h | h
    · exact hi h
    obtain ⟨e,he,eq⟩ := block_sub h
    exact out e he eq.symm
  rwa [eval,M.batch_outside R _ out]

theorem Legal.history (h : l.Legal M R) :
    M.Reach (l.eval M R) ∧ l.length ≤ (l.eval M R).time ∧
    ∀ i, (l.eval M R).input i ∈ l.box i := by
  induction l with
  | start B =>
    refine ⟨⟨pick B,.refl _⟩,le_rfl,?_⟩
    intro i
    change pick B i ∈ B i
    have ne := (show B.full from h) i (mem_univ i)
    unfold pick
    rw [dite_eq_left ne]
    exact ne.choose_spec
  | commit t s ih =>
    obtain ⟨ht,ne,ha⟩ := (show _ ∧ _ ∧ _ from h)
    obtain ⟨hr,hl,hi⟩ := ih ht
    have g := ha.poised.execute ha.fits
    rw [eval]
    refine ⟨g.reach hr,?_,?_⟩
    · rw [length,g.time]; exact Nat.add_le_add hl (card_pos.mpr ne)
    rw [box,g.input]; exact hi

end Log

end TruthMines.Results.Interference
