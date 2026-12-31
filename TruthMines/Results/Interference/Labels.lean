module

public import TruthMines.Results.Interference.Carrier
public import TruthMines.Core.Distributed.ExecutionCells.Augmentation

/-!
# Coning a terminal cell from a fixed decision

The witness for an output face is a single log whose representative
execution has all its decisions. Passing to that witness preserves
every original fixed decision, including the cone point.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On bind add_bind)

open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [DecidableEq U] [Nonempty D]
  {M : Protocol P D S U V} {R : Plan M}
  {l w : Log P D (P × U)} {c f : Cell P D (P × U)} {s a b : Finset (P × U)}
  {d : D} {B : Box P D} {e : P × U} {i : P}

variable [DecidableEq D]

open TruthMines.Core.Distributed.ExecutionCells (Chain unitTerm boundary)
open TruthMines.Core.Distributed.ExecutionCells.Space (cone cone_boundary)
open Cell

variable {X : Type} {k : ℕ}

theorem witness {Q : X → Prop} {z : Ch X} (h : On Q z)
    {u : X → ZMod 2} (e : z u ≠ 0) : ∃ x, Q x ∧ u x ≠ 0 := by
  classical
  by_contra! h'
  exact e (On.eval_zero h _ h')

namespace Cell

noncomputable def rim (R : Plan M) (g : Cell P D (P × U) → Chain D) (c : Cell P D (P × U))
    (O : Finset D) :=
  unitTerm c.dim O + bd R.prior c (fun y => g y O)

noncomputable def labels (R : Plan M) : ℕ → Cell P D (P × U) → Chain D := by
  classical
  exact Nat.rec (fun _ => 0) fun _ g c =>
    if h : c.Terminal M R then cone h.choose (rim R g c) else 0

noncomputable def label (R : Plan M) (c : Cell P D (P × U)) := labels R (c.dim+1) c

theorem label_eq (h : c.Terminal M R) : label R c = cone h.choose (rim R (label R) c) := by
  classical
  unfold label
  simp only [labels,dite_eq_left h]
  congr 1
  funext O
  unfold rim
  apply congrArg (unitTerm c.dim O + ·)
  apply On.eval_eq (faces R.prior c)
  intro y hy
  rw [← hy.degree]

theorem joint {c : Cell P D (P × U)} (h : c.Valid M R B) (g : c.Terminal M R)
    {O : Finset D} (ne : label R c O ≠ 0) :
    ∃ y : Cell P D (P × U), y.Valid M R B ∧
      (∀ d, c.past.Has M R d → y.past.Has M R d) ∧ ∀ d ∈ O, y.past.Has M R d := by
  rw [label_eq g,cone] at ne
  split at ne
  next hd =>
    have w : ∃ y : Cell P D (P × U), y.Valid M R B ∧
        (∀ d, c.past.Has M R d → y.past.Has M R d) ∧
        ∀ d ∈ O.erase g.choose, y.past.Has M R d := by
      by_cases e : O.erase g.choose = ∅
      · exact ⟨c,h,fun _ hh => hh,by simp [e]⟩
      simp only [rim,unitTerm,e,and_false,ite_false,zero_add] at ne
      obtain ⟨f,hf,he⟩ := witness (faces R.prior c) ne
      obtain ⟨y,hy,hp,ho⟩ := joint (h.face hf) (h.terminal hf g) he
      exact ⟨y,hy,fun d hg => hp d (h.preserve hf hg),ho⟩
    obtain ⟨y,hy,hp,ho⟩ := w
    refine ⟨y,hy,hp,fun d hd' => ?_⟩
    by_cases eq : d = g.choose
    · subst d; exact hp _ g.choose_spec
    exact ho _ (mem_erase.mpr ⟨eq,hd'⟩)
  exact (ne rfl).elim
termination_by c.dim
decreasing_by have := hf.degree; omega

variable [Fintype D]

omit [Nonempty D] in
theorem distribute {Q : X → Prop} {z : Ch X} (h : On Q z)
    (u : X → Chain D) (O : Finset D) :
    boundary (fun A => z (fun y => u y A)) O = z (fun y => boundary (u y) O) := by
  induction h with
  | zero => simp [boundary]
  | atom => rfl
  | add _ _ u v =>
    simp only [boundary,Pi.add_apply,sum_add_distrib] at *
    rw [u,v]

theorem label_bd {c : Cell P D (P × U)} (h : c.Valid M R B) (g : c.Terminal M R)
    (O : Finset D) :
    boundary (label R c) O = rim R (label R) c O := by
  rw [label_eq g]
  apply cone_boundary
  intro Q
  have e : boundary (unitTerm c.dim) Q = 0 := sum_eq_zero fun _ _ => by simp [unitTerm]
  have eq : boundary (rim R (label R) c) Q =
      boundary (unitTerm c.dim) Q +
      boundary (fun A => bd R.prior c (fun y => label R y A)) Q := by
    simp [boundary,rim,sum_add_distrib]
  rw [eq,e,zero_add,distribute (faces R.prior c)]
  refine Eq.trans (On.eval_eq (faces R.prior c) _
    (fun y => rim R (label R) y Q)
    (fun y hy => label_bd (h.face hy) (h.terminal hy g) Q)) ?_
  have split : bd R.prior c (fun y => rim R (label R) y Q) =
      bd R.prior c (fun y => unitTerm y.dim Q) +
      bind (bd R.prior c) (bd R.prior) (fun y => label R y Q) := by
    have d := faces R.prior c
    generalize bd R.prior c = z at d ⊢
    induction d with
    | zero => simp
    | atom => rfl
    | add _ _ u v => simp only [Pi.add_apply,add_bind,u,v,add_add_add_comm]
  rw [split,square,Pi.zero_apply,add_zero]
  by_cases a : Q = ∅
  · subst Q; simpa [unitTerm,aug] using augmented R.prior c
  exact On.eval_zero (faces R.prior c) _ fun _ _ => by simp [unitTerm,a]
termination_by c.dim
decreasing_by have := hy.degree; omega

theorem read_bd {z : Ch (Cell P D (P × U))}
    (h : On (fun x => x.Valid M R B ∧ x.Terminal M R) z) (O : Finset D) :
    boundary (fun Q => z (fun y => label R y Q)) O =
    z (fun y => unitTerm y.dim O) + bind z (bd R.prior) (fun y => label R y O) := by
  rw [distribute h]
  induction h with
  | zero => simp
  | atom hx => exact label_bd hx.1 hx.2 O
  | add _ _ u v => simp only [Pi.add_apply,add_bind,u,v,add_add_add_comm]

end Cell

end TruthMines.Results.Interference
