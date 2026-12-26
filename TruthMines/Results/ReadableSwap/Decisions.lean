module

public import TruthMines.Results.ReadableSwap.Initial

/-!
# Reading decisions from terminal cells

As in the register proof, cone the labels of the faces from a fixed
decision on the cell. The support invariant retains every decision
already fixed on the cell in one common execution on the permitted
input assignments.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open SetAgreement (Box)
open SetAgreement.Space (Disk On Ch pt bind pt_bind add_bind sum_bind sum_eval)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

open SetAgreement (Chain boundary unitTerm)
open SetAgreement.Space (ringChain aug cone cone_boundary)

noncomputable def labels (M : Model P A V S D) (x : Cell P A V S D) : Chain D := by
  classical
  exact if h : Done M x then
    cone (Classical.choose h) (fun R =>
      unitTerm (x.dim univ) R + ∑ c ∈ (x.cuts univ).attach, labels M (x.cut c.val) R)
    else 0
termination_by x.dim univ
decreasing_by have := Disk.dim_cut c.property; omega

theorem labels_eq (h : Done M x) :
    labels M x = cone (Classical.choose h) (ringChain x (labels M)) := by
  rw [labels,dite_eq_left h]
  congr 1
  funext R
  unfold ringChain
  rw [← sum_attach (x.cuts univ) (fun c => labels M (x.cut c) R)]

theorem joint {x : Cell P A V S D} (hx : Fits M B x) (h : Done M x) {O : Finset D}
    (hne : labels M x O ≠ 0) : ∃ y, Fits M B y ∧
      (∀ d, Has M x d → Has M y d) ∧ ∀ d ∈ O, Has M y d := by
  rw [labels_eq h,cone] at hne
  split at hne
  · rename_i hd
    by_cases e : O.erase (Classical.choose h) = ∅
    · refine ⟨x,hx,fun _ => id,fun d ht => ?_⟩
      have he := insert_erase hd
      rw [e] at he
      rw [← he,mem_insert] at ht
      replace ht := ht.resolve_right (notMem_empty _)
      exact ht.symm ▸ Classical.choose_spec h
    simp only [ringChain,unitTerm,e,and_false,ite_false,zero_add] at hne
    obtain ⟨c,hc,he⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y,hy,hu,hv⟩ := joint (hx.cut hc) (h.cut hc) he
    refine ⟨y,hy,fun d hh => hu d (hh.cut hc),fun d ht => ?_⟩
    by_cases eq : d = Classical.choose h
    · subst d; exact hu _ ((Classical.choose_spec h).cut hc)
    exact hv d (mem_erase.mpr ⟨eq,ht⟩)
  exact (hne rfl).elim
termination_by x.dim univ
decreasing_by have := Disk.dim_cut hc; omega

variable [Fintype D]

theorem labels_faces {x : Cell P A V S D} (hx : Fits M B x) (h : Done M x) (R : Finset D) :
    boundary (labels M x) R = ringChain x (labels M) R := by
  rw [labels_eq h]
  apply cone_boundary
  intro Q
  have e : (∑ i ∈ univ \ Q, unitTerm (x.dim univ) (insert i Q)) = 0 :=
    sum_eq_zero fun _ _ => by simp [unitTerm]
  unfold boundary ringChain
  rw [sum_add_distrib,e,zero_add,sum_comm]
  have hs : (∑ c ∈ x.cuts univ, ringChain (x.cut c) (labels M) Q) = 0 := by
    unfold ringChain
    have hu : (∑ c ∈ x.cuts univ, unitTerm ((x.cut c).dim univ) Q) = 0 :=
      Box.cuts_unit x.box Q
    rw [sum_add_distrib,hu,zero_add]
    simpa only [Disk.bd,sum_bind,pt_bind,sum_eval,pt,Pi.zero_apply] using
      congrFun hx.shape.square (fun y => labels M y Q)
  exact Eq.trans (sum_congr rfl fun c hc => labels_faces (hx.cut hc) (h.cut hc) Q) hs
termination_by x.dim univ
decreasing_by have := Disk.dim_cut hc; omega

noncomputable def decode (M : Model P A V S D) (z : Ch (Cell P A V S D)) : Chain D :=
  fun O => z (fun x => labels M x O)

variable {z : Ch (Cell P A V S D)}

omit [Fintype D] in
theorem decode_support (hs : M.Safe k) (h : On (fun x => Fits M B x ∧ Done M x) z)
    {O : Finset D} (hne : decode M z O ≠ 0) : O.card ≤ k ∧ ∀ d ∈ O, ∃ i, d ∈ B i := by
  by_contra hn
  refine hne (eval_zero h _ fun x hx => ?_)
  by_contra he
  obtain ⟨y,hy,_,hd⟩ := joint hx.1 hx.2 he
  exact hn (hy.safe hs O hd)

theorem decode_faces (h : On (fun x => Fits M B x ∧ Done M x) z) (R : Finset D) :
    boundary (decode M z) R = z (aug R) + decode M (bind z (Disk.bd univ)) R := by
  induction h with
  | zero => simp [boundary,decode]
  | atom hx =>
    rw [pt_bind]
    refine Eq.trans (labels_faces hx.1 hx.2 R) ?_
    simp only [ringChain,decode,Disk.bd,sum_eval,pt,aug]
  | add _ _ h g =>
    simp only [boundary,decode,add_bind,Pi.add_apply,sum_add_distrib] at *
    rw [h,g,add_add_add_comm]

end TruthMines.Results.ReadableSwap
