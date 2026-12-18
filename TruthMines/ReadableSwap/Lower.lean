module

public import TruthMines.ReadableSwap.Decisions

/-!
# A space lower bound for k-set agreement with readable swaps

Even with arbitrary register values and full-bank read-only steps,
a fixed number k of allowed outputs requires space growing at least
as the square root of the number of processes. It suffices that k+1
different proposals are possible.
-/

@[expose] public section

namespace TruthMines.ReadableSwap

open Finset Function
open SetAgreement (Box)
open SetAgreement.Space (On sum_bind sum_eval)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

open SetAgreement (BoxLabeling unitTerm)
open SetAgreement.Space (aug)

variable [Fintype A] [Fintype D]

theorem labeling (hs : M.Safe k) (g : M.ObstructionFree)
    (ht : threshold k (Fintype.card A) ≤ Fintype.card P) :
    ∃ f : Box P D → SetAgreement.Chain D, BoxLabeling k f := by
  classical
  obtain ⟨F,h⟩ := chain_map g ht le_rfl
  let valid (B : Box P D) := Box.full B ∧ Box.dim B ≤ k
  let f (B : Box P D) := if valid B then decode M (F (initial M B)) else 0
  have final (B) (hb : valid B) := h _ (initial_input M hb.1 hb.2)
  have cut {B} (hb : valid B) (a) (ha : a ∈ Box.cuts B) : valid (Box.cut B a) := by
    have := Box.dim_cut ha
    exact ⟨hb.1.cut ha, le_trans (by omega) hb.2⟩
  have supp {B O} (hne : f B O ≠ 0) : valid B := by
    by_contra he
    exact hne (by simp [f,he])
  have out {B} (hb : valid B) :
      On (fun x => Fits M B x ∧ Done M x) (F (initial M B)) :=
    (final B hb).out.mono fun _ hy => ⟨hy.1 B (initial_fits M hb.1),hy.2⟩
  refine ⟨f,fun {B O} hne => ?_,fun B R hf hd => ?_⟩
  · have hb := supp hne
    rw [show f B = _ from ite_eq_left hb] at hne
    exact ⟨hb.1,decode_support hs (out hb) hne⟩
  have hb : valid B := ⟨hf,hd⟩
  rw [show f B = _ from ite_eq_left hb,decode_faces (out hb),
    (final B hb).unit,aug,initial_dim,(final B hb).faces,initial_bd,
    ← Box.to_boxFaces (fun C => f C R) (fun _ e => (supp e).1)]
  refine congrArg (unitTerm (Box.dim B) R + ·) ?_
  unfold decode
  rw [sum_bind,sum_eval]
  exact sum_congr rfl fun a ha => by simp [f,cut hb a ha,decode]

/-- With more than k possible labels, the explicit budget of workers
cannot be available. -/
theorem below_threshold {D : Type} [Fintype D] [LinearOrder D] (hk : k < Fintype.card D)
    (M : Model P A V S D) (hs : M.Safe k) (g : M.ObstructionFree) :
    Fintype.card P < threshold k (Fintype.card A) := by
  by_contra! h
  obtain ⟨_,hf⟩ := labeling hs g h
  exact (not_le.mpr hk) hf.bound

omit [DecidableEq S] in
/-- An n-process obstruction-free one-shot k-set agreement algorithm
on r readable swaps must satisfy n < (k+1)(k+3)(r+1)². -/
theorem lower {n k r : ℕ} {D : Type} [Fintype D] (hk : k < Fintype.card D)
    (M : Model (Fin n) (Fin r) V S D) (hs : M.Safe k) (g : M.ObstructionFree) :
    n < (k+1) * (k+3) * (r+1)^2 := by
  classical
  let : LinearOrder D := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  have h := below_threshold hk M hs g
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact lt_of_lt_of_le h (threshold_le k r)

end TruthMines.ReadableSwap
