module

public import TruthMines.Results.SetAgreement.Space.Correction
public import TruthMines.Results.SetAgreement.Space.Decisions

/-!
# From a protocol to a labeling of the product of input simplices

The corrections have positive degree and the ordinary execution
boundary has zero augmentation. Thus the resulting chains still have
the augmentation of the initial cells. Reading their decision labels
gives the *augmented* boundary relation used in the diagonal argument.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open Finset

variable {P A V S D : Type} [Fintype P] [Fintype A] [DecidableEq P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Protocol P A V S D} {B : Box P D} {k : ℕ}

private theorem zero_test {X : Type} {z : Ch X} {Q : X → Prop} (h : On Q z)
    (f : Test X) (e : ∀ x, Q x → f x = 0) : z f = 0 := by
  induction h with
  | zero => rfl
  | atom hx => exact e _ hx
  | add _ _ h g => rw [Pi.add_apply, h, g, zero_add]

def aug (R : Finset D) (x : Disk P A V S) := unitTerm (x.dim univ) R

omit [Fintype A] in
theorem aug_bd (R : Finset D) (x : Disk P A V S) : Disk.bd univ x (aug R) = 0 := by
  simp only [Disk.bd,sum_eval,pt,aug]
  exact Box.cuts_unit x.box R

theorem Regular.Correction.aug_result {g : Regular M} {H : MapChain P A V S D}
    (h : g.Correction H B) (ih : ∀ a ∈ Box.cuts B, g.Correction H (Box.cut B a))
    (R : Finset D) : g.result H B (aug R) = unitTerm (Box.dim B) R := by
  have he : sides H B (aug R) = 0 := by
    rw [sides, sum_eval]
    exact sum_eq_zero fun a ha => zero_test (ih a ha).positive _ fun _ hx =>
      by simp [aug,unitTerm,ne_of_gt hx]
  have hw : bind (H B) (Disk.bd univ) (aug R) = 0 :=
    zero_test h.level _ fun x _ => aug_bd R x
  rw [result,rim, Pi.add_apply, Pi.add_apply, he, hw, add_zero, add_zero, pt, aug, g.dim]

noncomputable def decode (M : Protocol P A V S D) (z : Ch (Disk P A V S)) : Chain D :=
  fun O => z (fun x => labels M x O)

theorem decode_support [Nonempty S] (g : Regular M) (hs : M.Safe k)
    {z : Ch (Disk P A V S)} (h : On (OutputCell M B) z) {O : Finset D}
    (hne : decode M z O ≠ 0) : O.card ≤ k ∧ ∀ d ∈ O, ∃ i, d ∈ B i := by
  by_contra hn
  refine hne (zero_test h _ fun x hx => ?_)
  by_contra he
  obtain ⟨y,hy,_,hd⟩ := labels_support g hx.2 he B hx.1
  exact hn (hy.safe hs O hd)

variable [Fintype D]

theorem decode_faces (g : Regular M) {z : Ch (Disk P A V S)}
    (h : On (OutputCell M B) z) (R : Finset D) :
    boundary (decode M z) R = z (aug R) + decode M (bind z (Disk.bd univ)) R := by
  induction h with
  | zero => simp [boundary,decode]
  | atom hx =>
    rw [pt_bind]
    refine Eq.trans (labels_faces g hx R) ?_
    simp only [ringChain,decode,Disk.bd,sum_eval,pt,aug]
  | add _ _ h g =>
    simp only [boundary,decode,add_bind,Pi.add_apply,sum_add_distrib] at *
    rw [h,g,add_add_add_comm]

theorem Regular.labeling [Nonempty S] (g : Regular M) (hs : M.Safe k)
    (hk : k + Fintype.card A ≤ Fintype.card P) (hn : k < Fintype.card P) :
    ∃ f : Box P D → Chain D, BoxLabeling k f := by
  classical
  obtain ⟨H,h⟩ := g.corrections hk hn (k+1)
  let valid (B : Box P D) := Box.full B ∧ Box.dim B ≤ k
  let f (B : Box P D) := if valid B then decode M (g.result H B) else 0
  have corr (B) (hb : valid B) := h B hb.1 hb.2 (Nat.lt_succ_of_le hb.2)
  have cut {B} (hb : valid B) (a) (ha : a ∈ Box.cuts B) : valid (Box.cut B a) := by
    have := Box.dim_cut ha
    exact ⟨hb.1.cut ha, le_trans (by omega) hb.2⟩
  have supp {B O} (hne : f B O ≠ 0) : valid B := by
    by_contra he
    exact hne (by simp [f,he])
  have out {B} (hb : valid B) := (corr B hb).output hb.1 (fun a ha => corr _ (cut hb a ha))
  refine ⟨f,fun {B O} hne => ?_,fun B R hf hd => ?_⟩
  · have hb := supp hne
    rw [show f B = _ from ite_eq_left hb] at hne
    exact ⟨hb.1,decode_support g hs (out hb) hne⟩
  have hb : valid B := ⟨hf,hd⟩
  rw [show f B = _ from ite_eq_left hb, decode_faces g (out hb),
    (corr B hb).aug_result (fun a ha => corr _ (cut hb a ha)), (corr B hb).faces,
    ← Box.to_boxFaces (fun C => f C R) (fun _ e => (supp e).1)]
  refine congrArg (unitTerm (Box.dim B) R + ·) ?_
  unfold decode sides
  rw [sum_eval]
  exact sum_congr rfl fun a ha => by simp [f,cut hb a ha,decode]

end TruthMines.Results.SetAgreement.Space
