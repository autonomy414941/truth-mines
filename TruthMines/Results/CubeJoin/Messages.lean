module

public import TruthMines.Results.CubeJoin.Compression
public import TruthMines.Results.CubeJoin.Matching
public import Mathlib.Data.Finset.SymmDiff

/-!
# Making room for exceptional messages

An ordinary message specifies disagreements with a default prediction.
If a set R is too large to shatter, choose the default on R opposite to
a missing trace. Then the disagreement set can never equal R. We give
this unused message a second meaning.
-/

@[expose] public section

namespace TruthMines.Results.CubeJoin

open Finset
open scoped symmDiff

variable {X Y : Type*} [DecidableEq X]

theorem missing (F : Finset (Finset X)) (R : Finset X) (h : F.vcDim < R.card) :
    ∃ B ⊆ R, ∀ f ∈ F, R ∩ f ≠ B := by
  by_contra! h'
  exact h.not_ge (Shatters.card_le_vcDim (𝒜 := F) (s := R) (fun _ hb => h' _ hb))

/-- The default is zero except where needed to prevent the ordinary
encoder from producing the reserved marker R. -/
noncomputable def mask (F : Finset (Finset X)) (R : Finset X) : Finset X :=
  if h : F.vcDim < R.card then R \ (missing F R h).choose else ∅

theorem mask_empty (F : Finset (Finset X)) : mask F ∅ = ∅ := by simp [mask]

/-- At the observed sites S, report disagreements of the observed
positives P with the mask. -/
def marks (S P M : Finset X) : Finset X := S ∩ (P ∆ M)

theorem marks_empty (S f : Finset X) : marks S (S ∩ f) ∅ = S ∩ f := by
  ext x
  simp [marks, mem_symmDiff]

theorem marks_correct (S f M : Finset X) : S ∩ (M ∆ marks S (S ∩ f) M) = S ∩ f := by
  ext x
  simp only [marks, mem_inter, mem_symmDiff]
  tauto

/-- An ordinary message with these marks would witness the missing
trace, since every marked coordinate has been observed. -/
theorem marks_ne {F : Finset (Finset X)} {f : Finset X} (hf : f ∈ F)
    (S R : Finset X) (h : F.vcDim < R.card) : marks S (S ∩ f) (mask F R) ≠ R := by
  rw [mask, dite_eq_left h]
  intro eq
  obtain ⟨hb, hmiss⟩ := (missing F R h).choose_spec
  apply hmiss f hf
  ext x
  have he := Finset.ext_iff.1 eq x
  have hi := @hb x
  simp only [marks, mem_inter, mem_symmDiff, mem_sdiff] at he ⊢
  tauto

variable [Fintype X] (F : Finset (Finset X)) (code : Request X Y → Finset Y)

/-- Invert the matching on its image. Elsewhere no marker is reserved. -/
noncomputable def entry (D : Finset Y) : Finset X × Finset Y :=
  Function.extend code Subtype.val (fun _ => (∅, ∅)) D

omit [DecidableEq X] in
theorem entry_small (hc : ∀ p, p.val.2 ⊆ code p ∧ Fintype.card X ≤ (code p).card)
    (D : Finset Y) (hd : D.card < Fintype.card X) : entry code D = (∅, ∅) := by
  apply Function.extend_apply'
  rintro ⟨p, rfl⟩
  exact hd.not_ge (hc p).2

variable [Fintype Y] [DecidableEq Y]

/-- On input T ⊔ W, consult the table at D = Wᶜ. When T matches a
reserved marker, recover the original cube positives from the table.
Otherwise toggle the marked bits in the default. -/
noncomputable def unpack (t : Finset (X ⊕ Y)) : Finset (X ⊕ Y) :=
  let q := entry code t.toRightᶜ
  if F.vcDim < q.1.card ∧ t.toLeft = q.1 then
    q.1.disjSum q.2ᶜ
  else
    (mask F q.1 ∆ t.toLeft).disjSum t.toRight

theorem unpack_reserved (hi : Function.Injective code) (p : Request X Y)
    (hp : F.vcDim < p.val.1.card) :
    unpack F code (p.val.1.disjSum (code p)ᶜ) = p.val.1.disjSum p.val.2ᶜ := by
  have he : entry code (code p) = p.val := hi.extend_apply _ _ _
  simp [unpack, he, hp]

theorem unpack_ordinary {f : Finset X} (hf : f ∈ F) (S : Finset X) (E : Finset Y) :
    let M := mask F (entry code E).1
    let T := marks S (S ∩ f) M
    unpack F code (T.disjSum Eᶜ) = (M ∆ T).disjSum Eᶜ := by
  simp only [unpack, toRight_disjSum, compl_compl, toLeft_disjSum]
  exact ite_eq_right fun h => marks_ne hf S _ h.1 h.2

end TruthMines.Results.CubeJoin
