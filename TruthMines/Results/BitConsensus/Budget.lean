module

public import TruthMines.Results.BitConsensus.Trace

/-!
# Bounding the positions that can supply an opposing vote

Count addresses that initially differ from a bit v together with
steps posting the other bit. The count also bounds observations
made at different instants. If a reader has just received the other
bit from a swap, its old address can be removed from the first term.
The step itself is counted in the second term if it posts against v.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

namespace Trace

def Opposes (E : Trace k) (v : Bool) (t : ℕ) :=
  E.writes t = true ∧ E.value t ≠ v

def against (E : Trace k) (v : Bool) (a b : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun t => E.writes t = true ∧ E.value t ≠ v)

@[simp] theorem mem_against :
    t ∈ E.against v a b ↔ a ≤ t ∧ t < b ∧ E.Opposes v t := by
  simp [against,Opposes,and_assoc]

theorem sum_against (E : Trace k) (v : Bool) (h : a ≤ s) (g : s ≤ b) :
    (E.against v a s).card + (E.against v s b).card = (E.against v a b).card := by
  have hd : Disjoint (E.against v a s) (E.against v s b) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      (not_lt.mpr (mem_against.mp h₂).1) (mem_against.mp h₁).2.1
  rw [← card_union_of_disjoint hd,against,against,← filter_union,Ico_union_Ico_eq_Ico h g]
  rfl

def cover (E : Trace k) (v : Bool) (B : Finset (Bit k)) (a b : ℕ) :=
  B ∪ (E.against v a b).image E.loc

theorem cover_size (E : Trace k) (v : Bool) (B : Finset (Bit k)) (a b : ℕ) :
    (E.cover v B a b).card ≤ B.card + (E.against v a b).card :=
  (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

theorem Law.bad_at (h : E.Law) (H : E.All v B a) (lo : a ≤ t) (hi : t ≤ b)
    (bad : E.mem t x ≠ v) : x ∈ E.cover v B a b := by
  induction t,lo using Nat.le_induction with
  | base => exact mem_union_left _ (by_contra fun hx => bad (H x hx))
  | succ t ht ih =>
    by_cases e : E.mem t x = v
    · obtain ⟨hw,hl,hv⟩ := h.change (show E.mem t x ≠ E.mem (t+1) x from
        fun z => bad (z.symm.trans e))
      exact mem_union_right _ (mem_image.mpr
        ⟨t,mem_against.mpr ⟨ht,hi,hw,fun z => bad (hv.trans z)⟩,hl⟩)
    exact ih (by omega) e

theorem Law.seen (h : E.Law) (H : E.All v B a) (lo : a ≤ s)
    (hi : u ≤ b) (read : E.Read w s u) (hv : z ≠ v) :
    (positions w z).card ≤ B.card + (E.against v a b).card := by
  apply le_trans _ (E.cover_size v B a b)
  apply card_le_card
  intro x hx
  obtain ⟨t,ht,hu,he⟩ := read x
  exact h.bad_at H (lo.trans ht) (hu.trans hi)
    (fun e => hv (((mem_positions.mp hx).symm.trans he.symm).trans e))

theorem Law.after_old (h : E.Law) (H : E.All v B a)
    (lo : a ≤ s) (hi : s < b) (write : E.writes s = true) (old : E.old s ≠ v) :
    ∃ D : Finset (Bit k), E.All v D (s+1) ∧
      D.card + (E.against v (s+1) b).card < B.card + (E.against v a b).card := by
  let F := E.cover v B a s
  let D := E.cover v (F.erase (E.loc s)) s (s+1)
  have he : E.loc s ∈ F := h.bad_at H lo le_rfl old
  have hg : E.All v D (s+1) := by
    intro x hx
    by_contra hb
    apply hx
    by_cases hw : E.mem s x ≠ E.mem (s+1) x
    · obtain ⟨h₁,h₂,h₃⟩ := h.change hw
      exact mem_union_right _ (mem_image.mpr
        ⟨s,mem_against.mpr ⟨le_rfl,by omega,h₁,fun z => hb (h₃.trans z)⟩,h₂⟩)
    have bold : E.mem s x ≠ v := fun z => hb ((not_not.mp hw).symm.trans z)
    by_cases e : x = E.loc s
    · subst x
      exact mem_union_right _ (mem_image.mpr ⟨s,
        mem_against.mpr ⟨le_rfl,by omega,write,fun z => hb ((h.next write).trans z)⟩,rfl⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨e,h.bad_at H lo le_rfl bold⟩)
  refine ⟨D,hg,?_⟩
  have hD : D.card ≤ (F.erase (E.loc s)).card + (E.against v s (s+1)).card :=
    E.cover_size ..
  have hF : F.card ≤ B.card + (E.against v a s).card := E.cover_size ..
  have := card_erase_add_one he
  have := E.sum_against v lo hi.le
  have := E.sum_against v (show s ≤ s+1 by omega) hi
  omega

end Trace

end TruthMines.Results.BitConsensus
