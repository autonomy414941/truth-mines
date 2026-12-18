module

public import TruthMines.EqualPower.Numbers
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic

/-!
# The projective plane on 31 points
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

abbrev Pt := Fin 31
abbrev Ix := Fin 6
abbrev Hue := Fin 3
abbrev F := ZMod 2

def diff : Ix → Pt
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 8
  | 4 => 12
  | _ => 18

def pt (r : Pt) (i : Ix) := r + diff i
def On (r x : Pt) := ∃ i : Ix, pt r i = x

instance (r x : Pt) : Decidable (On r x) := by unfold On; infer_instance

theorem pt_inj (r : Pt) : Injective (pt r) := by
  have e : ∀ i j, diff i = diff j → i = j := by decide
  exact fun i j h => e _ _ (add_left_cancel h)

set_option maxHeartbeats 1000000 in
theorem difference : ∀ i j a b, i ≠ j → diff i - diff j = diff a - diff b →
    i = a ∧ j = b := by decide

theorem line_eq {r s x y : Pt} (ne : x ≠ y)
    (a : On r x) (b : On r y) (c : On s x) (d : On s y) : r = s := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  obtain ⟨k,hk⟩ := c
  obtain ⟨l,hl⟩ := d
  have he : pt r i - pt r j = pt s k - pt s l := by rw [hk,hl]
  simp only [pt,add_sub_add_left_eq_sub] at he
  obtain ⟨rfl,rfl⟩ := difference _ _ _ _ (ne_of_apply_ne _ ne) he
  exact (add_right_cancel hk).symm

theorem zero_twice (x : F) : x + x = 0 := by
  have h : ∀ z : F, z + z = 0 := by decide
  exact h _

theorem parity_pair {A : Type} [Fintype A] [LinearOrder A] (f : A → F) (w : A → A)
    (hw : Involutive w) (hne : ∀ i, w i ≠ i) (hf : ∀ i, f (w i) = f i) :
    ∑ i, f i = 0 := by
  let s := univ.filter (fun i => i < w i)
  have he : ∑ i, f i = (∑ i ∈ s, f i) + ∑ i ∈ s, f (w i) := by
    rw [← sum_image (f := f) (hw.injective.injOn)]
    have hd : Disjoint s (s.image w) := by
      rw [disjoint_left]
      rintro _ h
      rw [mem_image]
      rintro ⟨i,hi,rfl⟩
      simp only [s,mem_filter,hw _,mem_univ,true_and] at h hi
      exact hi.not_ge h.le
    rw [← sum_union hd]
    congr 1
    symm; apply eq_univ_of_forall
    intro i
    rcases lt_or_gt_of_ne (hne i) with h | h
    · exact mem_union_right _ (mem_image.mpr ⟨w i,by simp [s,hw i,h],hw i⟩)
    · exact mem_union_left _ (by simp [s,h])
  simp only [he,hf,zero_twice]

end TruthMines.CycleLibrary
