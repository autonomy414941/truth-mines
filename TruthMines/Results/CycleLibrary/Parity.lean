module

public import TruthMines.Results.CycleLibrary.Plane

/-!
# Line sums over the field of two elements
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

set_option maxHeartbeats 600000 in
theorem covers : ∀ t : Pt, t ≠ 0 → ∃ i j, diff i - diff j = t := by decide

theorem differences (f : Pt → F) :
    (∑ i : Ix, ∑ j : Ix, f (diff i - diff j)) = ∑ t ∈ univ.erase 0, f t := by
  let g (z : Ix × Ix) := f (diff z.1 - diff z.2)
  let s := univ.filter (fun z : Ix × Ix => z.1 ≠ z.2)
  have he : ∑ z ∈ s, g z = ∑ t ∈ univ.erase 0, f t := by
    refine sum_bij (fun z _ => diff z.1 - diff z.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i,j⟩ h
      have ne : i ≠ j := (mem_filter.mp h).2
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro hz
      have e : diff i = diff j := sub_eq_zero.mp hz
      exact ne (pt_inj 0 (congrArg (fun z : Pt => 0 + z) e))
    · rintro ⟨i,j⟩ h ⟨a,b⟩ _ e
      exact Prod.ext (difference _ _ _ _ (mem_filter.mp h).2 e).1
        (difference _ _ _ _ (mem_filter.mp h).2 e).2
    · intro t ht
      obtain ⟨i,j,h⟩ := covers t (mem_erase.mp ht).1
      have ne : i ≠ j := by rintro rfl; rw [sub_self] at h; exact (mem_erase.mp ht).1 h.symm
      exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩,h⟩
  have hd : (∑ z ∈ univ.filter (fun z : Ix × Ix => ¬ z.1 ≠ z.2), g z) = ∑ _ : Ix, f 0 := by
    refine (sum_bij (s := univ) (fun i _ => (i,i)) ?_ ?_ ?_ ?_).symm
    · intro i _; simp
    · intro i _ j _ e; exact congrArg Prod.fst e
    · rintro ⟨i,j⟩ h; simp at h; exact ⟨i,mem_univ _,by simp [h]⟩
    · intro i _; simp [g]
  have z : (∑ _ : Ix, f 0) = 0 := by
    rw [sum_const,card_univ,Fintype.card_fin]
    have w : ∀ x : F, 6 • x = 0 := by decide
    exact w _
  rw [← he, ← Fintype.sum_prod_type g, ← sum_filter_add_sum_filter_not univ
    (fun z : Ix × Ix => z.1 ≠ z.2) g,hd,z,add_zero]

theorem through (f : Pt → F) (x : Pt) :
    (∑ i : Ix, ∑ j : Ix, f (x + (diff i - diff j))) + f x = ∑ t, f t := by
  have hr := differences (fun a => f (x+a))
  rw [hr]
  have hs := Equiv.sum_comp (Equiv.addLeft x) f
  simpa using (sum_erase_add univ (fun t => f (x+t)) (mem_univ 0)).trans hs

theorem constant_sums (f : Pt → F) (h : ∀ r, ∑ i, f (pt r i) = 0)
    (x : Pt) : f x = ∑ t, f t := by
  rw [←through f x, sum_comm]
  have hz (j : Ix) : (∑ i, f (x + (diff i - diff j))) = 0 := by
    simpa only [pt,sub_add_eq_add_sub,add_sub_assoc] using h (x - diff j)
  simp [hz]

theorem constant_dual (f : Pt → F) (h : ∀ x, ∑ i, f (x - diff i) = 0)
    (x : Pt) : f x = ∑ t, f t := by
  rw [←through f x]
  have hz (i : Ix) : (∑ j, f (x + (diff i - diff j))) = 0 := by
    simpa only [add_sub_assoc] using h (x + diff i)
  simp [hz]

end TruthMines.Results.CycleLibrary
