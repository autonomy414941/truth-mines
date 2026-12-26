module

public import TruthMines.Results.CycleLibrary.Lines

/-!
# Injective matching of the odd lines forces all lines to occur
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

def OddLine (g : Pt → Pt) (r : Pt) : Prop := ∃ y, weight (g ∘ pt r) y ≠ 0

theorem some_odd {g : Pt → Pt} (h : Varies g) : ∃ r, OddLine g r := by
  obtain ⟨x,y,ne⟩ := h
  by_contra! h
  let f := delta (g x) ∘ g
  have hz (r : Pt) : ∑ i, f (pt r i) = 0 := by
    by_contra hn
    exact h r ⟨g x,hn⟩
  have e := (constant_sums f hz x).trans (constant_sums f hz y).symm
  simp [f,delta,ne.symm] at e

theorem row_zero (g : Pt → Pt) (y : Pt) : ∑ r, weight (g ∘ pt r) y = 0 := by
  simp only [weight,comp_apply,pt]
  rw [sum_comm]
  have shift (i : Ix) :
      ∑ r, delta y (g (r + diff i)) = ∑ r, delta y (g r) :=
    Equiv.sum_comp (Equiv.addRight (diff i)) (delta y ∘ g)
  simp only [shift,sum_const,card_univ,Fintype.card_fin]
  exact (by decide : ∀ a : F, 6 • a = 0) _

theorem transpose (S : Finset Pt) (y : Pt) :
    ∑ r ∈ S, weight (pt r) y = ∑ i, (if y - diff i ∈ S then 1 else 0 : F) := by
  simp only [weight,pt,delta,← eq_sub_iff_add_eq]
  rw [sum_comm]
  simp

theorem all_lines {g : Pt → Pt} (h : Varies g) (f : Pt → Pt)
    (fit : ∀ r, OddLine g r → Onto (g ∘ pt r) (f r))
    (inj : ∀ r u, OddLine g r → OddLine g u → f r = f u → r = u) :
    ∀ a, ∃ r, OddLine g r ∧ f r = a := by
  let A := univ.filter (OddLine g)
  let S := A.image f
  let u (b : Pt) : F := if b ∈ S then 1 else 0
  have hi : Set.InjOn f A :=
    fun r hr j hj e => inj r j (mem_filter.mp hr).2 (mem_filter.mp hj).2 e
  have hv (y : Pt) : ∑ i, u (y - diff i) = 0 := by
    change (∑ i, (if y - diff i ∈ S then 1 else 0 : F)) = 0
    rw [←transpose]
    unfold S
    rw [sum_image hi]
    have eq (r : Pt) (hr : r ∈ A) : weight (pt (f r)) y = weight (g ∘ pt r) y := by
      obtain ⟨e,he⟩ := fit r (mem_filter.mp hr).2
      unfold weight
      simp only [he]
      exact (Equiv.sum_comp e (fun j => delta y (pt (f r) j))).symm
    rw [sum_congr rfl eq,←row_zero g y]
    apply sum_subset (subset_univ _)
    intro r hr hn
    by_contra hh; exact hn (mem_filter.mpr ⟨hr,⟨y,hh⟩⟩)
  obtain ⟨p,hp⟩ := some_odd h
  have hs : f p ∈ S := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  intro a
  have e := (constant_dual u hv a).trans (constant_dual u hv (f p)).symm
  by_cases ha : a ∈ S
  · obtain ⟨j,hj,hf⟩ := mem_image.mp ha
    exact ⟨j,(mem_filter.mp hj).2,hf⟩
  · simp [u,ha,hs] at e

end TruthMines.Results.CycleLibrary
