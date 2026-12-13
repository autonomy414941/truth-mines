module

public import TruthMines.CriticalFourierDisk.Volume
public import TruthMines.FourierTail.Sizes

/-!
# Packing balls of unequal radii while reserving the origin

At each finite stage remove a smallest requested ball. Reinserting it only
requires avoiding the larger balls and a ball of its own size at the origin.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

variable {d : ℕ} {R : ℕ → ℝ} {S : Finset ℕ}

structure PackedOn (c : ℕ → Space d) (R : ℕ → ℝ) (S : Finset ℕ) : Prop where
  inside : ∀ i, ‖c i‖ ≤ 1/2
  unused : ∀ i ∉ S, c i = 0
  away : ∀ i ∈ S, R i ≤ dist (c i) 0
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i ≤ dist (c i) (c j)

lemma pack (d : ℕ) (hR : ∀ i, 0 < R i) (hs : ∑ i ∈ S, R i ^ d < (1/2:ℝ)^d) :
    ∃ c : ℕ → Space d, PackedOn c R S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨fun _ => 0,by constructor <;> simp⟩
    obtain ⟨i,hi,hl⟩ := S.exists_min_image R h
    obtain ⟨c,C⟩ := ih (S.erase i) (erase_ssubset hi)
      (lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (erase_subset i S)
        (fun j _ _ => pow_nonneg (hR j).le _)) hs)
    obtain ⟨x,hx,he⟩ := CriticalFourierDisk.Examples.room S R hR hs c
    let u j := if j = i then x else c j
    have hu : u i = x := ite_eq_left rfl
    have hv (j : ℕ) (hj : j ≠ i) : u j = c j := ite_eq_right hj
    refine ⟨u,?_,?_,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · rw [hj,hu]; exact hx.le
      rw [hv j hj]
      exact C.inside j
    · intro j hj
      rw [hv j (by rintro rfl; contradiction)]
      exact C.unused j (fun h => hj (mem_of_mem_erase h))
    · intro j hj
      by_cases e : j = i
      · rw [e,hu,← C.unused i (notMem_erase i S)]
        exact he i hi
      rw [hv j e]
      exact C.away j (mem_erase.mpr ⟨e,hj⟩)
    intro j hj k hk hjk
    by_cases ej : j = i
    · subst j
      rw [hu,hv k (Ne.symm hjk)]
      exact (hl k hk).trans (he k hk)
    rw [hv j ej]
    by_cases ek : k = i
    · rw [ek,hu,dist_comm]
      exact he j hj
    rw [hv k ek]
    exact C.apart j (mem_erase.mpr ⟨ej,hj⟩) k (mem_erase.mpr ⟨ek,hk⟩) hjk

end TruthMines.FourierTail
