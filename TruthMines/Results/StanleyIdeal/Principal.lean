module

public import TruthMines.Results.StanleyIdeal.Koszul

/-!
# Exactness on one principal filter

Translate by the generating face a. The remaining differential acts
on the star of a with a removed from the ground set. Removing |a|
from both the strand size and the residual degree leaves the required
vanishing range unchanged.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics MaximumDualVC.Parity

variable {W : Type} [DecidableEq W] {a s t : Finset W} {f : Cochain W}

private theorem translate (hd : Disjoint a s) (hg : ∀ i ∈ a, f ((a ∪ s).erase i) = 0) :
    faces f (a ∪ s) = faces (fun u => f (a ∪ u)) s := by
  unfold faces
  rw [sum_union hd, sum_eq_zero hg, zero_add]
  refine sum_congr rfl ?_
  intro i hi
  rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd.symm hi)]

private def back (a : Finset W) (p : Cochain W) : Cochain W :=
  fun s => if a ⊆ s then p (s \ a) else 0

private theorem back_eq (p : Cochain W) (hs : a ⊆ s) :
    faces (back a p) s = faces p (s \ a) := by
  have he : a ∪ s \ a = s := union_sdiff_of_subset hs
  have h₁ : ∀ i ∈ a, back a p ((a ∪ s \ a).erase i) = 0 := by
    intro i hi
    have hn : ¬a ⊆ (a ∪ s \ a).erase i := fun h => notMem_erase i _ (h hi)
    exact ite_eq_right hn
  conv_lhs => rw [← he]
  rw [translate disjoint_sdiff h₁]
  apply delta_congr
  intro i _
  have hd : Disjoint a ((s \ a).erase i) :=
    disjoint_of_subset_right (erase_subset _ _) disjoint_sdiff
  simp [back, union_sdiff_cancel_left hd]

variable [Fintype W] {B : Set (Finset W)} {k r : ℕ}

theorem on_filter (hb : Constructible r B) (ha : a ∈ B)
    (hk : k + Fintype.card W < t.card + r)
    (hclosed : ∀ u ⊆ t, u.card = k + 1 → faces f u = 0)
    (hzero : ∀ u ⊆ t, u.card = k + 1 → u ∈ B → a ⊆ u →
      ∀ i ∈ a, f (u.erase i) = 0) :
    ∃ g : Cochain W, (∀ u, ¬a ⊆ u → g u = 0) ∧
      ∀ u ⊆ t, u.card = k → u ∈ B → a ⊆ u → faces g u = f u := by
  by_cases had : a ⊆ t ∧ a.card ≤ k
  · obtain ⟨hat, hac⟩ := had
    have hr : k - a.card + Fintype.card W < (t \ a).card + r := by
      rw [card_sdiff_of_subset hat]
      omega
    obtain ⟨p, hp⟩ := constructible_exact (star_constructible hb ha) (t \ a) (k - a.card) hr
      (fun z => f (a ∪ z)) (by
        intro z hz hc hzB
        have hd : Disjoint a z := disjoint_of_subset_right hz disjoint_sdiff
        have ht := union_subset hat (hz.trans sdiff_subset)
        have hsz : (a ∪ z).card = k + 1 := by rw [card_union_of_disjoint hd]; omega
        have hB : a ∪ z ∈ B := by rw [union_comm]; exact hzB
        rw [← translate hd (hzero _ ht hsz hB subset_union_left)]
        exact hclosed _ ht hsz)
    refine ⟨back a p, fun u hu => by simp [back, hu], ?_⟩
    intro u hu hc hB hau
    have he : u \ a ∈ star B a := by
      change u \ a ∪ a ∈ B
      rwa [sdiff_union_of_subset hau]
    rw [back_eq p hau, hp _ (sdiff_subset_sdiff_left _ hu)
      (by rw [card_sdiff_of_subset hau, hc]) he, union_sdiff_of_subset hau]
  refine ⟨0, fun _ _ => rfl, ?_⟩
  intro u hu hc _ hau
  exact (had ⟨hau.trans hu, (card_le_card hau).trans hc.le⟩).elim

end TruthMines.Results.StanleyIdeal
