module

public import TruthMines.Results.SignedBall.Coverage

/-!
# Multiplicities on slices

Fix the labels outside u. When only t inside u is additionally observed,
a column with bottom s contributes precisely when s ∩ u ⊆ t. Subset
inversion gives the weight with s ∩ u = t.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset AmpleObstruction

variable {X : Type} [DecidableEq X] [Fintype X]

noncomputable def count (C : Finset (Finset X)) (t : Finset X) : ℝ :=
  if t ∈ C.shatterer then 1 else 0

private theorem fixed_count {C : Finset (Finset X)} (hc : C.card = C.shatterer.card)
    (u z t : Finset X) :
    (∑ y with uᶜ ∩ y = uᶜ ∩ z, hit C (t ∪ uᶜ,y)) =
      ∑ v ∈ t.powerset, count (face C u z) v := by
  simp only [hit, count, sum_boole]
  have he : (univ.filter fun y => uᶜ ∩ y = uᶜ ∩ z).filter
      (fun y => y ∈ traces C (t ∪ uᶜ)) = traces (face C u z) (t ∪ uᶜ) := by
    rw [trace_on_face]
    ext y
    simp [and_comm]
  rw [he, trace_count_on_face hc]

variable {A D : Finset (Finset X)} {c : Pair X → ℝ}

private theorem mass_le (h : Cover A D c) (ha : A.card = A.shatterer.card)
    (hd : D.card = D.shatterer.card) (u z t : Finset X) :
    (∑ p with uᶜ ∩ p.2 = uᶜ ∩ z ∧ u ∩ p.1 ⊆ t, c p) =
      ∑ v ∈ t.powerset, (count (face A u z) v - count (face D u z) v) := by
  rw [sum_sub_distrib, ← fixed_count ha, ← fixed_count hd, ← sum_sub_distrib]
  simp_rw [← h.exact_mass]
  let S := t ∪ uᶜ
  let L : Finset (Pair X) := univ.filter fun p => p.1 ⊆ S
  let B := univ.filter fun y => uᶜ ∩ y = uᶜ ∩ z
  have he (y) : (univ.filter fun p : Pair X => p.1 ⊆ S ∧ S ∩ p.2 = y) =
      L.filter fun p => S ∩ p.2 = y := by rw [show L = _ from rfl, filter_filter]
  change _ = ∑ y ∈ B, ∑ p with p.1 ⊆ S ∧ S ∩ p.2 = y, c p
  simp_rw [he]
  rw [sum_fiberwise_eq_sum_filter L B (fun p => S ∩ p.2)]
  apply sum_congr _ fun _ _ => rfl
  ext p
  have eq : uᶜ ∩ (S ∩ p.2) = uᶜ ∩ p.2 := by
    rw [← inter_assoc, inter_eq_left.mpr (show uᶜ ⊆ S from subset_union_right)]
  have sub : u ∩ p.1 ⊆ t ↔ p.1 ⊆ S := by
    constructor
    · intro hs i hi
      by_cases h : i ∈ u
      · exact mem_union_left _ (hs (mem_inter.mpr ⟨h, hi⟩))
      exact mem_union_right _ (mem_compl.mpr h)
    intro hs i hi
    obtain ⟨hi, hj⟩ := mem_inter.mp hi
    exact (mem_union.mp (hs hj)).resolve_right fun hn => mem_compl.mp hn hi
  simp only [L, B, mem_filter, mem_univ, true_and, eq, sub, and_comm]

theorem Cover.slice (h : Cover A D c) (ha : A.card = A.shatterer.card)
    (hd : D.card = D.shatterer.card) (u z t : Finset X) :
    (∑ p with uᶜ ∩ p.2 = uᶜ ∩ z ∧ u ∩ p.1 = t, c p) =
      count (face A u z) t - count (face D u z) t := by
  let M := univ.filter fun p : Pair X => uᶜ ∩ p.2 = uᶜ ∩ z
  let f (v) := ∑ p ∈ M with u ∩ p.1 = v, c p
  let g (v) := count (face A u z) v - count (face D u z) v
  have full (s : Finset X) : ∑ v ∈ s.powerset, f v = ∑ v ∈ s.powerset, g v := by
    unfold f
    rw [sum_fiberwise_eq_sum_filter M s.powerset (fun p => u ∩ p.1)]
    simpa only [M, g, filter_filter, mem_powerset] using mass_le h ha hd u z s
  suffices f t = g t by simpa only [f, g, M, filter_filter] using this
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have ht : t ∈ t.powerset := mem_powerset.mpr Subset.rfl
    have he : ∑ v ∈ t.powerset.erase t, f v = ∑ v ∈ t.powerset.erase t, g v := by
      refine sum_congr rfl fun v hv => ih v ?_
      obtain ⟨hn, hv⟩ := mem_erase.mp hv
      exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hv, hn⟩
    have hf := sum_erase_add _ f ht
    rw [he, full] at hf
    exact add_left_cancel (hf.trans (sum_erase_add _ g ht).symm)

theorem Cover.total (h : Cover A D c) (ha : A.card = A.shatterer.card)
    (hd : D.card = D.shatterer.card) (s : Finset X) :
    (∑ p with p.1 = s, c p) = count A s - count D s := by
  simpa [face] using h.slice ha hd univ ∅ s

end TruthMines.Results.SignedBall
