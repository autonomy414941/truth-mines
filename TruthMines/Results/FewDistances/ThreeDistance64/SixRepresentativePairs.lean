module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # The fixed five-representative relation allows only three eligible pairs -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.FewDistances.ThreeDistance64

/-- Pairwise intersecting edges represented in the two parts of a
bipartite graph have a common endpoint. -/
theorem exists_common_side_of_pairwise_pairs {A B : Type*} (P : Finset (A × B))
    (hne : P.Nonempty) (h : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 ∨ p.2 = q.2) :
    (∃ a : A, ∀ p ∈ P, p.1 = a) ∨ (∃ b : B, ∀ p ∈ P, p.2 = b) := by
  classical
  obtain ⟨p,hp⟩ := hne
  by_cases hp1 : ∀ q ∈ P, q.1 = p.1
  · exact Or.inl ⟨p.1,hp1⟩
  · push Not at hp1
    obtain ⟨r,hr,hr1⟩ := hp1
    have hr2 : r.2 = p.2 := (h r hr p hp).resolve_left hr1
    refine Or.inr ⟨p.2,?_⟩
    intro q hq
    by_contra hq2
    have hqp := (h q hq p hp).resolve_right hq2
    have hqr := (h q hq r hr).resolve_right (fun he => hq2 (he.trans hr2))
    exact hr1 (hqr.symm.trans hqp)

/-- Two distinct positive/negative zero-pairs in a nonvanishing
five-term zero sum cannot be disjoint. -/
theorem zero_pair_common_side (a : Fin 5 → ℝ) (hsum : ∑ i, a i = 0)
    (hnz : ∀ i, a i ≠ 0) {p q r s : Fin 5}
    (hp : 0 < a p) (hq : a q < 0) (hr : 0 < a r) (hs : a s < 0)
    (hpq : a p + a q = 0) (hrs : a r + a s = 0) :
    p = r ∨ q = s := by
  classical
  by_contra! h
  obtain ⟨hpr,hqs⟩ := h
  have hpnq : p ≠ q := fun he => by rw [he] at hp; linarith
  have hpns : p ≠ s := fun he => by rw [he] at hp; linarith
  have hqnr : q ≠ r := fun he => by rw [he] at hq; linarith
  have hrns : r ≠ s := fun he => by rw [he] at hr; linarith
  let T : Finset (Fin 5) := {p,q,r,s}
  have hTcard : T.card = 4 := by simp [T,hpnq,hpr,hpns,hqnr,hqs,hrns]
  have hTsum : ∑ i ∈ T, a i = 0 := by
    simp [T, hpnq,hpr,hpns,hqnr,hqs,hrns]
    linarith
  let W := (Finset.univ : Finset (Fin 5)) \ T
  have hWcard : W.card = 1 := by
    rw [show W = Finset.univ \ T from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      hTcard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hWcard
  have hsum' := Finset.sum_sdiff (f := a) (Finset.subset_univ T)
  change (∑ j ∈ W, a j) + (∑ j ∈ T, a j) = (∑ j, a j) at hsum'
  rw [hi, Finset.sum_singleton, hTsum, hsum, add_zero] at hsum'
  exact hnz i hsum'

private theorem card_le_three_of_leaves (a : Fin 5 → ℝ)
    (hsum : ∑ i, a i = 0) (i : Fin 5) (hi : a i ≠ 0)
    (S : Finset (Fin 5)) (h : ∀ j ∈ S, j ≠ i ∧ a j = -a i) : S.card ≤ 3 := by
  classical
  let E := (Finset.univ : Finset (Fin 5)).erase i
  have hEcard : E.card = 4 := by simp [E]
  have hsub : S ⊆ E := fun j hj => Finset.mem_erase.mpr ⟨(h j hj).1,Finset.mem_univ j⟩
  by_contra! hsize
  have hEq : S = E := Finset.eq_of_subset_of_card_le hsub (by rw [hEcard]; omega)
  have hc : S.card = 4 := by simpa only [hEq] using hEcard
  have hSsum : ∑ j ∈ S, a j = 4 * (-a i) := by
    calc
      _ = ∑ _j ∈ S, -a i := Finset.sum_congr rfl (fun j hj => (h j hj).2)
      _ = _ := by simp [hc, nsmul_eq_mul]
  have hE := Finset.sum_erase_add (s := Finset.univ) (f := a) (Finset.mem_univ i)
  change (∑ j ∈ E, a j) + a i = (∑ j, a j) at hE
  rw [← hEq, hSsum, hsum] at hE
  exact hi (by linarith)

/-- The six-point split is used pointwise. A fixed foreign relation gives
at most three eligible level-one pairs, without requiring a common split. -/
theorem card_le_three_of_eligible_pairs (a : Fin 5 → ℝ)
    (hsum : ∑ i, a i = 0) (hnz : ∀ i, a i ≠ 0) (P : Finset (Fin 5 × Fin 5))
    (h : ∀ p ∈ P, 0 < a p.1 ∧ a p.2 < 0 ∧ a p.1 + a p.2 = 0) : P.card ≤ 3 := by
  classical
  by_cases hne : P.Nonempty
  · have hpairs (p : Fin 5 × Fin 5) (hp : p ∈ P) (q : Fin 5 × Fin 5) (hq : q ∈ P) :
        p.1 = q.1 ∨ p.2 = q.2 :=
      zero_pair_common_side a hsum hnz (h p hp).1 (h p hp).2.1 (h q hq).1 (h q hq).2.1
        (h p hp).2.2 (h q hq).2.2
    rcases exists_common_side_of_pairwise_pairs P hne hpairs with ⟨i,hi⟩ | ⟨i,hi⟩
    · have hinj : Set.InjOn Prod.snd (P : Set (Fin 5 × Fin 5)) := by
        intro p hp q hq hs
        exact Prod.ext ((hi p hp).trans (hi q hq).symm) hs
      have hle := card_le_three_of_leaves a hsum i (hnz i) (P.image Prod.snd) (by
        intro j hj
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
        have hv := h p hp
        rw [hi p hp] at hv
        exact ⟨fun he => by rw [he] at hv; linarith [hv.1,hv.2.1], by linarith [hv.2.2]⟩)
      simpa only [Finset.card_image_of_injOn hinj] using hle
    · have hinj : Set.InjOn Prod.fst (P : Set (Fin 5 × Fin 5)) := by
        intro p hp q hq hs
        exact Prod.ext hs ((hi p hp).trans (hi q hq).symm)
      have hle := card_le_three_of_leaves a hsum i (hnz i) (P.image Prod.fst) (by
        intro j hj
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
        have hv := h p hp
        rw [hi p hp] at hv
        exact ⟨fun he => by rw [he] at hv; linarith [hv.1,hv.2.1], by linarith [hv.2.2]⟩)
      simpa only [Finset.card_image_of_injOn hinj] using hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end TruthMines.FewDistances.ThreeDistance64
