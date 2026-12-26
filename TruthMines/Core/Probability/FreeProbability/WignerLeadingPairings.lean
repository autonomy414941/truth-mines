/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WignerModel

/-! # Leading Wigner walks and the Gaussian pairing formula

For a maximal tree walk the full pairing in the actual Gaussian
moment formula is uniquely prescribed: its blocks are exactly the
fibers of unordered traversed edges. Thus the centered variance-one
entry law and the GUE contribute identically on the leading walks.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset Equiv
open TruthMines.Core.Probability.GaussianWick
open scoped BigOperators
namespace TruthMines.Core.Probability.Wigner

variable {α : Type*} [Fintype α] [LinearOrder α] {N : ℕ}

def reversePairing (γ : Perm α) (x : α→Fin N) (P : FullPairing α) : Prop :=
  ∀ i,x (γ (pairingPerm P i))=x i

theorem reversePairing_edge (γ : Perm α) (x : α→Fin N) (P : FullPairing α)
    (h : reversePairing γ x P) (i : α) :
    walkEdge γ x (pairingPerm P i)=walkEdge γ x i := by
  rw [walkEdge_eq_iff]
  exact Or.inr ⟨by simpa only [pairingPerm_sq] using (h (pairingPerm P i)).symm,h i⟩

theorem reversePairing_two_le (γ : Perm α) (x : α→Fin N) (P : FullPairing α)
    (h : reversePairing γ x P) (e : Sym2 (WalkVertex x)) (he : e∈walkEdges γ x) :
    2≤edgeMultiplicity γ x e := by
  classical
  obtain ⟨i,rfl⟩ := (mem_walkEdges_iff γ x e).mp he
  have hsub : ({i,pairingPerm P i}:Finset α) ⊆ edgeFiber γ x (walkEdge γ x i) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact (mem_edgeFiber γ x _ _).mpr rfl
    · obtain rfl := mem_singleton.mp hj
      exact (mem_edgeFiber γ x _ _).mpr (reversePairing_edge γ x P h i)
  have hc := card_le_card hsub
  simpa [edgeMultiplicity,show i≠pairingPerm P i from (partner_ne P i).symm] using hc

theorem reversePairing_part_eq (γ : Perm α) (x : α→Fin N) (P : FullPairing α)
    (h : reversePairing γ x P)
    (h2 : ∀ e∈walkEdges γ x,edgeMultiplicity γ x e=2) (i : α) :
    P.val.part i=edgeFiber γ x (walkEdge γ x i) := by
  classical
  apply eq_of_subset_of_card_le
  · rw [pair_part,← pairingPerm_apply]
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact (mem_edgeFiber γ x _ _).mpr rfl
    · obtain rfl := mem_singleton.mp hj
      exact (mem_edgeFiber γ x _ _).mpr (reversePairing_edge γ x P h i)
  · rw [P.property _ (P.val.part_mem.mpr (mem_univ i))]
    exact (h2 _ (walkEdges_mem γ x i)).le

theorem fullPairing_eq_of_parts (P Q : FullPairing α)
    (h : ∀ i,P.val.part i=Q.val.part i) : P=Q := by
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨i,hi⟩ := P.val.nonempty_of_mem_parts hB
    rw [← P.val.part_eq_of_mem hB hi,h i]
    exact Q.val.part_mem.mpr (mem_univ i)
  · intro hB
    obtain ⟨i,hi⟩ := Q.val.nonempty_of_mem_parts hB
    rw [← Q.val.part_eq_of_mem hB hi,← h i]
    exact P.val.part_mem.mpr (mem_univ i)

/-- A closed tree walk using each actual edge twice admits exactly one
orientation-reversing full Wick pairing. -/
theorem existsUnique_reversePairing_of_tree (γ : Perm α) (x : α→Fin N)
    (ht : (walkGraph γ x).IsTree)
    (he : ∀ i,walkEdge γ x i∈(walkGraph γ x).edgeSet)
    (h2 : ∀ e∈walkEdges γ x,edgeMultiplicity γ x e=2) :
    ∃! P : FullPairing α,reversePairing γ x P := by
  classical
  let S := Setoid.ker (walkEdge γ x)
  let Q := Finpartition.ofSetoid S
  have hp (i : α) : Q.part i=edgeFiber γ x (walkEdge γ x i) := by
    ext j
    rw [Finpartition.mem_part_ofSetoid_iff_rel,mem_edgeFiber]
    exact eq_comm
  let P : FullPairing α := ⟨Q,by
    intro B hB
    obtain ⟨i,hi⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB hi,hp]
    exact h2 _ (walkEdges_mem γ x i)⟩
  have hr : reversePairing γ x P := by
    intro i
    obtain ⟨j,hj₁,hj₂⟩ := walk_bridge_reverse γ x ht id γ (fun _=>rfl) i (he i)
    simp only [id] at hj₁ hj₂
    have hne : j≠i := by
      intro h
      subst j
      have hh : walkVertex x i=walkVertex x (γ i) := Subtype.ext hj₁
      have ha : (walkGraph γ x).Adj (walkVertex x i) (walkVertex x (γ i)) := he i
      exact (walkGraph γ x).loopless.irrefl _ (hh ▸ ha)
    have hj : j∈Q.part i := by
      rw [hp,mem_edgeFiber,walkEdge_eq_iff]
      exact Or.inr ⟨hj₁,hj₂⟩
    change j∈P.val.part i at hj
    rw [pair_part,← pairingPerm_apply] at hj
    rcases mem_insert.mp hj with hh|hh
    · exact False.elim (hne hh)
    · rw [← mem_singleton.mp hh]
      exact hj₂
  refine ⟨P,hr,?_⟩
  intro R hR
  apply fullPairing_eq_of_parts
  intro i
  rw [reversePairing_part_eq γ x R hR h2]
  exact (hp i).symm

def wickMultiplicity (γ : Perm α) (x : α→Fin N) : ℂ := by
  classical
  exact ∑ P : FullPairing α,if reversePairing γ x P then 1 else 0

theorem wickMultiplicity_eq_zero (γ : Perm α) (x : α→Fin N)
    (h : ¬∃ P : FullPairing α,reversePairing γ x P) : wickMultiplicity γ x=0 := by
  classical
  unfold wickMultiplicity
  apply sum_eq_zero
  intro P _
  exact if_neg (fun hP=>h ⟨P,hP⟩)

theorem wickMultiplicity_eq_one (γ : Perm α) (x : α→Fin N)
    (h : ∃! P : FullPairing α,reversePairing γ x P) :
    wickMultiplicity γ x=1 := by
  classical
  obtain ⟨P,hP,hu⟩ := h
  unfold wickMultiplicity
  rw [sum_eq_single P]
  · exact if_pos hP
  · intro Q _ hQ
    exact if_neg (fun hq=>hQ (hu Q hq))
  · simp

theorem wickMultiplicity_norm_le (γ : Perm α) (x : α→Fin N) :
    ‖wickMultiplicity γ x‖≤(Fintype.card (FullPairing α):ℝ) := by
  classical
  unfold wickMultiplicity
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ P : FullPairing α,(1:ℝ) := sum_le_sum (fun P _=>by split_ifs <;> simp)
    _ = _ := by simp

end TruthMines.Core.Probability.Wigner
end
