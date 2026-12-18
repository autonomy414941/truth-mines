module

public import TruthMines.ErasureMAC.Reduction
public import TruthMines.ErasureMAC.Optimum

/-!
# The maximum over all finite common input laws
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureMAC

open Finset Function Real
open scoped Classical

variable {I : Type} {s : ℕ} {S : Finset I} {p : I → ℝ} {x : ℝ}

theorem two_atoms (hp : law S p) (hS : S.card = 2) :
    ∃ i j : I, i ≠ j ∧ S = {i,j} ∧ p i ∈ Set.Icc (1/2:ℝ) 1 ∧ p j = 1-p i := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hS
  have hi := hp.1 i (by simp)
  have hj := hp.1 j (by simp)
  have h : p i+p j = 1 := (sum_pair hij).symm.trans hp.2
  rcases le_total (p j) (p i) with hji|hij'
  · exact ⟨i,j,hij,rfl,⟨by linarith, by linarith⟩,by linarith⟩
  · exact ⟨j,i,hij.symm,pair_comm _ _,⟨by linarith, by linarith⟩,by linarith⟩

theorem score_bound (hs : 2 ≤ s) (h : Best s x) (hp : law S p) :
    score s S p ≤ binary s x ∧ (score s S p = binary s x →
      ∃ i j : I, i ≠ j ∧ S = {i,j} ∧ p i = x ∧ p j = 1-x) := by
  induction n : S.card using Nat.strong_induction_on generalizing S p with
  | h n ih =>
    by_cases h3 : 3 ≤ S.card
    · have ht : score s S p < binary s x := by
        rcases reduce hs hp h3 with hl|⟨T,q,ht,hq,hg⟩
        · exact hl.trans_le (h.2 (Set.left_mem_Icc.mpr (by norm_num)))
        · exact hg.trans_le (ih T.card (by omega) hq rfl).1
      exact ⟨ht.le,fun h' ↦ (ht.ne h').elim⟩
    by_cases h2 : S.card = 2
    · obtain ⟨i,j,hij,rfl,hi,hj⟩ := two_atoms hp h2
      have he : score s {i,j} p = binary s (p i) := by
        rw [score,sum_pair hij,sum_pair hij,hj,binary,add_assoc]
      rw [he]
      refine ⟨h.2 hi,fun hh ↦ ?_⟩
      have hh' := h.equal hs hi hh
      exact ⟨i,j,hij,rfl,hh',by rw [hj,hh']⟩
    have hz : S.card ≠ 0 := by
      intro hu
      have he := hp.2
      simp [card_eq_zero.mp hu] at he
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have hi : p i = 1 := by simpa using hp.2
    have he : score s {i} p = 0 := by simp [score,hi]
    have hl := he.trans_lt (h.positive hs)
    exact ⟨hl.le,fun hh ↦ (hl.ne hh).elim⟩

def two (x : ℝ) (i j k : I) := if k = i then x else if k = j then 1-x else 0

variable [Fintype I]

def IsLaw (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

theorem support_bound (hs : 2 ≤ s) (h : Best s x) (hp : IsLaw p) :
    score s univ p ≤ binary s x ∧ (score s univ p = binary s x →
      ∃ i j : I, i ≠ j ∧ p = two x i j) := by
  let S := univ.filter (fun i ↦ 0 < p i)
  have hz (i) (hi : i ∉ S) : p i = 0 :=
    (not_lt.mp (fun h ↦ hi (mem_filter.mpr ⟨mem_univ _,h⟩))).antisymm (hp.1 _)
  have hl : law S p := ⟨fun i hi ↦ (mem_filter.mp hi).2,
    (sum_subset (subset_univ S) (fun i _ h ↦ hz i h)).trans hp.2⟩
  have he : score s univ p = score s S p := by
    have hn : s ≠ 0 := by omega
    unfold score
    rw [sum_subset (subset_univ S) (f := fun i ↦ p i^s) (fun i _ h ↦ by simp [hz i h,hn]),
      sum_subset (subset_univ S) (f := fun i ↦ negMulLog (p i^s))
        (fun i _ h ↦ by simp [hz i h,hn])]
  rw [he]
  have hh := score_bound hs h hl
  refine ⟨hh.1,fun ht ↦ ?_⟩
  obtain ⟨i,j,hij,hS,hi,hj⟩ := hh.2 ht
  refine ⟨i,j,hij,?_⟩
  funext k
  unfold two
  split_ifs with h1 h2
  · rwa [h1]
  · rwa [h2]
  · exact hz k (by simp [hS,h1,h2])

end TruthMines.ErasureMAC
