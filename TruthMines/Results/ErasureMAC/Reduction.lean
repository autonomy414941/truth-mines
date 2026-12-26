module

public import TruthMines.Results.ErasureMAC.Merge
public import TruthMines.Results.ErasureMAC.Triangle

/-!
# A strict improvement whenever the input has three or more atoms
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureMAC

open Finset Function Real
open scoped Classical

variable {I : Type} {s : ℕ}

def law (S : Finset I) (p : I → ℝ) : Prop :=
  (∀ i ∈ S, 0 < p i) ∧ ∑ i ∈ S, p i = 1

def score (s : ℕ) (S : Finset I) (p : I → ℝ) :=
  negMulLog (1-∑ i ∈ S, p i^s) + ∑ i ∈ S, negMulLog (p i^s)

def combine (p : I → ℝ) (i j k : I) := if k = j then p i+p j else p k

theorem after_merge (r : ℝ → ℝ) {S : Finset I} {i j : I}
    (p : I → ℝ) (hj : j ∈ S.erase i) :
    ∑ k ∈ S.erase i, r (combine p i j k) =
    r (p i+p j) + ∑ k ∈ (S.erase i).erase j, r (p k) := by
  rw [← add_sum_erase _ _ hj]
  simp only [combine,ite_true]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [ite_eq_right (mem_erase.mp hk).1]

theorem before_merge (r : ℝ → ℝ) {S : Finset I} {i j : I}
    (p : I → ℝ) (hi : i ∈ S) (hj : j ∈ S.erase i) :
    ∑ k ∈ S, r (p k) = r (p i)+r (p j)+∑ k ∈ (S.erase i).erase j, r (p k) := by
  rw [add_assoc,add_sum_erase _ (fun k ↦ r (p k)) hj,add_sum_erase _ (fun k ↦ r (p k)) hi]

theorem combine_law {S : Finset I} {p : I → ℝ} (hp : law S p) {i j : I}
    (hi : i ∈ S) (hj : j ∈ S.erase i) : law (S.erase i) (combine p i j) := by
  constructor
  · intro k hk
    unfold combine
    split
    · exact add_pos (hp.1 _ hi) (hp.1 _ (mem_erase.mp hj).2)
    · exact hp.1 _ (mem_erase.mp hk).2
  · exact (after_merge id p hj).trans ((before_merge id p hi hj).symm.trans hp.2)

theorem score_increase {S : Finset I} {p : I → ℝ} {i j : I} (hi : i ∈ S) (hj : j ∈ S.erase i)
    (hc : Better s (p i) (p j)
      (1-((p i+p j)^s+∑ k ∈ (S.erase i).erase j, p k^s))) :
    score s S p < score s (S.erase i) (combine p i j) := by
  unfold score
  rw [before_merge (fun t ↦ t^s) p hi hj, before_merge (fun t ↦ negMulLog (t^s)) p hi hj,
    after_merge (fun t ↦ t^s) p hj, after_merge (fun t ↦ negMulLog (t^s)) p hj]
  unfold Better at hc
  rw [show 1-((p i+p j)^s+∑ k ∈ (S.erase i).erase j, p k^s) + ((p i+p j)^s-p i^s-p j^s) =
    1-(p i^s+p j^s+∑ k ∈ (S.erase i).erase j, p k^s) by ring] at hc
  linarith

theorem reduce {S : Finset I} {p : I → ℝ} (hs : 2 ≤ s) (hp : law S p) (hS : 3 ≤ S.card) :
    score s S p < binary s (1/2) ∨ ∃ (T : Finset I) (q : I → ℝ),
      T.card < S.card ∧ law T q ∧ score s S p < score s T q := by
  obtain ⟨i,hi,hx⟩ := S.exists_min_image p (card_pos.mp (by omega))
  have hd := card_erase_of_mem hi
  obtain ⟨j,hj,hy⟩ := (S.erase i).exists_min_image p (card_pos.mp (by omega))
  let T := (S.erase i).erase j
  have ht : T.card = (S.erase i).card-1 := card_erase_of_mem hj
  have hx' := hp.1 i hi
  have hy' := hp.1 j (mem_erase.mp hj).2
  have hxy := hx j (mem_erase.mp hj).2
  have hl (k) (hk : k ∈ T) := hy k (mem_erase.mp hk).2
  have hu : p i+p j+∑ k ∈ T, p k = 1 := (before_merge id p hi hj).symm.trans hp.2
  have hw : (T.card : ℝ)*p j ≤ ∑ k ∈ T, p k := by
    simpa using sum_le_sum hl
  have hT : (1:ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
  have hz : p i+p j ≤ 2*(∑ k ∈ T, p k) := by nlinarith
  have ha := powers_le T p (fun k hk ↦ hy'.le.trans (hl k hk)) (show s ≠ 0 by omega)
  have he : (p i+p j + ∑ k ∈ T, p k)^s = 1 := by rw [hu,one_pow]
  by_cases hh : s = 2 ∧ 1/2 < p i+p j
  · left
    obtain ⟨rfl,hb⟩ := hh
    have hc : T.card = 1 := by
      by_contra hn
      have htc : (2:ℝ) ≤ T.card := by exact_mod_cast (show 2 ≤ T.card by omega)
      nlinarith
    obtain ⟨k,hk⟩ := card_eq_one.mp hc
    have hyk := hl k (by simp [hk])
    rw [hk,sum_singleton] at hu
    unfold score
    rw [before_merge (fun t ↦ t^2) p hi hj, before_merge (fun t ↦ negMulLog (t^2)) p hi hj]
    change negMulLog (1-(p i^2+p j^2+∑ k ∈ T, p k^2)) +
      (negMulLog (p i^2)+negMulLog (p j^2)+∑ k ∈ T, negMulLog (p k^2)) < _
    rw [hk,sum_singleton,sum_singleton]
    linarith [triangle hx' hxy hyk (by linarith) hu]
  right
  refine ⟨S.erase i,combine p i j,by omega,combine_law hp hi hj,score_increase hi hj ?_⟩
  change Better s (p i) (p j) (1-((p i+p j)^s+∑ k ∈ T, p k^s))
  rcases hs.eq_or_lt with h2|h3
  · subst s
    apply merge_two hx' hy'
    have hc : p i+p j ≤ 1/2 := le_of_not_gt (fun h ↦ hh ⟨rfl,h⟩)
    nlinarith [mul_le_mul_of_nonneg_left (show p i+p j ≤ ∑ k ∈ T, p k by linarith)
      (add_pos hx' hy').le]
  · apply merge_many hx' hy' h3
    linarith [remainder_large (add_pos hx' hy') hz h3]

end TruthMines.Results.ErasureMAC
