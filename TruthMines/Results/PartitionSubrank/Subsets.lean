module

public import TruthMines.Core.Algebra.PartitionRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

/-! Keep the exact subset of derivatives hitting each scalar coefficient. -/

@[expose] public section

open Finset MvPolynomial
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {V K : Type} [Field K] {n : ℕ}

abbrev inside (l : List (Fin n)) (s : Finset (Fin n)) :=
  l.filter fun i => i ∈ s

abbrev outside (l : List (Fin n)) (s : Finset (Fin n)) :=
  l.filter fun i => i ∉ s

private theorem product_aux (l : List (Fin n)) (hl : l.Nodup)
    (x : Fin n → V) (P Q : MvPolynomial V K) :
    diff x l (P*Q) = ∑ s ∈ l.toFinset.powerset,
      diff x (inside l s) P * diff x (outside l s) Q := by
  induction l generalizing P Q with
  | nil => simp [diff,inside,outside]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa
    rw [diff,pderiv_mul,diff_add,ih hl,ih hl,List.toFinset_cons,sum_powerset_insert hi',add_comm]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      have hn : i ∉ s := fun h => hi' (mem_powerset.mp hs h)
      simp [inside,outside,hn,diff]
    · refine sum_congr rfl fun s _ => ?_
      have h₁ : inside l (insert i s) = inside l s := by
        apply List.filter_congr
        intro j hj
        simp [show j ≠ i by rintro rfl; contradiction]
      have h₂ : outside l (insert i s) = outside l s := by
        apply List.filter_congr
        intro j hj
        simp [show j ≠ i by rintro rfl; contradiction]
      rw [show inside (i :: l) (insert i s) = i :: inside l s by
            simp [inside] at h₁ ⊢; exact h₁,
          show outside (i :: l) (insert i s) = outside l s by
            simp [outside] at h₂ ⊢; exact h₂,diff]

theorem product (x : Fin n → V) (P Q : MvPolynomial V K) :
    diff x univ.toList (P*Q) = ∑ s : Finset (Fin n),
      diff x (inside univ.toList s) P * diff x (outside univ.toList s) Q := by
  simpa using product_aux univ.toList univ.nodup_toList x P Q

theorem diff_zero (x : Fin n → V) (l : List (Fin n)) :
    diff x l (0 : MvPolynomial V K) = 0 := by
  simpa using diff_factor x l (0 : MvPolynomial V K) 0 (by simp)

theorem missing {x : Fin n → V} {l : List (Fin n)} {i : Fin n} (hi : i ∈ l)
    {P : MvPolynomial V K} (h : pderiv (x i) P = 0) : diff x l P = 0 := by
  induction l generalizing P with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [diff,h,diff_zero]
    rw [diff]
    exact ih hi (by rw [pderiv_comm, h, map_zero])

end
end TruthMines.Results.PartitionSubrank
