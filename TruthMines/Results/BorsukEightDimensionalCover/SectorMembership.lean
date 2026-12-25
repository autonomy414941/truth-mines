module

public import TruthMines.Results.BorsukEightDimensionalCover.Axis
public import TruthMines.Results.BorsukEightDimensionalCover.Parity
public import TruthMines.Results.BorsukEightDimensionalCover.SignCone

/-! # Membership in one of the fourteen axis cones or sixty-four half-cube cones -/

public section

namespace TruthMines.Results.BorsukEightDimensionalCover

open Finset

/-- At a largest absolute coordinate, either the transverse squared length
satisfies the axis bound, or an even signing puts the vector into a half-cube cone. -/
theorem lower_membership (x : EuclideanSpace ℝ (Fin 7)) :
    (∃ i : Fin 7, (∑ k ∈ Finset.univ.erase i, (x k)^2) ≤ (706/625 : ℝ)*(x i)^2) ∨
    ∃ s : EvenSign, InSignCone (fun k => signAt s k * x k) ∧
      0 < ∑ k, signAt s k * x k := by
  classical
  let a := fun k : Fin 7 => |x k|
  obtain ⟨i, _, hmax'⟩ := univ.exists_max_image a univ_nonempty
  have hmax (k) : a k ≤ a i := hmax' k (mem_univ _)
  have hcard : (univ.erase i).card = 6 := by simp
  obtain ⟨j, hj, hmin⟩ := (univ.erase i).exists_min_image a
    (Finset.card_pos.mp (by omega))
  have hmin' (k) : a j ≤ a k := by
    by_cases hk : k = i
    · subst k
      exact hmax j
    · exact hmin k (by simp [hk])
  by_cases hmass : (∑ k ∈ univ.erase i, a k) - 2*a j ≤ (34/25)*a i
  · left
    refine ⟨i, ?_⟩
    have h := axis_sq_sum_le (univ.erase i) a hcard (abs_nonneg _) hmin
      (fun k _ => hmax k) hmass
    simpa [a, sq_abs] using h
  right
  obtain ⟨s, hs, hjabs⟩ := exists_even_orientation (fun k => x k) j
  let f := fun k => signAt s k * x k
  have hjlo : -a j ≤ f j := by
    have h := neg_abs_le (f j)
    rw [← hjabs] at h
    exact h
  have hjhi : f j ≤ a j := (le_abs_self (f j)).trans_eq hjabs.symm
  have hothers (k) (hkj : k ≠ j) : f k = a k := hs k hkj
  have hle (k) : f k ≤ a k := by
    by_cases hkj : k = j
    · subst k
      exact hjhi
    · exact (hothers k hkj).le
  have ht : (∑ k, a k) - 2*a j ≤ ∑ k, f k := by
    have he : (∑ k ∈ univ.erase j, f k) = ∑ k ∈ univ.erase j, a k :=
      sum_congr rfl fun k hk => hothers k (mem_erase.mp hk).1
    have h₁ := Finset.sum_erase_add univ f (mem_univ j)
    have h₂ := Finset.sum_erase_add univ a (mem_univ j)
    linarith
  have hall : (59/25)*a i < ∑ k, f k := by
    linarith [Finset.sum_erase_add univ a (mem_univ i)]
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro k l hkl
    change 0 ≤ f k + f l
    by_cases hkj : k = j
    · subst k
      rw [hothers l (Ne.symm hkl)]
      linarith [hmin' l]
    by_cases hlj : l = j
    · subst l
      rw [hothers k hkj]
      linarith [hmin' k]
    rw [hothers k hkj, hothers l hlj]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · intro k
    change 59 * f k ≤ 25 * ∑ k, f k
    linarith [(hle k).trans (hmax k)]
  · change 0 < ∑ k, f k
    linarith [show 0 ≤ a i from abs_nonneg _]

end TruthMines.Results.BorsukEightDimensionalCover
