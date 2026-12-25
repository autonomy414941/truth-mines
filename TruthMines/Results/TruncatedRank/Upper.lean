module

public import TruthMines.Results.TruncatedRank.Lower

/-! Truncated linear weights give the matching necessary inequalities. -/

@[expose] public section


open Finset Module

namespace TruthMines.Results.TruncatedRank
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {D : ℕ} {α : I → ℝ} {t : ℝ}

private def ramp (l j : ℕ) : ℝ := ((l - j : ℕ) : ℝ)

private theorem ramp_sum (D l : ℕ) :
    2 * ∑ j : Ix D, ramp l j.val ≤ (l : ℝ) * (l + 1 : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range]
  have hl : ∑ j ∈ range (D+1), ramp l j ≤ ∑ j ∈ range (D+l+1), ramp l j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => Nat.cast_nonneg _
  have he : ∑ j ∈ range (l+1), ramp l j = ∑ j ∈ range (D+l+1), ramp l j := by
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    have h : l ≤ j := by rw [mem_range] at hj; omega
    simp [ramp,Nat.sub_eq_zero_of_le h]
  rw [← he] at hl
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  have href := sum_range_reflect (fun j => (j : ℝ)) (l+1)
  rw [Nat.add_sub_cancel] at href
  change 2 * ∑ j ∈ range (l+1), ((l-j : ℕ) : ℝ) = _
  rw [href]
  have hid := sum_range_id_mul_two (l+1)
  rw [Nat.add_sub_cancel] at hid
  rw [mul_comm,mul_comm (l : ℝ)]
  rw [← Nat.cast_sum]
  exact_mod_cast hid

omit [DecidableEq I] in
private theorem ramp_covers (l a : I → ℕ) (ha : ∑ i, a i = D) :
    (∑ i, (l i : ℝ)) - D ≤ ∑ i, ramp (l i) (a i) := by
  rw [← ha,Nat.cast_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [sub_le_iff_le_add]
  unfold ramp
  exact_mod_cast (show l i ≤ l i - a i + a i by omega)

private theorem necessary (K : Type) [Field K] (hα : ∀ i, 0 ≤ α i)
    (ht : 0 ≤ t) (h : t ≤ stableRank K D α) (l : I → ℕ) :
    2*t*((∑ i, (l i : ℝ)) - D) ≤ ∑ i, α i * l i * (l i + 1 : ℝ) := by
  let z := (∑ i, (l i : ℝ)) - D
  by_cases hz : 0 < z
  · let w (i : I) (j : Ix D) := ramp (l i) j.val / z
    have collect {J : Type} [Fintype J] (f : J → ℝ) :
        (∑ j, f j / z) = (∑ j, f j) / z := by simp only [div_eq_mul_inv,sum_mul]
    have hc : Cover (fun _ => Pi.basisFun K (Ix D)) w := by
      refine ⟨fun i j => div_nonneg (Nat.cast_nonneg _) hz.le,fun a ha => ?_⟩
      have he := (mem_plane a).mp ((standard_nonzero K a).mp ha)
      unfold w
      rw [collect,le_div_iff₀ hz,one_mul]
      exact ramp_covers l (fun i => (a i).val) he
    have hb : t ≤ ∑ i, α i * ∑ j, w i j :=
      h.trans (csInf_le (costs_bounded K D hα) ⟨_,w,hc,rfl⟩)
    simp only [w,collect,← mul_div_assoc] at hb
    rw [le_div_iff₀ hz] at hb
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm,mul_assoc (α i)]
    exact mul_le_mul_of_nonneg_left (ramp_sum D (l i)) (hα i)
  · refine (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ht)
      (le_of_not_gt hz)).trans ?_
    exact sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hα i) (Nat.cast_nonneg _)) (by positivity)

/-- All weights are allowed to be unequal. The singleton inequalities
and the family of integer threshold inequalities characterize the rank. -/
theorem weighted_rank_iff_proof (K : Type) [Field K] (hm : 2 ≤ Fintype.card I)
    (hα : ∀ i, 0 ≤ α i) (ht : 0 ≤ t) :
    t ≤ stableRank K D α ↔ Threshold D α t := by
  refine ⟨fun h => ⟨?_,fun l _ => necessary K hα ht h l⟩,lower K hm hα ht⟩
  exact fun i => h.trans (csInf_le (costs_bounded K D hα) (one_leg K D α i))

end
end TruthMines.Results.TruncatedRank
