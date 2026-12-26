module

public import TruthMines.Results.ReciprocalIsotropy.Forces

/-!
# A uniform relative error bound

Cauchy–Schwarz on the incidence sums would overcount each diagonal
term once per plane through a normal. Orthogonality to that normal
removes the diagonal *before* estimating, so the bound has no factor
depending on the number of planes.
-/

@[expose] public section

open Finset Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Arrangement ι E) (Q : ι → ι → ℝ)

lemma force_orthogonal (B : Finset ι) (i : ι) : ⟪A.v i, A.force Q B i⟫ = 0 := by
  simp [force, inner_sum, real_inner_smul_right, A.dual_left]

variable [DecidableEq ι]

private def cross (x : E) (i j : ι) :=
  if i = j then 0 else (A.w i * A.eta i x ^ 2) * (A.w j * A.eta j x ^ 2)

private lemma cross_nonneg (x : E) (i j : ι) : 0 ≤ A.cross x i j := by
  have := A.pos i
  have := A.pos j
  unfold cross
  split <;> positivity

private lemma force_component (B : Finset ι) (x : E) (i : ι) :
    (A.w i * (A.eta i x * ⟪A.part B x, A.force Q B i⟫)) ^ 2 ≤
      A.w i * ‖A.force Q B i‖ ^ 2 * (A.weight B * ∑ j ∈ B, A.cross x i j) := by
  let y := A.force Q B i
  let c := A.w i * ‖y‖ ^ 2
  have hc : 0 ≤ c := mul_nonneg (A.pos i).le (sq_nonneg _)
  let r j := A.w i * (A.eta i x * (A.w j * A.eta j x * ⟪A.v j,y⟫))
  have he (j : ι) (_ : j ∈ B) : r j ^ 2 ≤ A.w j * (c * A.cross x i j) := by
    by_cases h : i = j
    · subst j
      simp [r, y, cross, A.force_orthogonal]
    have hb : ⟪A.v j,y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
      have ht := abs_real_inner_le_norm (A.v j) y
      rw [A.unit, one_mul] at ht
      exact sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
    simp only [r, cross, h, ↓reduceIte, c]
    convert mul_le_mul_of_nonneg_left hb
      (sq_nonneg (A.w i * A.eta i x * (A.w j * A.eta j x))) using 1 <;> ring
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul B (fun j _ => (A.pos j).le)
    (fun j _ => mul_nonneg hc (A.cross_nonneg x i j)) he
  simp only [← mul_sum] at h
  rw [mul_left_comm _ c] at h
  simp only [part, sum_inner, real_inner_smul_left, mul_sum]
  simpa only [r, c, weight, y, mul_sum] using h

private lemma force_flat (B : Finset ι) (x : E) :
    (∑ i ∈ B, A.w i * (A.eta i x * ⟪A.part B x,A.force Q B i⟫)) ^ 2 ≤
      A.energy Q B * (A.weight B * ∑ i ∈ B, ∑ j ∈ B, A.cross x i j) := by
  rw [mul_sum]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul B
    (fun i _ => mul_nonneg (A.pos i).le (sq_nonneg _))
    (fun i _ => mul_nonneg (sum_nonneg fun k _ => (A.pos k).le)
      (sum_nonneg fun j _ => A.cross_nonneg x i j)) (fun i _ => A.force_component Q B x i)

variable [FiniteDimensional ℝ E] {Q}

omit [DecidableEq ι] in
theorem interaction_le (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0)
    {x : E} (hx : A.Regular x) :
    |A.interaction Q x| ≤ 2 * √(A.defect Q) * (∑ i, A.w i * A.eta i x ^ 2) := by
  classical
  let r := fun B => (2 * ∑ i ∈ B, A.w i * (A.eta i x * ⟪A.part B x,A.force Q B i⟫)) /
    A.weight B
  have he (B : Finset ι) (hB : B ∈ A.flats) :
      r B ^ 2 ≤ A.energy Q B / A.weight B * (4 * ∑ i ∈ B, ∑ j ∈ B, A.cross x i j) := by
    have hm := A.weight_pos hB
    unfold r
    field_simp
    have hf := A.force_flat Q B x
    simp only [← mul_assoc] at hf
    linarith only [hf]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul A.flats
    (fun _ hB => div_nonneg (A.energy_nonneg Q _) (A.weight_pos hB).le)
    (fun B _ => mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => A.cross_nonneg x i j)) he
  rw [← mul_sum, A.sum_flats _ (fun i => by simp [cross])] at h
  have hb : (∑ i, ∑ j, A.cross x i j) ≤ (∑ i, A.w i * A.eta i x ^ 2) ^ 2 := by
    rw [sq, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := A.pos i
    have := A.pos j
    unfold cross
    split
    · positivity
    · exact le_rfl
  have hn := A.defect_nonneg Q
  have ht := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0 : ℝ) ≤ 4)) hn)
  have hp : 0 ≤ ∑ i, A.w i * A.eta i x ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (A.pos i).le (sq_nonneg _)
  rw [A.interaction_eq hs hd hx]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hn]
  exact ht.trans_eq (by unfold defect; ring)

end TruthMines.ReciprocalIsotropy.Arrangement
