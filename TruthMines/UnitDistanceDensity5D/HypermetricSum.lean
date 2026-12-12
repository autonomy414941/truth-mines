import TruthMines.UnitDistanceDensity5D.HypermetricFeatures

/-!
# Summing the angular minorant

Use the Gram matrices of the unit vectors and their traceless symmetric squares.
The scalar feature completes a square around the fixed center in the table.
-/

namespace TruthMines.UnitDistanceDensity5D.Hypermetric

noncomputable section

open Finset

private def tensor (x : Space5) : EuclideanSpace ℝ (Fin 5 × Fin 5) :=
  WithLp.toLp 2 fun ij => x ij.1 * x ij.2 - if ij.1 = ij.2 then 1/5 else 0

private theorem tensor_inner {x y : Space5} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ (tensor x) (tensor y) = (inner ℝ x y)^2 - 1/5 := by
  have hx' := real_inner_self_eq_norm_sq x
  have hy' := real_inner_self_eq_norm_sq y
  rw [hx] at hx'
  rw [hy] at hy'
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ] at hx' hy'
  simp [tensor, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num at hx' hy' ⊢
  linarith only [hx', hy']

variable {ι : Type*} (P : Finset ι)

private theorem gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ι → E) (b : ι → ℝ) :
    0 ≤ ∑ i ∈ P, ∑ j ∈ P, b i*b j*inner ℝ (x i) (x j) := by
  have h := real_inner_self_nonneg (x := ∑ i ∈ P, b i • x i)
  rw [sum_inner] at h
  simpa only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm] using h

private theorem minor_sum (x : ι → Space5) (hx : ∀ i ∈ P, ‖x i‖ = 1) (v : ι → Feature) :
    2*(P.card : ℝ)*(∑ i ∈ P, (v i).u) + (∑ i ∈ P, (v i).a)^2 ≤
      ∑ i ∈ P, ∑ j ∈ P, minor (v i) (v j) (inner ℝ (x i) (x j)) := by
  have hc : 0 ≤ ∑ i ∈ P, ∑ j ∈ P,
      (v i).c*(v j).c*((5*(inner ℝ (x i) (x j))^2-1)/4) := by
    refine le_trans (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5/4)
      (gram P (fun i => tensor (x i)) (fun i => (v i).c))) (le_of_eq ?_)
    simp only [mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [tensor_inner (hx i hi) (hx j hj)]
    ring
  have hb := gram P x (fun i => (v i).b)
  simp only [minor, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  linarith only [hb, hc]

private theorem allowance_sum (hP : 0 < P.card) (v : ι → Feature) :
    2*(∑ i ∈ P, allowance (v i) P.card) + (∑ i ∈ P, minor (v i) (v i) 1) ≤
      2 + (2*(P.card : ℝ)*(∑ i ∈ P, (v i).u) + (∑ i ∈ P, (v i).a)^2) := by
  have he : 2*(∑ i ∈ P, allowance (v i) P.card) + (∑ i ∈ P, minor (v i) (v i) 1) =
      ∑ i ∈ P, ((2-center^2)/(P.card : ℝ) + 2*P.card*(v i).u + 2*center*(v i).a) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp [allowance, minor]
    ring
  rw [he, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum,
    mul_div_cancel₀ _ (show (P.card : ℝ) ≠ 0 by positivity)]
  linarith only [sq_nonneg ((∑ i ∈ P, (v i).a)-center)]

/-- The angular certificate allows any directions, repeated positive points included.
Distances use the smooth part of the normalized kernel. -/
theorem one_negative [DecidableEq ι] (hP : P.card ∈ Set.Icc 1 11)
    (X : ι → Space5) (hne : ∀ i ∈ P, X i ≠ 0) :
    2*(∑ i ∈ P, smooth ‖X i‖) < 2 +
      ∑ i ∈ P, ∑ j ∈ P, if i = j then 0 else smooth (dist (X i) (X j)) := by
  let x (i : ι) := ‖X i‖⁻¹ • X i
  have hx (i : ι) (hi : i ∈ P) : ‖x i‖ = 1 := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne i hi))]
  have he (i : ι) (hi : i ∈ P) : ‖X i‖ • x i = X i :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr (hne i hi)) _
  choose v hv using fun i => fits (norm_nonneg (X i))
  have hs := sum_lt_sum_of_nonempty (card_pos.mp hP.1) (fun i hi => (hv i).single hP (hx i hi))
  have ht := allowance_sum P hP.1 v
  have hm := minor_sum P x hx v
  have hp : (∑ i ∈ P, ∑ j ∈ P, minor (v i) (v j) (inner ℝ (x i) (x j))) ≤
      (∑ i ∈ P, minor (v i) (v i) 1) +
        ∑ i ∈ P, ∑ j ∈ P, if i = j then 0 else smooth (dist (X i) (X j)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hd : minor (v i) (v i) 1 = ∑ j ∈ P, if i = j then minor (v i) (v j) 1 else 0 := by
      simp [hi]
    rw [hd, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst j
      simp [hx i hi]
    · have h := Fits.pair (hv i) (hv j) (hx i hi) (hx j hj)
      rw [he i hi, he j hj] at h
      simpa only [hij, ↓reduceIte, zero_add] using h
  linarith only [hs, ht, hm, hp]

end

end TruthMines.UnitDistanceDensity5D.Hypermetric
