module

public import TruthMines.Results.OptimalMatrixOrbitDimension.ZeroSumDistances

/-! # Summing pairwise radial tests extracts motion of the centroid -/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def meanPoint (v : ι → H) : H :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, v i

theorem sum_centered (v : ι → H) : ∑ i, (v i - meanPoint v) = 0 := by
  classical
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_sub_distrib, meanPoint,← Nat.cast_smul_eq_nsmul ℝ, smul_smul,hn]

/-- This cancellation removes cross terms without differentiating the map.
The input involves differences of radial squared sizes, not an unsupported
claim that all individual shell points move orthogonally. -/
theorem center_motion_inner (v z : ι → H) (c : H) (i : ι) {A B : ℝ}
    (hv : ∑ j, v j = 0) (hz : ∑ j, z j = 0)
    (hp : ∀ j, |⟪(2:ℝ) • c+v i+v j,z i-z j⟫_ℝ| ≤ A)
    (hq : ∀ j, |⟪v i,z i⟫_ℝ-⟪v j,z j⟫_ℝ| ≤ B) :
    2*|⟪c,z i⟫_ℝ| ≤ A+B := by
  classical
  let p (j : ι) := ⟪(2:ℝ) • c+v i+v j,z i-z j⟫_ℝ
  let q (j : ι) := ⟪v i,z i⟫_ℝ-⟪v j,z j⟫_ℝ
  have id (j : ι) : p j-q j =
      2*⟪c,z i⟫_ℝ - 2*⟪c,z j⟫_ℝ - ⟪v i,z j⟫_ℝ + ⟪v j,z i⟫_ℝ := by
    simp only [p,q,inner_add_left,inner_sub_right,real_inner_smul_left]; ring
  have hs : ∑ j, (p j-q j) = (Fintype.card ι : ℝ)*(2*⟪c,z i⟫_ℝ) := by
    simp only [id,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← inner_sum,← sum_inner,hv,hz,inner_zero_right,inner_zero_left,mul_zero,
      sub_zero,add_zero,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right]; ring
  have hs' : |∑ j, (p j-q j)| ≤ (Fintype.card ι : ℝ)*(A+B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j, |p j-q j| ≤ ∑ _j : ι, (A+B) := Finset.sum_le_sum (fun j _ =>
        (abs_sub (p j) (q j)).trans (add_le_add (hp j) (hq j)))
      _ = _ := by simp [mul_add]
  rw [hs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs'
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card ι)).mp hs'

/-- Two polarization identities compare radial products at different vertices
from their centered squared lengths at the two ends of the radial step. -/
theorem centered_products_close (x y x' y' : H) {E C : ℝ}
    (hxx : |‖x‖^2-‖y‖^2| ≤ E) (hyy : |‖x'‖^2-‖y'‖^2| ≤ E)
    (hx : ‖x-x'‖^2 ≤ C) (hy : ‖y-y'‖^2 ≤ C) :
    |⟪x-x',x⟫_ℝ-⟪y-y',y⟫_ℝ| ≤ E+C := by
  rw [inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm x x',real_inner_comm y y']
  have hx0 := sq_nonneg ‖x-x'‖
  have hy0 := sq_nonneg ‖y-y'‖
  rw [norm_sub_sq_real] at hx0 hx
  rw [norm_sub_sq_real] at hy0 hy
  refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith [(abs_le.mp hxx).1,(abs_le.mp hxx).2,(abs_le.mp hyy).1,(abs_le.mp hyy).2]

end TruthMines.Results.OptimalMatrixOrbitDimension
