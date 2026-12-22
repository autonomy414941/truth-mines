module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Covariance

/-!
# A codimension-one estimate for ratios of transfer eigenvalues
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- A positive summable spectrum attains its maximum. -/
theorem exists_top :
    ∃ i, 0 < T.value i ∧ ∀ j, T.value j ≤ T.value i := by
  classical
  obtain ⟨k, hk⟩ := T.some_pos
  have hv : Summable T.value := by simpa only [pow_one] using T.summable 1 (by decide)
  have hs : {j | ¬ T.value j < T.value k}.Finite :=
    hv.tendsto_cofinite_zero (gt_mem_nhds hk)
  have hm (j) : j ∈ hs.toFinset ↔ T.value k ≤ T.value j := by simp
  obtain ⟨i, hi, hmax⟩ := hs.toFinset.exists_max_image T.value ⟨k, (hm k).mpr le_rfl⟩
  refine ⟨i, hk.trans_le ((hm i).mp hi), ?_⟩
  intro j
  rcases le_total (T.value k) (T.value j) with h | h
  · exact hmax j ((hm j).mpr h)
  · exact h.trans ((hm i).mp hi)

theorem norm_op_le (x : H) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j, ⟪T.basis j, x⟫_ℂ ≠ 0 → T.value j ≤ M) :
    ‖T.op x‖ ≤ M * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun j => ?_) (T.hasSum_spectral_weight (T.op x))
    ((T.hasSum_spectral_weight x).mul_left (M ^ 2))
  have he : ⟪T.basis j, T.op x⟫_ℂ = ⟪T.op (T.basis j), x⟫_ℂ := by
    simpa only [pow_one] using (T.self_pow 1 (T.basis j) x).symm
  rw [he, T.eigen, inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (T.nonneg j), mul_pow]
  by_cases hz : ⟪T.basis j, x⟫_ℂ = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.nonneg j) (h j hz) 2) (sq_nonneg _)

private theorem two_modes {i j : T.Index} (hne : i ≠ j) (a b : ℂ) :
    ‖a • T.basis i - b • T.basis j‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    T.basis.orthonormal.inner_eq_zero hne]
  simp only [norm_smul, T.basis.orthonormal.1, mul_one, mul_zero, map_zero, sub_zero]

/-- If one linear constraint contracts the transfer by a fraction of
the top eigenvalue, every other eigenvalue satisfies that bound. -/
theorem ratio_of_hyperplane {i : T.Index} (hi : 0 < T.value i)
    (htop : ∀ j, T.value j ≤ T.value i) (φ : H →ₗ[ℂ] ℂ)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (h : ∀ f, φ f = 0 → ∃ g, ‖g‖ = ‖f‖ ∧ ‖T.op f‖ ≤ b * ‖T.op g‖)
    {j : T.Index} (hne : j ≠ i) : T.value j ≤ b * T.value i := by
  have hc (x : H) (hx : φ x = 0) : ‖T.op x‖ ≤ b * T.value i * ‖x‖ := by
    obtain ⟨y, hy, he⟩ := h x hx
    have hy' := T.norm_op_le y hi.le (fun j _ => htop j)
    refine he.trans ((mul_le_mul_of_nonneg_left hy' hb).trans_eq ?_)
    rw [hy, mul_assoc]
  have hφ : φ (T.basis i) ≠ 0 := by
    intro hz
    have h₁ := hc (T.basis i) hz
    rw [T.eigen, norm_smul, Complex.norm_real, Real.norm_of_nonneg hi.le,
      T.basis.orthonormal.1 i, mul_one, mul_one] at h₁
    exact (mul_lt_of_lt_one_left hi hb').not_ge h₁
  let u := φ (T.basis i)
  let v := φ (T.basis j)
  let x := u • T.basis j - v • T.basis i
  have hz : φ x = 0 := by
    simp only [x, map_sub, map_smul, smul_eq_mul, u, v, mul_comm, sub_self]
  have he : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := T.two_modes hne _ _
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr hφ
  have hx : 0 < ‖x‖ := by
    have hh : 0 < ‖x‖ ^ 2 := he.symm ▸ (by positivity : 0 < ‖u‖^2 + ‖v‖^2)
    exact lt_of_le_of_ne (norm_nonneg _) (by intro heq; rw [← heq] at hh; simp at hh)
  apply (mul_le_mul_iff_left₀ hx).mp
  refine le_trans ?_ (hc x hz)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, he, mul_add]
  unfold x
  rw [map_sub, map_smul, map_smul, T.eigen, T.eigen, smul_smul, smul_smul, T.two_modes hne]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.nonneg _), mul_pow]
  rw [mul_comm (‖u‖ ^ 2), mul_comm (‖v‖ ^ 2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (T.nonneg _) (htop j) 2) (sq_nonneg _))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
