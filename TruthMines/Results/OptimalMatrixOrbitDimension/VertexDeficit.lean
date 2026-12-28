module

public import TruthMines.Results.OptimalMatrixOrbitDimension.BasisCenters

/-! # The shell center is separated from the cone vertex -/

@[expose] public section

open scoped BigOperators InnerProductSpace
namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} [NeZero n] {F : RowSpace 𝕜 n → Coordinates m}

omit [NeZero n] in
private theorem radial_vertex_sq {e : ℝ} (h : RowBounds F e) (he : 0≤e) (he' : e≤1)
    (x : RowSpace 𝕜 n) (hx : ‖x‖=1) : (1:ℝ)/2-3*e≤‖F x-F 0‖^2 := by
  have hu : ‖F x-F 0‖≤1 := by simpa [hx] using h.upper x 0
  have hl := h.orthogonal x 0 (by simp)
  simp only [hx,norm_zero,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,Real.sqrt_one] at hl
  have hs := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (by positivity)).mpr hl
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)] at hs
  let a := ‖F x-F 0‖
  have ha : a^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hu
  have hc : 0 ≤ 2*e+e^2 := by positivity
  have he2 : e^2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  change 1^2 ≤ 2*(1+e)^2*a^2 at hs
  change _ ≤ a^2
  nlinarith only [hs,he2,mul_le_mul_of_nonneg_left ha hc]

theorem RowBounds.vertex_deficit {t : ℝ} (h : RowBounds F ((t^6)^3)) (ht : 0<t)
    (ht6 : t^6≤1/16) (b : RowBasis 𝕜 n) :
    (1:ℝ)/2 - (n:ℝ)*(3*(t^6)^3+64*t^6) ≤ (n:ℝ)*‖F 0-basisCenter F b 1‖^2 := by
  classical
  let Y := fun i => atRadius F 1 (b i)
  let N : ℝ := n
  have he : (t^6)^3≤1 := by
    have h1 : t^6 ≤ 1 := by linarith
    exact (pow_le_one₀ (pow_nonneg ht.le 6) h1)
  have h1 (i : Fin n) : (1:ℝ)/2-3*(t^6)^3≤‖F 0-Y i‖^2 := by
    have hf := radial_vertex_sq h (by positivity) he (b i) (b.orthonormal.norm_eq_one i)
    simpa [Y,atRadius,norm_sub_rev] using hf
  have hlow := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h1 i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlow
  rw [sum_sq_from_center] at hlow
  have hvar := simplex_total_variance Y (h.basis_squares ht ht6 (s:=1) (by norm_num) b)
  rw [Fintype.card_fin] at hlow hvar
  change _ ≤ (n:ℝ)*‖F 0-meanPoint Y‖^2 + _ at hlow
  change _ ≤ (n:ℝ)*‖F 0-meanPoint Y‖^2
  nlinarith only [hlow,hvar]

end TruthMines.Results.OptimalMatrixOrbitDimension
