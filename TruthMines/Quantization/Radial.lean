module

public import TruthMines.Quantization.Simplex

/-!
# Gaussian price of a shared label and the optimal radius
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem peak_affine (y : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    peak (fun i => a*y i - b) = a * peak y - b := by
  obtain ⟨i, hi⟩ := peak_attains y
  obtain ⟨j, hj⟩ := peak_attains (fun k => a*y k-b)
  apply le_antisymm
  · rw [hj]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (peak_ge y j) ha) le_rfl
  · rw [hi]
    exact peak_ge (fun k => a*y k-b) i

local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

/-- Expected maximum of independent standard normal variables. -/
def price (ι : Type*) [Fintype ι] [Nonempty ι] :=
  ∫ x : EuclideanSpace ℝ ι, peak (fun i => x i) ∂stdGaussian (EuclideanSpace ℝ ι)

theorem coords_int : Integrable (fun x : V => peak (fun i => x i)) γ := by
  have H := peak_int 0 (EuclideanSpace.basisFun ι ℝ)
  refine H.congr (ae_of_all _ fun x => ?_)
  apply congrArg peak
  ext i
  simp [score, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem price_pos [Nontrivial ι] : 0 < price ι := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let e := EuclideanSpace.basisFun ι ℝ
  have he (k : ι) (x : V) : ⟪e k,x⟫ = x k := by
    simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  by_contra! h
  have ha (k : ι) : ∀ᵐ x : V ∂γ, peak (fun l => x l) = x k := by
    have H (x : V) : 0 ≤ peak (fun l => x l) - ⟪e k,x⟫ := by
      rw [he]
      exact sub_nonneg.mpr (peak_ge _ _)
    have hi : Integrable (fun x : V => ⟪e k,x⟫) γ := IsGaussian.integrable_dual _ (innerSL ℝ (e k))
    have hz : (∫ x, ⟪e k,x⟫ ∂γ) = 0 := integral_strongDual_stdGaussian (innerSL ℝ (e k))
    have h0 : (∫ x : V, peak (fun l => x l) - ⟪e k,x⟫ ∂γ) = 0 := by
      apply le_antisymm _ (integral_nonneg H)
      rw [integral_sub coords_int hi, hz, sub_zero]
      exact h
    have hh := (integral_eq_zero_iff_of_nonneg H (coords_int.sub hi)).mp h0
    filter_upwards [hh] with x hx
    simpa [he, sub_eq_zero] using hx
  have hz : (∫ x, ⟪e i-e j,x⟫^2 ∂γ) = 0 := by
    rw [← integral_zero V ℝ (μ := γ)]
    apply integral_congr_ae
    filter_upwards [ha i, ha j] with x hi hj
    simp [inner_sub_left, he, ← hi, ← hj]
  rw [square_mean, norm_sub_sq_real, e.orthonormal.inner_eq_zero hij,
    e.norm_eq_one, e.norm_eq_one] at hz
  norm_num at hz

def radiusFactor (ι : Type*) [Fintype ι] [Nonempty ι] := price ι / shape ι

def optimum (ι : Type*) [Fintype ι] [Nonempty ι] := price ι ^ 2 / (2 * shape ι)

theorem radial {a : ℝ} (ha : 0 ≤ a) :
    value (fun i : ι => a • vertex i) = a * price ι - a^2 * shape ι / 2 := by
  have he (x : V) : peak (score 1 (fun i : ι => a • vertex i) x) =
      a * peak (fun i => x i) - (a*⟪bary ι,x⟫+a^2*shape ι/2) := by
    rw [← peak_affine _ ha]
    apply congrArg peak
    ext i
    rw [score, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      vertex_sq, vertex, inner_sub_left]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    ring
  have hi : Integrable (fun x : V => ⟪bary ι,x⟫) γ :=
    IsGaussian.integrable_dual _ (innerSL ℝ (bary ι))
  have hz : (∫ x, ⟪bary ι,x⟫ ∂γ) = 0 := integral_strongDual_stdGaussian (innerSL ℝ (bary ι))
  unfold value
  simp_rw [he]
  rw [integral_sub (coords_int.const_mul _) ((hi.const_mul a).fun_add (integrable_const _)),
    integral_add (hi.const_mul a) (integrable_const _), integral_const_mul, integral_const_mul, hz]
  simp [price]

omit [DecidableEq ι] in
theorem radial_le [Nontrivial ι] (a : ℝ) :
    a * price ι - a^2 * shape ι / 2 ≤ optimum ι := by
  have hp : 0 < shape ι := shape_pos
  rw [optimum, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a*shape ι-price ι)]

theorem radius_pos [Nontrivial ι] : 0 < radiusFactor ι := div_pos price_pos shape_pos

theorem radial_max [Nontrivial ι] :
    value (fun i : ι => radiusFactor ι • vertex i) = optimum ι := by
  have hp : 0 < shape ι := shape_pos
  rw [radial radius_pos.le, optimum, radiusFactor]
  field_simp
  ring

end TruthMines.Quantization
