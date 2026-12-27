module

public import Scratch15.Cells
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Matrix.Order

/-! Lattice density from Gaussian Riemann sums with the full Gram matrix. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Real
open scoped MatrixOrder Matrix

namespace Projection.Thermal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {s : ℝ}

def quad (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ i, (M.toLin' x i)^2
def gau (M : Matrix ι ι ℝ) (b : ℝ) (x : ι → ℝ) := exp (-b * quad M x)

theorem quad_cont (M : Matrix ι ι ℝ) : Continuous (quad M) := by
  have hc := M.toLin'.continuous_of_finiteDimensional
  unfold quad
  fun_prop

theorem gau_cont (M : Matrix ι ι ℝ) (b : ℝ) : Continuous (gau M b) :=
  (continuous_const.mul (quad_cont M)).rexp

theorem gau_integral (h : M.det ≠ 0) (b : ℝ) :
    ∫ x, gau M b x = |M.det⁻¹| * (√(π/b))^Fintype.card ι := by
  let f (x : ι → ℝ) := ∏ i, exp (-b*(x i)^2)
  have he : gau M b = fun x => f (M.toLin' x) := by
    funext x
    rw [gau,quad,Finset.mul_sum,Real.exp_sum]
  have hc : Continuous f := by unfold f; fun_prop
  rw [he,← integral_map M.toLin'.continuous_of_finiteDimensional.aemeasurable
    hc.aestronglyMeasurable,Real.map_matrix_volume_pi_eq_smul_volume_pi h,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  unfold f
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => exp (-b*x^2)),integral_gaussian]

theorem quad_two (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    quad M x ≤ 2*(quad M y + quad M (y-x)) := by
  simp only [quad,map_sub,Pi.sub_apply]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (2*M.toLin' y i-M.toLin' x i)]

def sampled (M : Matrix ι ι ℝ) (s : ℝ) (x : ι → ℝ) := gau M π (round s x)

theorem sampled_meas (M : Matrix ι ι ℝ) (s : ℝ) :
    AEStronglyMeasurable (sampled M s) volume :=
  ((gau_cont M π).measurable.comp (measurable_round s)).aestronglyMeasurable

theorem majorant (h : M.det ≠ 0) :
    ∃ B : (ι → ℝ) → ℝ, Integrable B ∧
      ∀ s : ℝ, 1 ≤ s → ∀ x, ‖sampled M s x‖ ≤ B x := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ι → ℝ) 1).bddAbove_image (quad_cont M).continuousOn
  have hi : Integrable (gau M (π/2)) :=
    Integrable.of_integral_ne_zero (by rw [gau_integral h]; positivity)
  refine ⟨_,hi.const_mul (exp (π*C)),?_⟩
  intro s hs x
  have hx := (round_bound (zero_lt_one.trans_le hs) x).trans (inv_le_one_of_one_le₀ hs)
  have hy : quad M (round s x - x) ≤ C := hC ⟨_,by simpa using hx,rfl⟩
  rw [sampled, gau, gau, Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,Real.exp_le_exp]
  have h1 := quad_two M x (round s x)
  nlinarith [mul_le_mul_of_nonneg_left h1 pi_pos.le, mul_le_mul_of_nonneg_left hy pi_pos.le]

theorem sampled_int (h : M.det ≠ 0) (hs : 1 ≤ s) : Integrable (sampled M s) := by
  obtain ⟨B,hB,hx⟩ := majorant h
  exact hB.mono' (sampled_meas M s) (Eventually.of_forall (hx s hs))

theorem sampled_limit (h : M.det ≠ 0) :
    Tendsto (fun s : ℝ => ∫ x, sampled M s x) atTop (𝓝 |M.det⁻¹|) := by
  obtain ⟨B,hB,hx⟩ := majorant h
  have he : ∫ x, gau M π x = |M.det⁻¹| := by
    simp [gau_integral h, pi_pos.ne']
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall (sampled_meas M)) ?_ hB ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    exact Eventually.of_forall (hx s hs)
  filter_upwards with x
  exact (gau_cont M π).continuousAt.tendsto.comp (round_tendsto x)

end Projection.Thermal
