module

public import TruthMines.Results.NegativeSimplex.Dual
public import TruthMines.Results.NegativeSimplex.Lower

/-!
# A Gaussian transport test on slices normal to a fixed direction
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

open Quantization

theorem exp_average {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hi : Integrable (fun x => exp (f x)) μ) :
    exp (∫ x, f x ∂μ) ≤ ∫ x, exp (f x) ∂μ := by
  let b := ∫ x, f x ∂μ
  have hh (x : α) : exp b * (f x + (1-b)) ≤ exp (f x) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos b).le)
      (le_of_eq (show exp b * exp (f x - b) = _ by rw [← exp_add]; congr 1; ring))
    linarith [add_one_le_exp (f x-b)]
  have he := integral_mono ((hf.fun_add (integrable_const (1-b))).const_mul (exp b)) hi hh
  rw [integral_const_mul, integral_add hf (integrable_const _),
    integral_const, probReal_univ, one_smul, show (∫ x, f x ∂μ) + (1-b) = 1 by unfold b; ring,
    mul_one] at he
  exact he

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
private theorem unit_exp {f : E → ℝ} {C : ℝ} (hc : Continuous f) (hf : ∀ x, f x ≤ C) :
    UnitWeight (fun x => exp ((f x-C)/4)) :=
  ⟨by fun_prop, fun _ => exp_pos _, fun x => exp_le_one_iff.mpr (by linarith [hf x])⟩

private theorem marginal_test {C : ℝ} {f g : E → ℝ}
    (hC : 0 ≤ C) (hf : Continuous f) (hfu : ∀ x, f x ≤ C) (hfi : Integrable f γ)
    (hg : Continuous g) (hgu : ∀ x, g x ≤ C)
    (h : ∀ x y, f x + g y ≤ ‖x-y‖^2) :
    let w := fun y => exp (((∫ x, f x ∂γ) + g y)/4)
    Integrable w γ ∧ (∫ y, w y ∂γ) ≤ 1 := by
  intro w
  have hx := unit_exp hf hfu
  have hy := unit_exp hg hgu
  have hh : UnitWeight (fun _ : E => exp (-C/4)) := by
    exact ⟨continuous_const, fun _ => exp_pos _, fun _ => exp_le_one_iff.mpr (by linarith)⟩
  have hm := (gaussian_marginal (P := False) (a := 1/2) (b := 1/2) (by norm_num)
    (by norm_num) (by norm_num) hx hy hh (by
      intro x y
      simp only [Bound, log_exp]
      constructor
      · linarith [h x y]
      · simp)).1
  rw [integral_const, probReal_univ, one_smul, log_exp] at hm
  have hj := exp_average ((hfi.sub' (integrable_const C)).div_const 4) hx.integ
  rw [integral_div, integral_sub hfi (integrable_const _), integral_const,
    probReal_univ, one_smul, ← le_log_iff_exp_le hx.mean_pos] at hj
  have he : w = fun y => exp (((∫ x, f x ∂γ)+C)/4) * exp ((g y-C)/4) := by
    ext y
    rw [← exp_add]
    unfold w
    congr 1
    ring
  rw [he]
  refine ⟨hy.integ.const_mul _, ?_⟩
  rw [integral_const_mul, ← log_le_log_iff (mul_pos (exp_pos _) hy.mean_pos) one_pos,
    log_mul (exp_pos _).ne' hy.mean_pos.ne', log_exp, log_one]
  linarith

def slice (v : E) (u : ℝ) (x : E) := x + (u - ⟪v,x⟫) • v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slice_coord {v : E} (hv : ‖v‖ = 1) (u : ℝ) (x : E) :
    ⟪v,slice v u x⟫ = u := by
  rw [slice, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

theorem slice_test {C : ℝ} {f g : E → ℝ} (hC : 0 ≤ C)
    (hf : Potential f C) (hg : Potential g C) {v : E} (hv : ‖v‖ = 1)
    (m u : ℝ) (h : ∀ x y, f x + g y ≤ ‖y-x-m • v‖^2) :
    let w := fun y => exp (((∫ x, f x ∂γ) - (1+(u-m)^2) + g (slice v u y))/4)
    Integrable w γ ∧ (∫ y, w y ∂γ) ≤ 1 := by
  let r (x : E) := (⟪v,x⟫ - (u-m))^2
  have hi : Integrable r γ :=
    (show MemLp (fun x => ⟪v,x⟫ - (u-m)) 2 γ from
      (projection_lp v (by norm_num)).sub (memLp_const _)).integrable_sq
  have he : (∫ x, r x ∂γ) = 1+(u-m)^2 := by
    have hu := (projection_int v).const_mul (2*(u-m))
    have hr (x : E) : r x = ⟪v,x⟫ * ⟪v,x⟫ - (2*(u-m))*⟪v,x⟫ + (u-m)^2 := by
      unfold r; ring
    simp_rw [hr]
    rw [integral_add ((pair_int v v).sub' hu) (integrable_const _),
      integral_sub (pair_int v v) hu, pair_mean, real_inner_self_eq_norm_sq, hv,
      integral_const_mul, projection_mean]
    simp
  have hs (x y : E) : f x - r x + g (slice v u y) ≤ ‖x-y‖^2 := by
    have hh := h x (slice v u y)
    rw [slice, show y + (u-⟪v,y⟫) • v - x - m • v =
        (y-x) + (u-⟪v,y⟫-m) • v by rw [sub_smul (u-⟪v,y⟫) m]; abel,
      norm_add_sq_real, norm_sub_rev y x, real_inner_smul_right, norm_smul, norm_eq_abs,
      mul_pow, sq_abs, hv, real_inner_comm _ (y-x), inner_sub_right] at hh
    unfold r slice
    linarith [sq_nonneg (⟪v,x⟫ - ⟪v,y⟫)]
  have ht := marginal_test hC (f := fun x => f x - r x) (g := fun y => g (slice v u y))
    (hf.cont.sub (by unfold r; fun_prop))
    (fun x => (sub_le_self _ (sq_nonneg _)).trans (abs_le.mp (hf.bound x)).2)
    (hf.int.sub' hi) (hg.cont.comp (by unfold slice; fun_prop))
    (fun y => (abs_le.mp (hg.bound _)).2) hs
  rw [integral_sub hf.int hi, he] at ht
  exact ht

theorem normal_laplace (t : ℝ) : (∫ x, exp (t*x) ∂normal) = exp (t^2/2) := by
  have he : HasLaw id normal normal := ⟨by fun_prop, Measure.map_id⟩
  simpa [mgf] using mgf_gaussianReal he t

theorem slice_preserving {v : E} (hv : ‖v‖ = 1) :
    MeasurePreserving (fun z : ℝ × E => slice v z.1 z.2) (normal.prod γ) γ := by
  refine ⟨by unfold slice; fun_prop, Eq.symm (laplace_ext laplace_int ?_)⟩
  intro u
  let w := ⟪v,u⟫ • v
  have he (z : ℝ × E) : exp ⟪slice v z.1 z.2,u⟫ =
      exp (⟪v,u⟫ * z.1) * exp ⟪z.2,u-w⟫ := by
    rw [← Real.exp_add, slice, inner_add_left, real_inner_smul_left, inner_sub_right,
      show w = ⟪v,u⟫ • v from rfl, real_inner_smul_right, real_inner_comm v z.2]
    ring_nf
  rw [integral_map (by unfold slice; fun_prop) (by fun_prop)]
  simp_rw [he]
  rw [integral_prod_mul (fun x => exp (⟪v,u⟫ * x)) (fun y => exp ⟪y,u-w⟫),
    normal_laplace, std_laplace, std_laplace, ← exp_add, norm_sub_sq_real,
    real_inner_comm w u, show w = ⟪v,u⟫ • v from rfl, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, hv, mul_one, sq_abs]
  ring_nf
