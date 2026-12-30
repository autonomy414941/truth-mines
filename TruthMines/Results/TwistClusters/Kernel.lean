module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Riesz
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Inversion
public import TruthMines.Results.TwistClusters.Vector
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im intWeight intWeight_integrable intBound intBound_nonneg)

open Complex Finset MeasureTheory
open scoped Classical

/-! # Uniform integration of the averaged kernel in Euclidean norm -/

open TruthMines.Core.NumberTheory.Analytic

namespace Smooth

variable {ι : Type*} {α ρ B : ℝ} {r k : ℕ} {s : ℂ} {S : Finset ι}

private theorem pole (ha : 0 < α) (y : ℝ) :
    2*α / ‖line (-α) y‖ / ‖line (-α) y‖ ≤ 8/α * intWeight (α⁻¹*y) := by
  have h0 := abs_re_le_norm (line (-α) y)
  rw [line_re,abs_neg,abs_of_pos ha] at h0
  have h1 := abs_im_le_norm (line (-α) y)
  rw [line_im] at h1
  have h2 : α * (1+|α⁻¹*y|) ≤ 2*‖line (-α) y‖ := by
    rw [abs_mul,abs_inv,abs_of_pos ha,mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ ha.ne']
    linarith
  have hp := ha.trans_le h0
  have hh := pow_le_pow_left₀ (by positivity) h2 2
  rw [inv_mul_eq_div] at hh
  unfold intWeight
  field_simp
  nlinarith

private theorem kernel_bound (ha : 0 < α) (ha' : α ≤ 7/8) (hk : r ≤ k)
    (hB : 0 ≤ B) {f : ι → ℂ → ℂ}
    (h : ∀ y : ℝ, ‖vec S (fun i => f i (s+line (-α) y))‖ ≤ B * (1+|y|)^r)
    (y : ℝ) :
    ‖vec S (fun i => error (f i) k s ρ α y)‖ ≤
      (8 * rieszBound k * Real.exp (-ρ*α) * B) / α * intWeight (α⁻¹*y) := by
  let z := line (-α) y
  have hd := riesz_decay hk (show -7/8 ≤ z.re by unfold z; rw [line_re];linarith)
  rw [show z.im = y from line_im _ _] at hd
  have he : vec S (fun i => error (f i) k s ρ α y) =
      (avg ρ α z * rieszMellinKernel k z) • vec S (fun i => f i (s+line (-α) y)) := by
    ext i : 1
    change avg ρ α z * (f i (s+z) * rieszMellinKernel k z) =
      (avg ρ α z * rieszMellinKernel k z) * f i (s+z)
    ring
  have hz : 0 < ‖z‖ := lt_of_lt_of_le ha (by simpa [z,abs_of_pos ha] using abs_re_le_norm z)
  have hp := rieszBound_pos k
  rw [he,norm_smul,norm_mul,rieszMellinKernel_eq,norm_div]
  refine (mul_le_mul (mul_le_mul (avg_bound ρ ha (show z.re = -α from line_re _ _))
    (div_le_div_of_nonneg_right hd hz.le) (by positivity) (by positivity)) (h y)
    (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (2*α / ‖z‖ / ‖z‖) * (rieszBound k * Real.exp (-ρ*α) * B) := by
      field_simp
    _ ≤ (8/α * intWeight (α⁻¹*y)) * (rieszBound k * Real.exp (-ρ*α) * B) :=
      mul_le_mul_of_nonneg_right (pole ha y) (by positivity)
    _ = _ := by ring

def constant (k : ℕ) := intBound * (8 * rieszBound k)

theorem constant_nonneg (k : ℕ) : 0 ≤ constant k :=
  mul_nonneg intBound_nonneg (mul_nonneg (by norm_num) (rieszBound_pos _).le)

theorem mean_error (ha : 0 < α) (ha' : α ≤ 7/8) (hk : r ≤ k)
    (hB : 0 ≤ B) {f : ι → ℂ → ℂ}
    (hi : ∀ i ∈ S, Integrable (error (f i) k s ρ α))
    (h : ∀ y : ℝ, ‖vec S (fun i => f i (s+line (-α) y))‖ ≤ B * (1+|y|)^r) :
    ‖vec S (fun i => (2 * (Real.pi:ℂ))⁻¹ * ∫ y, error (f i) k s ρ α y)‖ ≤
      constant k * Real.exp (-ρ*α) * B := by
  let g (y : ℝ) (i : ι) := error (f i) k s ρ α y
  have hint : Integrable (fun y => vec S (g y)) :=
    integrable_piLp_iff.mpr fun i => hi i i.property
  rw [vec_smul,vec_integral hint,norm_smul,norm_inv,norm_mul,norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hw := (integrable_comp_mul_left_iff intWeight (inv_ne_zero ha.ne')).mpr intWeight_integrable
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (hw.const_mul _) (Filter.Eventually.of_forall
      (kernel_bound (ρ := ρ) ha ha' hk hB h))) (by positivity)).trans ?_
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left,abs_of_pos ha,smul_eq_mul]
  unfold constant intBound
  exact le_of_eq (by field_simp)

end Smooth

end TruthMines.Results.TwistClusters
