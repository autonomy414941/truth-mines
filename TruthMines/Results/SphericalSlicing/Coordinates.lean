module

public import TruthMines.Results.SphericalSlicing.Sheets
public import TruthMines.Results.SphericalSlicing.AngularTest

/-!
# Two coordinates of a projected layer

The first axis points towards the projection of the pole. Along it
the Gaussian has standard deviation equal to the distance of the pole
from the plane. The second coordinate is unaffected by the translation.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

def away (p : E × E) (x : E) := x - lift p (raw p x)

lemma away_sq {p : E × E} (hp : Good p) (x : E) :
    ‖away p x‖^2 = ‖x‖^2 - ‖raw p x‖^2 := by
  rw [away, norm_sub_sq_real, norm_lift hp, inner_lift, real_inner_self_eq_norm_sq]
  ring

lemma raw_bound {p : E × E} (hp : Good p) (a : S) : ‖raw p a‖ ≤ 1 := by
  have H := sq_nonneg ‖away p a‖
  rw [away_sq hp, show ‖(a:E)‖ = 1 by simp] at H
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

lemma axes_recover {e : ℂ} (he : ‖e‖ = 1) (w : ℂ) :
    axes e ⟪w,e⟫ ⟪w,e*Complex.I⟫ = w := by
  have H := Complex.normSq_eq_norm_sq e
  rw [Complex.normSq_apply, he, one_pow] at H
  apply Complex.ext <;>
    simp only [axes, Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im,
      smul_eq_mul, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im]
  · linarith only [congrArg (w.re * ·) H]
  · linarith only [congrArg (w.im * ·) H]

lemma axis_exists (w : ℂ) : ∃ e : ℂ, ‖e‖ = 1 ∧ w = ‖w‖ • e := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  exact ⟨η w, NormedSpace.norm_normalize hw, (NormedSpace.norm_smul_normalize w).symm⟩

private lemma coordinate (a : S) (p : E × E) (x : E) (t : ℝ) (e : ℂ) :
    ⟪raw p (sheet a t x),e⟫ = t * ⟪raw p a,e⟫ + ⟪flat a (lift p e),x⟫ := by
  rw [← inner_lift, sheet, inner_add_left, real_inner_smul_left, ← inner_lift,
    flat, flat, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm x (lift p e)]
  ring

theorem coordinates {p : E × E} (hp : Good p) (a : S) :
    ∃ (e : ℂ) (u v : E), ‖e‖ = 1 ∧ ‖u‖ = ‖away p a‖ ∧ ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 ∧
      ∀ (t : ℝ) (x : E), raw p (sheet a t x) =
        axes e (t*‖raw p a‖ + ⟪u,x⟫) ⟪v,x⟫ := by
  obtain ⟨e,he,heq⟩ := axis_exists (raw p a)
  have he1 : ⟪raw p a,e⟫ = ‖raw p a‖ := by
    conv_lhs => lhs; rw [heq]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have he2 : ⟪raw p a,e*Complex.I⟫ = 0 := by
    rw [heq, real_inner_smul_left, orthogonal_I, mul_zero]
  have h2 : ⟪(a:E),lift p (e*Complex.I)⟫ = 0 := by rw [inner_lift, he2]
  refine ⟨e, flat a (lift p e), lift p (e*Complex.I), he, ?_, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [away_sq hp, flat, residual_sq (by simp), norm_lift hp, he, inner_lift, he1]
    simp
  · rw [norm_lift hp, norm_mul, he, Complex.norm_I, mul_one]
  · rw [flat, inner_sub_left, real_inner_smul_left, h2, mul_zero, sub_zero, inner_lift,
      raw_lift hp, orthogonal_I]
  · intro t x
    have H := axes_recover he (raw p (sheet a t x))
    rw [coordinate, coordinate, he1, he2, mul_zero, zero_add,
      show flat a (lift p (e*Complex.I)) = lift p (e*Complex.I) by simp [flat, h2]] at H
    exact H.symm

end TruthMines.SphericalSlicing.Sharp
