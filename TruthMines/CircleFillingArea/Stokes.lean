module

public import TruthMines.CircleFillingArea.Difference
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Stokes' formula for Lipschitz parametrizations of a square

The edge rule averages the two endpoint covectors. Its circulation around
a cell is a pairing of diagonal differences. This avoids differentiating any
boundary trace, which could lie entirely in an exceptional set for Rademacher's
theorem in the plane.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace TruthMines.CircleFillingArea

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trapezoidal sampling of a one-form on profile space. -/
def edge (α : E → E →L[ℝ] ℝ) (p q : E) : ℝ :=
  (α p (q - p) + α q (q - p)) / 2

lemma edge_swap (α : E → E →L[ℝ] ℝ) (p q : E) : edge α p q = -edge α q p := by
  simp only [edge, map_sub]
  ring

/-- Value of the exterior derivative on the two coordinate vectors after pullback. -/
def jacobian (D : E →L[ℝ] E →L[ℝ] ℝ) (L : Plane →L[ℝ] E) : ℝ :=
  D (L (1, 0)) (L (0, 1)) - D (L (0, 1)) (L (1, 0))

def pullback (α : E → E →L[ℝ] ℝ) (f : Plane → E) (x : Plane) : ℝ :=
  jacobian (fderiv ℝ α (f x)) (fderiv ℝ f x)

namespace Grid

private lemma loop_edge (α : E → E →L[ℝ] ℝ) (a b c d : E) :
    loop (edge α) a b c d =
      ((α b - α d) (c - a) - (α c - α a) (b - d)) / 2 := by
  simp only [edge, loop, sub_apply, map_sub]
  ring

private lemma density_slope (α : E → E →L[ℝ] ℝ) (f : Plane → E) (n : ℕ) (x : Plane) :
    density (edge α) f n x =
      (slope (α ∘ f) x (1, 0) (0, 1) n (slope f x (1, 1) (0, 0) n) -
        slope (α ∘ f) x (1, 1) (0, 0) n (slope f x (1, 0) (0, 1) n)) / 2 := by
  simp only [density, flux, loop_edge, slope, Function.comp_apply,
    smul_apply, map_smul, smul_eq_mul, vertex, Prod.smul_mk,
    Prod.mk_add_mk, coord_add_one, mul_zero, mul_one, add_zero]
  ring

private lemma tendsto_eval {A : ℕ → E →L[ℝ] ℝ} {a : E →L[ℝ] ℝ} {v : ℕ → E} {b : E}
    (hA : Tendsto A atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n ↦ A n (v n)) atTop (𝓝 (a b)) := by
  have hc : Continuous (fun p : (E →L[ℝ] ℝ) × E ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (a, b)).comp (hA.prodMk_nhds hv)

theorem tendsto_density {α : E → E →L[ℝ] ℝ} {f : Plane → E}
    {x : Plane} (hx : x ∈ square) (hf : DifferentiableAt ℝ f x)
    (hα : DifferentiableAt ℝ α (f x)) :
    Tendsto (fun n : ℕ ↦ density (edge α) f n x) atTop (𝓝 (pullback α f x)) := by
  have hA := hα.hasFDerivAt.comp x hf.hasFDerivAt
  have hp := tendsto_eval (tendsto_slope hx (1, 0) (0, 1) hA)
    (tendsto_slope hx (1, 1) (0, 0) hf.hasFDerivAt)
  have hq := tendsto_eval (tendsto_slope hx (1, 1) (0, 0) hA)
    (tendsto_slope hx (1, 0) (0, 1) hf.hasFDerivAt)
  have h := (hp.sub hq).div_const 2
  have hsum : ((1, 1) : Plane) - (0, 0) = (1, 0) + (0, 1) := by ext <;> simp
  simp only [hsum, ContinuousLinearMap.comp_apply, map_add, map_sub,
    add_apply, sub_apply] at h
  simp_rw [density_slope]
  unfold pullback jacobian
  convert h using 2
  ring

theorem norm_density_le {α : E → E →L[ℝ] ℝ} {f : Plane → E}
    {K M : ℝ≥0} (hf : LipschitzWith K f) (hα : LipschitzWith M (α ∘ f))
    (n : ℕ) (x : Plane) :
    ‖density (edge α) f n x‖ ≤ (M : ℝ) * K := by
  by_cases hn : n = 0
  · simp [hn, density]
    positivity
  have aux (r s u v : Plane) (hrs : ‖r - s‖ = 1) (huv : ‖u - v‖ = 1) :
      ‖slope (α ∘ f) x r s n (slope f x u v n)‖ ≤ (M : ℝ) * K := by
    refine ((slope (α ∘ f) x r s n).le_opNorm _).trans ?_
    have h₁ := norm_slope_le hα (Nat.pos_of_ne_zero hn) x r s
    have h₂ := norm_slope_le hf (Nat.pos_of_ne_zero hn) x u v
    rw [hrs, mul_one] at h₁
    rw [huv, mul_one] at h₂
    exact mul_le_mul h₁ h₂ (norm_nonneg _) M.coe_nonneg
  have ha : ‖((1, 0) : Plane) - (0, 1)‖ = 1 := by simp [Prod.norm_def]
  have hb : ‖((1, 1) : Plane) - (0, 0)‖ = 1 := by simp [Prod.norm_def]
  rw [density_slope, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  exact (norm_sub_le _ _).trans ((add_le_add (aux _ _ _ _ ha hb) (aux _ _ _ _ hb ha)).trans
    (by rw [mul_two]))

end Grid


/-- Weak Stokes formula with polygonal sampling of the boundary. Differentiability
of the form is only needed at almost every image point with respect to the
parameter measure. The composed covector field must be Lipschitz. -/
theorem stokes_square [FiniteDimensional ℝ E]
    {α : E → E →L[ℝ] ℝ} {f : Plane → E} {K M : ℝ≥0}
    (hf : LipschitzWith K f) (hα : LipschitzWith M (α ∘ f))
    (hd : ∀ᵐ x ∂volume.restrict square, DifferentiableAt ℝ α (f x)) :
    IntegrableOn (pullback α f) square ∧
      Tendsto (Grid.boundaryAction (edge α) f) atTop (𝓝 (∫ x in square, pullback α f x)) := by
  let μ : Measure Plane := volume.restrict square
  let g := Grid.density (edge α) f
  let B : Plane → ℝ := fun _ ↦ (M : ℝ) * K
  have hB : Integrable B μ := integrableOn_const (by rw [volume_square]; simp)
  have hmeas (n : ℕ) : AEStronglyMeasurable (g n) μ := by
    by_cases hn : n = 0
    · rw [show g n = fun _ ↦ 0 from by funext x; simp [hn, g, Grid.density]]
      exact aestronglyMeasurable_const
    exact (Grid.integrableOn_density (Nat.pos_of_ne_zero hn) (edge α) f).aestronglyMeasurable
  let : (volume : Measure Plane).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (pullback α f x)) := by
    filter_upwards [ae_restrict_mem measurableSet_square,
      ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume)), hd] with x hx hfx hαx
    exact Grid.tendsto_density hx hfx hαx
  constructor
  · apply hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim)
    filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun n ↦ Grid.norm_density_le hf hα n x)
  · have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖g n x‖ ≤ B x :=
      Eventually.of_forall (Grid.norm_density_le hf hα n)
    refine (tendsto_integral_of_dominated_convergence B hmeas hB hbound hlim).congr' ?_
    exact (eventually_gt_atTop 0).mono fun n hn ↦ Grid.integral_density hn (edge α) f

end TruthMines.CircleFillingArea
