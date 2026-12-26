module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement
public import TruthMines.Results.VacuumSimilarityRigidity.ChangeChart
import Mathlib.Tactic.Ring

/-! # Critical L² limits, including both factors of the quadratic term -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
open scoped RealInnerProductSpace
local notation "μ" => (volume.restrict patch)

theorem patch_memLp {f : V → ℝ} (h : ContinuousOn f patch) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq (h.aestronglyMeasurable measurable_patch)).mpr
    ((h.pow 2).integrableOn_compact compact_patch)

theorem memLp_test {f ψ : V → ℝ} (h : MemLp f 2 μ) (d : ContinuousOn ψ patch) :
    MemLp (fun x => f x * ψ x) 2 μ := by
  obtain ⟨C,hC⟩ := compact_patch.exists_bound_of_continuousOn d
  refine h.of_le_mul (c := C) (h.aestronglyMeasurable.mul (d.aestronglyMeasurable measurable_patch)) ?_
  filter_upwards [ae_restrict_mem measurable_patch] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private theorem pair_integral {f g : V → ℝ} (a : MemLp f 2 μ) (b : MemLp g 2 μ) :
    ⟪a.toLp f, b.toLp g⟫ = ∫ x in patch, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [a.coeFn_toLp, b.coeFn_toLp] with x ax bx
  rw [Real.inner_apply, ax, bx]

private theorem sq_integral {f g : V → ℝ} (a : MemLp f 2 μ) (b : MemLp g 2 μ) :
    ‖a.toLp f - b.toLp g‖ ^ 2 = ∫ x in patch, (f x - g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← a.toLp_sub b, pair_integral]
  simp only [Pi.sub_apply, sq]

private theorem lp_convergence {f : ℕ → V → ℝ} {u : V → ℝ}
    (a : ∀ n, MemLp (f n) 2 μ) (b : MemLp u 2 μ)
    (h : Tendsto (fun n => ∫ x in patch, (f n x - u x)^2) atTop (𝓝 0)) :
    Tendsto (fun n => (a n).toLp (f n)) atTop (𝓝 (b.toLp u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun n => ‖(a n).toLp (f n) - b.toLp u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [sq_integral]
    exact h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem pair_limit {f g : ℕ → V → ℝ} {u v : V → ℝ}
    (a : ∀ n, MemLp (f n) 2 μ) (b : MemLp u 2 μ)
    (hf : Tendsto (fun n => ∫ x in patch, (f n x - u x)^2) atTop (𝓝 0))
    (c : ∀ n, MemLp (g n) 2 μ) (d : MemLp v 2 μ)
    (hg : Tendsto (fun n => ∫ x in patch, (g n x - v x)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in patch, f n x * g n x) atTop (𝓝 (∫ x in patch, u x * v x)) := by
  have hh := (lp_convergence a b hf).inner (𝕜 := ℝ) (lp_convergence c d hg)
  simp only [pair_integral] at hh
  exact hh

theorem fixed_limit {f : ℕ → V → ℝ} {u ψ : V → ℝ}
    (a : ∀ n, MemLp (f n) 2 μ) (b : MemLp u 2 μ)
    (hf : Tendsto (fun n => ∫ x in patch, (f n x - u x)^2) atTop (𝓝 0))
    (hψ : ContinuousOn ψ patch) :
    Tendsto (fun n => ∫ x in patch, f n x * ψ x) atTop (𝓝 (∫ x in patch, u x * ψ x)) :=
  pair_limit (g := fun _ => ψ) a b hf (fun _ => patch_memLp hψ) (patch_memLp hψ)
    (by simp)

theorem weighted_sq_limit {g : ℕ → V → ℝ} {v ψ : V → ℝ}
    (a : ∀ n, MemLp (g n) 2 μ) (b : MemLp v 2 μ)
    (h : Tendsto (fun n => ∫ x in patch, (g n x - v x)^2) atTop (𝓝 0))
    (hψ : ContinuousOn ψ patch) :
    Tendsto (fun n => ∫ x in patch, (g n x * ψ x - v x * ψ x)^2) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := compact_patch.exists_bound_of_continuousOn hψ
  have bound (n : ℕ) : (∫ x in patch, (g n x * ψ x - v x * ψ x)^2) ≤
      C ^ 2 * ∫ x in patch, (g n x - v x)^2 := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((a n).sub b).integrable_sq.const_mul _)
    filter_upwards [ae_restrict_mem measurable_patch] with x hx
    have le : |ψ x| ≤ C := hC x hx
    rw [← sub_mul, mul_pow, mul_comm, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp le).1 (abs_le.mp le).2) (sq_nonneg _)
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) bound
    (by simpa only [mul_zero] using h.const_mul (C ^ 2))

theorem quadratic_limit {f g : ℕ → V → ℝ} {u v ψ : V → ℝ}
    (a : ∀ n, MemLp (f n) 2 μ) (b : MemLp u 2 μ)
    (hf : Tendsto (fun n => ∫ x in patch, (f n x - u x)^2) atTop (𝓝 0))
    (c : ∀ n, MemLp (g n) 2 μ) (d : MemLp v 2 μ)
    (hg : Tendsto (fun n => ∫ x in patch, (g n x - v x)^2) atTop (𝓝 0))
    (hψ : ContinuousOn ψ patch) :
    Tendsto (fun n => ∫ x in patch, f n x * g n x * ψ x)
      atTop (𝓝 (∫ x in patch, u x * v x * ψ x)) := by
  simp_rw [mul_assoc]
  exact pair_limit a b hf (fun n => memLp_test (c n) hψ) (memLp_test d hψ)
    (weighted_sq_limit c d hg hψ)

end TruthMines.Results.VacuumSimilarityRigidity
