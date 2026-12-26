module

public import TruthMines.Results.TwistClusters.Vector
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Simultaneous evaluation with a different point in each coordinate -/

open Metric

variable {ι : Type*} {S : Finset ι} {c : ℂ} {R : ℝ}

private theorem proj_circle {g : ℂ → EuclideanSpace ℂ S}
    (hg : CircleIntegrable g c R) (i : S) :
    EuclideanSpace.proj i (∮ w in C(c,R), g w) =
      ∮ w in C(c,R), EuclideanSpace.proj i (g w) := by
  unfold circleIntegral
  rw [← (EuclideanSpace.proj i).intervalIntegral_comp_comm hg.out]
  simp only [map_smul]

theorem vec_disk {f : ι → ℂ → ℂ} (hf : ∀ i ∈ S, Differentiable ℂ (f i))
    {w : ι → ℂ} (hR : 0 < R) (hw : ∀ i ∈ S, dist (w i) c ≤ R)
    {M : ℝ} (hM : ∀ z ∈ sphere c (2*R), ‖vec S (fun i => f i z)‖ ≤ M) :
    ‖vec S (fun i => f i (w i))‖ ≤ 2 * M := by
  let g := fun z => vec S (fun i => (z - w i)⁻¹ • f i z)
  have hfar {z : ℂ} (hz : z ∈ sphere c (2*R)) (i : ι) (hi : i ∈ S) : R ≤ ‖z - w i‖ := by
    have h := dist_triangle z (w i) c
    rw [mem_sphere.mp hz,dist_eq_norm z] at h
    linarith [hw i hi]
  have hg : CircleIntegrable g c (2*R) := by
    refine ContinuousOn.circleIntegrable (by positivity) ?_
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    refine DifferentiableAt.continuousAt (𝕜 := ℂ) ?_
    refine (differentiableAt_piLp 2).mpr fun i => ?_
    have hh : DifferentiableAt ℂ (fun y : ℂ => y - w i) z := by fun_prop
    exact ((hh.inv
      (norm_pos_iff.mp (hR.trans_le (hfar hz i i.property)))).smul
      (hf i i.property z))
  have he : (2 * Real.pi * I : ℂ)⁻¹ • (∮ z in C(c, 2*R), g z) =
      vec S (fun i => f i (w i)) := by
    ext i : 1
    change (EuclideanSpace.proj (𝕜 := ℂ) i) ((2 * Real.pi * I : ℂ)⁻¹ • (∮ z in C(c, 2*R), g z)) = f i (w i)
    rw [map_smul,proj_circle hg]
    exact (hf i i.property).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (mem_ball.mpr (by linarith [hw i i.property]))
  rw [← he]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C := R⁻¹ * M) (by positivity) ?_).trans (le_of_eq (by field_simp))
  intro z hz
  refine (vec_mul_le (g := fun i => f i z) (by positivity : 0 ≤ R⁻¹) ?_).trans
    (mul_le_mul_of_nonneg_left (hM _ hz) (by positivity))
  intro i hi
  rw [norm_smul,norm_inv]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using (one_div_le_one_div_of_le hR (hfar hz i hi))) (norm_nonneg _)

end TruthMines.Results.TwistClusters
