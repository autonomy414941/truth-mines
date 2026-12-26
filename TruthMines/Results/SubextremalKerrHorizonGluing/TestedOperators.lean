module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Operator norm regularity from derivatives on vectors
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


set_option backward.isDefEq.respectTransparency false

variable {E V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → V →L[ℝ] F} {D : E → E →L[ℝ] V →L[ℝ] F}
    (hd : ∀ x ∈ U, ∀ v, HasFDerivAt (fun y => f y v) ((D x).flip v) x)

include hd

private lemma tested_bound {x y : E} {B : E →L[ℝ] V →L[ℝ] F}
    {C : ℝ} (hC : 0 ≤ C) {S : Set E} (hS : Convex ℝ S) (hSU : S ⊆ U)
    (hm : ∀ z ∈ S, ‖D z - B‖ ≤ C) (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - B (y - x)‖ ≤ C * ‖y - x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) fun v => ?_
  let g := fun z => f z v - B.flip v z
  have h₁ : ∀ z ∈ S, HasFDerivWithinAt g ((D z - B).flip v) S z :=
    fun z hz => ((hd z (hSU hz) v).sub (B.flip v).hasFDerivAt).hasFDerivWithinAt
  have h₂ (z) (hz : z ∈ S) : ‖(D z - B).flip v‖ ≤ C * ‖v‖ := by
    apply ((D z - B).flip.le_opNorm v).trans
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right (hm z hz) (norm_nonneg _)
  have h := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le h₁ h₂ hx hy
  rw [mul_right_comm] at h
  simp only [g, ContinuousLinearMap.flip_apply] at h
  simp only [sub_apply, map_sub]
  convert h using 2
  abel

lemma continuous_tested (hU : IsOpen U) {C : ℝ} (hm : ∀ x ∈ U, ‖D x‖ ≤ C) :
    ContinuousOn f U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU _ hx
  have hle (y) (hy : y ∈ Metric.ball x r) : ‖f y - f x‖ ≤ C * ‖y-x‖ := by
    simpa using tested_bound hd (B := 0) ((norm_nonneg (D x)).trans (hm x hx))
      (convex_ball x r) hrU (fun z hz => by simpa using hm z (hrU hz))
      (Metric.mem_ball_self hr) hy
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_set.mpr (Metric.ball_mem_nhds x hr) |>.mono hle)
    (by
      have h : Continuous (fun y => C * ‖y - x‖) := by fun_prop
      simpa using h.tendsto x)

lemma derivative_tested (hU : IsOpen U) (hD : ContinuousOn D U) {x : E} (hx : x ∈ U) :
    HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hx) ((hD.continuousAt (hU.mem_nhds hx))
      (Metric.ball_mem_nhds (D x) hε)))
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact tested_bound hd hε.le (convex_ball x r) (fun z hz => (hr' hz).1)
    (fun z hz => (dist_eq_norm (D z) (D x)).symm.le.trans (Metric.mem_ball.mp (hr' hz).2).le)
    (Metric.mem_ball_self hr) hy

end TruthMines.SubextremalKerrHorizonGluing.Parametric
