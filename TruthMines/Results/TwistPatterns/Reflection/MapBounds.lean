-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/TBound.lean. Use analyticity of the regular part.
module

public import TruthMines.Results.TwistPatterns.Reflection.TraceBounds
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma T_sub_bound (hS : A.Small) {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm)
    (h' : A.Γ.Ball Dp' Dm') {ε : ℝ} (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s)
    (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.T Dp Dm i z - A.T Dp' Dm' i z‖ ≤ ε / 2 * A.Γ.ℓ i z.im := by
  have hε : 0 ≤ ε := by
    have := (norm_nonneg _).trans (hp i 0)
    exact nonneg_of_mul_nonneg_left this (A.Γ.ℓ_pos i 0)
  have h1 := A.U_sub_bound (A.trace_admissible hS h) (A.trace_admissible hS h')
    (A.tr_sub_bound h h' hp hm) i hz
  have h3 := A.Int_sub_bound h h' hp hm i hz
  have e : A.T Dp Dm i z - A.T Dp' Dm' i z =
      (A.U (A.trace Dp Dm) i z - A.U (A.trace Dp' Dm') i z) +
        (A.Int Dp Dm i z - A.Int Dp' Dm' i z) := by unfold T; ring
  rw [e]
  have hL := A.Lz_le i z.im
  have hL0 := A.Lz_nonneg i z.im
  have hℓ := A.Γ.ℓ_one i z.im
  have hη := A.Γ.η_nonneg
  have hpi := Real.pi_pos
  have hCU := A.CU_nonneg
  have hCH := A.CH_nonneg
  have hs := hS.η_small2
  have k1 : 4 / Real.pi * A.Γ.η * ε * A.CU ≤ ε * (4 / Real.pi * A.Γ.η * A.CU) * A.Γ.ℓ i z.im := by
    have : 0 ≤ ε * (4 / Real.pi * A.Γ.η * A.CU) := by positivity
    nlinarith
  have k2 : 4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi * A.Γ.η ≤
      ε * (4 / Real.pi * A.Γ.η * (2 * A.CH)) * A.Γ.ℓ i z.im := by
    have : 0 ≤ ε * (4 / Real.pi * A.Γ.η * A.CH) := by positivity
    have e2 : 4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi * A.Γ.η =
        ε * (4 / Real.pi * A.Γ.η * A.CH) * (A.Lz i z.im + 1) := by ring
    rw [e2]
    nlinarith
  have k3 : ε * (4 / Real.pi * A.Γ.η * A.CU) * A.Γ.ℓ i z.im +
      ε * (4 / Real.pi * A.Γ.η * (2 * A.CH)) * A.Γ.ℓ i z.im ≤ ε / 2 * A.Γ.ℓ i z.im := by
    have : ε * (4 / Real.pi * A.Γ.η * A.CU) + ε * (4 / Real.pi * A.Γ.η * (2 * A.CH)) ≤ ε / 2 := by
      nlinarith
    nlinarith
  calc _ ≤ ‖A.U (A.trace Dp Dm) i z - A.U (A.trace Dp' Dm') i z‖ +
        ‖A.Int Dp Dm i z - A.Int Dp' Dm' i z‖ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma T_differentiableOn (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) :
    DifferentiableOn ℂ (A.T Dp Dm i) {z | A.lo < z.re} := by
  unfold T
  exact ((A.U_differentiableOn (A.trace_admissible hS h) i).add (A.lin_diff i)).add
    (A.Int_differentiableOn h i)

lemma T_le (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) : ‖A.T Dp Dm i z‖ ≤ A.P.r * A.Γ.ℓ i z.im := by
  have h1 := A.T_bound hS h i hz
  have hℓ := hS.ℓ_big i z.im
  have hL := A.Lz_le i z.im
  have hℓ1 := A.Γ.ℓ_one i z.im
  have hr := A.P.r_pos
  have hrc := A.rc_pos
  have hrc1 := A.rc_le
  have hc1 := A.c1_nonneg
  have hcη := A.cη_nonneg
  have hs := hS.η_small1
  have e1 : A.c1 ≤ A.P.r * A.rc / 2 * A.Γ.ℓ i z.im := by
    rw [div_le_iff₀ (by positivity)] at hℓ
    nlinarith
  have e2 : A.cη * (A.Lz i z.im + 1) ≤ A.cη * (2 * A.Γ.ℓ i z.im) := by
    apply mul_le_mul_of_nonneg_left _ hcη; linarith
  have e3 : A.P.r * A.rc ≤ A.P.r := by nlinarith
  nlinarith

lemma T_deriv_le (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : -A.P.θ ≤ z.re) : ‖deriv (A.T Dp Dm i) z‖ ≤ A.P.r * A.Γ.ℓ i z.im := by
  have hrc := A.rc_pos
  have hrc1 := A.rc_le
  have hsub : closedBall z A.rc ⊆ {w : ℂ | A.lo < w.re} := by
    intro w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at this
    have := neg_abs_le (w.re - z.re)
    show A.lo < w.re
    rw [A.lo_eq]
    linarith
  have hd := (A.T_differentiableOn hS h i).diffContOnCl_ball hsub
  have hC : ∀ w ∈ sphere z A.rc, ‖A.T Dp Dm i w‖ ≤ A.c1 + A.cη * (A.Lz i z.im + 2) := by
    intro w hw
    rw [mem_sphere, Complex.dist_eq] at hw
    refine (A.T_bound hS h i (le_of_lt (hsub (sphere_subset_closedBall
      (by rw [mem_sphere, Complex.dist_eq]; exact hw))))).trans ?_
    have h1 := A.Lz_le_add i w.im z.im
    have h2 : |w.im - z.im| ≤ ‖w - z‖ := by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have := A.cη_nonneg
    have : A.Lz i w.im + 1 ≤ A.Lz i z.im + 2 := by linarith
    gcongr
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrc hd hC).trans ?_
  have hℓ := hS.ℓ_big i z.im
  have hL := A.Lz_le i z.im
  have hℓ1 := A.Γ.ℓ_one i z.im
  have hr := A.P.r_pos
  have hc1 := A.c1_nonneg
  have hcη := A.cη_nonneg
  have hs := hS.η_small1
  rw [div_le_iff₀ hrc]
  have e1 : A.c1 ≤ A.P.r * A.rc / 2 * A.Γ.ℓ i z.im := by
    rw [div_le_iff₀ (by positivity)] at hℓ
    nlinarith
  have e2 : A.cη * (A.Lz i z.im + 2) ≤ A.cη * (3 * A.Γ.ℓ i z.im) := by
    apply mul_le_mul_of_nonneg_left _ hcη; linarith
  nlinarith

end Data

end TruthMines.Results.TwistPatterns.Reflection
