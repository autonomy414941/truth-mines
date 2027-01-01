/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSuperharmonic
import Mathlib.Tactic

/-! # Uniform exponential moments for vanishing superharmonic sources

On a fixed disk, bounded actual absolute means and vanishing positive
source mass turn the signed Green/Jensen estimate into uniform
positive and negative exponential integrals, including on every
central unit-speed line. -/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem exp_abs_le_of_lower {s C t:ℝ}(hs:0≤s)(ht:-C≤t):
    Real.exp (s*|t|)≤Real.exp (s*t)+Real.exp (s*C):=by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h]
    have h' : -t≤C:=by linarith
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' hs)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Actual local source mass convergence and absolute mean control
give uniform lower, area-exponential and line-exponential bounds
on the concentric half disk. -/
theorem superharmonic_sequence_exponential_uniform
    (q:ℕ→Plane→ℝ)(c:Plane){R S M s:ℝ}
    (hR:0<R)(hRS:R<S)(hM:0≤M)(hs:0≤s)
    (hq:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball c S))
    (hmean:∀ᶠ n in atTop,(∫x in ball c R,|q n x|)≤M)
    (hneg:∀ᶠ n in atTop,∀x∈ball c R,Laplacian.laplacian (q n) x≤0)
    (hsource:Tendsto (fun n=>∫x in ball c R,-Laplacian.laplacian (q n) x) atTop (𝓝 0)):
    ∃ C:ℝ,0≤C∧∃ A B:ℝ,∀ᶠ n in atTop,
      (∀ x∈ball c (R/2),-C≤q n x)∧
      (IntegrableOn (fun x=>Real.exp (s*|q n x|)) (ball c (R/2))∧
        (∫x in ball c (R/2),Real.exp (s*|q n x|))≤A)∧
      ∀ e:Plane,‖e‖=1→
        IntegrableOn (fun t:ℝ=>Real.exp (s*|q n (c+t•e)|)) (Ioo (-R/2) (R/2))∧
        (∫t in Ioo (-R/2) (R/2),Real.exp (s*|q n (c+t•e)|))≤B:=by
  let C:= (8/R^2*M)/surfaceMass
  let A:=Real.exp (s*C)*(diskExpAreaConstant R+volume.real (ball c (R/2)))
  let B:=Real.exp (s*C)*(diskExpLineConstant R+volume.real (Ioo (-R/2) (R/2)))
  have hC:0≤C:=div_nonneg (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) hM) surfaceMass_pos.le
  refine ⟨C,hC,A,B,?_⟩
  have hsmall:Tendsto (fun n=>s*(∫x in ball c R,-Laplacian.laplacian (q n) x)) atTop (𝓝 0):=by
    simpa using hsource.const_mul s
  filter_upwards [hq,hmean,hneg,hsmall.eventually (gt_mem_nhds (half_pos surfaceMass_pos))] with n hqn hmn hnn hsn
  have hm:localMeanBound (q n) c R≤C:=by
    unfold localMeanBound C
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmn (div_nonneg (by norm_num) (sq_nonneg _))) surfaceMass_pos.le
  obtain ⟨hlo,⟨hi,hiB⟩,hl⟩:=superharmonic_local_exponential_bounds hR hRS hs c hqn hnn hsn.le
  have hLower(x:Plane)(hx:x∈ball c (R/2)):-C≤q n x:=
    (neg_le_neg hm).trans (hlo x hx)
  have hsub:closedBall c (R/2)⊆ball c S:=closedBall_subset_ball (by linarith)
  have hcont:ContinuousOn (q n) (closedBall c (R/2)):=hqn.continuousOn.mono hsub
  have hAbs:IntegrableOn (fun x=>Real.exp (s*|q n x|)) (ball c (R/2)):=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont.abs)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hc:IntegrableOn (fun _:Plane=>Real.exp (s*C)) (ball c (R/2)):=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall c (R/2))).mono_set ball_subset_closedBall
  have he:Real.exp (s*localMeanBound (q n) c R)≤Real.exp (s*C):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hs)
  refine ⟨hLower,⟨hAbs,?_⟩,?_⟩
  · have H:=setIntegral_mono_on hAbs (hi.add hc) measurableSet_ball
      (fun x hx=>exp_abs_le_of_lower hs (hLower x hx))
    simp only [Pi.add_apply] at H
    rw [integral_add hi hc,integral_const] at H
    have hA0:0≤diskExpAreaConstant R:=by
      unfold diskExpAreaConstant
      exact integral_nonneg (fun x=>zero_le_one.trans (logKernelMajorant_ge_one (by positivity) x))
    have eq:(volume.restrict (ball c (R/2))).real univ • Real.exp (s*C)=
        Real.exp (s*C)*volume.real (ball c (R/2)):=by simp [measureReal_def,smul_eq_mul,mul_comm]
    rw [eq] at H
    calc
      _≤_:=H
      _≤Real.exp (s*C)*diskExpAreaConstant R+
            Real.exp (s*C)*volume.real (ball c (R/2)):=
        add_le_add (hiB.trans (mul_le_mul_of_nonneg_right he hA0)) le_rfl
      _=A:=by unfold A;ring
  · intro e he'
    obtain ⟨hli,hlB⟩:=hl e he'
    let line:ℝ→Plane:=fun t=>c+t•e
    have lc:Continuous line:=by fun_prop
    have lm:MapsTo line (Icc (-R/2) (R/2)) (closedBall c (R/2)):=by
      intro t ht
      rw [mem_closedBall,dist_eq_norm]
      change ‖c+t•e-c‖≤R/2
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,he',mul_one]
      exact abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
    have hlAbs:IntegrableOn (fun t:ℝ=>Real.exp (s*|q n (line t)|)) (Ioo (-R/2) (R/2)):=
      ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hcont.comp lc.continuousOn lm).abs)).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hcl:IntegrableOn (fun _:ℝ=>Real.exp (s*C)) (Ioo (-R/2) (R/2)):=
      (continuousOn_const.integrableOn_compact (isCompact_Icc (a:=-R/2) (b:=R/2))).mono_set Ioo_subset_Icc_self
    have hli':IntegrableOn (fun t:ℝ=>Real.exp (s*q n (line t))) (Ioo (-R/2) (R/2)):=hli
    refine ⟨hlAbs,?_⟩
    have H:=setIntegral_mono_on hlAbs (hli'.add hcl) measurableSet_Ioo (fun t ht=>exp_abs_le_of_lower hs (hLower (line t) (by
      rw [mem_ball,dist_eq_norm]
      change ‖c+t•e-c‖<R/2
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,he',mul_one]
      exact abs_lt.mpr (by constructor <;> linarith [ht.1,ht.2]))))
    simp only [Pi.add_apply] at H
    rw [integral_add hli' hcl,integral_const] at H
    have hB0:0≤diskExpLineConstant R:=by
      unfold diskExpLineConstant
      exact add_nonneg (by positivity) (mul_nonneg (by positivity)
        (integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _))
    have eq:(volume.restrict (Ioo (-R/2) (R/2))).real univ • Real.exp (s*C)=
        Real.exp (s*C)*volume.real (Ioo (-R/2) (R/2)):=by simp [measureReal_def,smul_eq_mul,mul_comm]
    rw [eq] at H
    calc
      _≤_:=H
      _≤Real.exp (s*C)*diskExpLineConstant R+
            Real.exp (s*C)*volume.real (Ioo (-R/2) (R/2)):=
        add_le_add (hlB.trans (mul_le_mul_of_nonneg_right he hB0)) le_rfl
      _=B:=by unfold B;ring

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
