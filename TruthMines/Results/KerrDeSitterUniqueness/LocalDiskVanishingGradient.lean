/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientExponential
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! # Vanishing Dirichlet energy and local scalar concentration

The actual disk moment inequality gives vanishing centered moments
when the genuine Euclidean gradient energy tends to zero. Bounded
local means then give every fixed exponential moment. -/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem diskVolumeReal_pos (c:Plane){R:ℝ}(hR:0<R):0<volume.real (ball c R):=
  ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne

private theorem disk_closed_subset (c:Plane){R S:ℝ}(hRS:R<S):closedBall c R⊆ball c S:=
  fun _ hx=>mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hRS)

theorem diskMean_abs_le_mass {u:Plane→ℝ}(c:Plane){R M:ℝ}
    (hR:0<R)
    (hM:(∫x in ball c R,|u x|)≤M):
    |diskMean u c R|≤M/volume.real (ball c R):=by
  unfold diskMean
  rw [abs_div,abs_of_nonneg (diskVolumeReal_pos c hR).le]
  exact div_le_div_of_nonneg_right ((abs_integral_le_integral_abs (f:=u)
    (μ:=volume.restrict (ball c R))).trans hM) (diskVolumeReal_pos c hR).le

theorem diskMean_vanishing_moment (u:ℕ→Plane→ℝ)(c:Plane){R S:ℝ}
    (hR:0<R)(hRS:3*R<S)
    (hu:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (u n) (ball c S))
    (hE:Tendsto (fun n=>diskDirichletEnergy (u n) c R) atTop (𝓝 0))
    {k:ℕ}(hk:2≤k):
    Tendsto (fun n=>∫x in ball c R,|u n x-diskMean (u n) c R|^k) atTop (𝓝 0):=by
  have hlim:Tendsto (fun n=>(diskMomentConstant R*Real.sqrt k*
      Real.sqrt (diskDirichletEnergy (u n) c R))^k) atTop (𝓝 0):=by
    have h: Tendsto (fun n=>Real.sqrt (diskDirichletEnergy (u n) c R)) atTop (𝓝 0):=by
      simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hE
    simpa [zero_pow (by omega : k≠0)] using
      (h.const_mul (diskMomentConstant R*Real.sqrt (k:ℝ))).pow k
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun n=>integral_nonneg fun _=>pow_nonneg (abs_nonneg _) _
  · filter_upwards [hu] with n hn
    exact diskMean_local_moment_le hR hRS c hn hk

private theorem disk_abs_integral_le_sqrt_moment {f:Plane→ℝ}(c:Plane){R:ℝ}
    (hf:ContinuousOn f (closedBall c R)):
    (∫x in ball c R,|f x|)≤
      Real.sqrt (∫x in ball c R,|f x|^2)*Real.sqrt (volume.real (ball c R)):=by
  let μ:Measure Plane:=volume.restrict (ball c R)
  let :IsFiniteMeasure μ:=⟨by simpa [μ] using
    (measure_ball_lt_top : volume (ball c R)<⊤)⟩
  have hi:Integrable f μ:=
    (hf.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hi2:Integrable (fun x=>f x^2) μ:=
    ((hf.pow 2).integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hf2:MemLp f (2:ℝ≥0∞) μ:=(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 hi2
  have h1:MemLp (fun _:Plane=>(1:ℝ)) (2:ℝ≥0∞) μ:=memLp_const _
  have H:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hf2)
    (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,←Real.sqrt_eq_rpow,one_pow,integral_const,
    smul_eq_mul,μ,measureReal_def,Measure.restrict_apply_univ] at H
  simpa only [mul_one,measureReal_def] using H

theorem diskMean_vanishing_L1 (u:ℕ→Plane→ℝ)(c:Plane){R S:ℝ}
    (hR:0<R)(hRS:3*R<S)
    (hu:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (u n) (ball c S))
    (hE:Tendsto (fun n=>diskDirichletEnergy (u n) c R) atTop (𝓝 0)):
    Tendsto (fun n=>∫x in ball c R,|u n x-diskMean (u n) c R|) atTop (𝓝 0):=by
  have hm:=diskMean_vanishing_moment u c hR hRS hu hE (k:=2) (by norm_num)
  have ht:Tendsto (fun n=>Real.sqrt (∫x in ball c R,|u n x-diskMean (u n) c R|^2)*
      Real.sqrt (volume.real (ball c R))) atTop (𝓝 0):=by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hm).mul_const
      (Real.sqrt (volume.real (ball c R)))
  apply squeeze_zero' (Eventually.of_forall fun _=>integral_nonneg fun _=>abs_nonneg _) _ ht
  filter_upwards [hu] with n hn
  exact disk_abs_integral_le_sqrt_moment c ((hn.continuousOn.mono
    (disk_closed_subset c (by linarith))).sub continuousOn_const)

theorem disk_local_exponential_uniform (u:ℕ→Plane→ℝ)(c:Plane){R S M s:ℝ}
    (hR:0<R)(hRS:3*R<S)(hs:0≤s)
    (hu:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (u n) (ball c S))
    (hE:Tendsto (fun n=>diskDirichletEnergy (u n) c R) atTop (𝓝 0))
    (hM:∀ᶠ n in atTop,(∫x in ball c R,|u n x|)≤M):
    ∃ C:ℝ,∀ᶠ n in atTop,IntegrableOn (fun x=>Real.exp (s*|u n x|)) (ball c R)∧
      (∫x in ball c R,Real.exp (s*|u n x|))≤C:=by
  refine ⟨Real.exp (s*(M/volume.real (ball c R)))*(2*volume.real (ball c R)+1),?_⟩
  have ht:Tendsto (fun n=>s*diskMomentConstant R*Real.sqrt (diskDirichletEnergy (u n) c R)*
      Real.exp 1) atTop (𝓝 0):=by
    have h:Tendsto (fun n=>Real.sqrt (diskDirichletEnergy (u n) c R)) atTop (𝓝 0):=by
      simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hE
    simpa using (h.const_mul (s*diskMomentConstant R)).mul_const (Real.exp 1)
  filter_upwards [hu,hM,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hmn ht
  obtain ⟨hi,hb⟩:=disk_local_exponential_le hR hRS hs c hn ht.le
  have hmn':|diskMean (u n) c R|≤M/volume.real (ball c R):=
    diskMean_abs_le_mass c hR hmn
  refine ⟨hi,hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmn' hs))
    (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
