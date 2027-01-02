/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Uniform disk and line estimates for logarithmic kernels

For a small nonnegative exponent the exponential of the actual logarithm
is dominated by an integrable inverse power, both in two-dimensional area
measure and one-dimensional line measure.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Core.MeasureTheory.SphereMeasure

theorem integral_norm_rpow {R p : ℝ} (hR : 0 < R) (hp : p < 2) :
    (∫ x in ball (0:Plane) R, ‖x‖^(-p)) = surfaceMass * (R^(2-p)/(2-p)) := by
  rw [← integral_indicator measurableSet_ball]
  rw [show (ball (0:Plane) R).indicator (fun x => ‖x‖^(-p)) =
      fun x => (Iio R).indicator (fun t : ℝ => t^(-p)) ‖x‖ by
    funext x; simp [indicator],
    integral_fun_norm_addHaar (volume : Measure Plane)]
  rw [show Module.finrank ℝ Plane = 2 by simp]
  simp only [Nat.reduceSubDiff,pow_one,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  have he : (∫ y in Ioi (0:ℝ), y * (Iio R).indicator (fun t => t^(-p)) y) =
      ∫ y in Ioo 0 R, y^(1-p) := by
    rw [show (fun y : ℝ => y * (Iio R).indicator (fun t => t^(-p)) y) =
        (Iio R).indicator (fun y => y * y^(-p)) by
      funext y; by_cases hy : y < R <;> simp [indicator,hy],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio R ∩ Ioi (0:ℝ) = Ioo 0 R by ext y; simp [and_comm]]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    change y * y^(-p) = y^(1-p)
    rw [show 1-p = 1 + -p by ring,Real.rpow_add hy.1,Real.rpow_one]
  rw [he, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (show -1 < 1-p by linarith))]
  rw [show 1-p+1 = 2-p by ring, Real.zero_rpow (by linarith : 2-p ≠ 0), sub_zero]
  unfold surfaceMass
  rw [Measure.toSphere_real_apply_univ, show Module.finrank ℝ Plane = 2 by simp, Nat.cast_ofNat]
  ring

def logKernelMajorant (D : ℝ) (x : Plane) : ℝ :=
  1 + D ^ (1/2:ℝ) * ‖x‖ ^ (-(1/2:ℝ))

theorem logKernelMajorant_nonneg {D : ℝ} (hD : 0 ≤ D) (x : Plane) : 0 ≤ logKernelMajorant D x := by
  unfold logKernelMajorant
  positivity

theorem logKernelMajorant_measurable (D : ℝ) : Measurable (logKernelMajorant D) := by
  unfold logKernelMajorant
  fun_prop

theorem logKernelMajorant_integrableOn {D : ℝ} (hD : 0 < D) :
    IntegrableOn (logKernelMajorant D) (ball 0 D) := by
  unfold logKernelMajorant
  exact (integrableOn_const (measure_ball_lt_top.ne)).add
    ((integrableOn_norm_rpow hD (p:=1/2) (by norm_num)).const_mul _)

/-- The Jensen exponential of a logarithm is majorized by the same
integrable inverse square root at every exponent between zero and one half.
The value at the single singular point is taken as the native `log 0 = 0`. -/
theorem exp_diskLog_le_majorant {D p : ℝ} (hD : 0 < D)
    (_hp : 0 ≤ p) (hp' : p ≤ 1/2) {x : Plane} (hx : x ∈ ball 0 D) :
    Real.exp (p * diskLog D x) ≤ logKernelMajorant D x := by
  by_cases hz : x=0
  · simp [diskLog,logKernelMajorant,hz]
  have hn := norm_pos_iff.mpr hz
  calc
    _ ≤ Real.exp ((1/2:ℝ)*diskLog D x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp' (diskLog_nonneg hD hx))
    _ = D^(1/2:ℝ)*‖x‖^(-(1/2:ℝ)) := by
      unfold diskLog
      rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hD hn),
        Real.div_rpow hD.le hn.le, Real.rpow_neg hn.le, div_eq_mul_inv]
    _ ≤ _ := by unfold logKernelMajorant; linarith

/-- Translation of the integrability condition on an actual ball. -/
theorem integrableOn_ball_translate {f : Plane → ℝ} {z : Plane} {D : ℝ}
    (hf : IntegrableOn f (ball 0 D)) :
    IntegrableOn (fun x => f (x-z)) (ball z D) := by
  rw [← integrable_indicator_iff measurableSet_ball] at hf ⊢
  have h := (measurePreserving_add_right (volume : Measure Plane) (-z)).integrable_comp_of_integrable hf
  convert h using 1
  funext x
  simp [indicator,dist_eq_norm,sub_eq_add_neg]

theorem integral_ball_sub_translate (f : Plane → ℝ) (z : Plane) (D : ℝ) :
    (∫ x in ball z D, f (x-z)) = ∫ x in ball (0:Plane) D, f x := by
  simpa using (integral_ball_translate (fun x => f (x-z)) z D).symm

theorem logKernelMajorant_area {D R : ℝ} (hD : 0 < D) (c y : Plane)
    (hsub : ball c R ⊆ ball y D) :
    IntegrableOn (fun x => logKernelMajorant D (x-y)) (ball c R) ∧
      (∫ x in ball c R, logKernelMajorant D (x-y)) ≤
        ∫ x in ball (0:Plane) D, logKernelMajorant D x := by
  have hi := integrableOn_ball_translate (z:=y) (logKernelMajorant_integrableOn hD)
  refine ⟨hi.mono_set hsub,?_⟩
  rw [← integral_ball_sub_translate _ y D]
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => logKernelMajorant_nonneg hD.le (x-y))
    (Filter.Eventually.of_forall hsub)

private theorem linePower_integrable (R : ℝ) :
    IntegrableOn (fun t : ℝ => |t|^(-(1/2:ℝ))) (ball 0 R) := by
  apply integrableOn_ball_of_norm_le_rpow (μ:=volume) (E:=ℝ)
    (C:=1) (α:=1/2) (by simp) (by norm_num)
  · filter_upwards with t
    simp [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  · exact (show Measurable (fun t : ℝ => |t|^(-(1/2:ℝ))) by fun_prop).aestronglyMeasurable

private theorem linePower_shift_integrable {A R : ℝ} (hA : |A| ≤ R) (_hR : 0 < R) :
    IntegrableOn (fun t : ℝ => |t-A|^(-(1/2:ℝ))) (Ioo (-R) R) ∧
    (∫ t in Ioo (-R) R, |t-A|^(-(1/2:ℝ))) ≤
      ∫ t in ball (0:ℝ) (2*R), |t|^(-(1/2:ℝ)) := by
  let f (t : ℝ) := |t|^(-(1/2:ℝ))
  let I : Set ℝ := ball A (2*R)
  have hI : Ioo (-R) R ⊆ I := by
    intro t ht
    rw [mem_ball,Real.dist_eq]
    calc |t-A| ≤ |t|+|A| := by simpa [sub_eq_add_neg] using abs_add_le t (-A)
         _ < 2*R := by linarith [abs_lt.mpr ht]
  have hi : IntegrableOn (fun t : ℝ => f (t-A)) I := by
    rw [← integrable_indicator_iff measurableSet_ball]
    have h := (measurePreserving_add_right (volume : Measure ℝ) (-A)).integrable_comp_of_integrable
      ((integrable_indicator_iff measurableSet_ball).mpr (linePower_integrable (2*R)))
    convert h using 1
    funext t
    simp [f,indicator,Real.dist_eq,sub_eq_add_neg]
  refine ⟨hi.mono_set hI,?_⟩
  calc
    _ ≤ ∫ t in I, f (t-A) := setIntegral_mono_set hi
      (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (abs_nonneg (t-A)) _)
      (Filter.Eventually.of_forall hI)
    _ = ∫ t in ball (0:ℝ) (2*R), f t := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      have h := (measurePreserving_add_right (volume:Measure ℝ) (-A)).integral_comp
        (Homeomorph.addRight (-A)).measurableEmbedding ((ball (0:ℝ) (2*R)).indicator f)
      convert h using 1
      apply integral_congr_ae
      filter_upwards with t
      simp [indicator,Real.dist_eq,sub_eq_add_neg]

/-- Uniform inverse-power control along a unit-speed line, including sources
on that line. The exceptional point of its scalar projection is null. -/
theorem logKernelMajorant_line {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (c y e : Plane) (he : ‖e‖ = 1) (hy : y ∈ closedBall c R) :
    IntegrableOn (fun t : ℝ => logKernelMajorant D (c+t • e-y)) (Ioo (-R) R) ∧
    (∫ t in Ioo (-R) R, logKernelMajorant D (c+t • e-y)) ≤
      2*R + D^(1/2:ℝ)*(∫ t in ball (0:ℝ) (2*R), |t|^(-(1/2:ℝ))) := by
  let A := inner ℝ (y-c) e
  have hA : |A| ≤ R := by
    calc |A| ≤ ‖y-c‖*‖e‖ := abs_real_inner_le_norm _ _
         _ = ‖y-c‖ := by rw [he,mul_one]
         _ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hy
  obtain ⟨hi,hle⟩ := linePower_shift_integrable hA hR
  have hpt : ∀ᵐ t ∂volume.restrict (Ioo (-R) R),
      logKernelMajorant D (c+t • e-y) ≤ 1+D^(1/2:ℝ)*|t-A|^(-(1/2:ℝ)) := by
    filter_upwards [ae_restrict_of_ae ((volume:Measure ℝ).ae_ne A)] with t ht
    have hp : |t-A| ≤ ‖c+t • e-y‖ := by
      have h := abs_real_inner_le_norm (c+t • e-y) e
      have hinner : inner ℝ (c+t • e-y) e = t-A := by
        unfold A
        simp [inner_sub_left,inner_add_left,real_inner_smul_left,he]
        ring
      simpa [hinner,he] using h
    unfold logKernelMajorant
    apply add_le_add (le_refl 1)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr ht)) hp
        (show -(1/2:ℝ) ≤ 0 by norm_num)) (Real.rpow_nonneg hD.le _)
  have hi' : IntegrableOn (fun t : ℝ => 1 + D^(1/2:ℝ)*|t-A|^(-(1/2:ℝ))) (Ioo (-R) R) :=
    (integrableOn_const (by simp)).add (hi.const_mul _)
  have hm : AEStronglyMeasurable (fun t : ℝ => logKernelMajorant D (c+t • e-y))
      (volume.restrict (Ioo (-R) R)) :=
    ((logKernelMajorant_measurable D).comp (by fun_prop)).aestronglyMeasurable
  have hg : IntegrableOn (fun t : ℝ => logKernelMajorant D (c+t • e-y)) (Ioo (-R) R) := by
    apply hi'.mono' hm
    filter_upwards [hpt] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg (logKernelMajorant_nonneg hD.le _)] using ht
  refine ⟨hg,?_⟩
  calc
    _ ≤ ∫ t in Ioo (-R) R, 1+D^(1/2:ℝ)*|t-A|^(-(1/2:ℝ)) :=
      integral_mono_ae hg hi' hpt
    _ = (2*R) + D^(1/2:ℝ)*(∫ t in Ioo (-R) R, |t-A|^(-(1/2:ℝ))) := by
      rw [integral_add (integrableOn_const (by simp)) (hi.const_mul _),integral_const_mul]
      simp [hR.le]
      ring
    _ ≤ _ := by gcongr

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
