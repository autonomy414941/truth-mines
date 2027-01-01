/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapseLocalMass
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPotentialAbsorption
import Mathlib.Tactic

/-! # Local uniform bounds and vanishing signed source of the actual lapse

From the true mass bound and L²-small potential, absorb the actual
potential term on each fixed disk by the Green estimate. The genuine
reflected equation then gives a vanishing L⁴ Laplacian.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Interval BigOperators Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem continuous_lpNorm_pow_eq {f:E₂→ℝ}(hf:Continuous f)(μ:Measure E₂)
    {k:ℕ}(hk:0<k):
    lpNorm f (ENNReal.ofReal (k:ℝ)) μ ^ k=∫z,|f z|^k ∂μ:=by
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have h0:ENNReal.ofReal (k:ℝ)≠0:=by simpa using hk.ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal h0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal kp.le]
  simp only [Real.norm_eq_abs,Real.rpow_natCast]
  rw [←Real.rpow_natCast,←Real.rpow_mul (integral_nonneg fun _=>pow_nonneg (abs_nonneg _) _),
    inv_mul_cancel₀ kp.ne',Real.rpow_one]

private theorem potential_moment_zero (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {R:ℝ}{k:ℕ}(hk:0<k)
    (h:Tendsto (fun n=>lpNorm (orientedMicroscopicPotential (S n) (T n) (c n))
      (ENNReal.ofReal (k:ℝ)) (volume.restrict (ball (0:E₂) R))) atTop (𝓝 0)):
    Tendsto (fun n=>∫z in ball (0:E₂) R,|orientedMicroscopicPotential (S n) (T n) (c n) z|^k) atTop (𝓝 0):=by
  have H:=h.pow k
  rw [zero_pow hk.ne'] at H
  exact H.congr (fun n=>continuous_lpNorm_pow_eq (orientedMicroscopicPotential_smooth (S n) (T n) (c n)).continuous _ hk)

/-- Uniform local bound on the literal normalized reflected lapse.
The trace and potential inputs are exactly the limits supplied by
the logarithmic common subsequence. -/
theorem orientedMicroscopicLapse_disk_sup
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b:ℝ}(ha:0<a)(hb:b<Real.pi)(hc:∀n,c n∈Icc a b)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (htrace:∀r>0,∃ M≥0,∀ᶠ n in atTop,
      (∫y in Icc (-r) r,Real.exp (orientedMicroscopicQ (S n) (T n) (c n)
        (microscopicEuclidean (0,y))))≤M)
    (hV2:∀R>0,Tendsto (fun n=>lpNorm (orientedMicroscopicPotential (S n) (T n) (c n))
      (ENNReal.ofReal 2) (volume.restrict (ball (0:E₂) R))) atTop (𝓝 0))
    {R:ℝ}(hR:0<R):
    ∃M≥0,∀ᶠ n in atTop,∀z∈closedBall (0:E₂) (2*R),|orientedMicroscopicLapse (S n) (T n) (c n) z|≤M:=by
  let r:ℝ:=4*R
  have hr:0<r:=by dsimp [r];positivity
  obtain ⟨B,hB,hMass⟩:=orientedMicroscopicLapse_disk_L1 S T c ha hb hc hlim htrace hr
  let C:=64/(surfaceMass*r^2)
  have hC:0≤C:=div_nonneg (by norm_num) (mul_nonneg surfaceMass_pos.le (sq_nonneg _))
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  have hvT:=potential_moment_zero S T c (R:=r) (k:=2) (by decide) (by simpa using hV2 r hr)
  have hvSq:Tendsto (fun n=>∫z in ball (0:E₂) r,(orientedMicroscopicPotential (S n) (T n) (c n) z)^2) atTop (𝓝 0):=by
    simpa only [sq_abs] using hvT
  have hl := (Real.continuous_sqrt.continuousAt.tendsto.comp hvSq).const_mul (8*Real.sqrt surfaceMass*r)
  rw [Real.sqrt_zero,mul_zero] at hl
  filter_upwards [hMass,hl.eventually (gt_mem_nhds surfaceMass_pos)] with n hn hnSmall
  have H:=small_potential_interior_bound_global (u:=orientedMicroscopicLapse (S n) (T n) (c n))
    (V:=orientedMicroscopicPotential (S n) (T n) (c n))
    (orientedMicroscopicLapse_smooth (S n) (T n) (c n))
    (orientedMicroscopicPotential_smooth (S n) (T n) (c n)).continuous hr (0:E₂)
    (fun y _=>by
      have E:=orientedMicroscopicLapse_equation (S n) (T n) (c n) y
      linarith only [E]) hnSmall.le
  intro z hz
  have hz':z∈closedBall (0:E₂) (r/2):=by simpa only [r,show 4*R/2=2*R by ring] using hz
  exact (H z hz').trans (mul_le_mul_of_nonneg_left hn hC)

/-- Signed Laplacian of the actual lapse: compact-disk L⁴ membership
and convergence to zero, not a surrogate source. -/
theorem orientedMicroscopicLapse_laplacian_lp4_zero
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    (hsup:∀R>0,∃M≥0,∀ᶠ n in atTop,∀z∈closedBall (0:E₂) (2*R),
      |orientedMicroscopicLapse (S n) (T n) (c n) z|≤M)
    (hV4:∀R>0,Tendsto (fun n=>lpNorm (orientedMicroscopicPotential (S n) (T n) (c n))
      (ENNReal.ofReal 4) (volume.restrict (ball (0:E₂) R))) atTop (𝓝 0))
    {R:ℝ}(hR:0<R):
    (∀n,MemLp (Δ (orientedMicroscopicLapse (S n) (T n) (c n))) (ENNReal.ofReal 4)
      (volume.restrict (ball (0:E₂) (2*R)))) ∧
      Tendsto (fun n=>lpNorm (Δ (orientedMicroscopicLapse (S n) (T n) (c n)))
        (ENNReal.ofReal 4) (volume.restrict (ball (0:E₂) (2*R)))) atTop (𝓝 0):=by
  let u:=fun n=>orientedMicroscopicLapse (S n) (T n) (c n)
  let V:=fun n=>orientedMicroscopicPotential (S n) (T n) (c n)
  let r:=2*R
  let μ:=volume.restrict (ball (0:E₂) r)
  have hr:0<r:=by dsimp [r];positivity
  have uc(n:ℕ):Continuous (Δ (u n)):=
    laplacian_continuous (orientedMicroscopicLapse_smooth (S n) (T n) (c n))
  have vc(n:ℕ):Continuous (V n):=(orientedMicroscopicPotential_smooth (S n) (T n) (c n)).continuous
  have I(f:E₂→ℝ)(hf:Continuous f):Integrable (fun z=>|f z|^4) μ:=
    ((hf.abs.pow 4).continuousOn.integrableOn_compact (isCompact_closedBall (0:E₂) r)).mono_set ball_subset_closedBall
  have memL(n:ℕ):MemLp (Δ (u n)) (ENNReal.ofReal 4) μ:=by
    apply (integrable_norm_rpow_iff (uc n).aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).1
    simpa [Real.norm_eq_abs] using I _ (uc n)
  refine ⟨memL,?_⟩
  obtain ⟨M,hM,hm⟩:=hsup R hR
  have Vmom:Tendsto (fun n=>∫z,|V n z|^4 ∂μ) atTop (𝓝 0):=
    potential_moment_zero S T c (R:=r) (k:=4) (by decide) (by simpa using hV4 r hr)
  have VV:=Vmom.const_mul (M^4)
  rw [mul_zero] at VV
  have E:Tendsto (fun n=>∫z,|Δ (u n) z|^4 ∂μ) atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds VV
      (Eventually.of_forall fun _=>integral_nonneg fun _=>pow_nonneg (abs_nonneg _) _) ?_
    filter_upwards [hm] with n hn
    change (∫z in ball (0:E₂) r,|Δ (u n) z|^4)≤M^4*(∫z in ball (0:E₂) r,|V n z|^4)
    rw [←integral_const_mul]
    apply setIntegral_mono_on (I _ (uc n)) ((I _ (vc n)).const_mul _) measurableSet_ball
    intro z hz
    have eq:Δ (u n) z= -(V n z*u n z):=by
      have H:=orientedMicroscopicLapse_equation (S n) (T n) (c n) z
      change Δ (u n) z+V n z*u n z=0 at H
      linarith only [H]
    rw [eq,abs_neg,abs_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hn z (ball_subset_closedBall hz)) _) (pow_nonneg (abs_nonneg _) _)
  have L:= (Real.continuousAt_rpow_const 0 (4:ℝ)⁻¹ (Or.inr (by positivity))).tendsto.comp E
  rw [Real.zero_rpow (by norm_num: (4:ℝ)⁻¹≠0)] at L
  have eq(n:ℕ):lpNorm (Δ (u n)) (ENNReal.ofReal 4) μ=(∫z,|Δ (u n) z|^4 ∂μ)^(4:ℝ)⁻¹:=by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofReal_ne_top (uc n).aestronglyMeasurable]
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤4)]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact Real.rpow_natCast _ 4
  exact L.congr (fun n=>(eq n).symm)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
