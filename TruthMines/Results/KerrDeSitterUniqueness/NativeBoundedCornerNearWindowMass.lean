/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerEscapingGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedDefects
import Mathlib.Tactic

/-! # Moving near-axis windows in a bounded unshifted corner

The actual raw gradient and signed source masses, divided by their
own positive normalization, equal the corresponding packed integrals.
A moving unit rectangle is a subset of the fixed compact rectangle;
the two nonnegative masses therefore inherit its vanishing limit.
No compactness, extraction, or constant-limit assertion is used here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The selected near-axis halves of the raw F and H integrals tend
to zero when their actual normalized compact integrals do. -/
theorem nativeBoundedCorner_near_window_mass_zero
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d C:ℝ}(hr:0<r0)(hrx:∀n,r0≤(S n).μ*Real.pi/2)(hry:r0≤Real.pi/3)
    (hrδ:r0≤δ)(hB:0≤B)
    (hb:∀n north p,p∈relativeAxisCollar north δ→
      |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:∀n,t n∈Icc 0 C)
    (hSig:Tendsto (fun n=>∫z in cornerPackedRect 0 (C+1) 0 (Real.pi/12),
      ‖planarGradient (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d (fun _=>0) n) z‖)
      atTop (𝓝 0))
    (hQ:Tendsto (fun n=>∫z in cornerPackedRect 0 (C+1) 0 (Real.pi/12),
      -Δ (nativeCornerNormalizedAxisFamily S T left north r0 δ B d (fun _=>0) n) z)
      atTop (𝓝 0)):
    Tendsto (fun n=>(∫p in Icc (t n) (t n+1)×ˢ Icc 0 (Real.pi/12),
      Real.sqrt (conformalDot 1 (logCornerSigma (S n) left north r0)
        (logCornerSigma (S n) left north r0) p)) /
      nativeCornerSequenceNormalization S T r0 δ B d n) atTop (𝓝 0) ∧
    Tendsto (fun n=>(∫p in Icc (t n) (t n+1)×ˢ Icc 0 (Real.pi/12),
      -conformalLaplacian 1 (logCornerW (S n) (T n) left north r0 (axisSquareEta B)) p) /
      nativeCornerSequenceNormalization S T r0 δ B d n) atTop (𝓝 0):=by
  let K:=cornerPackedRect 0 (C+1) 0 (Real.pi/12)
  let I:=Icc (0:ℝ) (C+1)×ˢ Icc 0 (Real.pi/12)
  let J:ℕ→Set OrbitPlane:=fun n=>Icc (t n) (t n+1)×ˢ Icc 0 (Real.pi/12)
  let M:=nativeCornerSequenceNormalization S T r0 δ B d
  let f:ℕ→OrbitPlane→ℝ:=fun n=>logCornerSigma (S n) left north r0
  let W:ℕ→OrbitPlane→ℝ:=fun n=>logCornerW (S n) (T n) left north r0 (axisSquareEta B)
  let F:ℕ→OrbitPlane→ℝ:=fun n p=>Real.sqrt (conformalDot 1 (f n) (f n) p)
  let H:ℕ→OrbitPlane→ℝ:=fun n p=>-conformalLaplacian 1 (W n) p
  let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d (fun _=>0)
  let q:=nativeCornerNormalizedAxisFamily S T left north r0 δ B d (fun _=>0)
  have hM(n:ℕ):0<M n:=(by norm_num : (0:ℝ)<1).trans_le
    (nativeCornerSequenceNormalization_ge_one S T r0 δ B d n)
  have hI:MeasurableSet I:=measurableSet_Icc.prod measurableSet_Icc
  have hIc:IsCompact I:=isCompact_Icc.prod isCompact_Icc
  have hJ(n:ℕ):MeasurableSet (J n):=measurableSet_Icc.prod measurableSet_Icc
  have hJI(n:ℕ):J n⊆I:=by
    intro p hp
    exact ⟨⟨(ht n).1.trans hp.1.1,by linarith [hp.1.2,(ht n).2]⟩,hp.2⟩
  have hpx(n:ℕ):r0<(S n).μ*Real.pi:=by nlinarith [hrx n,mul_pos (S n).μ_pos Real.pi_pos]
  have hpy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hb0(n:ℕ)(p:OrbitPlane)(hp:p∈relativeAxisCollar north r0):
      |nativeAxisNormalizedTwist (S n) (T n) north p|≤B:=by
    apply hb n north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      change p∈Icc 0 Real.pi×ˢ Icc 0 δ
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  have htheta(p:OrbitPlane)(hp:p∈I):p.2∈Ioo (-(Real.pi/2)) (Real.pi/2):=
    ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩
  have hs(n:ℕ):ContDiff ℝ ∞ (f n):=logCornerSigma_smooth_reflected _ _ _ hr
  have hsW(n:ℕ)(p:OrbitPlane)(hp:p∈I):ContDiffAt ℝ ∞ (W n) p:=
    logCornerW_reflected_smoothAt (S n) (T n) left north hr (hpx n) hpy _ hp.1.1 (htheta p hp)
  have hnH(n:ℕ)(p:OrbitPlane)(hp:p∈I):0≤H n p:=neg_nonneg.mpr
    (logCornerW_reflected_superharmonic (S n) (T n) left north hr (hpx n) hpy hB (hb0 n)
      hp.1.1 (htheta p hp))
  have hnF(n:ℕ)(p:OrbitPlane):0≤F n p:=Real.sqrt_nonneg _
  have hIF(n:ℕ):IntegrableOn (F n) I:=by
    have hcont:Continuous (F n):=Real.continuous_sqrt.comp
      ((continuous_const.mul ((orbD_smooth (hs n) 0).continuous.mul (orbD_smooth (hs n) 0).continuous)).add
        ((orbD_smooth (hs n) 1).continuous.mul (orbD_smooth (hs n) 1).continuous))
    exact hcont.continuousOn.integrableOn_compact hIc
  have hIH(n:ℕ):IntegrableOn (H n) I:=by
    have hcont:ContinuousOn (H n) I:=by
      intro p hp
      have hd (g:OrbitPlane→ℝ)(hg:ContDiffAt ℝ ∞ g p)(i:Fin 2):ContDiffAt ℝ ∞ (orbD i g) p:=
        (hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
      have hc:ContinuousAt (conformalLaplacian 1 (W n)) p:=
        (continuousAt_const.mul
          (hd _ (hd _ (hsW n p hp) 0) 0).continuousAt).add
          (hd _ (hd _ (hsW n p hp) 1) 1).continuousAt
      exact hc.neg.continuousWithinAt
    exact hcont.integrableOn_compact hIc
  have hpre:(cornerShiftEquiv 0)⁻¹' I=K:=by
    ext z
    change cornerShiftEquiv 0 z∈Icc 0 (C+1)×ˢ Icc 0 (Real.pi/12)↔
      z 0∈Icc 0 (C+1)∧z 1∈Icc 0 (Real.pi/12)
    rw [cornerShiftEquiv_apply,zero_add]
    rfl
  have eF(n:ℕ):(∫z in K,‖planarGradient (sigma n) z‖)=(∫p in I,F n p)/M n:=by
    rw [←hpre]
    calc
      _ = ∫z in (cornerShiftEquiv 0)⁻¹' I,F n (cornerShiftEquiv 0 z)/M n:=by
        apply setIntegral_congr_fun (hI.preimage (cornerShiftEquiv 0).measurable)
        intro z _
        exact cornerNormalizedPull_planarGradient_norm (hM n) 0 ((hs n).differentiable (by simp) _)
      _ = _ := by rw [integral_div,cornerShift_integral]
  have eH(n:ℕ):(∫z in K,-Δ (q n) z)=(∫p in I,H n p)/M n:=by
    rw [←hpre]
    calc
      _ = ∫z in (cornerShiftEquiv 0)⁻¹' I,H n (cornerShiftEquiv 0 z)/M n:=by
        apply setIntegral_congr_fun (hI.preimage (cornerShiftEquiv 0).measurable)
        intro z hz
        change -Δ (cornerNormalizedPull (M n) 0 (W n)) z=
          (-conformalLaplacian 1 (W n) (cornerShiftEquiv 0 z))/M n
        rw [cornerNormalizedPull_laplacian (M n) 0 (hsW n _ hz),neg_div]
      _ = _ := by rw [integral_div,cornerShift_integral]
  have HlimF:Tendsto (fun n=>(∫p in I,F n p)/M n) atTop (𝓝 0):=
    (funext eF) ▸ hSig
  have HlimH:Tendsto (fun n=>(∫p in I,H n p)/M n) atTop (𝓝 0):=
    (funext eH) ▸ hQ
  change Tendsto (fun n=>(∫p in J n,F n p)/M n) atTop (𝓝 0) ∧
    Tendsto (fun n=>(∫p in J n,H n p)/M n) atTop (𝓝 0)
  constructor
  · apply squeeze_zero (fun n=>div_nonneg (setIntegral_nonneg (hJ n) (fun p _=>hnF n p)) (hM n).le) _ HlimF
    intro n
    apply div_le_div_of_nonneg_right _ (hM n).le
    exact setIntegral_mono_set (hIF n) (Eventually.of_forall (hnF n)) (hJI n).eventuallySubset
  · apply squeeze_zero (fun n=>div_nonneg (setIntegral_nonneg (hJ n)
      (fun p hp=>hnH n p (hJI n hp))) (hM n).le) _ HlimH
    intro n
    apply div_le_div_of_nonneg_right _ (hM n).le
    exact setIntegral_mono_set (hIH n) ((ae_restrict_mem hI).mono (hnH n)) (hJI n).eventuallySubset

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
