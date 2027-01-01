/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerEscapingPatchInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLocalDiskBounds
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientThreeHalves
import Mathlib.Tactic

/-! # Actual local inputs for escaping corner compactness

The individual normalization bound on the actual reflected
rectangles yields ordinary local signed-source and gradient
mass bounds, a genuinely vanishing gradient defect, and the
local three-halves moment. Applying the existing compactness
theorem gives a common gradient subsequence on both named
families of disks; no scalar value or trace limit is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem planarGradient_norm_fderiv (f:E₂→ℝ)(x:E₂):
    ‖planarGradient f x‖=‖fderiv ℝ f x‖:=by
  have H1:‖planarGradient f x‖^2=gradSq f x:=by
    rw [EuclideanSpace.norm_sq_eq]
    unfold gradSq
    apply Finset.sum_congr rfl
    intro i _
    simp [planarGradient,Real.norm_eq_abs,sq_abs]
  have H2:‖fderiv ℝ f x‖^2=gradSq f x:=gradientMagnitude_sq_eq_gradSq f x
  rw [←Real.sqrt_sq (norm_nonneg (planarGradient f x)),H1,←H2,Real.sqrt_sq (norm_nonneg _)]

/-- The actual local data needed by the common-gradient extraction
and by the subsequent retained-disc moment argument. -/
structure NativeCornerLocalDiskInputs (q sigma:ℕ→E₂→ℝ)(c:E₂)(R:ℝ):Prop where
  bounds : ∃ K N:ℝ,0≤K∧0≤N∧∀ᶠ n in atTop,
    ContDiffOn ℝ ∞ (q n) (ball c (4*R)) ∧
    (∫y in ball c (3*R),|Laplacian.laplacian (q n) y|)≤K ∧
    (∫y in ball c (3*R),‖planarGradient (q n) y‖)≤N
  defectIntegrable : ∀ᶠ n in atTop,IntegrableOn
    (fun x=>‖planarGradient (q n) x-planarGradient (sigma n) x‖) (ball c R)
  defectLimit : Tendsto (fun n=>∫x in ball c R,
    ‖planarGradient (q n) x-planarGradient (sigma n) x‖) atTop (𝓝 0)
  defectSquareIntegrable : ∀ᶠ n in atTop,IntegrableOn
    (fun x=>‖planarGradient (q n) x-planarGradient (sigma n) x‖^2) (ball c R)
  defectSquareLimit : Tendsto (fun n=>∫x in ball c R,
    ‖planarGradient (q n) x-planarGradient (sigma n) x‖^2) atTop (𝓝 0)
  sourceMoment : ∃K≥0,∀ᶠ n in atTop,
    IntegrableOn (fun x=>|Laplacian.laplacian (q n) x|) (ball c R)∧
    (∫x in ball c R,|Laplacian.laplacian (q n) x|)≤K
  gradientMass : ∃K≥0,∀ᶠ n in atTop,
    IntegrableOn (fun x=>‖planarGradient (q n) x‖) (ball c R)∧
    (∫x in ball c R,‖planarGradient (q n) x‖)≤K
  gradientMoment : ∃K≥0,∀ᶠ n in atTop,
    IntegrableOn (fun x=>‖planarGradient (q n) x‖^(3/2:ℝ)) (ball c R)∧
    (∫x in ball c R,‖planarGradient (q n) x‖^(3/2:ℝ))≤K

private theorem cornerEscaping_one_disk (M t:ℕ→ℝ)(f sigma:ℕ→OrbitPlane→ℝ)
    (hM : Tendsto M atTop atTop)(hM1:∀n,1≤M n)
    (c:E₂){R K C:ℝ}(hR:0<R)(hK:0≤K)(hC:0≤C)(U:ℕ→Set OrbitPlane)
    (hPatch:∀ᶠ n in atTop, ReflectedCornerPatchBounds (M n) K C (U n) (f n) (sigma n)∧
      closedBall c (4*R)⊆cornerShiftEquiv (t n) ⁻¹' U n):
    NativeCornerLocalDiskInputs (fun n=>cornerNormalizedPull (M n) (t n) (f n))
      (fun n=>cornerNormalizedPull (M n) (t n) (sigma n)) c R:=by
  let q:ℕ→E₂→ℝ:=fun n=>cornerNormalizedPull (M n) (t n) (f n)
  let s:ℕ→E₂→ℝ:=fun n=>cornerNormalizedPull (M n) (t n) (sigma n)
  let V:=ball c (3*R)
  let N:=K+Real.sqrt (C*K)*Real.sqrt (volume.real V)
  let E (n:ℕ)(x:E₂):ℝ:=‖planarGradient (q n) x-planarGradient (s n) x‖
  have hN:0≤N:=add_nonneg hK (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hOut(n:ℕ)(h:ReflectedCornerPatchBounds (M n) K C (U n) (f n) (sigma n)∧
      closedBall c (4*R)⊆cornerShiftEquiv (t n) ⁻¹' U n):=
    cornerNormalizedPull_local_disk_bounds (M:=M n) (t:=t n) (K:=K) (C:=C) (R:=R)
      (hM1 n) hK hC hR c (f n) (sigma n) (U n)
      h.1.meas h.1.smooth h.1.sigmaSmooth h.1.sourceNonneg h.1.sourceIntegrable
      h.1.sigmaGradientIntegrable h.1.sourceMass h.1.sigmaGradientMass h.1.defect h.2
  have hSub:ball c R⊆V:=ball_subset_ball (by linarith)
  have hQN(n:ℕ):K+Real.sqrt (C*K/M n)*Real.sqrt (volume.real V)≤N:=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (div_le_self (mul_nonneg hC hK) (hM1 n))) (Real.sqrt_nonneg _))
  have hLocal:∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball c (4*R))∧
      (∫x in V,|Laplacian.laplacian (q n) x|)≤K ∧
      (∫x in V,‖planarGradient (q n) x‖)≤N:=by
    filter_upwards [hPatch] with n hn
    obtain ⟨hq,hs,⟨hI,hB⟩,⟨hSI,hSB⟩,⟨hDI2,hDB2⟩,⟨hDI,hDB⟩,⟨hQI,hQB⟩⟩:=hOut n hn
    exact ⟨hq,hB,hQB.trans (hQN n)⟩
  have hDefI:∀ᶠ n in atTop,IntegrableOn (E n) (ball c R):=by
    filter_upwards [hPatch] with n hn
    obtain ⟨_,_,_,_,_,⟨hDI,_⟩,_⟩:=hOut n hn
    exact hDI.mono_set hSub
  have hInv:Tendsto (fun n=>(M n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hM
  have hScale:Tendsto (fun n=>C*K/M n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds (x:=C*K)).mul hInv
  have hDefSqI:∀ᶠ n in atTop,IntegrableOn (fun x=>E n x^2) (ball c R):=by
    filter_upwards [hPatch] with n hn
    obtain ⟨_,_,_,_,⟨hDI2,_⟩,_,_⟩:=hOut n hn
    exact hDI2.mono_set hSub
  have hDefSqLim:Tendsto (fun n=>∫x in ball c R,E n x^2) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall fun n=>integral_nonneg (fun _=>sq_nonneg _)) _ hScale
    filter_upwards [hPatch] with n hn
    obtain ⟨_,_,_,_,⟨hDI2,hDB2⟩,_,_⟩:=hOut n hn
    exact (setIntegral_mono_set hDI2 (Eventually.of_forall fun _=>sq_nonneg _) hSub.eventuallySubset).trans hDB2
  have hDefLim:Tendsto (fun n=>∫x in ball c R,E n x) atTop (𝓝 0):=by
    have hLim:Tendsto (fun n=>Real.sqrt (C*K/M n)*Real.sqrt (volume.real V)) atTop (𝓝 0):=by
      simpa only [Function.comp_apply,Real.sqrt_zero,zero_mul] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hScale).mul
          (tendsto_const_nhds (x:=Real.sqrt (volume.real V)))
    apply squeeze_zero' (Eventually.of_forall fun n=>integral_nonneg (fun _=>norm_nonneg _)) _ hLim
    filter_upwards [hPatch] with n hn
    obtain ⟨_,_,_,_,_,⟨hDI,hDB⟩,_⟩:=hOut n hn
    exact (setIntegral_mono_set hDI (Eventually.of_forall fun _=>norm_nonneg _) hSub.eventuallySubset).trans hDB
  have hSource:∀ᶠ n in atTop,
      IntegrableOn (fun x=>|Laplacian.laplacian (q n) x|) (ball c R)∧
        (∫x in ball c R,|Laplacian.laplacian (q n) x|)≤K:=by
    filter_upwards [hPatch] with n hn
    obtain ⟨_,_,⟨hI,hB⟩,_,_,_,_⟩:=hOut n hn
    exact ⟨hI.mono_set hSub,(setIntegral_mono_set hI
      (Eventually.of_forall fun _=>abs_nonneg _) hSub.eventuallySubset).trans hB⟩
  have hGradMass:∀ᶠ n in atTop,
      IntegrableOn (fun x=>‖planarGradient (q n) x‖) (ball c R)∧
      (∫x in ball c R,‖planarGradient (q n) x‖)≤N:=by
    filter_upwards [hPatch] with n hn
    obtain ⟨_,_,_,_,_,_,⟨hI,hB⟩⟩:=hOut n hn
    exact ⟨hI.mono_set hSub,(setIntegral_mono_set hI
      (Eventually.of_forall fun _=>norm_nonneg _) hSub.eventuallySubset).trans (hB.trans (hQN n))⟩
  obtain ⟨Km,hKm,hMoment⟩:=gradient_threeHalves_bound hR hK hN
  have hGrad:∀ᶠ n in atTop,
      IntegrableOn (fun x=>‖planarGradient (q n) x‖^(3/2:ℝ)) (ball c R)∧
        (∫x in ball c R,‖planarGradient (q n) x‖^(3/2:ℝ))≤Km:=by
    filter_upwards [hLocal] with n hn
    have hg:(∫x in V,‖fderiv ℝ (q n) x‖)≤N:=by
      simpa only [planarGradient_norm_fderiv] using hn.2.2
    simpa only [planarGradient_norm_fderiv] using hMoment c (q n) hn.1 hn.2.1 hg
  exact ⟨⟨K,N,hK,hN,hLocal⟩,hDefI,hDefLim,hDefSqI,hDefSqLim,⟨K,hK,hSource⟩,⟨N,hN,hGradMass⟩,⟨Km,hKm,hGrad⟩⟩

theorem nativeCornerEscaping_local_disk_inputs
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12)):
    (∀j,NativeCornerLocalDiskInputs (nativeCornerNormalizedAxisFamily S T left north r0 δ B d t)
      (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t) (A.center j) (A.radius j))∧
    (∀j,NativeCornerLocalDiskInputs (nativeCornerNormalizedHorizonFamily S T left north r0 δ B d t)
      (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t) (H.center j) (H.radius j)):=by
  obtain ⟨hA,hH⟩:=nativeCornerEscaping_patch_inputs S T left north hr hry hrδ hδ hδπ hB hd hparam t ht A H
  let M:=nativeCornerSequenceNormalization S T r0 δ B d
  have hM1(n:ℕ):1≤M n:=nativeCornerSequenceNormalization_ge_one S T r0 δ B d n
  constructor
  · intro j
    obtain ⟨K,hK,hP⟩:=hA j
    exact cornerEscaping_one_disk M t (fun n=>logCornerW (S n) (T n) left north r0 (axisSquareEta B))
      (fun n=>logCornerSigma (S n) left north r0) hM hM1 (A.center j) (A.positive j)
      hK (axisDefectConstant_nonneg B)
      (fun n=>nativeCornerAxisWideRect (t n+A.center j 0-4*A.radius j)
        (t n+A.center j 0+4*A.radius j)) hP
  · intro j
    obtain ⟨K,hK,hP⟩:=hH j
    exact cornerEscaping_one_disk M t (fun n=>logCornerw (S n) (T n) left north r0)
      (fun n=>logCornerSigma (S n) left north r0) hM hM1 (H.center j) (H.positive j)
      hK (by norm_num:0≤(1:ℝ))
      (fun n=>nativeCornerHorizonWideRect (t n+H.center j 0-4*H.radius j)
        (t n+H.center j 0+4*H.radius j)) hP

/-- Actual common-gradient subsequence of the three normalized
fields in the escaping corner case, on the genuine countable
axis and horizon disk covers. -/
theorem nativeCornerEscaping_commonGradient
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12)):
    let q:=nativeCornerNormalizedAxisFamily S T left north r0 δ B d t
    let w:=nativeCornerNormalizedHorizonFamily S T left north r0 δ B d t
    let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃g:E₂→E₂,Measurable g∧
      (∀j,CommonGradientDiskLimit q sigma ψ g (A.center j) (A.radius j))∧
      (∀j,CommonGradientDiskLimit w sigma ψ g (H.center j) (H.radius j)):=by
  obtain ⟨hA,hH⟩:=nativeCornerEscaping_local_disk_inputs S T left north hr hry hrδ hδ hδπ hB hd hparam t ht hM A H
  exact exists_two_patch_commonGradient_L1_exhaustion _ _ _
    (nativeCornerNormalizedSigmaFamily_smooth S T left north hr δ B d t)
    A.center H.center A.radius H.radius A.positive H.positive
    (fun j=>(hA j).bounds) (fun j=>(hH j).bounds)
    (fun j=>⟨(hA j).defectIntegrable,(hA j).defectLimit⟩)
    (fun j=>⟨(hH j).defectIntegrable,(hH j).defectLimit⟩)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
