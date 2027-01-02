/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarPointwiseGradientZero
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import Mathlib.Tactic

/-! # Actual near-axis selected mass from a fixed compact chart

The moving near-axis rectangle is the exact affine image of a packed
subrectangle of a fixed compact chart. The actual normalized gradient
and source are nonnegative and integrable there. Their vanishing
compact masses therefore give vanishing selected physical masses. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem axis_scaled_laplacian {f : E₂→ℝ} {z : E₂} (h : ContDiffAt ℝ ∞ f z) (M : ℝ) :
    -Δ (fun x=>f x/M) z=(-Δ f z)/M := by
  have he : (fun x=>f x/M)=(M⁻¹)•f := by funext x;change f x/M=M⁻¹*f x;ring
  rw [he,InnerProductSpace.laplacian_smul _ (h.of_le (by simp))]
  simp only [smul_eq_mul]
  ring

private theorem normalized_axis_gradient_eq
    (S : ℕ→Space) (T : ∀n,GlobalTwist (S n)) (north : Bool)
    (r0 δ B d : ℝ) (a : ℕ→ℝ) (n : ℕ) (z : E₂) :
    ‖planarGradient (nativeOpenAxisNormalizedSigmaFamily S T north r0 δ B d a n) z‖=
      nativeOpenAxisGradient (S n) (nativeOpenAxisChart (S n) north (a n) z)/
        nativeCornerSequenceNormalization S T r0 δ B d n := by
  let M := nativeCornerSequenceNormalization S T r0 δ B d n
  let f := nativeOpenAxisReflectedSigma (S n) north (a n)
  have hM : 0<M := (by norm_num : (0:ℝ)<1).trans_le
    (nativeCornerSequenceNormalization_ge_one S T r0 δ B d n)
  rw [planarGradient_norm_fderiv]
  change ‖fderiv ℝ (fun w=>f w/M) z‖=_
  have he : (fun w=>f w/M)=fun w=>M⁻¹*f w := by funext w;ring
  have hfd : DifferentiableAt ℝ f z :=
    (nativeOpenAxisReflectedSigma_smooth (S n) north (a n)).differentiable (by simp) z
  rw [he,fderiv_const_mul hfd,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hM.le),
    nativeOpenAxisReflected_sigma_gradient,div_eq_inv_mul]

/-- Actual selected near-rectangle integrals tend to zero, conditional on
the genuine normalized compact gradient and source integral limits.
The width bound and strict physical margins concern the literal moving
axis window; no subsequence extraction or limit equation is assumed. -/
theorem nativeOpenAxis_near_window_mass_zero
    (S : ℕ→Space) (T : ∀n,GlobalTwist (S n)) (north : Bool)
    {r0 δ B d l eta : ℝ} (hr : 0<r0) (hrδ : r0≤δ) (hδπ : δ<Real.pi)
    (hB : 0≤B) (_hd : 0<d) (hη : 0<eta) (_hl : 0≤l)
    (hparam : ∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (a b : ℕ→ℝ)
    (_hvalid : ∀n,d≤a n∧a n≤b n∧b n≤(S n).μ*Real.pi-d)
    (hwidth : ∀ᶠ n in atTop,b n-a n≤l+eta/2)
    (hinterval : ∀ᶠ n in atTop,r0/8≤a n-eta/2 ∧ a n+l+eta/2≤(S n).μ*Real.pi-r0/8)
    (hS : Tendsto (fun n=>∫z in cornerPackedRect (-eta/2) (l+eta/2) 0 (r0/32),
      ‖planarGradient (nativeOpenAxisNormalizedSigmaFamily S T north r0 δ B d a n) z‖) atTop (𝓝 0))
    (hQ : Tendsto (fun n=>∫z in cornerPackedRect (-eta/2) (l+eta/2) 0 (r0/32),
      -Δ (fun w=>nativeOpenAxisReflectedW (S n) (T n) north (a n) B w/
        nativeCornerSequenceNormalization S T r0 δ B d n) z) atTop (𝓝 0)) :
    let P := fun n=>physicalTargetPoint (S n) ⁻¹' nativeOpenAxisWindow (S n) north (r0/32) (a n) (b n)
    let M := nativeCornerSequenceNormalization S T r0 δ B d
    Tendsto (fun n=>(∫z in P n,nativeOpenAxisGradient (S n) (physicalTargetPoint (S n) z))/M n) atTop (𝓝 0) ∧
    Tendsto (fun n=>(∫z in P n,nativeOpenAxisSquareDensity (S n) (T n) north B
      (physicalTargetPoint (S n) z))/M n) atTop (𝓝 0) := by
  let K := cornerPackedRect (-eta/2) (l+eta/2) 0 (r0/32)
  let P := fun n=>physicalTargetPoint (S n) ⁻¹' nativeOpenAxisWindow (S n) north (r0/32) (a n) (b n)
  let M := nativeCornerSequenceNormalization S T r0 δ B d
  let σ := nativeOpenAxisNormalizedSigmaFamily S T north r0 δ B d a
  let W := fun n=>nativeOpenAxisReflectedW (S n) (T n) north (a n) B
  let q := fun n (z:E₂)=>W n z/M n
  let G := fun n z=>‖planarGradient (σ n) z‖
  let H := fun n z=> -Δ (q n) z
  let Gp := fun n z=>nativeOpenAxisGradient (S n) (physicalTargetPoint (S n) z)
  let Hp := fun n z=>nativeOpenAxisSquareDensity (S n) (T n) north B (physicalTargetPoint (S n) z)
  have hδ : 0<δ := hr.trans_le hrδ
  have hK : IsCompact K := cornerPackedRect_compact _ _ _ _
  have hM (n : ℕ) : 0<M n := (by norm_num : (0:ℝ)<1).trans_le
    (nativeCornerSequenceNormalization_ge_one S T r0 δ B d n)
  have hbounds : ∀ᶠ n in atTop,
      (0≤(∫z in P n,Gp n z)/M n ∧ (∫z in P n,Gp n z)/M n≤∫z in K,G n z) ∧
      (0≤(∫z in P n,Hp n z)/M n ∧ (∫z in P n,Hp n z)/M n≤∫z in K,H n z) := by
    filter_upwards [hwidth,hinterval] with n hw hi
    let Q := cornerPackedRect 0 (b n-a n) 0 (r0/32)
    let A := nativeOpenAxisAffine north (a n)
    have hQm : MeasurableSet Q := (cornerPackedRect_compact _ _ _ _).measurableSet
    have hsub : Q⊆K := by
      intro z hz
      exact ⟨⟨(by linarith : -eta/2≤0).trans hz.1.1,hz.1.2.trans hw⟩,hz.2⟩
    have hdom (z : E₂) (hz : z∈K) : z∈nativeOpenAxisChartDomain (S n) (a n) δ := by
      change 0<a n+z 0 ∧ a n+z 0<(S n).μ*Real.pi ∧ |z 1|<δ
      exact ⟨by linarith [hz.1.1,hi.1],by linarith [hz.1.2,hi.2],
        by rw [abs_of_nonneg hz.2.1];linarith [hz.2.2]⟩
    have hdomπ (z : E₂) (hz : z∈K) : z∈nativeOpenAxisChartDomain (S n) (a n) Real.pi :=
      ⟨(hdom z hz).1,(hdom z hz).2.1,(hdom z hz).2.2.trans hδπ⟩
    have hW (z : E₂) (hz : z∈K) : ContDiffAt ℝ ∞ (W n) z :=
      nativeOpenAxisReflectedW_smoothAt (S n) (T n) north (a n) B (hdomπ z hz)
    have iG : IntegrableOn (G n) K volume := by
      have hs := nativeOpenAxisNormalizedSigmaFamily_smooth S T north r0 δ B d a n
      have hC : Continuous (fun z=>‖fderiv ℝ (σ n) z‖) := (hs.fderiv_right (m:=0) (by simp)).continuous.norm
      have he : G n=(fun z=>‖fderiv ℝ (σ n) z‖) := funext (planarGradient_norm_fderiv _)
      rw [he]
      exact hC.continuousOn.integrableOn_compact hK
    have hHs (z : E₂) (hz : z∈K) : H n z=(-Δ (W n) z)/M n := axis_scaled_laplacian (hW z hz) _
    have iH : IntegrableOn (H n) K volume := by
      have hC : ContinuousOn (H n) K := by
        refine ContinuousOn.congr ?_ (fun z hz=>hHs z hz)
        intro z hz
        exact ((nativeOpenAxisReflected_laplacian_continuousAt (S n) (T n) north (a n) B
          (hdomπ z hz)).neg.div_const _).continuousWithinAt
      exact hC.integrableOn_compact hK
    have nG : ∀z∈K,0≤G n z := fun z _=>norm_nonneg _
    have nH : ∀z∈K,0≤H n z := by
      intro z hz
      rw [hHs z hz]
      exact div_nonneg (neg_nonneg.mpr (nativeOpenAxisReflectedW_superharmonic
        (S n) (T n) north (a n) hδπ hB ((hparam n).2 north) (hdom z hz))) (hM n).le
    have hpre : A ⁻¹' P n=Q := by
      rw [show A=nativeOpenAxisAffine north (a n) from rfl,show P n=physicalTargetPoint (S n) ⁻¹'
        nativeOpenAxisWindow (S n) north (r0/32) (a n) (b n) from rfl,
        nativeOpenAxisHalfWindow_preimage,sub_self]
      rfl
    have hG (z : E₂) (_ : z∈Q) : G n z=Gp n (A z)/M n :=
      normalized_axis_gradient_eq S T north r0 δ B d a n z
    have hH (z : E₂) (hz : z∈Q) : H n z=Hp n (A z)/M n := by
      rw [hHs z (hsub hz),show -Δ (W n) z=Hp n (A z) from
        nativeOpenAxisReflected_W_laplacian (S n) (T n) north (a n) B (hdomπ z (hsub hz))]
    have eG : (∫z in Q,G n z)=(∫z in P n,Gp n z)/M n := by
      rw [setIntegral_congr_fun hQm hG,←hpre]
      calc
        _=∫z in P n,Gp n z/M n := polarAffine_preimage_integral _ _ _ (fun z=>Gp n z/M n) (P n)
        _=_ := integral_div _ _
    have eH : (∫z in Q,H n z)=(∫z in P n,Hp n z)/M n := by
      rw [setIntegral_congr_fun hQm hH,←hpre]
      calc
        _=∫z in P n,Hp n z/M n := polarAffine_preimage_integral _ _ _ (fun z=>Hp n z/M n) (P n)
        _=_ := integral_div _ _
    have bG : (∫z in Q,G n z)≤∫z in K,G n z :=
      setIntegral_mono_set iG ((ae_restrict_mem hK.measurableSet).mono nG) hsub.eventuallySubset
    have bH : (∫z in Q,H n z)≤∫z in K,H n z :=
      setIntegral_mono_set iH ((ae_restrict_mem hK.measurableSet).mono nH) hsub.eventuallySubset
    have g0 : 0≤∫z in Q,G n z := integral_nonneg_of_ae
      ((ae_restrict_mem hQm).mono fun z hz=>nG z (hsub hz))
    have h0 : 0≤∫z in Q,H n z := integral_nonneg_of_ae
      ((ae_restrict_mem hQm).mono fun z hz=>nH z (hsub hz))
    rw [eG] at bG g0
    rw [eH] at bH h0
    exact ⟨⟨g0,bG⟩,⟨h0,bH⟩⟩
  exact ⟨squeeze_zero' (hbounds.mono fun _ h=>h.1.1) (hbounds.mono fun _ h=>h.1.2) hS,
    squeeze_zero' (hbounds.mono fun _ h=>h.2.1) (hbounds.mono fun _ h=>h.2.2) hQ⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
