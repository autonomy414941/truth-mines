module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeRaySchwartzProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeRayGeometryProbe

@[expose] public section

noncomputable section
open Complex Set Filter MeasureTheory Function
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWForwardTubeActualKernel OSWForwardTubeRaySchwartz OSWForwardTubeRayGeometry
open OSWForwardTubeLocality OSWForwardTubeJointMomentum OSWForwardTubePolarMargin OSWForwardTubeBoundarySupport

open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe

namespace OSWForwardTubeRayBoundary

variable {k : ℕ}

def cutTest (M : ConeMask k) (f : 𝓢(Flat (k+1),ℂ)) : 𝓢(Flat (k+1),ℂ) :=
  SchwartzMap.smulLeftCLM ℂ M.χ f

@[simp] theorem cutTest_apply (M : ConeMask k) (f : 𝓢(Flat (k+1),ℂ)) (p : Flat (k+1)) :
    cutTest M f p=M.χ p*f p :=
  SchwartzMap.smulLeftCLM_apply_apply M.smoothGrowth f p

theorem cutTest_tsupport (M : ConeMask k) (f : 𝓢(Flat (k+1),ℂ)) :
    tsupport (cutTest M f : Flat (k+1)→ℂ)⊆tsupport M.χ := by
  apply closure_minimal _ (isClosed_tsupport M.χ)
  intro p hp
  by_contra h
  exact hp (show cutTest M f p=0 by rw [cutTest_apply,image_eq_zero_of_notMem_tsupport h,zero_mul])

theorem cutTest_pairing (T : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hT : Distribution.dsupport (fun f : 𝓢(Flat (k+1),ℂ)=>T f)⊆absoluteSpectrum k)
    (M : ConeMask k) (f : 𝓢(Flat (k+1),ℂ)) : T (cutTest M f)=T f := by
  apply tempered_congr_near_support T M.openU (hT.trans M.includesSpectrum)
  intro p hp
  rw [cutTest_apply,M.oneOn hp,one_mul]

/-- Momentum test associated to the forward ray with the true joint
suffix spectrum. The cutoff can be discarded after taking the
distributional limit. -/
def raySpectralTest (M : ConeMask k) (y : Flat (k+1)) {a b : ℝ} (ha : 0<a)
    (hM : ∀ p∈tsupport M.χ, a*‖p‖-b≤rayPair (k+1) y p)
    (f : 𝓢(Flat (k+1),ℂ)) (t : ℝ) : 𝓢(Flat (k+1),ℂ) :=
  dampedSchwartz (cutTest M f) (rayPair (k+1) y) ha
    (fun p hp=>hM p (cutTest_tsupport M f hp)) t

@[simp] theorem raySpectralTest_apply (M : ConeMask k) (y : Flat (k+1)) {a b : ℝ} (ha : 0<a)
    (hM : ∀ p∈tsupport M.χ, a*‖p‖-b≤rayPair (k+1) y p)
    (f : 𝓢(Flat (k+1),ℂ)) {t : ℝ} (ht : 0<t) (p : Flat (k+1)) :
    raySpectralTest M y ha hM f t p=M.χ p*f p*Complex.exp (realDamping (rayPair (k+1) y) t p) := by
  unfold raySpectralTest
  rw [dampedSchwartz_apply _ _ ha _ ht,cutTest_apply]

theorem raySpectral_pairing_tendsto (T : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hT : Distribution.dsupport (fun f : 𝓢(Flat (k+1),ℂ)=>T f)⊆absoluteSpectrum k)
    (M : ConeMask k) (y : Flat (k+1)) {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (hM : ∀ p∈tsupport M.χ, a*‖p‖-b≤rayPair (k+1) y p)
    (f : 𝓢(Flat (k+1),ℂ)) :
    Tendsto (fun t=>T (raySpectralTest M y ha hM f t)) (𝓝[>] (0:ℝ)) (𝓝 (T f)) := by
  rw [←cutTest_pairing T hT M f]
  exact (T.continuous.tendsto (cutTest M f)).comp
    (dampedSchwartz_tendsto (cutTest M f) (rayPair (k+1) y) ha hb
      (fun p hp=>hM p (cutTest_tsupport M f hp)))

/-- No ordinary convergence of pointwise spectral integrals is
assumed. This is the distribution's limit on every genuine full
Schwartz test along any strictly future joint direction. -/
theorem flatRay_momentum_boundary {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) {y : Flat (k+1)}
    (hy : ForwardImaginary k y) :
    ∃ (M : ConeMask k) (a b : ℝ) (ha : 0<a) (_ : 0≤b)
      (hM : ∀ p∈tsupport M.χ, a*‖p‖-b≤rayPair (k+1) y p),
      ∀ f : 𝓢(Flat (k+1),ℂ),
        Tendsto (fun t=>flatBoundary W k (𝓕 (raySpectralTest M y ha hM (𝓕⁻ f) t)))
          (𝓝[>] (0:ℝ)) (𝓝 (flatBoundary W k f)) := by
  obtain ⟨M,a,b,ha,hb,hM⟩ := exists_uniform_rayMask hy
  refine ⟨M,a,b,ha,hb,hM,fun f=>?_⟩
  have h := raySpectral_pairing_tendsto
    ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ))
    (joint_suffix_forward_spectrum hW hInv k) M y ha hb hM (𝓕⁻ f)
  simpa only [ContinuousLinearMap.comp_apply,SchwartzMap.fourierTransformCLM_apply,
    FourierTransform.fourier_fourierInv_eq] using h

end OSWForwardTubeRayBoundary
