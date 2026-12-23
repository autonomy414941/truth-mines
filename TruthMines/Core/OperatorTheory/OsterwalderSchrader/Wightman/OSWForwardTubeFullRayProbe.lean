import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeRayBoundaryProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeMaskedModulationProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeSchwartzFubiniProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped SchwartzMap Topology FourierTransform BigOperators OSWForwardTubeSchwartzFeatures
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeActualKernel OSWForwardTubePolarMargin OSWForwardTubeJointMomentum
open OSWForwardTubeRaySchwartz OSWForwardTubeRayGeometry OSWForwardTubeRayBoundary
open OSWForwardTubePlaneModulation OSWForwardTubeMaskedModulation OSWForwardTubeMaskedExponential
open OSWForwardTubeSchwartzFubini OSWForwardTubeBoundarySupport OSWForwardTubeSchwartzFeatures

namespace OSWForwardTubeFullRay

variable {k : ℕ}

private theorem rayDamping_decay (M : ConeMask k) (y : Flat (k+1)) {a b t : ℝ} (ht : 0<t)
    (hM : ∀ p ∈ tsupport M.χ, a*‖p‖-b≤rayPair (k+1) y p) :
    ∀ p∈tsupport M.χ, (realDamping (rayPair (k+1) y) t p).re≤t*b-(t*a)*‖p‖ := by
  intro p hp
  rw [realDamping_apply,Complex.ofReal_re]
  have h := mul_le_mul_of_nonneg_left (hM p hp) ht.le
  linarith [show t*(a*‖p‖-b)= t*a*‖p‖-t*b by ring]

private theorem phaseLinear_eq_modulation (x y p : Flat (k+1)) (t : ℝ) :
    phaseLinear (k+1) (rayPoint (k+1) x y t) p =
      (realDamping (rayPair (k+1) y) t + planeMode x) p := by
  rw [phaseLinear_rayPoint,add_apply,realDamping_apply,planeMode_apply,rayPair_apply (k+1) x p,
    real_inner_comm p x]
  push_cast
  ring

/-- An actual spacetime test of the same holomorphic forward-tube
kernel equals its damped momentum distribution test. The interchange
is through finitely many true weighted jets, not pointwise convergence. -/
theorem forwardLaplace_ray_integrable_testing (T : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hT : Distribution.dsupport (fun f : 𝓢(Flat (k+1),ℂ)=>T f)⊆absoluteSpectrum k)
    (M : ConeMask k) {y : Flat (k+1)} (hy : ForwardImaginary k y)
    {a b : ℝ} (ha : 0<a) (hM : ∀ p∈tsupport M.χ, a*‖p‖-b≤rayPair (k+1) y p)
    (q : 𝓢(Flat (k+1),ℂ)) {t : ℝ} (ht : 0<t) :
    Integrable (fun x => forwardLaplace T (rayPoint (k+1) x y t)*q x) ∧
      (∫ x, forwardLaplace T (rayPoint (k+1) x y t)*q x) =
      T (raySpectralTest M y ha hM (𝓕⁻ q) t) := by
  let v := realDamping (rayPair (k+1) y) t
  let d := rayDamping_decay M y ht hM
  let f := maskedModulation M.smoothGrowth v (mul_pos ht ha) (t*b) d
  have hF (x : Flat (k+1)) : forwardLaplace T (rayPoint (k+1) x y t)=T (f x) := by
    have h₁ (p : Flat (k+1)) (hp : p∈tsupport M.χ) :
        (phaseLinear (k+1) (rayPoint (k+1) x y t) p).re≤t*b-(t*a)*‖p‖ := by
      rw [phaseLinear_eq_modulation,add_apply,Complex.add_re,planeMode_re,add_zero]
      exact d p hp
    let N : AdmissibleMask (k:=k) (rayPoint (k+1) x y t) := ⟨M,t*a,t*b,mul_pos ht ha,h₁⟩
    rw [forwardLaplace_eq T hT (rayPoint_in_forwardTube x y hy ht) N]
    congr 1
    ext p
    change M.χ p*Complex.exp (phaseLinear (k+1) (rayPoint (k+1) x y t) p)=
      M.χ p*Complex.exp ((v+planeMode x) p)
    rw [phaseLinear_eq_modulation]
  let w := fun x : Flat (k+1)=>q x • f x
  let q' := raySpectralTest M y ha hM (𝓕⁻ q) t
  have hint (i j : ℕ) : Integrable (fun x=>weightedJet i j (w x)) volume :=
    maskedModulation_integrable_jets (μ:=volume) M.smoothGrowth v (mul_pos ht ha) (t*b) d q i j
  have he (p : Flat (k+1)) : q' p=∫ x,w x p := by
    have hf : (𝓕⁻ q) p = ∫ x : Flat (k+1),Complex.exp (planeMode x p)*q x := by
      rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
      simp only [planeMode_apply,smul_eq_mul]
    rw [show q' p=(M.χ p*Complex.exp (v p))*(𝓕⁻ q) p by
      dsimp [q',v]; rw [raySpectralTest_apply _ _ _ _ _ ht]; ring,
      hf,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [w,smul_apply,smul_eq_mul,f,maskedModulation,maskedExponential_apply,
      add_apply,Complex.exp_add]
    ring
  have hId : (fun x=>forwardLaplace T (rayPoint (k+1) x y t)*q x) = fun x=>T (w x) := by
    funext x
    rw [hF]
    change T (f x)*q x=T (q x • f x)
    rw [T.map_smul]
    exact mul_comm _ _
  rw [hId]
  exact distribution_integrable_integral_of_jets T w hint q' he

theorem forwardLaplace_ray_testing (T : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hT : Distribution.dsupport (fun f : 𝓢(Flat (k+1),ℂ)=>T f)⊆absoluteSpectrum k)
    (M : ConeMask k) {y : Flat (k+1)} (hy : ForwardImaginary k y)
    {a b : ℝ} (ha : 0<a) (hM : ∀ p∈tsupport M.χ, a*‖p‖-b≤rayPair (k+1) y p)
    (q : 𝓢(Flat (k+1),ℂ)) {t : ℝ} (ht : 0<t) :
    (∫ x, forwardLaplace T (rayPoint (k+1) x y t)*q x) =
      T (raySpectralTest M y ha hM (𝓕⁻ q) t) :=
  (forwardLaplace_ray_integrable_testing T hT M hy ha hM q ht).2

theorem flatRay_kernel_integrable {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) {y : Flat (k+1)}
    (hy : ForwardImaginary k y) (q : 𝓢(Flat (k+1),ℂ)) {t : ℝ} (ht : 0<t) :
    Integrable (fun x=>forwardLaplace ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ))
      (rayPoint (k+1) x y t)*q x) := by
  obtain ⟨M,a,b,ha,hb,hM,_⟩ := flatRay_momentum_boundary hW hInv hy
  exact (forwardLaplace_ray_integrable_testing _ (joint_suffix_forward_spectrum hW hInv k)
    M hy ha hM q ht).1

/-- The full complex forward tube reconstructs the same absolute
Wightman distribution on arbitrary joint Schwartz tests along
every strict future-cone ray. The cone direction is not required
to be parallel to the fixed time axis. -/
theorem flatRay_kernel_boundary {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) {y : Flat (k+1)}
    (hy : ForwardImaginary k y) (q : 𝓢(Flat (k+1),ℂ)) :
    Tendsto (fun t=>∫ x, forwardLaplace ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ))
      (rayPoint (k+1) x y t)*q x) (𝓝[>] (0:ℝ)) (𝓝 (flatBoundary W k q)) := by
  obtain ⟨M,a,b,ha,hb,hM,h⟩ := flatRay_momentum_boundary hW hInv hy
  let T := ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ))
  apply (h q).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  exact (forwardLaplace_ray_testing T (joint_suffix_forward_spectrum hW hInv k) M hy ha hM q ht).symm

#print axioms forwardLaplace_ray_testing
#print axioms flatRay_kernel_boundary
end OSWForwardTubeFullRay
