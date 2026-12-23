import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeActualKernelProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeMaskedTaylorProbe

noncomputable section
open Filter Set Complex Asymptotics
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWForwardTubeActualKernel OSWForwardTubeJointMomentum OSWForwardTubeMaskedExponential
open OSWForwardTubeBoundarySupport OSWForwardTubeMaskedTaylor OSWForwardTubeExponentialTaylor
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe

namespace OSWForwardTubeAnalyticPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem distribution_finite_seminorm {T : 𝓢(E,ℂ)→L[ℂ]ℂ} :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0≤C ∧
      ∀ f, ‖T f‖≤ C*(∑ j∈s,SchwartzMap.seminorm ℂ j.1 j.2 f) := by
  classical
  let P := (normSeminorm ℂ ℂ).comp T.toLinearMap
  obtain ⟨s,C,_,h⟩ := Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ E ℂ) P
    (continuous_norm.comp T.continuous)
  refine ⟨s,(C:ℝ),by positivity,fun f=>?_⟩
  have e : (∑ j ∈ s, schwartzSeminormFamily ℂ E ℂ j) f =
      ∑ j ∈ s, SchwartzMap.seminorm ℂ j.1 j.2 f := by
    clear h
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => simp [Finset.sum_insert hj,schwartzSeminormFamily,ih]
  have hf := h f
  change ‖T f‖≤(C:ℝ)*(∑ j ∈ s,schwartzSeminormFamily ℂ E ℂ j) f at hf
  simpa only [e] using hf

/-- The first parameter derivative is the same Schwartz test times
the linear variation of its exponent. -/
def exponentialVariation (f : 𝓢(E,ℂ)) : (E→L[ℝ]ℂ) →ₗ[ℂ] 𝓢(E,ℂ) where
  toFun h := SchwartzMap.smulLeftCLM ℂ (h:E→ℂ) f
  map_add' h l := by
    ext p
    rw [SchwartzMap.add_apply,SchwartzMap.smulLeftCLM_apply_apply (h+l).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth,SchwartzMap.smulLeftCLM_apply_apply l.hasTemperateGrowth]
    exact add_smul _ _ _
  map_smul' c h := by
    ext p
    rw [SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply_apply (c • h).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth]
    exact mul_smul _ _ _

@[simp] theorem exponentialVariation_apply (f : 𝓢(E,ℂ)) (h : E→L[ℝ]ℂ) (p : E) :
    exponentialVariation f h p=h p*f p :=
  SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth f p

theorem distribution_maskedRemainder_bound (T : 𝓢(E,ℂ)→L[ℂ]ℂ) {χ : E→ℂ}
    (hχ : χ.HasTemperateGrowth) (v : E→L[ℝ]ℂ) {a : ℝ} (ha : 0<a) (b : ℝ)
    (hdec : ∀ p∈tsupport χ, (v p).re≤b-a*‖p‖) :
    ∃ C : ℝ, 0≤C ∧ ∀ h : E→L[ℝ]ℂ, ‖h‖≤1 → ‖h‖≤a/2 →
      ∀ f : 𝓢(E,ℂ), (∀ p, f p=χ p*exponentialRemainder v h p) → ‖T f‖≤C*‖h‖^2 := by
  classical
  obtain ⟨s,A,hA,hbound⟩ := distribution_finite_seminorm (T:=T)
  have hs (j : ℕ×ℕ) := maskedRemainder_bound hχ v ha b hdec j.1 j.2
  choose B hB hBbound using hs
  refine ⟨A*(∑ j∈s,B j),mul_nonneg hA (Finset.sum_nonneg fun j _=>hB j),fun h h₁ h₂ f hf=>?_⟩
  apply (hbound f).trans
  rw [mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hA
  apply Finset.sum_le_sum
  intro j _
  refine SchwartzMap.seminorm_le_bound ℂ j.1 j.2 f (mul_nonneg (hB j) (sq_nonneg _)) ?_
  have e : (f:E→ℂ)=(fun p=>χ p*exponentialRemainder v h p) := funext hf
  intro p
  rw [e]
  exact hBbound j h h₁ h₂ p

private theorem derivative_littleO_of_quadratic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : Y→ℂ} {D : Y→L[ℂ]ℂ} {z : Y} (C : ℝ) (hC : 0≤C)
    (h : ∀ᶠ y in 𝓝 (0 : Y), ‖f (z+y)-f z-D y‖≤C*‖y‖^2) :
    HasFDerivAt f D z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hn : Tendsto (fun y : Y => C*‖y‖) (𝓝 0) (𝓝 (0:ℝ)) := by
    simpa using (continuous_norm.tendsto (0:Y)).const_mul C
  filter_upwards [h,hn.eventually (Iio_mem_nhds hε)] with y hy hεy
  change ‖f (z+y)-f z-D y‖≤ε*‖y‖
  calc
    _ ≤ C*‖y‖^2 := hy
    _ = (C*‖y‖)*‖y‖ := by ring
    _ ≤ ε*‖y‖ := mul_le_mul_of_nonneg_right (le_of_lt hεy) (norm_nonneg _)

/-- Complex Fréchet holomorphy on the true joint forward tube. This
is not coordinatewise differentiability with real spatial slots. -/
theorem forwardLaplace_differentiableOn {k : ℕ} (T : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hT : Distribution.dsupport (fun f : 𝓢(Flat (k+1),ℂ)=>T f)⊆absoluteSpectrum k) :
    DifferentiableOn ℂ (forwardLaplace T) (forwardTube k) := by
  intro z hz
  obtain ⟨M,a,b,V,ha,hV,hzV,hdec⟩ := exists_locally_uniform_tube_mask hz
  let L := phaseLinear (k+1)
  let M₀ : AdmissibleMask (k:=k) z := ⟨M,a,b,ha,hdec z hzV⟩
  let l : ComplexFlat (k+1)→ₗ[ℂ]ℂ :=
    T.toLinearMap.comp ((exponentialVariation M₀.test).comp L.toLinearMap)
  let d : ComplexFlat (k+1)→L[ℂ]ℂ := ⟨l,l.continuous_of_finiteDimensional⟩
  obtain ⟨C,hC,hR⟩ := distribution_maskedRemainder_bound T M.smoothGrowth (L z) ha b (hdec z hzV)
  refine (derivative_littleO_of_quadratic (D:=d) (C*‖L‖^2) (by positivity) ?_).differentiableAt.differentiableWithinAt
  have hU : ∀ᶠ y : ComplexFlat (k+1) in 𝓝 0, z+y∈V∩forwardTube k := by
    have hc : Tendsto (fun y : ComplexFlat (k+1)=>z+y) (𝓝 0) (𝓝 z) := by
      have hc' : Continuous (fun y : ComplexFlat (k+1)=>z+y) := continuous_const.add continuous_id
      simpa only [add_zero] using hc'.tendsto (0:ComplexFlat (k+1))
    exact hc.eventually ((hV.inter (forwardTube_open k)).mem_nhds ⟨hzV,hz⟩)
  have hsmall : ∀ᶠ y : ComplexFlat (k+1) in 𝓝 0, ‖L y‖≤1 ∧ ‖L y‖≤a/2 := by
    have hc : Tendsto (fun y : ComplexFlat (k+1)=>‖L y‖) (𝓝 0) (𝓝 (0:ℝ)) := by
      simpa using (L.continuous.norm.tendsto (0:ComplexFlat (k+1)))
    have ha' : (0:ℝ)<min 1 (a/2) := lt_min one_pos (by positivity)
    exact (hc.eventually (Iio_mem_nhds ha')).mono fun _ h=>le_min_iff.mp (le_of_lt h)
  filter_upwards [hU,hsmall] with y hy hn
  let M₁ : AdmissibleMask (k:=k) (z+y) := ⟨M,a,b,ha,hdec (z+y) hy.1⟩
  let f := M₁.test - M₀.test - exponentialVariation M₀.test (L y)
  have hf (p : Flat (k+1)) : f p=M.χ p*exponentialRemainder (L z) (L y) p := by
    simp only [f,SchwartzMap.sub_apply,exponentialVariation_apply]
    change M.χ p*Complex.exp (L (z+y) p)-M.χ p*Complex.exp (L z p)-
      L y p*(M.χ p*Complex.exp (L z p))=_
    rw [exponentialRemainder,L.map_add]
    ring
  rw [forwardLaplace_eq T hT hy.2 M₁,forwardLaplace_eq T hT hz M₀]
  change ‖T M₁.test-T M₀.test-T (exponentialVariation M₀.test (L y))‖≤_
  rw [←T.map_sub,←T.map_sub]
  apply (hR (L y) hn.1 hn.2 f hf).trans
  calc
    _ ≤ C*(‖L‖*‖y‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm y) _) hC
    _ = _ := by ring

/-- Same absolute analytic kernel for the distribution from corrected
scalar OS-II, without enlarging the recalled Fourier support. -/
theorem actual_os_forwardTube_holomorphic {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) (k : ℕ) :
    DifferentiableOn ℂ
      (forwardLaplace (k:=k) ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ)))
      (forwardTube k) :=
  forwardLaplace_differentiableOn _ (joint_suffix_forward_spectrum hW hInv k)

#print axioms forwardLaplace_differentiableOn
#print axioms actual_os_forwardTube_holomorphic
end OSWForwardTubeAnalyticPairing
