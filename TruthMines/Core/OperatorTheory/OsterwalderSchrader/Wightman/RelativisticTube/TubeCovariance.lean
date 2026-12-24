module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.LorentzMomentum

/-! Genuine covariance of the full jointly holomorphic forward tube.
The proof uses the actual flattened Fourier distribution and the
Euclidean adjoint of the physical Lorentz action. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function MeasureTheory FourierTransform
open scoped Topology BigOperators ContDiff SchwartzMap FourierTransform InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The inverse Fourier transform of a volume-preserving linear
inverse pullback is the exact adjoint pullback. -/
theorem fourierInv_adjoint_reparam (R : E≃L[ℝ]E) (hR : MeasurePreserving R volume volume)
    (f : 𝓢(E,ℂ)) :
    𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm f)=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (adjointEquiv R) (𝓕⁻ f) := by
  ext y
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  let Q (p : E) := Complex.exp ((↑(2*Real.pi*inner ℝ p y))*I)*f (R.symm p)
  calc
    _ = ∫ p,Q p := rfl
    _ = ∫ p,Q (R p) := (hR.integral_comp R.toHomeomorph.toMeasurableEquiv.measurableEmbedding Q).symm
    _ = _ := by
      simp only [Q,R.symm_apply_apply,adjointEquiv_apply,smul_eq_mul]
      apply integral_congr_ae
      filter_upwards with p
      rw [R.toContinuousLinearMap.adjoint_inner_right]
      rfl

theorem fourier_adjoint_reparam (R : E≃L[ℝ]E) (hR : MeasurePreserving R volume volume)
    (f : 𝓢(E,ℂ)) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (adjointEquiv R) f)=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm (𝓕 f) := by
  have h := fourierInv_adjoint_reparam R hR (𝓕 f)
  rw [fourierInv_fourier_eq] at h
  have hh := congrArg (fun g : 𝓢(E,ℂ)=>𝓕 g) h
  simpa only [fourier_fourierInv_eq] using hh.symm

theorem flatWightman_lorentz (U : DistributionFamily)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f)
    (L : Lorentz) (n : ℕ) (f : 𝓢(Flat n,ℂ)) :
    flatWightman U n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flatLorentz L n).symm f)=flatWightman U n f := by
  change U n (unflattenTest n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flatLorentz L n).symm f))=
    U n (unflattenTest n f)
  have he : unflattenTest n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flatLorentz L n).symm f)=
      actTest ⟨L,0⟩ n (unflattenTest n f) := by
    ext x
    simp [unflattenTest,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      flatLorentz_symm_apply,Poincare.inverse_apply,Function.comp_apply]
  rw [he,hCov]

theorem flatMomentumDistribution_lorentz (U : DistributionFamily)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f)
    (L : Lorentz) (n : ℕ) (f : 𝓢(Flat n,ℂ)) :
    flatMomentumDistribution U n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (adjointEquiv (flatLorentz L n)) f)=flatMomentumDistribution U n f := by
  change flatWightman U n (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (adjointEquiv (flatLorentz L n)) f))=flatWightman U n (𝓕 f)
  rw [fourier_adjoint_reparam _ (flatLorentz_measurePreserving L n),flatWightman_lorentz U hCov]

/-- The complexification of the actual real Lorentz map on the
consecutive complex four-vectors. -/
def complexLorentzGaps (L : Lorentz) (k : ℕ) (w : ComplexGaps k) : ComplexGaps k :=
  realGaps k (fun i=>L.linear (gapRe w i)) +
    Complex.I • realGaps k (fun i=>L.linear (gapIm w i))

theorem complexLorentzGaps_im (L : Lorentz) (k : ℕ) (w : ComplexGaps k) (i : Fin k) :
    gapIm (complexLorentzGaps L k w) i=L.linear (gapIm w i) := by
  ext μ
  simp [gapIm,complexLorentzGaps,realGaps,Complex.mul_im,smul_eq_mul]

theorem complexLorentzGaps_mem (L : Lorentz) (k : ℕ) {w : ComplexGaps k} (hw : w∈forwardTube k) :
    complexLorentzGaps L k w∈forwardTube k := by
  intro i
  rw [complexLorentzGaps_im]
  exact lorentz_openForward L (hw i)

theorem complexGaps_decompose {k : ℕ} (w : ComplexGaps k) :
    realGaps k (gapRe w)+I • realGaps k (gapIm w)=w := by
  funext i μ
  simp [realGaps,gapRe,gapIm,smul_eq_mul]
  rw [mul_comm I]
  exact Complex.re_add_im _

theorem complexPhase_realLorentz (L : Lorentz) (k : ℕ) (r : Tuples k) (p : Flat (k+1)) :
    complexPhase k (realGaps k (fun i=>L.linear (r i))) p=
      complexPhase k (realGaps k r) (adjointEquiv (flatLorentz L (k+1)) p) := by
  rw [complexPhase_realGaps,complexPhase_realGaps,pointPhase_apply,pointPhase_apply,
    inner_positiveAbsoluteLift,inner_positiveAbsoluteLift]
  have he : (∑ i : Fin k, inner ℝ (suffixMomentumAfter (k+1) (i.val+1) p) (L.linear (r i)))=
    ∑ i : Fin k,inner ℝ (suffixMomentumAfter (k+1) (i.val+1) (adjointEquiv (flatLorentz L (k+1)) p)) (r i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [flatLorentz_adjoint_suffix,L.linear.toContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [he]

theorem complexPhase_lorentz (L : Lorentz) (k : ℕ) (w : ComplexGaps k) (p : Flat (k+1)) :
    complexPhase k (complexLorentzGaps L k w) p=
      complexPhase k w (adjointEquiv (flatLorentz L (k+1)) p) := by
  rw [complexLorentzGaps,map_add,ContinuousLinearMap.add_apply,complexPhase_complex,
    complexPhase_realLorentz,complexPhase_realLorentz,←complexPhase_complex,←ContinuousLinearMap.add_apply,
    ←map_add,complexGaps_decompose]

/-- Full physical Lorentz covariance of the Fourier--Laplace
continuation, not merely covariance of the real boundary or of
imaginary-time-axis values. -/
theorem relativisticTubeValue_lorentz {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f)
    (L : Lorentz) (k : ℕ) {w : ComplexGaps k} (hw : w∈forwardTube k) :
    relativisticTubeValue U k (complexLorentzGaps L k w)=relativisticTubeValue U k w := by
  classical
  let z := complexLorentzGaps L k w
  let D : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ := flatMomentumDistribution U (k+1)
  let S := adjointEquiv (flatLorentz L (k+1))
  have hD := momentumConstraint_vanishing hU hSpec hCov k
  have hz : z∈forwardTube k := complexLorentzGaps_mem L k hw
  obtain ⟨C,hC⟩ := exists_forwardConeChart hz
  obtain ⟨C',hC'⟩ := exists_forwardConeChart hw
  let B i := C'.factor i ∘ S
  have hB (i : Option (Fin k)) : HasTemperateGrowth (B i) :=
    (C'.growth i).comp S.toContinuousLinearMap.hasTemperateGrowth
  have hB1 (i : Option (Fin k)) (p : Flat (k+1)) (hp : p∈momentumConstraint k i) :
      B i=ᶠ[𝓝 p] fun _=>1 :=
    (C'.one_near i (S p) (flatLorentz_adjoint_constraints L k i hp)).comp_tendsto
      S.continuous.continuousAt.tendsto
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ S (C'.packet w)
  rw [relativisticTubeValue_eq_chart hU hSpec hCov hz C hC,
    relativisticTubeValue_eq_chart hU hSpec hCov hw C' hC']
  change D (C.packet z)=D (C'.packet w)
  calc
    _ = D (SchwartzMap.smulLeftCLM ℂ (fun p=>∏ i,B i p) (C.packet z)) :=
      (product_cutoff_preserves_distribution D Finset.univ (momentumConstraint k) B
        (fun i _=>hB i) (fun i _=>hD i) (fun i _=>hB1 i) _).symm
    _ = D (SchwartzMap.smulLeftCLM ℂ C.cutoff f) := by
      congr 1
      ext p
      rw [SchwartzMap.smulLeftCLM_apply_apply (product_temperate _ _ (fun i _=>hB i)),
        SchwartzMap.smulLeftCLM_apply_apply C.cutoff_growth,C.packet_apply hC]
      change C'.cutoff (S p)*(C.cutoff p*Complex.exp (complexPhase k z p))=
        C.cutoff p*C'.packet w (S p)
      rw [C'.packet_apply hC',show complexPhase k z p=complexPhase k w (S p) by exact complexPhase_lorentz L k w p]
      ring
    _ = D f := C.remove_cutoff D hD f
    _ = _ := flatMomentumDistribution_lorentz U hCov L (k+1) (C'.packet w)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
