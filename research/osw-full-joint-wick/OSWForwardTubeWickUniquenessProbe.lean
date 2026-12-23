import OSWForwardTubeFullEndpointProbe
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeActualKernel OSWForwardTubePolarMargin OSWForwardTubeRayGeometry
open OSWForwardTubeBoundarySupport OSWForwardTubeActualTemporalTransport OSWForwardTubeTemporalMatching
open OSWForwardTubeCorrectedEndpoint OSWForwardTubeAnalyticPairing OSWForwardTubeEuclideanClock
open OSWForwardTubeEuclideanRawClock OSWForwardTubeEuclideanChart OSWForwardTubeEuclideanDensity
open OSWForwardTubeEuclideanGlobal OSWForwardTubeFullRay OSWForwardTubeFullEndpoint

namespace OSWForwardTubeWickUniqueness

theorem rawWickPoint_continuous (n : ℕ) : Continuous (rawWickPoint n) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n × Fin 4=>ℂ)).symm.continuous.comp
  apply continuous_pi
  intro ij
  have hC (j : Fin 4) : Continuous (fun X : Tuples n=>(X ij.1 j:ℂ)) :=
    Complex.continuous_ofReal.comp
      ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4=>ℝ) j).continuous.comp (continuous_apply ij.1))
  change Continuous (fun X : Tuples n=>if ij.2=0 then (X ij.1 0:ℂ)*Complex.I else (X ij.1 ij.2:ℂ))
  by_cases hj : ij.2=0
  · have e : (fun X : Tuples n=>if ij.2=0 then (X ij.1 0:ℂ)*Complex.I else (X ij.1 ij.2:ℂ))=
      (fun X : Tuples n=>(X ij.1 0:ℂ))*(fun _=>Complex.I) := by funext X; simp [hj,Pi.mul_apply]
    rw [e]
    exact (hC 0).mul continuous_const
  · simpa only [if_neg hj] using hC ij.2

private theorem flat_of_chronological_support {k : ℕ} (f : Test (k+1))
    (hf : tsupport (f:Tuples (k+1)→ℂ)⊆{X | rawWickPoint (k+1) X ∈ forwardTube k}) :
    CollisionFlat f := by
  intro X hX
  obtain ⟨i,j,hij,he⟩ := hX
  have hn : X∉tsupport (f:Tuples (k+1)→ℂ) := by
    intro ht
    exact hij (((rawWickPoint_forward_iff X).mp (hf ht)).injective (congrArg (fun x : Euclidean4=>x 0) he))
  exact ⟨image_eq_zero_of_notMem_tsupport hn,
    fun r=>image_eq_zero_of_notMem_tsupport (fun hr=>hn (tsupport_iteratedFDeriv_subset r hr))⟩

/-- Any two Wick pairs of the same genuine Euclidean family agree
pointwise once the imaginary Euclidean clocks are strictly ordered.
This follows from equality on the actual collision-flat Schwartz tests. -/
theorem wickPairs_agree_ordered {F W V : ScalarFamily} {A B : (k : ℕ)→ComplexFlat (k+1)→ℂ}
    (hA : FullWickRelation F W A) (hB : FullWickRelation F V B) (k : ℕ) :
    EqOn (fun X=>A k (rawWickPoint (k+1) X)) (fun X=>B k (rawWickPoint (k+1) X))
      ((rawWickPoint (k+1))⁻¹'forwardTube k) := by
  let U := (rawWickPoint (k+1))⁻¹'forwardTube k
  let a (X : Tuples (k+1)) := A k (rawWickPoint (k+1) X)
  let b (X : Tuples (k+1)) := B k (rawWickPoint (k+1) X)
  have ho : IsOpen U := (forwardTube_open k).preimage (rawWickPoint_continuous _)
  have ha : ContinuousOn a U := (hA.forward_hol k).continuousOn.comp
    (rawWickPoint_continuous _).continuousOn (fun _ hx=>hx)
  have hb : ContinuousOn b U := (hB.forward_hol k).continuousOn.comp
    (rawWickPoint_continuous _).continuousOn (fun _ hx=>hx)
  have loc : LocallyIntegrableOn (fun X=>a X-b X) U (volume:Measure (Tuples (k+1))) :=
    (ha.sub hb).locallyIntegrableOn ho.measurableSet
  have H := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc
    (fun q hq hC ht=>by
      let r := Complex.ofRealCLM ∘ q
      have hr : HasCompactSupport r := hC.comp_left rfl
      have hS : tsupport r⊆U := (tsupport_comp_subset rfl q).trans ht
      let f : Test (k+1) := hr.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hq)
      have hf : CollisionFlat f := flat_of_chronological_support f hS
      have ea := hA.original_euclid k f hf
      have eb := hB.original_euclid k f hf
      have e : (fun X=>q X • (a X-b X))=(fun X=>a X*r X-b X*r X) := by
        funext X
        change r X*(a X-b X)=_
        ring
      have ea' : F (k+1) (fun _=>PUnit.unit) f=∫ X,a X*r X := ea
      have eb' : F (k+1) (fun _=>PUnit.unit) f=∫ X,b X*r X := eb
      have hInt (g : Tuples (k+1)→ℂ) (hg : ContinuousOn g U) : Integrable (fun X=>g X*r X) := by
        have hSupp : Function.support (fun X=>g X*r X)⊆tsupport r :=
          fun X hx=>subset_tsupport _ (right_ne_zero_of_mul hx)
        exact (integrableOn_iff_integrable_of_support_subset hSupp).mp
          (((hg.mono hS).mul f.continuous.continuousOn).integrableOn_compact hr)
      have hai := hInt a ha
      have hbi := hInt b hb
      rw [e,integral_sub hai hbi,←ea',←eb',sub_self])
  apply Measure.eqOn_open_of_ae_eq (μ:=(volume:Measure (Tuples (k+1)))) _ ho ha hb
  apply (ae_restrict_iff' ho.measurableSet).mpr
  filter_upwards [H] with X hX hXU
  exact sub_eq_zero.mp (hX hXU)

/-- Only one holomorphic clock parameter is needed: varying it
along the imaginary axis stays on the Wick slice, and its real value
one restores *all* original real clock coordinates at once. -/
theorem wickPairs_agree_temporalRay {F W V : ScalarFamily}
    {A B : (k : ℕ)→ComplexFlat (k+1)→ℂ}
    (hA : FullWickRelation F W A) (hB : FullWickRelation F V B)
    {k : ℕ} (x y : Flat (k+1)) (hy : ForwardImaginary k y)
    (hySpace : ∀ i (j : Fin 3),y (i,j.succ)=0) {t : ℝ} (ht : 0<t) :
    A k (rayPoint (k+1) x y t)=B k (rayPoint (k+1) x y t) := by
  let n := k+1
  let X : Tuples n := fun i=>WithLp.toLp 2 (fun j=>if j=0 then t*y (i,0) else x (i,j))
  let C : ℂ→L[ℂ] ComplexFlat n := (ContinuousLinearMap.id ℂ ℂ).smulRight
    (WithLp.toLp 2 (fun (ij : Fin n × Fin 4)=>if ij.2=0 then (x (ij.1,0):ℂ) else 0))
  let p (w : ℂ) := rawWickPoint n X+C w
  have hp (w : ℂ) (i : Fin n) (j : Fin 4) : p w (i,j)=
      if j=0 then ((t*y (i,0):ℝ):ℂ)*Complex.I+w*(x (i,0):ℂ) else (x (i,j):ℂ) := by
    by_cases hj : j=0 <;>
      simp [p,C,X,rawWickPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hj]
  have hpD : Differentiable ℂ p := (differentiable_const _).add C.differentiable
  have hY : imaginary n (p 0)=t • y := by
    ext ⟨i,j⟩
    refine Fin.cases ?_ (fun j=>?_) j
    · simp [imaginary,hp,Complex.mul_im,PiLp.smul_apply,smul_eq_mul]
    · simp [imaginary,hp,Fin.succ_ne_zero,hySpace,PiLp.smul_apply]
  have hp0 : p 0∈forwardTube k := by
    change ForwardImaginary k (imaginary n (p 0))
    rw [hY]
    exact forwardImaginary_smul hy ht
  have hp1 : p 1=rayPoint n x y t := by
    ext ⟨i,j⟩
    refine Fin.cases ?_ (fun j=>?_) j
    · simp [hp,rayPoint,add_comm]
    · simp [hp,rayPoint,Fin.succ_ne_zero,hySpace]
  have hIm (w : ℂ) : imaginary n (p w)=imaginary n (p ((w.im:ℂ)*Complex.I)) := by
    ext ⟨i,j⟩
    by_cases hj : j=0 <;> simp [imaginary,hp,hj,Complex.mul_im]
  have hWk (s : ℝ) :
      p ((s:ℂ)*Complex.I)=rawWickPoint n (wickEuclideanCoordinates n (p ((s:ℂ)*Complex.I))) := by
    ext ⟨i,j⟩
    by_cases hj : j=0 <;> simp [hp,rawWickPoint,wickEuclideanCoordinates,hj,Complex.mul_im,Complex.ofReal_add] <;> ring
  let openP := p ⁻¹' forwardTube k
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp ((forwardTube_open k).preimage hpD.continuous) 0 hp0
  let S : Set ℂ := Complex.imCLM ⁻¹' Ioo (-r) r
  have hS : IsOpen S := isOpen_Ioo.preimage Complex.imCLM.continuous
  have hSsub (w : ℂ) (hw : w∈S) : p w∈forwardTube k := by
    have hIw : |w.im|<r := abs_lt.mpr hw
    have hM : (w.im:ℂ)*Complex.I∈Metric.ball 0 r := by
      simpa [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs] using hIw
    have H := hBall hM
    change ForwardImaginary k (imaginary n (p w))
    rw [hIm]
    exact H
  have h0 : (0:ℂ)∈S := by change -r<0 ∧ 0<r; constructor <;> linarith
  have h1 : (1:ℂ)∈S := by change -r<0 ∧ 0<r; constructor <;> linarith
  have hConv : Convex ℝ S := (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  let a (w : ℂ) := A k (p w)
  let b (w : ℂ) := B k (p w)
  have ha : AnalyticOnNhd ℂ a S := (Complex.analyticOnNhd_iff_differentiableOn hS).mpr
    (fun w hw=>(((hA.forward_hol k).differentiableAt
      ((forwardTube_open k).mem_nhds (hSsub w hw))).comp w (hpD w)).differentiableWithinAt)
  have hb : AnalyticOnNhd ℂ b S := (Complex.analyticOnNhd_iff_differentiableOn hS).mpr
    (fun w hw=>(((hB.forward_hol k).differentiableAt
      ((forwardTube_open k).mem_nhds (hSsub w hw))).comp w (hpD w)).differentiableWithinAt)
  have hClose : (0:ℂ)∈closure ({w : ℂ | a w=b w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let u := min ε r/2
    have hu : 0<u := by dsimp [u]; exact half_pos (lt_min hε hr)
    have heps : u<ε := by
      dsimp [u]
      linarith [min_le_left ε r]
    have hur : u<r := by
      dsimp [u]
      linarith [min_le_right ε r]
    let w := (u:ℂ)*Complex.I
    have hMem : w∈S := by
      change -r<w.im ∧ w.im<r
      dsimp [w]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
      exact ⟨by linarith,hur⟩
    have hW : a w=b w := by
      change A k (p w)=B k (p w)
      rw [show p w=rawWickPoint n (wickEuclideanCoordinates n (p w)) from hWk u]
      apply wickPairs_agree_ordered hA hB k
      change rawWickPoint n (wickEuclideanCoordinates n (p w))∈forwardTube k
      rw [←hWk u]
      exact hSsub w hMem
    refine ⟨w,⟨hW,?_⟩,?_⟩
    · exact Set.notMem_singleton_iff.mpr (mul_ne_zero (by exact_mod_cast hu.ne') Complex.I_ne_zero)
    · simpa [w,dist_zero_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] using heps
  have he := ha.eqOn_of_preconnected_of_mem_closure hb hConv.isPreconnected h0 hClose h1
  change A k (p 1)=B k (p 1) at he
  rwa [hp1] at he

#print axioms wickPairs_agree_ordered
#print axioms wickPairs_agree_temporalRay
end OSWForwardTubeWickUniqueness

namespace OSWForwardTubeWickUniqueness

/-- The vacuum term of a Wick pair is equality of the arity-zero
distributions. The empty-slot Haar measure has total mass one, so this
is precisely its zero-arity Wick condition. -/
def FullWickPair (F W : ScalarFamily) : Prop :=
  (∀ f : Test 0,W 0 (fun _=>PUnit.unit) f=F 0 (fun _=>PUnit.unit) f) ∧
    ∃ A,FullWickRelation F W A

theorem zero_arity_volume_one : (volume : Measure (Tuples 0)) univ=1 := by
  change (Measure.pi fun _ : Fin 0=>(volume:Measure Euclidean4)) univ=1
  rw [Measure.pi_univ]
  simp

theorem zero_arity_Wick_integral (f : Test 0) : (∫ X : Tuples 0,(1:ℂ)*f X)=f 0 := by
  have h : (fun X : Tuples 0=>(1:ℂ)*f X)=fun _=>f 0 := by
    funext X
    rw [Subsingleton.elim X 0,one_mul]
  rw [h,integral_const]
  change ((volume : Measure (Tuples 0)) univ).toReal • f 0=f 0
  rw [zero_arity_volume_one,ENNReal.toReal_one,one_smul]

/-- Uniqueness among arbitrary Wick pairs of the actual Euclidean
family, not merely among outputs of the native OS Hilbert construction
or among distributions satisfying a fixed analytic ansatz. -/
theorem fullWickPair_unique {F W V : ScalarFamily}
    (hW : FullWickPair F W) (hV : FullWickPair F V) : V=W := by
  obtain ⟨hW₀,A,hA⟩ := hW
  obtain ⟨hV₀,B,hB⟩ := hV
  funext n w
  have hw : w=(fun _=>PUnit.unit) := Subsingleton.elim _ _
  rw [hw]
  apply ContinuousLinearMap.ext
  intro f
  cases n with
  | zero => exact (hV₀ f).trans (hW₀ f).symm
  | succ k =>
    let v : Fin k→ℝ := fun _=>1
    let y := positiveTimeDirection v
    have hy : ForwardImaginary k y := positiveTimeDirection_forward (fun _=>one_pos)
    have hSp (i : Fin (k+1)) (j : Fin 3) : y (i,j.succ)=0 := by
      change -(0:ℝ)=0
      exact neg_zero
    let q := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1)).symm f
    have E : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1)) q=f := by
      ext X
      simp [q,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    have e : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
        (∫ x,B k (rayPoint (k+1) x y t)*q x)=∫ x,A k (rayPoint (k+1) x y t)*q x := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t∈Ioi (0:ℝ))
      congr 1
      funext x
      rw [wickPairs_agree_temporalRay hA hB x y hy hSp ht]
    have he := tendsto_nhds_unique ((hB.strict_ray k y hy q).congr' e) (hA.strict_ray k y hy q)
    change V (k+1) (fun _=>PUnit.unit) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1)) q)=
      W (k+1) (fun _=>PUnit.unit) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1)) q) at he
    rwa [E] at he

theorem corrected_OSII_full_Wightman_arbitrary_pair_unique {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) :
    ∃ W : ScalarFamily,CorrectedScalarFullWightman h W ∧ FullWickPair F W ∧
      ∀ V,FullWickPair F V→V=W := by
  obtain ⟨W,hW,_⟩ := corrected_OSII_existsUnique_full_scalar_Wightman h
  obtain ⟨_,hPos,_,_⟩ := hW.rprime
  have hP : FullWickPair F W := ⟨fun f=>(hPos.normalized f).trans (h.normalized _ f).symm,
    ⟨singleWickKernel W,hW.fullWick⟩⟩
  exact ⟨W,hW,hP,fun _ hV=>fullWickPair_unique hP hV⟩

#print axioms fullWickPair_unique
#print axioms corrected_OSII_full_Wightman_arbitrary_pair_unique
end OSWForwardTubeWickUniqueness

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open TruthMines.Core.MeasureTheory.GaugeTheory
open OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness

theorem wilson_corrected_full_osII_wick_pair_of_scale_estimates
    {I : Type*} {l : Filter I} [l.NeBot] {S : I→ScalarFamily} {F : ScalarFamily}
    (hlim : PointwiseScaleConvergence S l F) (hEst : ScalarSchwingerScaleEstimates l S)
    {N : ℕ} (β : I→ℝ) (μ : I→ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i,IsEvenTimePeriodicLimit N (β i) (μ i))
    (s : I→PositiveWord PUnit→futureObservables (SUN N))
    (hSampling : WilsonReflectedApproximation l S μ s) :
    ∃ h : ScalarOsterwalderSchrader F,∃ W : ScalarFamily,
      CorrectedScalarFullWightman h.correctedAxioms W ∧ FullWickPair F W ∧ ∀ V,FullWickPair F V→V=W := by
  let h : ScalarOsterwalderSchrader F := scalar_OS_of_scale_estimates hlim hEst
    (wilson_reflection_positive_schwinger_limit hlim hEst.permutations β μ law s hSampling)
  exact ⟨h,corrected_OSII_full_Wightman_arbitrary_pair_unique h.correctedAxioms⟩

#print axioms wilson_corrected_full_osII_wick_pair_of_scale_estimates
end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
