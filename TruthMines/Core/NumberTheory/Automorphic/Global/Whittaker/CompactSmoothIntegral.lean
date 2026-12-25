/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.SmoothParameterIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Actual smooth compact parameter integration
The parameter is a real finite-dimensional matrix chart, and the
integrated variable can be a genuine locally compact group mapped
continuously to its matrix coordinates.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {A V E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ A] in
/-- The exact partial jet of a smooth function is the full jet
precomposed with the inclusion of the parameter space. -/
theorem iteratedFDeriv_section_prod {s : Set A} (hs : IsOpen s) (F : A×V→E)
    (hF : ContDiffOn ℝ ∞ F (s×ˢuniv)) (m : ℕ) (x : A) (hx : x∈s) (z : V) :
    iteratedFDeriv ℝ m (fun a=>F (a,z)) x =
      (iteratedFDeriv ℝ m F (x,z)).compContinuousLinearMap
        (fun _=>ContinuousLinearMap.inl ℝ A V) := by
  let L := ContinuousLinearMap.inl ℝ A V
  let G (p : A×V) := F (p+(0,z))
  have hG : ContDiffOn ℝ ∞ G (s×ˢuniv) :=
    hF.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun p hp=>by simpa using hp)
  have hp : L ⁻¹' (s×ˢ(univ : Set V))=s := by ext a; simp [L]
  have hL : L x ∈ s×ˢ(univ : Set V) := by simp [L,hx]
  have h := L.iteratedFDerivWithin_comp_right hG (hs.prod isOpen_univ).uniqueDiffOn
    (show UniqueDiffOn ℝ (L ⁻¹' (s×ˢ(univ : Set V))) from hp.symm ▸ hs.uniqueDiffOn)
    hL (i:=m) (by simp)
  rw [hp,iteratedFDerivWithin_of_isOpen m hs hx,
    iteratedFDerivWithin_of_isOpen m (hs.prod isOpen_univ) hL] at h
  have hGx : iteratedFDeriv ℝ m G (L x)=iteratedFDeriv ℝ m F (x,z) := by
    rw [show G=(fun p=>F (p+(0,z))) from rfl,iteratedFDeriv_comp_add_right]
    congr
    simp [L]
  rw [hGx] at h
  have he : G ∘ L=(fun a=>F (a,z)) := by
    funext a
    change F ((a,0)+(0,z))=F (a,z)
    simp
  rw [he] at h
  exact h

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasureOnCompacts μ]

set_option maxHeartbeats 900000 in
omit [SecondCountableTopology Z] in
/-- A smooth matrix-coordinate integrand with a common compact support
in the integration variable gives a genuinely smooth Bochner integral,
and every partial derivative is the integral of the actual derivative. -/
theorem smooth_integral_compactSupport {s : Set A} (hs : IsOpen s)
    (F : A×V→E) (hF : ContDiffOn ℝ ∞ F (s×ˢuniv))
    (ι : Z→V) (hι : Continuous ι) {C : Set Z} (hC : IsCompact C)
    (hzero : ∀ x∈s,∀ z∉C,F (x,ι z)=0) :
    ContDiffOn ℝ ∞ (fun x=>∫ z,F (x,ι z) ∂μ) s ∧
      ∀ m (x : A),x∈s→∀ w : Fin m→A,
        iteratedFDeriv ℝ m (fun x=>∫ z,F (x,ι z) ∂μ) x w =
          ∫ z,iteratedFDeriv ℝ m (fun a=>F (a,ι z)) x w ∂μ := by
  let J (x : A) (z : Z) (m : ℕ) := iteratedFDeriv ℝ m (fun a=>F (a,ι z)) x
  have hsection (z : Z) : ContDiffOn ℝ ∞ (fun a=>F (a,ι z)) s :=
    hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun a ha=>⟨ha,mem_univ _⟩)
  have hJcont (m : ℕ) : ContinuousOn (fun p : A×Z=>J p.1 p.2 m) (s×ˢuniv) := by
    let L := ContinuousLinearMap.inl ℝ A V
    have hc : ContinuousOn (iteratedFDeriv ℝ m F) (s×ˢuniv) := by
      intro p hp
      exact ((hF.contDiffAt ((hs.prod isOpen_univ).mem_nhds hp)).iteratedFDeriv_right
        (m:=0) (i:=m) (by simp)).continuousAt.continuousWithinAt
    let R : ((A×V) [×m]→L[ℝ] E)→L[ℝ](A [×m]→L[ℝ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m=>L)
    have hc' : ContinuousOn (fun p : A×Z=>R (iteratedFDeriv ℝ m F (p.1,ι p.2))) (s×ˢuniv) :=
      R.continuous.comp_continuousOn (hc.comp (continuous_fst.prodMk
        (hι.comp continuous_snd)).continuousOn (fun p hp=>⟨hp.1,mem_univ _⟩))
    apply hc'.congr
    intro p hp
    exact iteratedFDeriv_section_prod hs F hF m p.1 hp.1 (ι p.2)
  have hJzero (m : ℕ) (x : A) (hx : x∈s) (z : Z) (hz : z∉C) : J x z m=0 := by
    have he : (fun a=>F (a,ι z))=ᶠ[𝓝 x] (fun _=> (0:E)) := by
      filter_upwards [hs.mem_nhds hx] with a ha
      exact hzero a ha z hz
    have hm := (he.iteratedFDeriv ℝ m).eq_of_nhds
    change J x z m=iteratedFDeriv ℝ m (fun _ : A=>(0:E)) x at hm
    rw [hm]
    cases m with
    | zero => ext w; simp
    | succ m => rw [iteratedFDeriv_const_of_ne (by simp)]; rfl
  refine contDiffOn_integral_dominatedJets hs (fun x z=>F (x,ι z)) J ?_ ?_ ?_ ?_
  · intro x hx z
    rfl
  · intro m x hx z
    have h := ((hsection z).contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right
      (m:=1) (i:=m) (by simp)
    have hd := (h.differentiableAt (by simp)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at hd
    exact hd
  · intro m x hx
    have hc : Continuous (fun z=>J x z m) :=
      (hJcont m).comp_continuous (continuous_const.prodMk continuous_id)
        (fun z=>⟨hx,mem_univ _⟩)
    have hsup : HasCompactSupport (fun z=>J x z m) :=
      hC.of_isClosed_subset isClosed_closure
        (closure_minimal (fun z hz=>by by_contra hn; exact hz (hJzero m x hx z hn)) hC.isClosed)
    exact hc.integrable_of_hasCompactSupport hsup
  · intro m x hx
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
    let D := Metric.closedBall x (r/2)
    have hD : IsCompact D := isCompact_closedBall _ _
    have hDs : D⊆s := fun a ha=>hrsub
      (Metric.closedBall_subset_ball (by linarith) ha)
    obtain ⟨M,hM⟩ := (hD.prod hC).exists_bound_of_continuousOn
      ((hJcont (m+1)).mono (prod_mono hDs (subset_univ C)))
    let b (z : Z) := C.indicator (fun _=>M) z
    have hb : Integrable b μ :=
      (integrable_indicator_iff hC.measurableSet).mpr (integrableOn_const hC.measure_ne_top)
    refine ⟨D,Metric.closedBall_mem_nhds _ (by positivity),hDs,b,hb,?_⟩
    exact Eventually.of_forall fun z y hy=>by
      by_cases hz : z∈C
      · rw [show b z=M from indicator_of_mem hz _]
        exact hM (y,z) ⟨hy,hz⟩
      · rw [show b z=0 from indicator_of_notMem hz _,hJzero (m+1) y (hDs hy) z hz,norm_zero]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
