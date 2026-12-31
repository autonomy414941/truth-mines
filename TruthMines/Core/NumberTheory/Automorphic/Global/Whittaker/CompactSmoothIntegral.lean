/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.SmoothParameterIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Actual smooth compact parameter integration

Jointly smooth integrands of fixed compact support permit exact partial jets.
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

/-- Partial derivatives in the first variable of a smooth map on a product of open sets. -/
theorem iteratedFDeriv_section_prod_open
    {A B V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set A} {t : Set B} (hs : IsOpen s) (ht : IsOpen t)
    (f : A × B → V) (hf : ContDiffOn ℝ ∞ f (s ×ˢ t))
    (m : ℕ) (x : A) (hx : x ∈ s) (z : B) (hz : z ∈ t) :
    iteratedFDeriv ℝ m (fun a => f (a,z)) x =
      (iteratedFDeriv ℝ m f (x,z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ A B) := by
  let L := ContinuousLinearMap.inl ℝ A B
  let W := (fun b : B => b + z) ⁻¹' t
  let g (p : A × B) := f (p + (0,z))
  have hW : IsOpen W := ht.preimage (continuous_id.add continuous_const)
  have hg : ContDiffOn ℝ ∞ g (s ×ˢ W) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun p hp => ⟨by simpa using hp.1,hp.2⟩)
  have hpre : L ⁻¹' (s ×ˢ W) = s := by
    ext a
    simp [L,W,hz]
  have hL : L x ∈ s ×ˢ W := by
    simp [L,W,hx,hz]
  have h := L.iteratedFDerivWithin_comp_right hg (hs.prod hW).uniqueDiffOn
    (show UniqueDiffOn ℝ (L ⁻¹' (s ×ˢ W)) from hpre.symm ▸ hs.uniqueDiffOn)
    hL (i:=m) (by simp)
  rw [hpre,iteratedFDerivWithin_of_isOpen m hs hx,
    iteratedFDerivWithin_of_isOpen m (hs.prod hW) hL] at h
  have he : g ∘ L = (fun a => f (a,z)) := by
    funext a
    change f ((a,0)+(0,z)) = f (a,z)
    simp
  have hgx : iteratedFDeriv ℝ m g (L x) = iteratedFDeriv ℝ m f (x,z) := by
    rw [show g = (fun p => f (p+(0,z))) from rfl,iteratedFDeriv_comp_add_right]
    congr
    simp [L]
  rw [he,hgx] at h
  exact h

omit [FiniteDimensional ℝ A] in
/-- Partial jets from the full jet and the inclusion of the parameter space. -/
theorem iteratedFDeriv_section_prod {s : Set A} (hs : IsOpen s) (F : A×V→E)
    (hF : ContDiffOn ℝ ∞ F (s×ˢuniv)) (m : ℕ) (x : A) (hx : x∈s) (z : V) :
    iteratedFDeriv ℝ m (fun a=>F (a,z)) x =
      (iteratedFDeriv ℝ m F (x,z)).compContinuousLinearMap
        (fun _=>ContinuousLinearMap.inl ℝ A V) :=
  iteratedFDeriv_section_prod_open hs isOpen_univ F hF m x hx z (mem_univ z)

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasureOnCompacts μ]

set_option maxHeartbeats 900000 in
omit [T2Space Z] [SecondCountableTopology Z] in
/-- Smooth parameter sections with jointly continuous partial jets and common compact support
can be integrated smoothly, with the exact Bochner integral jet at every order. -/
theorem smooth_integral_of_continuous_partialJets {s : Set A} (hs : IsOpen s)
    (F : A → Z → E) (hsection : ∀ z, ContDiffOn ℝ ∞ (fun a => F a z) s)
    (hJcont : ∀ m : ℕ, ContinuousOn
      (fun p : A × Z => iteratedFDeriv ℝ m (fun a => F a p.2) p.1) (s ×ˢ univ))
    {C : Set Z} (hC : IsCompact C) (hCclosed : IsClosed C)
    (hzero : ∀ x ∈ s, ∀ z ∉ C, F x z = 0) :
    ContDiffOn ℝ ∞ (fun x => ∫ z, F x z ∂μ) s ∧
      ∀ m (x : A), x ∈ s → ∀ w : Fin m → A,
        iteratedFDeriv ℝ m (fun x => ∫ z, F x z ∂μ) x w =
          ∫ z, iteratedFDeriv ℝ m (fun a => F a z) x w ∂μ := by
  let J (x : A) (z : Z) (m : ℕ) := iteratedFDeriv ℝ m (fun a => F a z) x
  have hJzero (m : ℕ) (x : A) (hx : x∈s) (z : Z) (hz : z∉C) : J x z m=0 := by
    have he : (fun a=>F a z)=ᶠ[𝓝 x] (fun _=> (0:E)) := by
      filter_upwards [hs.mem_nhds hx] with a ha
      exact hzero a ha z hz
    have hm := (he.iteratedFDeriv ℝ m).eq_of_nhds
    change J x z m=iteratedFDeriv ℝ m (fun _ : A=>(0:E)) x at hm
    rw [hm]
    cases m with
    | zero => ext w; simp
    | succ m => rw [iteratedFDeriv_const_of_ne (by simp)]; rfl
  refine contDiffOn_integral_dominatedJets hs (fun x z=>F x z) J ?_ ?_ ?_ ?_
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
        (closure_minimal (fun z hz=>by by_contra hn; exact hz (hJzero m x hx z hn)) hCclosed)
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
      (integrable_indicator_iff hCclosed.measurableSet).mpr (integrableOn_const hC.measure_ne_top)
    refine ⟨D,Metric.closedBall_mem_nhds _ (by positivity),hDs,b,hb,?_⟩
    exact Eventually.of_forall fun z y hy=>by
      by_cases hz : z∈C
      · rw [show b z=M from indicator_of_mem hz _]
        exact hM (y,z) ⟨hy,hz⟩
      · rw [show b z=0 from indicator_of_notMem hz _,hJzero (m+1) y (hDs hy) z hz,norm_zero]

set_option maxHeartbeats 900000 in
omit [SecondCountableTopology Z] in
/-- Jointly smooth integrands of common compact support have exact smooth integral jets. -/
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
  exact smooth_integral_of_continuous_partialJets hs (fun x z => F (x,ι z)) hsection
    hJcont hC hC.isClosed hzero

end TruthMines.Core.NumberTheory.Automorphic.Global
end
