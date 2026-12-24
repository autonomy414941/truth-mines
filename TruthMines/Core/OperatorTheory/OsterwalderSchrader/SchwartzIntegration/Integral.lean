module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Tempered-distribution pairing through integrable Schwartz jets -/

@[expose] public section

set_option autoImplicit false


noncomputable section
open Filter Set MeasureTheory
open scoped SchwartzMap Topology ContDiff BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.FeatureIntegral
open scoped TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem jet_at_integrable (w : X→𝓢(E,ℂ))
    (hInt : ∀ k n, Integrable (fun x=>weightedJet k n (w x)) μ) (n : ℕ) (p : E) :
    Integrable (fun x=>iteratedFDeriv ℝ n (w x:E→ℂ) p) μ := by
  let Q : BoundedContinuousFunction E (Jet E n)→L[ℝ] Jet E n :=
    BoundedContinuousFunction.evalCLM ℝ p
  have hi : Integrable (fun x=>Q (weightedJet 0 n (w x))) μ := by
    refine ContinuousLinearMap.integrable_comp (𝕜:=ℝ) (𝕜':=ℝ) (σ:=RingHom.id ℝ)
      (H:=BoundedContinuousFunction E (Jet E n)) (E:=Jet E n) Q ?_
    exact hInt 0 n
  simpa only [Q,Function.comp_def,BoundedContinuousFunction.evalCLM_apply,weightedJet_apply,pow_zero,one_smul] using hi

/-- Control of the actual weighted jets justifies differentiation
under a Schwartz-family parameter integral, with no derivative of
the distribution or exchange in a nonnormable space. -/
theorem integral_iteratedFDeriv_of_integrable_jets (w : X→𝓢(E,ℂ))
    (hInt : ∀ k n, Integrable (fun x=>weightedJet k n (w x)) μ)
    (n : ℕ) (p : E) :
    iteratedFDeriv ℝ n (fun q:E=>∫ x,w x q ∂μ) p =
      ∫ x,iteratedFDeriv ℝ n (w x:E→ℂ) p ∂μ := by
  induction n generalizing p with
  | zero =>
    ext u
    rw [iteratedFDeriv_zero_apply,ContinuousMultilinearMap.integral_apply (jet_at_integrable w hInt 0 p)]
    simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1)=>E) ℂ
    let F (p : E) (x : X) := iteratedFDeriv ℝ n (w x:E→ℂ) p
    let F' (p : E) (x : X) := C (iteratedFDeriv ℝ (n+1) (w x:E→ℂ) p)
    have hF (p : E) : Integrable (F p) μ := jet_at_integrable w hInt n p
    have hF₁ (p : E) : Integrable (F' p) μ := by
      change Integrable (fun x=>C (iteratedFDeriv ℝ (n+1) (w x:E→ℂ) p)) μ
      exact (LinearIsometryEquiv.integrable_comp_iff (𝕜:=ℝ) (𝕜':=ℝ) (σ:=RingHom.id ℝ)
        (H:=Jet E (n+1)) (E:=E→L[ℝ]Jet E n) C).2 (jet_at_integrable w hInt (n+1) p)
    have hBound (x : X) (p : E) : ‖F' p x‖≤‖weightedJet 0 (n+1) (w x)‖ := by
      simpa only [F',C.norm_map,weightedJet_apply,pow_zero,one_smul] using
        (weightedJet 0 (n+1) (w x)).norm_coe_le_norm p
    have hdiff (x : X) (p : E) : HasFDerivAt (F · x) (F' p x) p := by
      have hsm : ContDiff ℝ ∞ (w x:E→ℂ) := (w x).smooth'
      have hcd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (w x:E→ℂ)) p :=
        (ContDiff.differentiable_iteratedFDeriv (m:=n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) hsm) p
      have he : fderiv ℝ (F · x) p=F' p x := by
        apply C.symm.injective
        rw [show C.symm (fderiv ℝ (F · x) p) = iteratedFDeriv ℝ (n+1) (w x:E→ℂ) p by
          exact (congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜:=ℝ) (f:=(w x:E→ℂ)) (n:=n)) p).symm,
          C.symm_apply_apply]
      exact he ▸ hcd.hasFDerivAt
    have hnorm : Integrable (fun x=>‖weightedJet 0 (n+1) (w x)‖) μ := by
      apply Integrable.norm (β:=BoundedContinuousFunction E (Jet E (n+1)))
      exact hInt 0 (n+1)
    have hD : HasFDerivAt (fun y=>∫ x,F y x ∂μ) (∫ x,F' p x ∂μ) p :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=univ) univ_mem
        (Eventually.of_forall (fun y=>(hF y).aestronglyMeasurable)) (hF p) (hF₁ p).aestronglyMeasurable
        (Eventually.of_forall fun x y _=>hBound x y) hnorm
        (Eventually.of_forall fun x y _=>hdiff x y)
    have e : iteratedFDeriv ℝ n (fun q:E=>∫ x,w x q ∂μ)=(fun p=>∫ x,F p x ∂μ) :=
      funext ih
    let C' : Jet E (n+1)→L[ℝ] (E→L[ℝ]Jet E n) := C.toContinuousLinearEquiv.toContinuousLinearMap
    have hL : (∫ x,F' p x ∂μ)=C (∫ x,iteratedFDeriv ℝ (n+1) (w x:E→ℂ) p ∂μ) := by
      change (∫ x,C' (iteratedFDeriv ℝ (n+1) (w x:E→ℂ) p) ∂μ)=C' _
      exact ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ) (E:=Jet E (n+1))
        (Fₗ:=E→L[ℝ]Jet E n) C' (jet_at_integrable w hInt (n+1) p)
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,e,hD.fderiv,hL,C.symm_apply_apply]

theorem weightedJet_integral_of_integrable_jets (w : X→𝓢(E,ℂ))
    (hInt : ∀ k n, Integrable (fun x=>weightedJet k n (w x)) μ)
    (f : 𝓢(E,ℂ)) (hRep : ∀ p, f p=∫ x,w x p ∂μ) (k n : ℕ) :
    (∫ x,weightedJet k n (w x) ∂μ)=weightedJet k n f := by
  apply BoundedContinuousFunction.ext
  intro p
  let Q : BoundedContinuousFunction E (Jet E n)→L[ℝ] Jet E n :=
    BoundedContinuousFunction.evalCLM ℝ p
  have hq :
      (∫ x,Q (weightedJet k n (w x)) ∂μ)=
      Q (∫ x,weightedJet k n (w x) ∂μ) :=
    ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ)
      (E:=BoundedContinuousFunction E (Jet E n)) (Fₗ:=Jet E n) Q (hInt k n)
  change Q (∫ x,weightedJet k n (w x) ∂μ)=Q (weightedJet k n f)
  rw [←hq]
  simp only [Q,BoundedContinuousFunction.evalCLM_apply,weightedJet_apply]
  rw [integral_smul]
  have e : (f:E→ℂ)=(fun p=>∫ x,w x p ∂μ) := funext hRep
  rw [e,integral_iteratedFDeriv_of_integrable_jets w hInt]

theorem features_integral_of_integrable_jets (s : Finset (ℕ×ℕ)) (w : X→𝓢(E,ℂ))
    (hInt : ∀ k n, Integrable (fun x=>weightedJet k n (w x)) μ)
    (f : 𝓢(E,ℂ)) (hRep : ∀ p, f p=∫ x,w x p ∂μ) :
    (∫ x,features s (w x) ∂μ)=features s f := by
  have hi (i : s) : Integrable (fun x=>features s (w x) i) μ := hInt i.val.1 i.val.2
  funext i
  exact (eval_integral (f:=fun x=>features (E:=E) s (w x)) hi i).trans
    (weightedJet_integral_of_integrable_jets w hInt f hRep i.val.1 i.val.2)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency true in
/-- Exact pairing of a distribution with a family integrated through its
finite Schwartz jets. This is the distributional Fourier Fubini rule
used for all spacetime tests of the same forward-tube function. -/
theorem distribution_integrable_integral_of_jets (T : 𝓢(E,ℂ)→L[ℂ]ℂ) (w : X→𝓢(E,ℂ))
    (hInt : ∀ k n, Integrable (fun x=>weightedJet k n (w x)) μ) (f : 𝓢(E,ℂ))
    (hRep : ∀ p, f p=∫ x,w x p ∂μ) :
    Integrable (fun x => T (w x)) μ ∧ (∫ x,T (w x) ∂μ)=T f := by
  classical
  obtain ⟨s,C,_,h⟩ := distribution_bound_features T
  have hi (i : s) : Integrable (fun x=>features s (w x) i) μ := hInt i.val.1 i.val.2
  have hI := Integrable.of_eval (μ:=μ) (f:=fun x=>features (E:=E) s (w x)) hi
  have hU := features_integral_of_integrable_jets s w hInt f hRep
  exact integrable_integral_factor_through_features (S:=𝓢(E,ℂ)) (B:=Features E s) (I:=X) (μ:=μ)
    (features s) T.toLinearMap C h w f hI hU

theorem distribution_integral_of_integrable_jets (T : 𝓢(E,ℂ)→L[ℂ]ℂ) (w : X→𝓢(E,ℂ))
    (hInt : ∀ k n, Integrable (fun x=>weightedJet k n (w x)) μ) (f : 𝓢(E,ℂ))
    (hRep : ∀ p, f p=∫ x,w x p ∂μ) :
    (∫ x,T (w x) ∂μ)=T f :=
  (distribution_integrable_integral_of_jets T w hInt f hRep).2

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration
