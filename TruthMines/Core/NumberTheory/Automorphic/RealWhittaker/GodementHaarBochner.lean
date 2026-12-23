module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementHaar
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! # Native complex integration in the Gaussian lower chart

Equality of distributions of a left-orthogonally invariant observable transfers
both Bochner integrability and its integral; no probability normalization at
infinity is required. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix ENNReal NNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

/-- Jointly measurable group point, for using the lower chart in Bochner integrals. -/
theorem measurable_godementRowGroup (n:ℕ):Measurable (godementRowGroup (n:=n)):=by
  have h:godementRowGroup=(logLowerGroup (n:=n)) ∘ godementRowSplit:=funext (fun p=>(logLowerGroup_row p).symm)
  rw [h];exact (continuous_logLowerGroup n).measurable.comp (godementRowSplit_volume n).measurable

private def rowWeightNN (p:GodementRows n):ℝ≥0:=
  ⟨(2:ℝ)^n*godementLowerDensity p,mul_nonneg (by positivity)
    (Finset.prod_nonneg (fun i _=>(Real.exp_pos _).le))⟩

private theorem rowWeightNN_measurable (n:ℕ):Measurable (rowWeightNN (n:=n)):=by
  unfold rowWeightNN godementLowerDensity;fun_prop

/-- The exact distributional comparison, for a complex left-K invariant
group observable, transports total Bochner integrals and finiteness. -/
theorem godementHaar_bochner (f:Gn n ℝ→ℂ)(hf:Measurable f)
    (hK:∀(k:orthInGL n)(g:Gn n ℝ),f (k.val*g)=f g):
    (Integrable f (realGLHaar n) ↔
      Integrable (fun p:GodementRows n=>(((2:ℝ)^n*godementLowerDensity p:ℝ):ℂ)*f (godementRowGroup p))) ∧
    ((∫g,f g ∂realGLHaar n)=
      ∫p:GodementRows n,(((2:ℝ)^n*godementLowerDensity p:ℝ):ℂ)*f (godementRowGroup p)):=by
  let w:=rowWeightNN (n:=n)
  let μ:Measure (GodementRows n):=volume.withDensity (fun p=>(w p:ℝ≥0∞))
  let F:=fun p:GodementRows n=>f (godementRowGroup p)
  have hF:Measurable F:=hf.comp (measurable_godementRowGroup n)
  have hw:Measurable w:=rowWeightNN_measurable n
  have hw' :Measurable (fun p=>(w p:ℝ≥0∞)):=by fun_prop
  have valw (p:GodementRows n):(w p:ℝ)=(2:ℝ)^n*godementLowerDensity p:=rfl
  have eq:(realGLHaar n).map f=μ.map F:=by
    apply Measure.ext_of_lintegral
    intro L hL
    rw [lintegral_map hL hf,lintegral_map hL hF]
    change _=(∫⁻p,L (F p) ∂volume.withDensity (fun p=>(w p:ℝ≥0∞)))
    rw [lintegral_withDensity_eq_lintegral_mul volume (g:=fun p=>L (F p)) hw' (hL.comp hF)]
    have key:=godementHaar_lintegral (fun g=>L (f g)) (hL.comp hf) (fun k g=>congrArg L (hK k g))
    apply key.trans
    apply lintegral_congr;intro p
    change ENNReal.ofReal ((2:ℝ)^n*godementLowerDensity p)*L (F p)=(w p:ℝ≥0∞)*L (F p)
    rw [←valw p,ENNReal.ofReal_coe_nnreal]
  constructor
  · have h (ν:Measure ℂ):AEStronglyMeasurable (id:ℂ→ℂ) ν:=measurable_id.aestronglyMeasurable
    calc
      _ ↔ Integrable (id:ℂ→ℂ) ((realGLHaar n).map f):=(integrable_map_measure (h _) hf.aemeasurable).symm
      _ ↔ Integrable (id:ℂ→ℂ) (μ.map F):=by rw [eq]
      _ ↔ Integrable F μ:=integrable_map_measure (h _) hF.aemeasurable
      _ ↔ _:=by
        simpa only [μ,F,Complex.real_smul,valw] using (integrable_withDensity_iff_integrable_coe_smul (g:=F) hw)
  · calc
      _=∫v:ℂ,(id v) ∂(realGLHaar n).map f:=(integral_map hf.aemeasurable measurable_id.aestronglyMeasurable).symm
      _=∫v:ℂ,(id v) ∂μ.map F:=by rw [eq]
      _=∫p,F p ∂μ:=integral_map hF.aemeasurable measurable_id.aestronglyMeasurable
      _=_:=by
        simpa only [μ,F,NNReal.smul_def,Complex.real_smul,valw] using (integral_withDensity_eq_integral_smul hw F)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godementHaar_bochner
