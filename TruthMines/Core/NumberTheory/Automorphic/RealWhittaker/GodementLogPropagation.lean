module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementPropagation
/-! # Upper Haar integration in real logarithmic torus coordinates -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix ENNReal NNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def expUnits (h:Fin n→ℝ)(i:Fin n):ℝˣ:=Units.mk0 (Real.exp (h i)) (Real.exp_pos _).ne'

def logUpperModulus (h:Fin n→ℝ):ℝ≥0:=
  ⟨(2:ℝ)^n*rootJacobian (expUnits h),mul_nonneg (by positivity)
    (Finset.prod_nonneg (fun p _=>div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))⟩

private theorem logUpperModulus_measurable (n:ℕ):Measurable (logUpperModulus (n:=n)):=by
  apply Measurable.subtype_mk
  change Measurable (fun h:Fin n→ℝ=>(2:ℝ)^n*∏p:Unitriangular.UpperIndex n,Real.exp (h p.val.2)/Real.exp (h p.val.1))
  fun_prop

def positiveLogHomeomorph (n:ℕ):(Fin n→ℝ) ≃ₜ positiveDiagonal n where
  toFun:=expPositive
  invFun a i:=Real.log (a.val i)
  left_inv h:=funext fun i=>Real.log_exp (h i)
  right_inv a:=Subtype.ext (funext fun i=>Real.exp_log (a.property i))
  continuous_toFun:=continuous_expPositive n
  continuous_invFun:=continuous_pi (fun i=>((continuous_apply i).comp continuous_subtype_val).log (fun a=> (a.property i).ne'))

private theorem upper_log_weight (h:Fin n→ℝ):
    ENNReal.ofReal (∏i,Real.exp (h i))*realIwasawaDensity (expPositive h)=
       (logUpperModulus h:ℝ≥0∞):=by
  let A:=∏i,Real.exp (h i)
  have hA:0<A:=Finset.prod_pos (fun i _=>Real.exp_pos _)
  change ENNReal.ofReal A*ENNReal.ofReal ((∏i:Fin n,(2:ℝ)/Real.exp (h i))*rootJacobian (expUnits h))=_
  rw [←ENNReal.ofReal_mul hA.le,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hr:A*((2:ℝ)^n/A*rootJacobian (expUnits h))=2^n*rootJacobian (expUnits h):=by field_simp
  rw [hr];change ENNReal.ofReal ((logUpperModulus h:ℝ))=(logUpperModulus h:ℝ≥0∞)
  rw [ENNReal.ofReal_coe_nnreal]

def logUpperMeasure (n:ℕ):Measure (Fin n→ℝ):=volume.withDensity (fun h=>(logUpperModulus h:ℝ≥0∞))

/-- An equality of measures with the full 2^n normalization, not just a Haar class. -/
theorem upper_log_measurePreserving (n:ℕ):MeasurePreserving (positiveLogHomeomorph n)
    (logUpperMeasure n) ((positiveDiagonalLebesgue n).withDensity realIwasawaDensity):=by
  let e:=positiveLogHomeomorph n
  have he:Measurable e:=e.continuous.measurable
  have hw:=logUpperModulus_measurable n
  have hm:Measurable (fun h:Fin n→ℝ=>(logUpperModulus h:ℝ≥0∞)):=by fun_prop
  refine ⟨he,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF he,lintegral_withDensity_eq_lintegral_mul _ (realIwasawaDensity_measurable n) hF]
  change (∫⁻h,F (e h) ∂volume.withDensity (fun h=>(logUpperModulus h:ℝ≥0∞)))=_
  rw [lintegral_withDensity_eq_lintegral_mul volume (g:=fun h=>F (e h)) hm (hF.comp he),positiveDiagonal_log_lintegral]
  apply lintegral_congr;intro h;dsimp only [Pi.mul_apply]
  rw [←mul_assoc,upper_log_weight];rfl

theorem godement_group_log (a:Fin (n+1)→ℂ)(ha:StrictAnti (fun i=>(a i).re))
    (r:positiveDiagonal (n+1)):
    let G:=fun y:Fin n→ℝ=>((logUpperModulus y:ℝ):ℂ)*upperTorusKernel a r (expPositive y)
    Integrable G ∧ (∫B,godementObservable a r.val B ∂realGLHaar n)=∫y,G y:=by
  let e:=positiveLogHomeomorph n
  have M:=upper_log_measurePreserving n
  have U:=godement_group_upper a ha r
  let F:=upperTorusKernel a r
  have h:Integrable (F ∘ e) (logUpperMeasure n):=M.integrable_comp_of_integrable U.1
  have hm:=logUpperModulus_measurable n
  have eapp (y:Fin n→ℝ):e y=expPositive y:=rfl
  constructor
  · simpa only [Complex.real_smul,Function.comp_apply,eapp,F] using (integrable_withDensity_iff_integrable_coe_smul (g:=F ∘ e) hm).mp h
  · rw [U.2,←M.integral_comp e.isOpenEmbedding.measurableEmbedding F]
    exact (integral_withDensity_eq_integral_smul hm (F ∘ e)).trans (integral_congr_ae (Filter.Eventually.of_forall (fun _=>rfl)))

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godement_group_log
