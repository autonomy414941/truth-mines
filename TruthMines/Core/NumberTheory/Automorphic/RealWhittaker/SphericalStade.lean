module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalEntire
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalStade
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.SimpleRootCoordinates
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Wave

/-! # Stade's real spherical Rankin–Selberg integral

Both equal and adjacent ranks use the actual entire spherical Whittaker
function on the real general linear group. Positive simple-root coordinates
carry the quotient-Haar factors of Ishii–Stade. The integrals are absolutely
convergent when every pairwise shifted spectral sum has positive real part;
their gamma-factor expressions extend meromorphically to the Mellin plane. -/
@[expose] public noncomputable section
open MeasureTheory
open TruthMines.Core.NumberTheory.Transcendence.Wave
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n m:ℕ}

theorem realRankinFactor_meromorphic (a:Fin n→ℂ)(b:Fin m→ℂ):Meromorphic (realRankinFactor a b):=by
  intro w
  unfold realRankinFactor
  refine MeromorphicAt.fun_prod (s:=Finset.univ) (fun i _=>?_)
  refine MeromorphicAt.fun_prod (s:=Finset.univ) (fun j _=>?_)
  exact (Gamma_meromorphic _).comp_analyticAt (g:=fun z:ℂ=>z+a i+b j) (by fun_prop)

private theorem equal_kernel_transport (a b:Fin (n+1)→ℂ)(s:ℂ)(t:Fin (n+1)→ℝ):
    (2:ℂ)^(n+1)*equalRankKernel giventalWhittaker a b s t=
      radialEqualIntegrand a b s (tailLog t):=by
  have gauss:terminalGaussian (tailLog t)=Real.exp (-Real.pi*(Real.exp (t (Fin.last n)))^2):=by
    simp [terminalGaussian,logEdge,two_mul,sq,Real.exp_add]
  unfold equalRankKernel radialEqualIntegrand equalTodaWeight adjacentTodaWeight
  simp only [logTorus_eq,giventalWhittaker_diagonal,gauss]
  rw [←simpleRoot_square_density s t]
  ring

private theorem adjacent_kernel_transport (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ)(t:Fin n→ℝ):
    (2:ℂ)^n*adjacentRankKernel giventalWhittaker a b s t=
      radialAdjacentIntegrand a b s (tailLog t):=by
  unfold adjacentRankKernel radialAdjacentIntegrand adjacentTodaWeight
  simp only [logTorus_eq,giventalWhittaker_diagonal,tailLog_snoc,padZero]
  rw [←simpleRoot_adjacent_density s t]
  ring

private theorem integral_transport (F f:(Fin n→ℝ)→ℂ)(c:ℂ)(hc:c≠0)(hF:Integrable F)
    (h:∀t,c*f t=F (tailLog t)):
    Integrable f ∧ c*(∫t,f t)=∫x,F x:=by
  have mp:=tailLog_preserves_volume n
  have hi:Integrable (fun t=>F (tailLog t)):=mp.integrable_comp_of_integrable hF
  have eq:(fun t=>F (tailLog t))=fun t=>c*f t:=funext fun t=>(h t).symm
  rw [eq] at hi
  constructor
  · have hh:=hi.const_mul c⁻¹
    simpa only [←mul_assoc,inv_mul_cancel₀ hc,one_mul] using hh
  · rw [←integral_const_mul]
    simp_rw [h]
    have hm:AEStronglyMeasurable F (Measure.map (@tailLog n) volume):=by
      rw [mp.map_eq];exact hF.aestronglyMeasurable
    rw [←integral_map mp.measurable.aemeasurable hm,mp.map_eq]

/-- Passage from additive row coordinates to the original multiplicative
simple-root coordinates of Ishii--Stade, proof of Proposition 2.1. -/
theorem equalStadeRootCoordinates (a b:Fin (n+1)→ℂ)(s:ℂ)
    (hi:Integrable (radialEqualIntegrand a b s)):
    Integrable (equalRankKernel giventalWhittaker a b s) ∧
      2^(n+1)*(∫t,equalRankKernel giventalWhittaker a b s t)=∫h,radialEqualIntegrand a b s h:=
  integral_transport _ _ _ (pow_ne_zero _ (by norm_num : (2:ℂ)≠0)) hi (equal_kernel_transport a b s)

theorem adjacentStadeRootCoordinates (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ)
    (hi:Integrable (radialAdjacentIntegrand a b s)):
    Integrable (adjacentRankKernel giventalWhittaker a b s) ∧
      2^n*(∫t,adjacentRankKernel giventalWhittaker a b s t)=∫h,radialAdjacentIntegrand a b s h:=
  integral_transport _ _ _ (pow_ne_zero _ (by norm_num : (2:ℂ)≠0)) hi (adjacent_kernel_transport a b s)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
