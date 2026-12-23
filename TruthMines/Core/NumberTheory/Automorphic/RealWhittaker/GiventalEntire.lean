module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.WhittakerExtension
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalPyramid
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.EntireLaplace
/-! # Entire joint spectral continuation of the native real spherical Whittaker family

All exponential tilts of the triangular Givental measure are finite. Summing
the real tilts at the vertices of a cube controls the operator norm of the
full spectral linear form. This is a joint complex power series, not just
separate holomorphy or agreement of formal meromorphic factors. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

private def traceLinear (t:Fin n→ℝ):(Fin n→ℂ) →L[ℂ] ℂ:=
  ∑i:Fin n,(t i:ℂ) • ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i

private theorem traceLinear_apply (t:Fin n→ℝ)(a:Fin n→ℂ):traceLinear t a=∑i:Fin n,(t i:ℂ)*a i:=by
  simp [traceLinear,ContinuousLinearMap.sum_apply]

private theorem traceLinear_continuous (n:ℕ):Continuous (traceLinear (n:=n)):=by
  unfold traceLinear;fun_prop

private theorem traceLinear_bound (t:Fin n→ℝ):‖traceLinear t‖≤∑i:Fin n,|t i|:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun i _=>abs_nonneg _))
  intro a
  rw [traceLinear_apply,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum;intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (abs_nonneg _)

private theorem path_trace_moments (x:Fin n→ℝ)(R:ℝ)(hR:0≤R):
    Integrable (fun p:GiventalPath n=>‖(pathWeight n x p:ℂ)‖*
      Real.exp (R*‖traceLinear (pathTrace n x p)‖)):=by
  classical
  let v:=fun (σ:Fin n→Bool)(i:Fin n)=>if σ i then R else -R
  let P:=fun (σ:Fin n→Bool)(p:GiventalPath n)=>pathMass (v σ) x p
  have hP (σ:Fin n→Bool):Integrable (P σ):=(pathMass_integral n (v σ) x).1
  have hsum:Integrable (fun p:GiventalPath n=>∑σ:Fin n→Bool,P σ p):=integrable_finset_sum _ (fun i _=>hP i)
  have h:Measurable (fun p:GiventalPath n=>(x,p)):=measurable_const.prodMk measurable_id
  have ht:Measurable (pathTrace n x):=measurable_pi_iff.mpr (fun i=>(measurable_pathTrace n i).comp h)
  have hw:=Complex.continuous_ofReal.measurable.comp ((measurable_pathWeight n).comp h)
  have hL:Measurable (fun p=>traceLinear (pathTrace n x p)):=(traceLinear_continuous n).measurable.comp ht
  apply hsum.mono' (hw.norm.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hL.norm))).aestronglyMeasurable
  filter_upwards with p
  let t:=pathTrace n x p
  let σ:=fun i:Fin n=>decide (0≤t i)
  have sign:R*(∑i:Fin n,|t i|)=∑i:Fin n,t i*v σ i:=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    by_cases hi:0≤t i
    · simp [σ,v,hi,abs_of_nonneg hi,mul_comm]
    · simp [σ,v,hi,abs_of_neg (lt_of_not_ge hi)];ring
  change ‖‖(pathWeight n x p:ℂ)‖*Real.exp (R*‖traceLinear t‖)‖≤∑τ:Fin n→Bool,P τ p
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (pathWeight_pos n x p)]
  calc
    _≤pathWeight n x p*Real.exp (R*(∑i:Fin n,|t i|)):=by
      apply mul_le_mul_of_nonneg_left _ (pathWeight_pos n x p).le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (traceLinear_bound t) hR)
    _=P σ p:=by rw [sign];rfl
    _≤_:=Finset.single_le_sum (f:=fun τ:Fin n→Bool=>P τ p)
      (fun τ _=>pathMass_nonneg _ _ _) (Finset.mem_univ σ)

theorem radialGivental_spectral_analytic (n:ℕ)(x:Fin n→ℝ):
    AnalyticOnNhd ℂ (fun a:Fin n→ℂ=>radialGivental n a x) univ:=by
  let w:=fun p:GiventalPath n=>(pathWeight n x p:ℂ)
  let L:=fun p:GiventalPath n=>traceLinear (pathTrace n x p)
  have h:Measurable (fun p:GiventalPath n=>(x,p)):=measurable_const.prodMk measurable_id
  have ht:Measurable (pathTrace n x):=measurable_pi_iff.mpr (fun i=>(measurable_pathTrace n i).comp h)
  have hw:StronglyMeasurable w:=(Complex.continuous_ofReal.measurable.comp ((measurable_pathWeight n).comp h)).stronglyMeasurable
  have hL:StronglyMeasurable L:=(traceLinear_continuous n).comp_stronglyMeasurable ht.stronglyMeasurable
  have H:=analyticOnNhd_laplace (μ:=volume) w L hw hL (path_trace_moments x)
  have eq:(fun a:Fin n→ℂ=>∫p:GiventalPath n,w p*Complex.exp (L p a))=fun a=>radialGivental n a x:=by
    funext a
    have e (p:GiventalPath n):w p*Complex.exp (L p a)=pathSection a x p:=by
      unfold w L pathSection;rw [traceLinear_apply]
    simp_rw [e];exact (pathSection_integral n a x).2
  rw [←eq];exact H

theorem giventalWhittaker_entire (aRank:ℕ)(g:Gn aRank ℝ):
    AnalyticOnNhd ℂ (fun a=>giventalWhittaker aRank a g) univ:=by
  let c:=(realIwasawaHomeomorph aRank).symm g
  let x:=fun i=>Real.log (c.1.val i)
  change AnalyticOnNhd ℂ (fun a=>(realGenericCharacter aRank (rootChart aRank c.2.1):ℂ)*
    (radialDelta x*radialGivental aRank a x)) univ
  exact analyticOnNhd_const.mul (analyticOnNhd_const.mul (radialGivental_spectral_analytic aRank x))

/-- Holomorphic continuation of the genuine normalized spherical Jacquet
integral to all independent spectral parameters, in every rank and at
every real invertible matrix. Both symmetries hold globally. -/
theorem realWhittaker_entire_continuation:ExtendsChamberJacquet giventalWhittaker:=by
  intro n;exact ⟨giventalWhittaker_entire n,giventalWhittaker_chamber,
    giventalWhittaker_unipotent,giventalWhittaker_compact⟩

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.realWhittaker_entire_continuation
