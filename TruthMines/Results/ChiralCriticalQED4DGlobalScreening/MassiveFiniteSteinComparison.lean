/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveGibbsSteinIBP
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RegularizedResidualBounds
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.SteinScalarODE
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteFieldStrengthDomination
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonHaarTopWinding
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredHaarMonomerDimer
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Finite regularized massive screening comparison

The actual Gibbs score in the regularized Maxwell source direction
gives Cramér–Rao and cosine/exponential Stein bounds. The only
additional input is the quantitative averaged fermion Hessian estimate.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Set
open scoped BigOperators ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

section ProbabilityEstimates
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private theorem realL2_cs {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |∫ x, f x*g x ∂ν| ≤ Real.sqrt (∫ x, f x^2 ∂ν)*Real.sqrt (∫ x, g x^2 ∂ν) := by
  have hf' : MemLp f (ENNReal.ofReal (2:ℝ)) ν := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2:ℝ)) ν := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simp only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] at h
  exact (abs_integral_le_integral_abs (μ:=ν) (f:=fun x=>f x*g x)).trans
    (by simpa only [abs_mul] using h)

private theorem memLp_sin_linear {f : Ω → ℝ} (hf : MemLp f 2 ν) (t : ℝ) :
    MemLp (fun x => Real.sin (t*f x)) 2 ν :=
  MemLp.of_bound (Real.continuous_sin.comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.const_mul t)) 1
    (Filter.Eventually.of_forall fun _=>by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)

private theorem memLp_cos_linear {f : Ω → ℝ} (hf : MemLp f 2 ν) (t : ℝ) :
    MemLp (fun x => Real.cos (t*f x)) 2 ν :=
  MemLp.of_bound (Real.continuous_cos.comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.const_mul t)) 1
    (Filter.Eventually.of_forall fun _=>by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)

private theorem cosineIntegral_hasDerivAt {f : Ω → ℝ} (hf : MemLp f 2 ν) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x,Real.cos (s*f x) ∂ν)
      (∫ x,-f x*Real.sin (t*f x) ∂ν) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ν) (s:=Set.univ) (F:=fun t x=>Real.cos (t*f x))
    (F':=fun t x=>-f x*Real.sin (t*f x)) (bound:=fun x=>|f x|)
    Filter.univ_mem (Filter.Eventually.of_forall fun u=>(memLp_cos_linear ν hf u).aestronglyMeasurable)
    ((memLp_cos_linear ν hf t).integrable (by norm_num))
    (hf.aestronglyMeasurable.neg.mul (memLp_sin_linear ν hf t).aestronglyMeasurable)
    ?_ ?_ ?_).2
  · filter_upwards with x u _
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (u*f x)) (abs_nonneg (f x))
  · simpa only [Real.norm_eq_abs] using (hf.integrable (by norm_num)).norm
  · filter_upwards with x u _
    have h := ((hasDerivAt_id u).mul_const (f x)).cos
    simpa [mul_comm,neg_mul] using h

private theorem laplaceIntegral_hasDerivAt {f : Ω → ℝ} (hf : MemLp f 2 ν)
    (hExp : ∀ t : ℝ, MemLp (fun x => Real.exp (t*f x)) 2 ν) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x,Real.exp (s*f x) ∂ν)
      (∫ x,f x*Real.exp (t*f x) ∂ν) t := by
  let c := |t|+1
  let B (x : Ω) := |f x| *(Real.exp (c*f x)+Real.exp (-c*f x))
  have hB : Integrable B ν := by
    have h := hf.norm.integrable_mul ((hExp c).add (hExp (-c)))
    refine h.congr ?_
    filter_upwards with x
    simp [B,Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ν) (s:=Metric.ball t 1) (F:=fun t x=>Real.exp (t*f x))
    (F':=fun t x=>f x*Real.exp (t*f x)) (bound:=B) (Metric.ball_mem_nhds _ zero_lt_one)
    (Filter.Eventually.of_forall fun u=>(hExp u).aestronglyMeasurable)
    ((hExp t).integrable (by norm_num))
    (hf.aestronglyMeasurable.mul (hExp t).aestronglyMeasurable) ?_ hB ?_).2
  · filter_upwards with x u hu
    have hu' : |u|≤c := by
      have h := Metric.mem_ball.mp hu
      rw [Real.dist_eq] at h
      have ht := abs_add_le (u-t) t
      rw [sub_add_cancel] at ht
      dsimp [c]
      linarith
    have hle : Real.exp (u*f x)≤Real.exp (c*f x)+Real.exp (-c*f x) := by
      have hb : u*f x≤c*|f x| := by
        calc
          _ ≤ |u*f x| := le_abs_self _
          _ = |u| * |f x| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right hu' (abs_nonneg _)
      have hh := Real.exp_le_exp.mpr hb
      by_cases hx : 0≤f x
      · rw [abs_of_nonneg hx] at hh
        linarith [Real.exp_nonneg (-c*f x)]
      · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,← neg_mul] at hh
        linarith [Real.exp_nonneg (c*f x)]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  · filter_upwards with x u _
    simpa [mul_comm] using ((hasDerivAt_id u).mul_const (f x)).exp

private theorem regularizedStein_analytic
    (f R J S : Ω → ℝ) (hf : MemLp f 2 ν) (hR : MemLp R 2 ν) (hJ : MemLp J 2 ν)
    (hS : MemLp S 2 ν) (hExp : ∀ t : ℝ, MemLp (fun x => Real.exp (t*f x)) 2 ν)
    (a Q C e₀ : ℝ) (ha : 0≤a) (haQ : a≤Q) (hC : 0≤C) (he : 0<e₀)
    (hscore : ∀ x,S x=f x-R x+e₀*J x)
    (hcross : (∫ x,f x*S x ∂ν)=a)
    (hSsq : (∫ x,S x^2 ∂ν)≤a*(1+e₀^2*C))
    (hRsq : (∫ x,R x^2 ∂ν)≤Q-a)
    (hJsq : (∫ x,J x^2 ∂ν)≤C*a)
    (hsin : ∀ t : ℝ, (∫ x,S x*Real.sin (t*f x) ∂ν)=
      t*a*(∫ x,Real.cos (t*f x) ∂ν))
    (hexp : ∀ t : ℝ, (∫ x,S x*Real.exp (t*f x) ∂ν)=
      t*a*(∫ x,Real.exp (t*f x) ∂ν))
    (hMGF : ∀ t : ℝ, (∫ x,Real.exp (t*f x) ∂ν)≤Real.exp (Q*t^2/2)) :
    let B := Real.sqrt (Q-a)+Real.sqrt (e₀^2*C*a)
    a/(1+e₀^2*C)≤(∫ x,f x^2 ∂ν) ∧
      |(∫ x,Real.cos (f x) ∂ν)-Real.exp (-a/2)|≤B ∧
      Real.exp (a/2)-Real.exp Q*B≤(∫ x,Real.exp (f x) ∂ν) := by
  let B := Real.sqrt (Q-a)+Real.sqrt (e₀^2*C*a)
  have hB : 0≤B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hQ : 0≤Q := ha.trans haQ
  have hd : 0<1+e₀^2*C := by positivity
  have hcr : a/(1+e₀^2*C)≤(∫ x,f x^2 ∂ν) := by
    let V := ∫ x,f x^2 ∂ν
    let K := ∫ x,S x^2 ∂ν
    have hV : 0≤V := integral_nonneg fun _=>sq_nonneg _
    have hK : 0≤K := integral_nonneg fun _=>sq_nonneg _
    have hcs := realL2_cs ν hf hS
    rw [hcross,abs_of_nonneg ha] at hcs
    have hs : a^2≤V*K := calc
      _ ≤ (Real.sqrt V*Real.sqrt K)^2 := pow_le_pow_left₀ ha hcs 2
      _ = _ := by rw [mul_pow,Real.sq_sqrt hV,Real.sq_sqrt hK]
    have hp := hs.trans (mul_le_mul_of_nonneg_left hSsq hV)
    rcases ha.eq_or_lt with hzero|hpos
    · rw [← hzero,zero_div]; exact hV
    · apply (div_le_iff₀ hd).2
      apply le_of_mul_le_mul_left _ hpos
      nlinarith
  have hdecomp (g : Ω → ℝ) (hg : MemLp g 2 ν) :
      (∫ x,f x*g x ∂ν)=(∫ x,S x*g x ∂ν)+(∫ x,R x*g x ∂ν)-
        e₀*(∫ x,J x*g x ∂ν) := by
    have heq : (fun x=>f x*g x)=(fun x=>S x*g x+R x*g x-e₀*(J x*g x)) := by
      funext x; rw [hscore]; ring
    have hs : Integrable (fun x=>S x*g x) ν := hS.integrable_mul hg
    have hr : Integrable (fun x=>R x*g x) ν := hR.integrable_mul hg
    have hj : Integrable (fun x=>J x*g x) ν := hJ.integrable_mul hg
    have hsr : Integrable (fun x=>S x*g x+R x*g x) ν := hs.add hr
    rw [heq,integral_sub hsr (hj.const_mul e₀),integral_add hs hr,integral_const_mul]
  have herror (g : Ω → ℝ) (hg : MemLp g 2 ν) :
      |(∫ x,f x*g x ∂ν)-(∫ x,S x*g x ∂ν)|≤
        B*Real.sqrt (∫ x,g x^2 ∂ν) := by
    rw [hdecomp g hg]
    have hr := (realL2_cs ν hR hg).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRsq) (Real.sqrt_nonneg _))
    have hj := (realL2_cs ν hJ hg).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hJsq) (Real.sqrt_nonneg _))
    have hroot : Real.sqrt (e₀^2*C*a)=e₀*Real.sqrt (C*a) := by
      rw [mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos he]
    rw [show (∫ x,S x*g x ∂ν)+(∫ x,R x*g x ∂ν)-e₀*(∫ x,J x*g x ∂ν)-
      (∫ x,S x*g x ∂ν)=(∫ x,R x*g x ∂ν)-e₀*(∫ x,J x*g x ∂ν) by ring]
    calc
      _ ≤ |∫ x,R x*g x ∂ν|+|e₀*(∫ x,J x*g x ∂ν)| := abs_sub _ _
      _ ≤ Real.sqrt (Q-a)*Real.sqrt (∫ x,g x^2 ∂ν)+
          e₀*(Real.sqrt (C*a)*Real.sqrt (∫ x,g x^2 ∂ν)) := by
        rw [abs_mul,abs_of_pos he]
        exact add_le_add hr (mul_le_mul_of_nonneg_left hj he.le)
      _ = _ := by unfold B; rw [hroot]; ring
  let Fc (t : ℝ) := ∫ x,Real.cos (t*f x) ∂ν
  let Dc (t : ℝ) := ∫ x,-f x*Real.sin (t*f x) ∂ν
  have hc (t : ℝ) : HasDerivAt Fc (Dc t) t := cosineIntegral_hasDerivAt ν hf t
  have hc0 : Fc 0=1 := by simp [Fc]
  have hcErr (t : ℝ) (_ : t∈Icc (0:ℝ) 1) : |Dc t+a*t*Fc t|≤B := by
    have hg := memLp_sin_linear ν hf t
    have hb := herror (fun x=>Real.sin (t*f x)) hg
    have hsq : (∫ x,Real.sin (t*f x)^2 ∂ν)≤1 := by
      have h := integral_mono hg.integrable_sq (integrable_const (1:ℝ))
        (fun x=>by
          rw [← sq_abs (Real.sin (t*f x))]
          simpa using pow_le_pow_left₀ (abs_nonneg (Real.sin (t*f x))) (Real.abs_sin_le_one (t*f x)) 2)
      simpa using h
    have hi : Real.sqrt (∫ x,Real.sin (t*f x)^2 ∂ν)≤1 := by
      simpa using Real.sqrt_le_sqrt hsq
    unfold Fc Dc
    have heq : (fun x=>-f x*Real.sin (t*f x))=(fun x=>-(f x*Real.sin (t*f x))) :=
      funext fun _=>by ring
    rw [heq,integral_neg]
    rw [hsin] at hb
    rw [show -(∫ x,f x*Real.sin (t*f x) ∂ν)+a*t*(∫ x,Real.cos (t*f x) ∂ν)=
      -((∫ x,f x*Real.sin (t*f x) ∂ν)-t*a*(∫ x,Real.cos (t*f x) ∂ν)) by ring,abs_neg]
    exact hb.trans (by simpa using mul_le_mul_of_nonneg_left hi hB)
  have hcos := steinCosine_ode_bound a B ha hB Fc Dc hc hc0 hcErr
  let Fe (t : ℝ) := ∫ x,Real.exp (t*f x) ∂ν
  let De (t : ℝ) := ∫ x,f x*Real.exp (t*f x) ∂ν
  have heD (t : ℝ) : HasDerivAt Fe (De t) t := laplaceIntegral_hasDerivAt ν hf hExp t
  have he0 : Fe 0=1 := by simp [Fe]
  have heErr (t : ℝ) (_ : t∈Icc (0:ℝ) 1) : |De t-a*t*Fe t|≤Real.exp (Q*t^2)*B := by
    have hb := herror (fun x=>Real.exp (t*f x)) (hExp t)
    have hpt : (fun x=>Real.exp (t*f x)^2)=(fun x=>Real.exp ((2*t)*f x)) :=
      funext fun x=>by rw [pow_two,← Real.exp_add]; congr 1; ring
    have hsq : (∫ x,Real.exp (t*f x)^2 ∂ν)≤Real.exp (Q*t^2)^2 := by
      rw [hpt,pow_two,← Real.exp_add]
      convert hMGF (2*t) using 1
      congr 1
      ring
    have hi : Real.sqrt (∫ x,Real.exp (t*f x)^2 ∂ν)≤Real.exp (Q*t^2) := by
      rw [← Real.sqrt_sq (Real.exp_nonneg (Q*t^2))]
      exact Real.sqrt_le_sqrt hsq
    unfold Fe De
    rw [hexp] at hb
    rw [mul_comm a t]
    exact hb.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hi hB)
  have hLap := steinLaplace_ode_bound a Q B ha haQ hB Fe De heD he0 heErr
  refine ⟨hcr,?_,?_⟩
  · rw [show -(1/2:ℝ)*a=-a/2 by ring] at hcos
    simpa only [Fc,one_mul,B] using hcos
  · rw [show (1/2:ℝ)*a=a/2 by ring] at hLap
    simpa only [Fe,one_mul,B] using hLap

end ProbabilityEstimates

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem maxwellDirectionLinear_polarization (A v : NoncompactGaugeConfig L) :
    maxwellDirectionLinear 1 v A =
      (maxwellAction (A+v)+gaugeFixingAction 1 (A+v))-
      (maxwellAction A+gaugeFixingAction 1 A)-
      (maxwellAction v+gaugeFixingAction 1 v) := by
  change (1/2:ℝ)*(∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,
      fieldStrength A μ ν x*fieldStrength v μ ν x)+
      1*∑ x : Site4D L,gaugeDivergence A x*gaugeDivergence v x = _
  unfold maxwellAction gaugeFixingAction
  simp_rw [fieldStrength_add,gaugeDivergence_add,add_sq,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum]
  ring

private theorem maxwellDirectionLinear_feynman (A v : NoncompactGaugeConfig L) :
    maxwellDirectionLinear 1 v A =
      ∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,
        fwdDiff μ (fun y=>A (y,ν)) x*fwdDiff μ (fun y=>v (y,ν)) x := by
  rw [maxwellDirectionLinear_polarization,maxwellAction_hodge,maxwellAction_hodge,maxwellAction_hodge]
  have hp (x : Site4D L) (μ ν : Fin 4) :
      fwdDiff μ (fun y=>(A+v) (y,ν)) x=
        fwdDiff μ (fun y=>A (y,ν)) x+fwdDiff μ (fun y=>v (y,ν)) x := by
    simp [fwdDiff,Pi.add_apply]; ring
  simp_rw [hp,add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  ring

theorem regularizedMaxwell_score_pairing (δ : ℝ) (hδ : 0<δ) (c : Site4D L→Fin 4→Fin 4→ℝ)
    (A : NoncompactGaugeConfig L) :
    maxwellDirectionLinear 1 (regularizedSourcePotential δ hδ (plaquetteLinkSource c)) A=
      fieldStrengthPairing c A-
      fieldStrengthPairing (fun x μ ν=>δ*regularizedPlaquetteTest δ hδ c x μ ν) A := by
  rw [maxwellDirectionLinear_feynman,regularizedSourcePotential_pairing,plaquetteLinkSource_pair,
    ← regularizedResidualSource_plaquette]
  unfold regularizedResidualSource
  congr 1
  change δ*(∑ x : Site4D L,∑ ν : Fin 4,regularizedSourcePotential δ hδ (plaquetteLinkSource c) (x,ν)*A (x,ν))=
    ∑ x : Site4D L,∑ ν : Fin 4,(δ • regularizedSourcePotential δ hδ (plaquetteLinkSource c)) (x,ν)*A (x,ν)
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]

theorem regularizedMaxwell_score_self_le (δ : ℝ) (hδ : 0<δ) (c : Site4D L→Fin 4→Fin 4→ℝ) :
    maxwellDirectionLinear 1 (regularizedSourcePotential δ hδ (plaquetteLinkSource c))
      (regularizedSourcePotential δ hδ (plaquetteLinkSource c))≤
    regularizedSourceQuadratic δ hδ (plaquetteLinkSource c) := by
  have h := regularizedMaxwell_energy_identity δ hδ (plaquetteLinkSource c)
  let v := regularizedSourcePotential δ hδ (plaquetteLinkSource c)
  have hv : maxwellDirectionLinear 1 v v=2*(maxwellAction v+gaugeFixingAction 1 v) := by
    rw [maxwellDirectionLinear_feynman,maxwellAction_hodge]
    simp only [pow_two]; ring
  rw [hv]
  exact le_of_le_of_eq (le_add_of_nonneg_right (by positivity : 0≤δ*(∑ x : Site4D L,∑ ν : Fin 4,(v (x,ν))^2))) h

private theorem finiteRegularizedStein_bridge
    (ν : Measure (NoncompactGaugeConfig L)) [IsProbabilityMeasure ν]
    (E : (NoncompactGaugeConfig L→ℝ)→ℝ)
    (hE : ∀ O,(∫ A,O A ∂ν)=E O)
    (hInt : ∀ O,Continuous O→GibbsTestGrowth O→Integrable O ν)
    (e₀ : ℝ) (he : 0<e₀)
    (hdom : ∀ c : Site4D L→Fin 4→Fin 4→ℝ,
      E (fun A=>Real.exp (fieldStrengthPairing c A))≤
        Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing c A)^2)) ∧
      E (fun A=>(fieldStrengthPairing c A)^2)≤
        freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing c A)^2))
    (δ : ℝ) (hδ : 0<δ)
    (c : Site4D L→Fin 4→Fin 4→ℝ) (Γ : NoncompactGaugeConfig L→ℝ)
    (C : ℝ) (hC : 0≤C)
    (hGrowth :
      let v := regularizedSourcePotential δ hδ (plaquetteLinkSource c)
      let S := massiveGibbsScore 1 e₀ Γ v
      let J := massiveFermionCurrent Γ e₀ v
      (Continuous S ∧ GibbsTestGrowth S) ∧ (Continuous J ∧ GibbsTestGrowth J))
    (hSID :
      let v := regularizedSourcePotential δ hδ (plaquetteLinkSource c)
      E (fun A=>(massiveGibbsScore 1 e₀ Γ v A)^2)=maxwellDirectionLinear 1 v v+
        e₀^2*E (massiveFermionSecond Γ e₀ v))
    (hCurrent :
      let v := regularizedSourcePotential δ hδ (plaquetteLinkSource c)
      E (fun A=>(massiveFermionCurrent Γ e₀ v A)^2)≤E (massiveFermionSecond Γ e₀ v))
    (hUpper : E (massiveFermionSecond Γ e₀ (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      C*regularizedSourceQuadratic δ hδ (plaquetteLinkSource c))
    (hTests : ∀ l : NoncompactGaugeConfig L→ₗ[ℝ]ℝ, (∀ x,l (harmonicEmbedding L x)=0) →
      let v := regularizedSourcePotential δ hδ (plaquetteLinkSource c)
      let S := massiveGibbsScore 1 e₀ Γ v
      E (fun A=>l A*S A)=l v ∧
      E (fun A=>Real.sin (l A)*S A)=l v*E (fun A=>Real.cos (l A)) ∧
      E (fun A=>Real.exp (l A)*S A)=l v*E (fun A=>Real.exp (l A))) :
    let a := regularizedSourceQuadratic δ hδ (plaquetteLinkSource c)
    let Q := freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing c A)^2)
    let B := Real.sqrt (Q-a)+Real.sqrt (e₀^2*C*a)
    a/(1+e₀^2*C)≤E (fun A=>(fieldStrengthPairing c A)^2) ∧
    |E (fun A=>Real.cos (fieldStrengthPairing c A))-Real.exp (-a/2)|≤B ∧
    Real.exp (a/2)-Real.exp Q*B≤E (fun A=>Real.exp (fieldStrengthPairing c A)) := by
  let v := regularizedSourcePotential δ hδ (plaquetteLinkSource c)
  let a := regularizedSourceQuadratic δ hδ (plaquetteLinkSource c)
  let l := fieldStrengthPairingLinear c
  let Q := freeMaxwellExpectation L e₀ 1 (fun A=>(l A)^2)
  let S := massiveGibbsScore 1 e₀ Γ v
  let J := massiveFermionCurrent Γ e₀ v
  let cR := fun x μ ν=>δ*regularizedPlaquetteTest δ hδ c x μ ν
  let R := fieldStrengthPairingLinear cR
  have hlH (x : Fin 4→ℝ) : l (harmonicEmbedding L x)=0 := fieldStrengthPairingLinear_harmonic c x
  have hrH (x : Fin 4→ℝ) : R (harmonicEmbedding L x)=0 := fieldStrengthPairingLinear_harmonic cR x
  have hlpt (A : NoncompactGaugeConfig L) : l A=fieldStrengthPairing c A := rfl
  have hLp (O : NoncompactGaugeConfig L→ℝ) (hO : Continuous O) (hgO : GibbsTestGrowth O) :
      MemLp O 2 ν := (memLp_two_iff_integrable_sq hO.aestronglyMeasurable).2
        (hInt (fun A=>O A^2) (hO.pow 2) (by simpa [pow_two] using gibbsGrowth_mul hgO hgO))
  have hlf := hLp l l.continuous_of_finiteDimensional (gibbsGrowth_linear l hlH)
  have hrf := hLp R R.continuous_of_finiteDimensional (gibbsGrowth_linear R hrH)
  obtain ⟨⟨hs,hsg⟩,⟨hj,hjg⟩⟩ := hGrowth
  have hsf := hLp S hs hsg
  have hjf := hLp J hj hjg
  have hexpf (t : ℝ) : MemLp (fun A=>Real.exp (t*l A)) 2 ν := by
    have hc : Continuous (fun A=>Real.exp (t*l A)) := Real.continuous_exp.comp (l.continuous_of_finiteDimensional.const_mul t)
    have hg := gibbsGrowth_exp (t•l) (fun x=>by simp [hlH])
    exact hLp _ hc (by simpa [LinearMap.smul_apply,smul_eq_mul] using hg)
  have ha : 0≤a := regularizedSourceQuadratic_nonneg _ _ _
  have haQ : a≤Q := by
    simpa only [a,Q,hlpt,plaquetteLinkSource_pair] using
      regularizedSourceQuadratic_le_free δ hδ e₀ he (plaquetteLinkSource c) (plaquetteLinkSource_mean c)
  have hscore (A : NoncompactGaugeConfig L) : S A=l A-R A+e₀*J A := by
    unfold S J massiveGibbsScore
    rw [regularizedMaxwell_score_pairing]
    rfl
  have hlv : l v=a := by
    unfold a regularizedSourceQuadratic
    rw [plaquetteLinkSource_pair]
    rfl
  have hcross : (∫ A,l A*S A ∂ν)=a := by
    rw [hE,(hTests l hlH).1,hlv]
  have hSsq : (∫ A,S A^2 ∂ν)≤a*(1+e₀^2*C) := by
    rw [hE,hSID]
    have h := add_le_add (regularizedMaxwell_score_self_le δ hδ c)
      (mul_le_mul_of_nonneg_left hUpper (sq_nonneg e₀))
    convert h using 1
    ring
  have hJsq : (∫ A,J A^2 ∂ν)≤C*a := by
    rw [hE]; exact hCurrent.trans hUpper
  have hRsq : (∫ A,R A^2 ∂ν)≤Q-a := by
    rw [hE]
    have h := (hdom cR).2
    have hres := freeMaxwell_regularizedResidual_variance_le δ hδ e₀ he
      (plaquetteLinkSource c) (plaquetteLinkSource_mean c)
    simp_rw [regularizedResidualSource_plaquette,plaquetteLinkSource_pair] at hres
    exact h.trans hres
  have hsin (t : ℝ) : (∫ A,S A*Real.sin (t*l A) ∂ν)=t*a*(∫ A,Real.cos (t*l A) ∂ν) := by
    rw [hE,hE]
    have h := (hTests (t•l) (fun x=>by simp [hlH])).2.1
    simp only [LinearMap.smul_apply,smul_eq_mul] at h
    change (E fun A=>_) = t*l v*E _ at h
    rw [hlv] at h
    simpa only [S,mul_comm] using h
  have hexp (t : ℝ) : (∫ A,S A*Real.exp (t*l A) ∂ν)=t*a*(∫ A,Real.exp (t*l A) ∂ν) := by
    rw [hE,hE]
    have h := (hTests (t•l) (fun x=>by simp [hlH])).2.2
    simp only [LinearMap.smul_apply,smul_eq_mul] at h
    change (E fun A=>_) = t*l v*E _ at h
    rw [hlv] at h
    simpa only [S,mul_comm] using h
  have hMGF (t : ℝ) : (∫ A,Real.exp (t*l A) ∂ν)≤Real.exp (Q*t^2/2) := by
    rw [hE]
    have hp (A : NoncompactGaugeConfig L) : fieldStrengthPairing (fun x μ ν=>t*c x μ ν) A=t*l A := by
      change _=t*fieldStrengthPairing c A
      unfold fieldStrengthPairing
      simp only [mul_assoc,← Finset.mul_sum]
    have h := (hdom (fun x μ ν=>t*c x μ ν)).1
    simp_rw [hp] at h
    have ht := freeMaxwell_linear_square_smul e₀ 1 l t
    simp only [LinearMap.smul_apply,smul_eq_mul] at ht
    rw [ht] at h
    convert h using 1
    congr 1
    ring
  have h := regularizedStein_analytic ν l R J S hlf hrf hjf hsf hexpf a Q C e₀ ha haQ hC he
    hscore hcross hSsq hRsq hJsq hsin hexp hMGF
  simpa only [hE,a,Q,hlpt] using h

/-- Actual massive Wilson finite-volume comparison with the quantitative
fermion Hessian input left explicit. No covariance or Stein estimate is
assumed, and the tests use the frozen original expectation. -/
theorem wilsonFiniteSteinComparison (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (e₀ : ℝ) (he : 0<e₀) (δ : ℝ) (hδ : 0<δ)
    (c : Site4D L→Fin 4→Fin 4→ℝ) (C : ℝ) (hC : 0≤C)
    (hUpper : wilsonExpectation L (2*Nf) κ e₀ 1
      (massiveFermionSecond (wilsonEffectiveAction κ Nf) e₀
        (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      C*regularizedSourceQuadratic δ hδ (plaquetteLinkSource c)) :
    let E := wilsonExpectation L (2*Nf) κ e₀ 1
    let a := regularizedSourceQuadratic δ hδ (plaquetteLinkSource c)
    let Q := freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing c A)^2)
    let B := Real.sqrt (Q-a)+Real.sqrt (e₀^2*C*a)
    a/(1+e₀^2*C)≤E (fun A=>(fieldStrengthPairing c A)^2) ∧
    |E (fun A=>Real.cos (fieldStrengthPairing c A))-Real.exp (-a/2)|≤B ∧
    Real.exp (a/2)-Real.exp Q*B≤E (fun A=>Real.exp (fieldStrengthPairing c A)) := by
  let E := wilsonExpectation L (2*Nf) κ e₀ 1
  let w := wilsonBoltzmannWeight L (2*Nf) κ e₀ 1
  let μ := volume.restrict (zeroModeDomain L e₀)
  have hw := wilsonBoltzmannWeight_nonneg (L:=L) Nf κ e₀ 1
  have hi := wilsonBoltzmannWeight_integrableOn (L:=L) (2*Nf) κ e₀ 1 he one_pos
  have hm : Measurable w := ((continuous_freeMaxwellBoltzmannWeight (L:=L) 1).mul
    (continuous_wilsonFermionWeight (2*Nf) κ e₀)).measurable
  obtain ⟨A,hA,hA0⟩ := exists_wilson_interior_positive (L:=L) Nf κ e₀ he
  have hZ : 0<∫ A,w A ∂μ :=
    (wilsonFieldStrength_domination K hK hL Nf κ e₀ 1 he one_pos A hA hA0 c).1
  let ν : Measure (NoncompactGaugeConfig L) := (boltzmannProbabilityMeasure μ w hw hi : Measure _)
  have hE (O : NoncompactGaugeConfig L→ℝ) : (∫ A,O A ∂ν)=E O :=
    integral_boltzmannProbabilityMeasure μ w hw hm hi hZ O
  have hInt (O : NoncompactGaugeConfig L→ℝ) (hO : Continuous O) (hG : GibbsTestGrowth O) :
      Integrable O ν :=
    normalizedBoltzmann_integrable_of_mul μ w hw hm hi hZ O
      (wilsonGibbs_integrable_test κ hκ Nf e₀ 1 he one_pos O hO hG)
  have hdom (f : Site4D L→Fin 4→Fin 4→ℝ) :
      E (fun A=>Real.exp (fieldStrengthPairing f A))≤
        Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing f A)^2)) ∧
      E (fun A=>(fieldStrengthPairing f A)^2)≤freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing f A)^2) := by
    have h := wilsonFieldStrength_domination K hK hL Nf κ e₀ 1 he one_pos A hA hA0 f
    exact ⟨h.2.1,h.2.2.2⟩
  let v := regularizedSourcePotential δ hδ (plaquetteLinkSource c)
  have hv : harmonicMean L v=0 := regularizedSourcePotential_mean δ hδ _ (plaquetteLinkSource_mean c)
  have hg := wilsonGibbs_score_test_growth κ hκ Nf e₀ 1 v
  have hids := wilsonGibbs_score_identities κ hκ Nf e₀ 1 he one_pos v hv
  have hc := wilsonGibbs_currentSq_le_second K hK hL κ hκ Nf e₀ 1 he one_pos v hv
  exact finiteRegularizedStein_bridge ν E hE hInt e₀ he hdom δ hδ c (wilsonEffectiveAction κ Nf) C hC
    ⟨hg.1,hg.2.1⟩ hids.1 hc hUpper (fun l hl=>by
      have h := wilsonGibbs_linear_trigonometric_exponential_ibp κ hκ Nf e₀ 1 he one_pos v hv l hl
      exact ⟨h.1,h.2.1,h.2.2.2⟩)

/-- The staggered counterpart, on the actual even lattice and positive
mass. -/
theorem staggeredFiniteSteinComparison (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (m : ℝ) (hmass : 0<m) (Nf : ℕ)
    (e₀ : ℝ) (he : 0<e₀) (δ : ℝ) (hδ : 0<δ)
    (c : Site4D L→Fin 4→Fin 4→ℝ) (C : ℝ) (hC : 0≤C)
    (hUpper : staggeredExpectation L Nf m e₀ 1
      (massiveFermionSecond (staggeredEffectiveAction m Nf) e₀
        (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      C*regularizedSourceQuadratic δ hδ (plaquetteLinkSource c)) :
    let E := staggeredExpectation L Nf m e₀ 1
    let a := regularizedSourceQuadratic δ hδ (plaquetteLinkSource c)
    let Q := freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing c A)^2)
    let B := Real.sqrt (Q-a)+Real.sqrt (e₀^2*C*a)
    a/(1+e₀^2*C)≤E (fun A=>(fieldStrengthPairing c A)^2) ∧
    |E (fun A=>Real.cos (fieldStrengthPairing c A))-Real.exp (-a/2)|≤B ∧
    Real.exp (a/2)-Real.exp Q*B≤E (fun A=>Real.exp (fieldStrengthPairing c A)) := by
  have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  let E := staggeredExpectation L Nf m e₀ 1
  let w := staggeredBoltzmannWeight L Nf m e₀ 1
  let μ := volume.restrict (zeroModeDomain L e₀)
  have hw := staggeredBoltzmannWeight_nonneg hEven Nf m e₀ 1 hmass.le
  have hi := staggeredBoltzmannWeight_integrableOn (L:=L) Nf m e₀ 1 he one_pos
  have hm : Measurable w := ((continuous_freeMaxwellBoltzmannWeight (L:=L) 1).mul
    (continuous_staggeredFermionWeight Nf m e₀)).measurable
  obtain ⟨A,hA,hA0⟩ := exists_staggered_interior_positive hs hEven Nf m e₀ hmass.le he
  have hZ : 0<∫ A,w A ∂μ :=
    (staggeredFieldStrength_domination K hK hL Nf m e₀ 1 hmass.le he one_pos A hA hA0 c).1
  let ν : Measure (NoncompactGaugeConfig L) := (boltzmannProbabilityMeasure μ w hw hi : Measure _)
  have hE (O : NoncompactGaugeConfig L→ℝ) : (∫ A,O A ∂ν)=E O :=
    integral_boltzmannProbabilityMeasure μ w hw hm hi hZ O
  have hInt (O : NoncompactGaugeConfig L→ℝ) (hO : Continuous O) (hG : GibbsTestGrowth O) :
      Integrable O ν :=
    normalizedBoltzmann_integrable_of_mul μ w hw hm hi hZ O
      (staggeredGibbs_integrable_test hEven m hmass Nf e₀ 1 he one_pos O hO hG)
  have hdom (f : Site4D L→Fin 4→Fin 4→ℝ) :
      E (fun A=>Real.exp (fieldStrengthPairing f A))≤
        Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing f A)^2)) ∧
      E (fun A=>(fieldStrengthPairing f A)^2)≤freeMaxwellExpectation L e₀ 1 (fun A=>(fieldStrengthPairing f A)^2) := by
    have h := staggeredFieldStrength_domination K hK hL Nf m e₀ 1 hmass.le he one_pos A hA hA0 f
    exact ⟨h.2.1,h.2.2.2⟩
  let v := regularizedSourcePotential δ hδ (plaquetteLinkSource c)
  have hv : harmonicMean L v=0 := regularizedSourcePotential_mean δ hδ _ (plaquetteLinkSource_mean c)
  have hg := staggeredGibbs_score_test_growth hEven m hmass Nf e₀ 1 v
  have hids := staggeredGibbs_score_identities hEven m hmass Nf e₀ 1 he one_pos v hv
  have hc := staggeredGibbs_currentSq_le_second K hK hL m hmass Nf e₀ 1 he one_pos v hv
  exact finiteRegularizedStein_bridge ν E hE hInt e₀ he hdom δ hδ c (staggeredEffectiveAction m Nf) C hC
    ⟨hg.1,hg.2.1⟩ hids.1 hc hUpper (fun l hl=>by
      have h := staggeredGibbs_linear_trigonometric_exponential_ibp hEven m hmass Nf e₀ 1 he one_pos v hv l hl
      exact ⟨h.1,h.2.1,h.2.2.2⟩)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
