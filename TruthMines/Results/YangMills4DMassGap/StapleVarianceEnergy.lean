/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleStar
import all TruthMines.Results.YangMills4DMassGap.RainbowBessel.StarEnergy
import all TruthMines.Results.YangMills4DMassGap.RenyiAngleStar
import Mathlib.Tactic

/-! # Actual one-link conditional variance for the SU(2) Wilson star

The vMF moments and the actual singleton kernel are reused, including
zero staple. This yields the variance term in the refined-link
Dirichlet energy, not a relaxation spectral-mass estimate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory ProbabilityTheory Finset Set
open scoped ProbabilityTheory
namespace TruthMines.Results.YangMills4DMassGap
open RainbowBessel RenyiAngle SU2WilsonBessel

theorem integral_vmf_starEnergy_variance (b r:ℝ)(V:SUN 2):
    (∫g:SUN 2,(r*halfTrace (g*V⁻¹)-starEnergy b r)^2
      ∂su2VmfMeasure (b*r) V)=r^2*deriv (adjacentRatio 1) (b*r):=by
  let ν:=su2VmfMeasure (b*r) V
  let f:SUN 2→ℝ:=fun g=>halfTrace (g*V⁻¹)
  let m:=starEnergy b r
  have hf:Continuous f:=continuous_halfTrace.comp (continuous_id.mul continuous_const)
  have hi:Integrable f ν:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2:Integrable (fun g=>f g^2) ν:=(hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1:(∫g,f g ∂ν)=angularMoment 1 1 (b*r)/angularMoment 1 0 (b*r):=by
    simpa only [f,ν,pow_one] using vmf_moment_eq (b*r) V 1
  have h2:(∫g,f g^2 ∂ν)=angularMoment 1 2 (b*r)/angularMoment 1 0 (b*r):=
    vmf_moment_eq (b*r) V 2
  change (∫g,(r*f g-m)^2 ∂ν)=_
  simp_rw [show ∀g,(r*f g-m)^2=r^2*f g^2-(2*r*m)*f g+m^2 by intro;ring]
  have hA:(∫g,r^2*f g^2-(2*r*m)*f g+m^2 ∂ν)=
      (∫g,r^2*f g^2-(2*r*m)*f g ∂ν)+(∫_g:SUN 2,m^2 ∂ν):=
    integral_add ((hi2.const_mul (r^2)).sub (hi.const_mul (2*r*m))) (integrable_const _)
  have hB:(∫g,r^2*f g^2-(2*r*m)*f g ∂ν)=
      (∫g,r^2*f g^2 ∂ν)-(∫g,(2*r*m)*f g ∂ν):=
    integral_sub (hi2.const_mul (r^2)) (hi.const_mul (2*r*m))
  rw [hA,hB,integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul,h1,h2,
    (hasDerivAt_adjacentRatio 1 (b*r)).deriv]
  unfold m starEnergy adjacentRatio
  have h0:0<angularMoment 1 0 (b*r):=angularMoment_zero_pos _ _
  field_simp [h0.ne']
  ring

/-- True conditional variance of the local star under the canonical
one-link heat bath. The scale is the actual staple matrix scale. -/
theorem singleton_star_variance_energy {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (hL:∀μ,2≤L μ)(b:ℝ)(U:GaugeConfig 2 L)(e:Link4D L):
    blockHeatBath 2 b {e}
      (fun X=>(stapleTrace e X-starEnergy b (su2StapleScale X e))^2) U=
      (su2StapleScale U e)^2*deriv (adjacentRatio 1) (b*su2StapleScale U e):=by
  have hc:Continuous (fun X:GaugeConfig 2 L=>(stapleTrace e X-starEnergy b (su2StapleScale X e))^2):=
    (continuous_energy_residual b e).pow 2
  rw [singleton_integral_eq_vmf hL b U e hc]
  simp_rw [scale_update hL,stapleTrace_update hL]
  simpa only [inv_inv] using integral_vmf_starEnergy_variance b
    (su2StapleScale U e) (su2StapleDirection U e)⁻¹

/-- The energy sum H from the actual plaquette holonomies, before
centering. -/
def totalPlaquetteTrace {L:Fin 4→ℕ}[∀μ,NeZero (L μ)](U:GaugeConfig 2 L):ℝ:=
  ∑p:Plaquette4D L,halfTrace (plaquetteHolonomy U p)

private theorem continuous_totalPlaquetteTrace {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]:
    Continuous (totalPlaquetteTrace:GaugeConfig 2 L→ℝ):=
  continuous_finsetSum _ (fun p _=>continuous_halfTrace.comp (continuous_plaquetteHolonomy p))

private theorem total_minus_staple_update {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (hL:∀μ,2≤L μ)(U:GaugeConfig 2 L)(e:Link4D L)(g:SUN 2):
    totalPlaquetteTrace (Function.update U e g)-stapleTrace e (Function.update U e g)=
      totalPlaquetteTrace U-stapleTrace e U:=by
  classical
  let S:=WilsonPolymer.sourceFaces {e}
  have hsplit(X:GaugeConfig 2 L):
      totalPlaquetteTrace X-stapleTrace e X=
        ∑p∈univ.filter (fun p:Plaquette4D L=>p∉S),halfTrace (plaquetteHolonomy X p):=by
    have H:=sum_filter_add_sum_filter_not (s:=(univ:Finset (Plaquette4D L)))
      (p:=fun p=>p∈S) (f:=fun p=>halfTrace (plaquetteHolonomy X p))
    rw [show univ.filter (fun p=>p∈S)=S by ext p;simp] at H
    unfold totalPlaquetteTrace
    rw [stapleTrace_eq_plaquette_sum hL]
    linarith
  rw [hsplit,hsplit]
  refine sum_congr rfl fun p hp=>?_
  have he:e∉plaquetteEdgeSet p:=fun h=>(mem_filter.mp hp).2 ((mem_sourceFaces_singleton_iff e p).mpr h)
  rw [WilsonPolymer.plaquetteHolonomy_eq_of_edge_agreement p (fun i=>?_)]
  exact Function.update_of_ne
    (fun hi=>he (mem_image.mpr ⟨i,mem_univ _,hi⟩)) g U

/-- One-link defect of the actual total plaquette trace. The exterior
terms cancel, and the conditional replacement is the Bessel mean. -/
theorem singleton_total_trace_defect {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (hL:∀μ,2≤L μ)(b:ℝ)(U:GaugeConfig 2 L)(e:Link4D L):
    totalPlaquetteTrace U-blockHeatBath 2 b {e} totalPlaquetteTrace U=
      stapleTrace e U-starEnergy b (su2StapleScale U e):=by
  rw [singleton_integral_eq_vmf hL b U e continuous_totalPlaquetteTrace]
  have hEq(g:SUN 2):totalPlaquetteTrace (Function.update U e g)=
    (totalPlaquetteTrace U-stapleTrace e U)+su2StapleScale U e*halfTrace (g*su2StapleDirection U e):=by
    have H:=total_minus_staple_update hL U e g
    rw [stapleTrace_update hL] at H
    linarith
  simp_rw [hEq]
  have hc:Continuous (fun g:SUN 2=>su2StapleScale U e*halfTrace (g*su2StapleDirection U e)):=
    continuous_const.mul (continuous_halfTrace.comp (continuous_id.mul continuous_const))
  rw [integral_add (integrable_const _) (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const,probReal_univ,one_smul]
  have H:=integral_vmf_starEnergy b (su2StapleScale U e) (su2StapleDirection U e)⁻¹
  simp only [inv_inv] at H
  rw [H]
  ring

/-- The true Wilson expectation of the local residual is zero. -/
theorem integral_staple_residual_zero {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (hL:∀μ,2≤L μ)(b:ℝ)(e:Link4D L):
    (∫X,stapleTrace e X-starEnergy b (su2StapleScale X e) ∂wilsonMeasure 2 L b)=0:=by
  rw [←integral_wilsonMeasure_blockHeatBath 2 b {e} (continuous_energy_residual b e)]
  simp_rw [singleton_star_energy_identity hL]
  exact integral_zero _ _

/-- Integrated variance of the exact total-score defect. -/
theorem singleton_total_trace_defect_square_integral {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (hL:∀μ,2≤L μ)(b:ℝ)(e:Link4D L):
    (∫U,(totalPlaquetteTrace U-blockHeatBath 2 b {e} totalPlaquetteTrace U)^2
      ∂wilsonMeasure 2 L b)=
      ∫U,(su2StapleScale U e)^2*deriv (adjacentRatio 1) (b*su2StapleScale U e)
        ∂wilsonMeasure 2 L b:=by
  simp_rw [singleton_total_trace_defect hL b]
  have hc:Continuous (fun X:GaugeConfig 2 L=>(stapleTrace e X-starEnergy b (su2StapleScale X e))^2):=
    (continuous_energy_residual b e).pow 2
  rw [←integral_wilsonMeasure_blockHeatBath 2 b {e} hc]
  simp_rw [singleton_star_variance_energy hL]

end TruthMines.Results.YangMills4DMassGap
