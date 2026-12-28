/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingOrbitDifferential5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingCompactInjection5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing
namespace ReslicingGeodesicTube

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} (T : ReslicingGeodesicTube C)

def quotientTube : Vec4→Vec4 := stationaryQuotient5 Ω₁ Ω₂ ∘ T.tube0

lemma quotientTube_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) T.quotientTube T.tubeDomain :=
  (stationaryQuotient5_smooth Ω₁ Ω₂).comp_contDiffOn (T.tube0_smooth D)

lemma quotientTube_section_inj : InjOn T.quotientTube S.crossSectionSet3 := by
  intro q hq p hp he
  change stationaryQuotient5 Ω₁ Ω₂ (T.tube0 q)=stationaryQuotient5 Ω₁ Ω₂ (T.tube0 p) at he
  rw [T.tube0_initial hq,T.tube0_initial hp] at he
  exact C.frontQuotient_injective hq hp he

/-- Transversality of the geodesic rigging makes the compact front a
true local diffeomorphism on the stationary orbit space. -/
theorem quotientTube_deriv_injective (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    Injective (fderiv ℝ T.quotientTube q) := by
  let x := C.frontPoint q
  let X := stationaryGen5 Ω₁ Ω₂ x
  let N := nullTransverse5 S g C.w Ω₁ Ω₂ x
  let L := fderiv ℝ T.tube0 q
  let M := fderiv ℝ C.frontPoint q
  let P := tangentProj4CLM S q
  let r := fderiv ℝ S.r_fn q
  let A := clockScale C.w Ω₁ Ω₂ x
  have hx : x∈S.horizonSet5 := C.frontPoint_horizon hq
  have hx' : x∈clockDomain5 S := section_subset_smallerNativeShell S hx
  have hA : 0<A := clockScale_pos C.w_smooth C.w_radial C.w_drift hx'
  have hN := nullTransverse5_properties D C.w_smooth C.w_radial C.w_drift hx
  have hN' : radialCovector5 S x N=A := hN.2.1
  have hQ := ((stationaryQuotient5_smooth Ω₁ Ω₂).differentiable (by simp) (T.tube0 q)).hasFDerivAt
  have hL := (((T.tube0_smooth D).contDiffAt
    (T.tubeDomain_open.mem_nhds (T.section_subset_tubeDomain hq))).differentiableAt (by simp)).hasFDerivAt
  have hD := (hQ.comp q hL).fderiv
  rw [T.tube0_initial hq] at hD
  have hjet (v : Vec4) : L v=M (P v)+r v • N := T.tube0_deriv D hq v
  have hrad (v : Vec4) : radialCovector5 S x (M (P v))=0 := by
    rw [C.frontPoint_deriv_radial hq,radialGradient_dot,tangentProj4CLM_apply]
    exact S.inner_gradR4_tangentProj4 hq.1 v
  have hclock (v : Vec4) : clockCovector5 C.w Ω₁ Ω₂ x (M (P v))=0 :=
    C.frontPoint_deriv_clock (section_subset_smallerNativeShell S hq) _
  have hker (v : Vec4) (hv : fderiv ℝ T.quotientTube q v=0) : v=0 := by
    change fderiv ℝ (stationaryQuotient5 Ω₁ Ω₂ ∘ T.tube0) q v=0 at hv
    rw [hD,ContinuousLinearMap.comp_apply] at hv
    have hX : L v=(L v) 0 • X := stationaryQuotient_deriv_kernel Ω₁ Ω₂ x (L v) hv
    have he := congr_arg (radialCovector5 S x) hX
    rw [hjet,map_add,map_smul,hrad,hN',zero_add,map_smul,radialCovector_stationary hx.1,smul_zero] at he
    have hr0 : r v=0 := (mul_eq_zero.mp he).resolve_right hA.ne'
    have hP : P v=v := tangentProj4CLM_fixed S (by rw [←radialGradient_dot]; exact hr0)
    have hL' : L v=M v := by rw [hjet,hr0,zero_smul,add_zero,hP]
    have hc := congr_arg (clockCovector5 C.w Ω₁ Ω₂ x) hX
    rw [hL',C.frontPoint_deriv_clock (section_subset_smallerNativeShell S hq),
      map_smul,clockCovector_stationary C.w_smooth hx',smul_eq_mul,mul_one] at hc
    have hz : M v=0 := by rw [←hL',hX,hL',←hc,zero_smul]
    have hp := C.frontPoint_deriv_proj (section_subset_smallerNativeShell S hq) v
    change proj4 (M v)=v at hp
    rw [hz] at hp
    rw [←spatialProj45CLM_apply,map_zero] at hp
    exact hp.symm
  intro a b hab
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,hab,sub_self]

end ReslicingGeodesicTube
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
