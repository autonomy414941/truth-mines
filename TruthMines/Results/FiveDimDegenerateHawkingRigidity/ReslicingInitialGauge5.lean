/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHorizonTangent5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingGlobalNull5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing
namespace ReslicingOrbitChart

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}
    (B : ReslicingOrbitChart T)

lemma radialPath_zero (S : CompactT2HorizonShell3) (q : Vec4) :
    radialPath S q 0=embed4_5 0 q := by simp [radialPath,radialRay]

lemma initialGauge (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (v : Vec5) :
    bilinForm5 (B.adaptedMetric (embed4_5 0 q)) (radialVelocity S q) v=v 0 := by
  let x := embed4_5 0 q
  let y := B.forward x
  let L := radialVelocity S q
  have hx : x∈S.horizonSet5 := by simpa [x,CompactT2HorizonShell3.horizonSet5,CompactT2HorizonShell3.crossSectionSet3] using hq
  have hx' := B.horizon_subset_source hx
  have hy : y∈S.horizonSet5 := B.forward_horizon hx
  have hy' : y=C.frontPoint q := by
    change B.forward x=C.frontPoint q
    rw [B.forward_horizon_expr hx]
    simp [x,stationaryQuotient5,stationaryFlow5_zero,rotT2_4_zero]
  have h0 : (0:ℝ)∈Ioo (-B.ε) B.ε := ⟨by linarith [B.ε_pos],B.ε_pos⟩
  have hL : fderiv ℝ B.forward x L=nullTransverse5 S g C.w Ω₁ Ω₂ y := by
    have h := B.radialPath_forward_deriv D hq h0
    rw [radialPath_zero,T.zero _ (T.front_in hq)] at h
    change fderiv ℝ B.forward x L=_
    rw [hy']
    exact h
  have hradL : radialCovector5 S x L=1 := by
    rw [radialCovector5_eval hx.1]
    dsimp [x,L,radialVelocity]
    rw [proj4_embed4_5,proj4_embed4_5,S.inner_gradR4_self hq.1]
  let a := radialCovector5 S x v
  let w := v-a • L
  have hw : radialCovector5 S x w=0 := by
    unfold w
    rw [map_sub,map_smul,hradL,smul_eq_mul,mul_one,sub_self]
  have hw0 : w 0=v 0 := by simp [w,L,radialVelocity]
  have hdecomp : v=w+a • L := by unfold w; abel
  have hW := B.forward_tangent_deriv D hx hw
  have hN := nullTransverse5_properties D C.w_smooth C.w_radial C.w_drift hy
  have hd := ((B.forward_smooth D).contDiffAt (B.source_open.mem_nhds hx')).differentiableAt (by simp)
  have hsym := ((B.adaptedVacuum D).lorentzian x hx').isSymm
  have hW' : bilinForm5 (B.adaptedMetric x) L w=w 0 := by
    unfold adaptedMetric
    rw [bilinForm5_pullback hd,hL]
    exact (hN.2.2 _ hW.2.1).trans hW.2.2
  have hLL : bilinForm5 (B.adaptedMetric x) L L=0 := by
    unfold adaptedMetric
    rw [bilinForm5_pullback hd,hL]
    exact hN.1
  change bilinForm5 (B.adaptedMetric x) L v=v 0
  conv_lhs => rw [hdecomp,bilinForm5_symm hsym L,bilinForm5_add_left,bilinForm5_smul_left,
    bilinForm5_symm hsym w L,hLL,hW',mul_zero,add_zero]
  exact hw0

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
