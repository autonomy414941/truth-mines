/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonInteriorWindowHolderGain
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAwayWindowHBase
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualNearWindowAllOrders
import Mathlib.Tactic

/-! Arbitrary finite order in the actual horizon and interior charts.
The H2 safe cutoff and the actual center margins are retained throughout
the iteration, without rechoosing the fields. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem fixedSpin_horizon_physical_H_all_orders {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap)(m:ℕ):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧∃R>0,R≤margin/2∧R≤1/16∧2*R<r∧
      ∃N≥0,∀(S:Space)(T:GlobalTwist S),
        S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀(right:Bool)(d:ℝ),4*margin≤d→d+4*margin≤Real.pi→
        let q:=densityNormalizedAt (horizonTranslatedDensity S right d∘euclideanPlane) 0
        let v:=horizonTranslatedVLog S right d r∘euclideanPlane
        let z:=T.Y∘horizonTranslatedOrbit S right d∘euclideanPlane
        let σ:=S.a∘horizonTranslatedOrbit S right d∘euclideanPlane
        let K:=euclideanNewtonHarnackConstant 2
        2*R<S.μ*Real.pi∧PhysicalWindowHolderData (m+1) (1/3) q v z σ R N K⁻¹ K:=by
  induction m with
  | zero =>
    obtain ⟨margin,hm,hmcap,r,hr,hrm,R,hR,hRm,hR1,hRr,N,hN,H⟩:=
      fixedSpin_horizon_physical_H_base (A:=A) hΛ hJ hδ hδπ hcap
    obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
    let R':=min R (ε/4)
    have hR':0<R':=lt_min hR (by positivity)
    have hR'R:R'≤R:=min_le_left _ _
    have hR'ε:R'≤ε/4:=min_le_right _ _
    refine ⟨margin,hm,hmcap,r,hr,hrm,R',hR',hR'R.trans hRm,hR'R.trans hR1,
      by linarith only [hR'R,hRr],N,hN,?_⟩
    intro S T hS hT hAl hAr right d hd hd'
    have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
    have hL:=Hε S hS hspin
    exact ⟨by linarith only [hL,hR'ε,hε],(H S T hS hT hAl hAr right d hd hd').mono hR'R le_rfl⟩
  | succ m ih =>
    obtain ⟨margin,hm,hmcap,r,hr,hrm,R,hR,hRm,hR1,hRr,N,hN,H⟩:=ih
    obtain ⟨N',hN',H'⟩:=horizonWindow_H_gain (Λ:=Λ) (a:=(euclideanNewtonHarnackConstant 2)⁻¹)
      (b:=euclideanNewtonHarnackConstant 2) m (by norm_num:0<(1/3:ℝ≥0))
      (by norm_num:(1/3:ℝ≥0)<1) hR hR1 hN (inv_pos.mpr (euclideanNewtonHarnackConstant_pos 2))
    refine ⟨margin,hm,hmcap,r,hr,hrm,R/65536,by positivity,by linarith only [hR,hRm],
      by linarith only [hR,hR1],by linarith only [hR,hRr],N',hN',?_⟩
    intro S T hS hT hAl hAr right d hd hd'
    obtain ⟨hL,D⟩:=H S T hS hT hAl hAr right d hd hd'
    exact ⟨by linarith only [hR,hL],H' S T right d r hS hr
      (by linarith only [hm,hrm,hd]) (by linarith only [hm,hrm,hd']) hL hRr.le D⟩

theorem fixedSpin_interior_physical_H_all_orders {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap)(m:ℕ):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧r≤δ/8∧∃R>0,R≤margin/2∧R≤δ/8∧R≤1/16∧2*R<r∧
      ∃K≥1,∃N≥0,∀(S:Space)(T:GlobalTwist S),
        S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
        let Aorb:=interiorAxialChart S c
        let q:=densityNormalizedAt (interiorAxialDensity S c) 0
        let v:=interiorAxialVLog S c r
        let z:=T.Y∘Aorb
        let σ:=S.a∘Aorb
        PhysicalWindowHolderData (m+1) (1/3) q v z σ R N K⁻¹ K:=by
  induction m with
  | zero => exact fixedSpin_interior_physical_H_base hΛ hJ hδ hδπ hcap
  | succ m ih =>
    obtain ⟨margin,hm,hmcap,r,hr,hrm,hrδ,R,hR,hRm,hRδ,hR1,hRr,K,hK,N,hN,H⟩:=ih
    obtain ⟨N',hN',H'⟩:=interiorWindow_H_gain (Λ:=Λ) (a:=K⁻¹) (b:=K) m
      (by norm_num:0<(1/3:ℝ≥0)) (by norm_num:(1/3:ℝ≥0)<1) hR hR1 hN
      (inv_pos.mpr (by linarith only [hK]))
    refine ⟨margin,hm,hmcap,r,hr,hrm,hrδ,R/65536,by positivity,by linarith only [hR,hRm],
      by linarith only [hR,hRδ],by linarith only [hR,hR1],by linarith only [hR,hRr],K,hK,N',hN',?_⟩
    intro S T hS hT hAl hAr c hc hx hx'
    exact H' S T c r hS hr (by linarith only [hrδ,hδ,hc.1]) (by linarith only [hrδ,hδ,hc.2])
      (by linarith only [hRm,hm,hx]) (by linarith only [hRm,hm,hx']) hRr.le
      (H S T hS hT hAl hAr c hc hx hx')

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
