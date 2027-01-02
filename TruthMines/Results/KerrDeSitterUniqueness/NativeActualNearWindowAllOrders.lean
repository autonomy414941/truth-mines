/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisWindowHolderGain
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerWindowHBase
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisWindowHBase
import Mathlib.Tactic

/-! Arbitrary finite order at the actual near charts, using the
same normalized density and actual axial/fourth twist/conformal fields
throughout induction. The ordinary-axis margin is kept fixed. -/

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

theorem fixedSpin_corner_physical_H_all_orders {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(m:ℕ):
    ∃R>0,R≤1/16∧∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
      let q:=densityNormalizedAt (cornerPhysicalDensityProfile S right north∘euclideanPlane) 0
      let v:=cornerPhysicalVLog S right north∘euclideanPlane
      let z:=cornerPhysicalTwistZ S T right north∘euclideanPlane
      let σ:=S.a∘cornerPhysicalOrbit S right north∘euclideanPlane
      let K:=euclideanNewtonHarnackConstant 4
      2*R<S.μ*Real.pi∧PhysicalWindowHolderData (m+1) (1/3) q v z σ R N K⁻¹ K:=by
  induction m with
  | zero =>
    obtain ⟨R,hR,hR1,N,hN,H⟩:=fixedSpin_corner_physical_H_base (A:=A) hΛ hJ hδ hδπ
    obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
    let r:=min R (ε/4)
    have hr:0<r:=lt_min hR (by positivity)
    have hrR:r≤R:=min_le_left _ _
    have hrε:r≤ε/4:=min_le_right _ _
    refine ⟨r,hr,hrR.trans hR1,N,hN,?_⟩
    intro S T hS hT hAl hAr right north
    have hspin:actualSpin S=J:= (T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
    have hL:=Hε S hS hspin
    exact ⟨by linarith only [hL,hrε,hε],(H S T hS hT hAl hAr right north).mono hrR le_rfl⟩
  | succ m ih =>
    obtain ⟨R,hR,hR1,N,hN,H⟩:=ih
    obtain ⟨N',hN',H'⟩:=cornerWindow_H_gain (Λ:=Λ) (a:=(euclideanNewtonHarnackConstant 4)⁻¹)
      (b:=euclideanNewtonHarnackConstant 4) m (by norm_num:0<(1/3:ℝ≥0))
      (by norm_num:(1/3:ℝ≥0)<1) hR hR1 hN (inv_pos.mpr (euclideanNewtonHarnackConstant_pos 4))
    refine ⟨R/65536,by positivity,by linarith only [hR,hR1],N',hN',?_⟩
    intro S T hS hT hAl hAr right north
    obtain ⟨hL,D⟩:=H S T hS hT hAl hAr right north
    exact ⟨by linarith only [hR,hL],H' S T right north hS hL D⟩

theorem fixedSpin_axis_physical_H_all_orders {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap)(m:ℕ):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤margin/2∧R≤1/16∧∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),4*margin≤c→c+4*margin≤S.μ*Real.pi→
      let q:=densityNormalizedAt (axisPhysicalDensityProfile S north c∘euclideanPlane) 0
      let v:=axisPhysicalVLog S north c∘euclideanPlane
      let z:=axisPhysicalTwistZ S T north c∘euclideanPlane
      let σ:=S.a∘axisPhysicalOrbit S north c∘euclideanPlane
      let K:=euclideanNewtonHarnackConstant 2
      PhysicalWindowHolderData (m+1) (1/3) q v z σ R N K⁻¹ K:=by
  induction m with
  | zero => exact fixedSpin_axis_physical_H_base hΛ hJ hδ hδπ hcap
  | succ m ih =>
    obtain ⟨margin,hm,hmcap,R,hR,hRm,hR1,N,hN,H⟩:=ih
    obtain ⟨N',hN',H'⟩:=axisWindow_H_gain (Λ:=Λ) (a:=(euclideanNewtonHarnackConstant 2)⁻¹)
      (b:=euclideanNewtonHarnackConstant 2) m (by norm_num:0<(1/3:ℝ≥0))
      (by norm_num:(1/3:ℝ≥0)<1) hR hR1 hN (inv_pos.mpr (euclideanNewtonHarnackConstant_pos 2))
    refine ⟨margin,hm,hmcap,R/65536,by positivity,by linarith only [hR,hRm],
      by linarith only [hR,hR1],N',hN',?_⟩
    intro S T hS hT hAl hAr north c hc hc'
    exact H' S T north c hS (by linarith only [hm,hRm,hc]) (by linarith only [hm,hRm,hc'])
      (H S T hS hT hAl hAr north c hc hc')

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
