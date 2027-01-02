/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseMinimumRigidity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseMinimumRigidity

/-! The same genuine minimum-rigidity comparison, starting at a leaf
whose pointwise initial criticality is already established. The native
collapsed-axis distance and ordinary leaf minimum remain actual inputs.
This is useful without prescribing a particular parametrization of the
critical leaf. No continuation or restart is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => OrbitPlane
local notation "Ω" => (Set.prod (univ:Set ℝ) (Ioo 0 Real.pi))

section Family
variable {σ U V Y:E₂→ℝ}{β:ℝ→Plane}{φ:Plane→Plane}{δ:ℝ}
variable (family:InfiniteStripOpticalFamily
  (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p))) β φ δ)
local notation "AF" => (infiniteLapseComparisonFields σ U V Y)
local notation "l" => (infiniteLapseFlowDensity σ U V Y φ)
local notation "R" => (infiniteLapseFlowExpansion σ U V Y φ)
local notation "H" => (infiniteLapseFlowMean σ U V Y φ)
local notation "II" => (infiniteLapseFlowSecondFormSq σ U V Y φ)
local notation "Bn" => (infiniteLapseFlowTwistNormal U V Y φ)
local notation "ang" => (infiniteLapseFlowAngular U V φ)
local notation "J" => (Ioo (-δ) δ)
local notation "P" => (Set.prod (Ioo (0:ℝ) 1) J)
local notation "u" => (fun z:Plane=>U (microscopicEuclidean (φ z)))

include family

theorem infiniteLapseFlow_minimum_rigidity_of_initial_mean_zero {D:ℝ}
    (hF:ContinuousOn (completionDensity AF) infiniteAreaStrip)
    (haxis:∀z∈infiniteAreaStrip,z.2=0∨z.2=Real.pi→(AF).axial z=0)
    (up:∀z∈P,0<u z)(vp:∀z∈P,0<V (microscopicEuclidean (φ z)))
    (rates:∀z∈P,InfiniteLapseFlowRates σ U V Y φ z)
    (crit:∀s∈Ioo 0 1,H (s,0)=0)
    (hβlen:(∫s in (0:ℝ)..1,areaSpeed 1 AF (β s) (deriv β s))=D)
    (hmin:D≤finiteAreaDistance 1 AF infiniteAreaStrip (0,0) (0,Real.pi)):
    (∀t∈J,(∫s in (0:ℝ)..1,l (s,t))=D)∧
    ∀z∈P,l z=l (z.1,0)∧H z=0∧II z=0∧Bn z=0∧ang z=0:=by
  obtain ⟨ini,m⟩:=infiniteLapseFlow_leaf_minimum family hF haxis hmin hβlen
  have hm(t:ℝ)(ht:t∈J):(∫s in (0:ℝ)..1,l (s,0))≤∫s in (0:ℝ)..1,l (s,t):=
    ini.trans_le (m t ht)
  have Eq(t:ℝ)(ht:t∈J):=infinite_minimum_density_eq family hF up vp rates crit hm ht
  refine ⟨fun t ht=>(Eq t ht).1.trans ini,?_⟩
  have Hzero(z:Plane)(hz:z∈P):H z=0:=by
    have d:HasDerivAt (fun t=>l (z.1,t)) 0 z.2:=
      (hasDerivAt_const z.2 (l (z.1,0))).congr_of_eventuallyEq
        ((show ∀ᶠ t in 𝓝 z.2,t∈J from isOpen_Ioo.mem_nhds hz.2).mono
          (fun t ht=>(Eq t ht).2 z.1 hz.1))
    have E:u z*H z*l z=0:=(rates z hz).density_rate.unique d
    exact (mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (infinite_density_pos family vp hz).ne')).resolve_left
      (up z hz).ne'
  intro z hz
  have Rzero(t:ℝ)(ht:t∈J):R (z.1,t)=0:=
    (mul_eq_zero.mp (Hzero (z.1,t) ⟨hz.1,ht⟩)).resolve_left (up (z.1,t) ⟨hz.1,ht⟩).ne'
  have d:HasDerivAt (fun t=>R (z.1,t)) 0 z.2:=
    (hasDerivAt_const z.2 (0:ℝ)).congr_of_eventuallyEq
      ((show ∀ᶠ t in 𝓝 z.2,t∈J from isOpen_Ioo.mem_nhds hz.2).mono
        (fun t ht=>Rzero t ht))
  have E:=(rates z hz).expansion_rate.unique d
  have A:0≤II z:=by unfold infiniteLapseFlowSecondFormSq;positivity
  have B:0≤(Bn z)^2:=sq_nonneg _
  have hII:II z=0:=by linarith only [E,A,B]
  have hBn:Bn z=0:=by nlinarith only [E,A,B]
  have hAng:ang z=0:=by
    unfold infiniteLapseFlowSecondFormSq at hII
    nlinarith only [hII,sq_nonneg (H z-ang z)]
  exact ⟨(Eq z.2 hz.2).2 z.1 hz.1,Hzero z hz,hII,hBn,hAng⟩


end Family
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
