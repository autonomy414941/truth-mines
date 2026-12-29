/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryBoostFrame5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveLowerOrder5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeStationaryBoost_connection_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i j k : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>movingFrameConnection5 (stationaryChartMetric5 Ω₁ Ω₂ g)
        (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) z i j k) (nativeNonzeroCalibratedDomain5 S g) := by
  have h := (nativeBoostConnection_smooth5 D i j k).comp (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn
    (stationaryChart_maps_nonzero5 S g Ω₁ Ω₂)
  apply h.congr
  intro z hz
  exact congrFun (congrFun (nativeStationaryBoost_connection5 D hz i) j) k

lemma nativeStationaryBoost_directional_transfer5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {f : Vec5→ℝ} {x : Vec5}
    (hx : x∈S.collarDomain5) (hf : DifferentiableAt ℝ f (stationaryChart5 Ω₁ Ω₂ x)) (i : Fin 5) :
    frameDirectional5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) (f ∘ stationaryChart5 Ω₁ Ω₂) x i=
      frameDirectional5 (nativeBoostFrameMatrix5 S g) f (stationaryChart5 Ω₁ Ω₂ x) i := by
  let F:=stationaryChart5 Ω₁ Ω₂
  let C:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
  let B:=nativeBoostFrameMatrix5 S g
  let v : Vec5 := (WithLp.equiv 2 (Fin 5→ℝ)).symm (fun a=>C x a i)
  let w : Vec5 := (WithLp.equiv 2 (Fin 5→ℝ)).symm (fun a=>B (F x) a i)
  have hF : DifferentiableAt ℝ F x := (stationaryChart5_smooth Ω₁ Ω₂).contDiffAt.differentiableAt (by simp)
  have hJ := nativeStationaryBoost_intertwines5 D hx (x:=x)
  have he : fderiv ℝ F x v=w := by
    ext a
    have hh := congrFun (jacobianMat5_mulVec_deriv hF v) a
    change (∑ s : Fin 5,jacobianMat5 F x a s*C x s i)=(fderiv ℝ F x v) a at hh
    change _=B (F x) a i
    rw [←hh]
    exact congrFun (congrFun hJ a) i
  rw [frameDirectional_fderiv5,frameDirectional_fderiv5]
  change fderiv ℝ (f ∘ F) x v=fderiv ℝ f (F x) w
  rw [fderiv_comp x hf hF,ContinuousLinearMap.comp_apply,he]

lemma nativeStationaryBoost_connectionDirectional5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5}
    (hx : x∈nativeNonzeroCalibratedDomain5 S g) (i j k l : Fin 5) :
    frameDirectional5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂)
      (fun z=>movingFrameConnection5 (stationaryChartMetric5 Ω₁ Ω₂ g)
        (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) z j k l) x i=
      frameDirectional5 (nativeBoostFrameMatrix5 S g) (fun z=>nativeBoostConnection5 S g z j k l)
        (stationaryChart5 Ω₁ Ω₂ x) i := by
  let F:=stationaryChart5 Ω₁ Ω₂
  let H:=fun z=>nativeBoostConnection5 S g z j k l
  let h:=fun z=>movingFrameConnection5 (stationaryChartMetric5 Ω₁ Ω₂ g)
        (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) z j k l
  have hu:=nativeNonzeroCalibratedDomain_open5 D
  have hy:=stationaryChart_maps_nonzero5 S g Ω₁ Ω₂ hx
  have he : h=ᶠ[𝓝 x] H ∘ F := by
    filter_upwards [hu.mem_nhds hx] with z hz
    exact congrFun (congrFun (nativeStationaryBoost_connection5 D hz j) k) l
  have hH : DifferentiableAt ℝ H (F x) :=
    ((nativeBoostConnection_smooth5 D j k l).contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp)
  change frameDirectional5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) h x i=_
  rw [frameDirectional_fderiv5,he.fderiv_eq,←frameDirectional_fderiv5]
  exact nativeStationaryBoost_directional_transfer5 D hx.1 hH i

/-- The actual moving-frame connection in the co-rotating chart
and all its frame first derivatives have a uniform two-sided
bound on the time-zero punctured collar. -/
theorem nativeStationaryBoost_uniform_connection_derivative5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ C : ℝ,0<δ ∧ 0≤C ∧ ∀ y∈S.collarDomain5,y 0=0→
      0 < |S.r_fn (proj4 y)| → |S.r_fn (proj4 y)| ≤ δ →∀ i j k l,
        |frameDirectional5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂)
          (fun z=>movingFrameConnection5 (stationaryChartMetric5 Ω₁ Ω₂ g)
            (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) z j k l) y i|≤C := by
  obtain ⟨δ,C,hδ,hC,hb⟩:=nativeBoost_uniform_connection_derivative5 D hAs hBs hA hB
  refine ⟨δ,C,hδ,hC,fun y hy ht hr he i j k l=>?_⟩
  have hρ : calR5 S g y≠0 := div_ne_zero (abs_pos.mp hr) (collingFactor5_pos S g y).ne'
  rw [nativeStationaryBoost_connectionDirectional5 D ⟨hy,hρ⟩,stationaryChart_time_zero5 Ω₁ Ω₂ ht]
  exact hb y hy ht hr he i j k l

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

