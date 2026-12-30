/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveErrorBound5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWaveBound5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

lemma nativeFrameTensor_chain5 {n : ℕ} {J F B : Matrix (Fin 5) (Fin 5) ℝ}
    {T U : Fin 5→(Fin n→Fin 5)→ℝ}
    (hJ : J.det≠0) (h : J*F=B)
    (he : vectorPush (fun a b=>J a b) T=lowerPull (fun a b=>J a b) U) :
    frameTensor F T=frameTensor B U := by
  have ht : T=frameTensor J U := by
    have he' := congrArg (vectorPush (fun a b=>J⁻¹ a b)) he
    rw [←vectorPush_matrix_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ),vectorPush_one] at he'
    exact he'
  rw [ht,←frameTensor_mul5,h]

/-- Curvature and both covariant derivatives are compared in the
actual moving co-rotating frame by the genuine stationary
diffeomorphism. This carries uniform boost bounds without any
loss from unbounded coordinate components. -/
theorem nativeStationaryBoost_curvature_intertwines5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) :
    let F:=stationaryChart5 Ω₁ Ω₂
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    let B:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x
    let C:=nativeBoostFrameMatrix5 S g (F x)
    frameTensor B (nativeRiemannTensor5 G x)=frameTensor C (nativeRiemannTensor5 g (F x)) ∧
    frameTensor B (nativeRiemannDerivTensor5 G x)=frameTensor C (nativeRiemannDerivTensor5 g (F x)) ∧
    frameTensor B (nativeRiemannDeriv2Tensor5 G x)=frameTensor C (nativeRiemannDeriv2Tensor5 g (F x)) := by
  intro F G B C
  let U:=S.collarDomain5
  have hu:=S.isOpen_collarDomain5
  have hf : ContDiffOn ℝ ∞ F U := (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn
  have hm : MapsTo F U U := stationaryChart5_maps S Ω₁ Ω₂
  have hG := (stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂).smooth
  have hdG : ∀ y∈U,(G y).det≠0 := fun y hy=>((stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂).lorentzian y hy).det_neg.ne
  have hdg : ∀ y∈U,(g y).det≠0 := fun y hy=>(D.vacuum.lorentzian y hy).det_neg.ne
  have hs : ∀ y∈U,(g y).IsSymm := fun y hy=>(D.vacuum.lorentzian y hy).isSymm
  have h₀ (y : Vec5) (hy : y∈U) (k : Fin 5) (i : Fin 3→Fin 5) :=
    nativeRiemannTensor_pullback5 hu hu hf hm D.vacuum.smooth hs hdG hdg hy k i
  have h₁ (y : Vec5) (hy : y∈U) (k : Fin 5) (i : Fin 4→Fin 5) :
      vectorPush (fun a b=>jacobianMat5 F y a b) (nativeRiemannDerivTensor5 G y) k i=
        lowerPull (fun a b=>jacobianMat5 F y a b) (nativeRiemannDerivTensor5 g (F y)) k i := by
    have he := nativeTensorDerivative_pullback5 hu hu hf hm D.vacuum.smooth hs hdG hdg
      (nativeRiemannTensor_smooth5 hu hG hdG) (nativeRiemannTensor_smooth5 hu D.vacuum.smooth hdg) h₀ hy k i
    have heq (M : Sym2Field5) : nativeTensorDerivative5 M (nativeRiemannTensor5 M)=nativeRiemannDerivTensor5 M := by
      funext z a j; exact nativeRiemannDerivTensor_eq5 M z a j
    change vectorPush (fun a b=>jacobianMat5 F y a b)
      (nativeTensorDerivative5 G (nativeRiemannTensor5 G) y) k i=
      lowerPull (fun a b=>jacobianMat5 F y a b) (nativeTensorDerivative5 g (nativeRiemannTensor5 g) (F y)) k i at he
    rw [heq G,heq g] at he
    exact he
  have h₂ (k : Fin 5) (i : Fin 5→Fin 5) :
      vectorPush (fun a b=>jacobianMat5 F x a b) (nativeRiemannDeriv2Tensor5 G x) k i=
        lowerPull (fun a b=>jacobianMat5 F x a b) (nativeRiemannDeriv2Tensor5 g (F x)) k i := by
    have he := nativeTensorDerivative_pullback5 hu hu hf hm D.vacuum.smooth hs hdG hdg
      (nativeRiemannDerivTensor_smooth5 hu hG hdG) (nativeRiemannDerivTensor_smooth5 hu D.vacuum.smooth hdg) h₁ hx.1 k i
    have heq (M : Sym2Field5) : nativeTensorDerivative5 M (nativeRiemannDerivTensor5 M)=nativeRiemannDeriv2Tensor5 M := by
      funext z a j; exact nativeRiemannDeriv2Tensor_eq5 M z a j
    change vectorPush (fun a b=>jacobianMat5 F x a b)
      (nativeTensorDerivative5 G (nativeRiemannDerivTensor5 G) x) k i=
      lowerPull (fun a b=>jacobianMat5 F x a b) (nativeTensorDerivative5 g (nativeRiemannDerivTensor5 g) (F x)) k i at he
    rw [heq G,heq g] at he
    exact he
  have hJ : (jacobianMat5 F x).det≠0:=stationaryChartJac_det_ne5 D hx.1
  have hC : jacobianMat5 F x*B=C:=nativeStationaryBoost_intertwines5 D hx.1
  exact ⟨nativeFrameTensor_chain5 hJ hC (funext fun k=>funext fun i=>h₀ x hx.1 k i),
    nativeFrameTensor_chain5 hJ hC (funext fun k=>funext fun i=>h₁ x hx.1 k i),
    nativeFrameTensor_chain5 hJ hC (funext fun k=>funext fun i=>h₂ k i)⟩

theorem nativeStationaryBoost_uniform_curvature5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    let B:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
    ∃ δ C : ℝ,0<δ ∧ 0≤C ∧ ∀ x∈S.collarDomain5,x 0=0→
      0 < |S.r_fn (proj4 x)| → |S.r_fn (proj4 x)| ≤ δ →
      (∀ k i,|frameTensor (B x) (nativeRiemannTensor5 G x) k i|≤C) ∧
      (∀ k i,|frameTensor (B x) (nativeRiemannDerivTensor5 G x) k i|≤C) ∧
      (∀ k i,|frameTensor (B x) (nativeRiemannDeriv2Tensor5 G x) k i|≤C) := by
  intro G F
  obtain ⟨δ,C,hδ,hC,hb⟩:=nativeBoost_uniform_curvature5 D hAs hBs hA hB
  refine ⟨δ,C,hδ,hC,fun x hx ht hr he=>?_⟩
  have hn : calR5 S g x≠0:=div_ne_zero (abs_pos.mp hr) (collingFactor5_pos S g x).ne'
  have h:=nativeStationaryBoost_curvature_intertwines5 D ⟨hx,hn⟩
  have htime:=stationaryChart_time_zero5 Ω₁ Ω₂ ht
  obtain ⟨h1,h2,h3⟩:=h
  change frameTensor (F x) (nativeRiemannTensor5 G x)=
    frameTensor (nativeBoostFrameMatrix5 S g (stationaryChart5 Ω₁ Ω₂ x))
      (nativeRiemannTensor5 g (stationaryChart5 Ω₁ Ω₂ x)) at h1
  change frameTensor (F x) (nativeRiemannDerivTensor5 G x)=
    frameTensor (nativeBoostFrameMatrix5 S g (stationaryChart5 Ω₁ Ω₂ x))
      (nativeRiemannDerivTensor5 g (stationaryChart5 Ω₁ Ω₂ x)) at h2
  change frameTensor (F x) (nativeRiemannDeriv2Tensor5 G x)=
    frameTensor (nativeBoostFrameMatrix5 S g (stationaryChart5 Ω₁ Ω₂ x))
      (nativeRiemannDeriv2Tensor5 g (stationaryChart5 Ω₁ Ω₂ x)) at h3
  rw [htime] at h1 h2 h3
  rw [h1,h2,h3]
  exact (hb x hx ht hr he).2

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
