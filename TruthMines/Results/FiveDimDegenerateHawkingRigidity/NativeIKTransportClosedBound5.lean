/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportEnergy5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryBoostConnection5

@[expose] public noncomputable section

open Finset Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5 UnadaptedReslicing

/-- Actual moving data with the precise radial weights used in the
six-field transport equations. -/
abbrev nativeIKMovingData5 (g : Sym2Field5) (Z L : VecField5) (A F : Sym2Field5)
    (r : Vec5→ℝ) (x : Vec5) : IKTransportData5 :=
  scaleIKTransportData5 (r x) (transformIKTransportData5 (F x)
    (nativeIKTransportData5 g Z L A x))

/-- One simultaneous ordinary directional Frobenius-energy estimate
on the actual six-field weighted IK system. All six derivatives are
of the actual moving-frame components along rL. -/
theorem nativeIKTransport_ordinary_energy_le5
    {F : Sym2Field5} (r : Vec5→ℝ)
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L : VecField5} {A : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL_geod : ∀ z ∈ U, covDerivVec5 g L L z = 0)
    (hL_gauge : ∀ z ∈ U, ∀ β : Fin 5, ∑ μ : Fin 5, L z μ * lieDerivMetric5 Z g z μ β = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 5,
      ∑ μ : Fin 5, L z μ * covDerivSym2_5 g A z μ ν τ =
        (∑ μ : Fin 5, covDerivVec10_5 g L z τ μ * lieDerivMetric5 Z g z ν μ) -
        (∑ μ : Fin 5, covDerivVec10_5 g L z ν μ * lieDerivMetric5 Z g z τ μ))
    {x : Vec5} (hx : x ∈ U)
    (hr : ContDiffOn ℝ ∞ r U)
    (hF : ∀ a b,ContDiffOn ℝ ∞ (fun z=>F z a b) U)
    (hdF : ∀ z∈U,(F z).det≠0)
    {C : ℝ} (hC : 1≤C) (hrate : |nativeIKRadialRate5 L r x|≤C)
    (hLbd : ∀ k i,|nativeIKMovingData5 g Z L A F r x .L k i|≤C)
    (hdLbd : ∀ k i,|nativeIKMovingData5 g Z L A F r x .dL k i|≤C)
    (hddLbd : ∀ k i,|nativeIKMovingData5 g Z L A F r x .ddL k i|≤C)
    (hRbd : ∀ k i,|nativeIKMovingData5 g Z L A F r x .R k i|≤C)
    (hdRbd : ∀ k i,|nativeIKMovingData5 g Z L A F r x .dR k i|≤C)
    (hconn : ∀ a b c,|movingFrameConnection5 g F x a b c|≤C) :
    ikTransportBundleEnergy5 (fun q=>nativeIKOrdinaryDerivative5 q g Z L A F r x) ≤
      3750*(100100:ℝ)^2*C^6*ikTransportSourceEnergy5 (nativeIKMovingData5 g Z L A F r x) := by
  let Y : IKTransportBundle5 := fun q=>nativeIKOrdinaryDerivative5 q g Z L A F r x
  let V : IKTransportBundle5 := fun q=>ikTransportOrdinaryRHS5 q (nativeIKMovingData5 g Z L A F r x)
      (nativeIKRadialRate5 L r x) (movingFrameConnection5 g F x)
  have he : @Y = @V := by
    funext n q k i
    exact nativeIKTransport_ordinary_eq5 q r hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode
      hx hr hF hdF k i
  change ikTransportBundleEnergy5 Y≤_
  rw [he]
  exact ikTransportOrdinaryRHS_energy_le5 _ hC hrate hLbd hdLbd hddLbd hRbd hdRbd _ hconn

/-- The three weighted radial coefficients and true moving-frame
connection have a common uniform constant in the physical stationary
chart, and the radius derivative is exactly one. -/
theorem nativeStationaryBoost_uniform_transport_coefficients5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ C : ℝ,0<δ ∧ 1≤C ∧ ∀ x∈S.collarDomain5,x 0=0→
      0 < |S.r_fn (proj4 x)| → |S.r_fn (proj4 x)| ≤ δ →
      let F:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
      let G:=stationaryChartMetric5 Ω₁ Ω₂ g
      let r:=fun z=>S.r_fn (proj4 z)
      (F x).det≠0 ∧ |nativeIKRadialRate5 S.radialDir5 r x|≤C ∧
      (∀ Z A,
        let d : IKTransportData5 := nativeIKMovingData5 G Z S.radialDir5 A F r x
        (∀ k i,|d .L k i|≤C) ∧ (∀ k i,|d .dL k i|≤C) ∧ (∀ k i,|d .ddL k i|≤C)) ∧
      (∀ a b c,|movingFrameConnection5 G F x a b c|≤C) := by
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hR⟩:=nativeStationaryBoost_uniform_radial5 D hAs hBs hA hB
  obtain ⟨δ₂,C₂,hδ₂,hC₂,hC⟩:=nativeBoost_uniform_connection5 D hAs hBs hA hB
  refine ⟨min δ₁ δ₂,max C₁ C₂,lt_min hδ₁ hδ₂,hC₁.trans (le_max_left _ _),
    fun x hx ht hr hδx=>?_⟩
  have hδx₁:=hδx.trans (min_le_left _ _)
  have hδx₂:=hδx.trans (min_le_right _ _)
  obtain ⟨hd,hL,hdL,hddL⟩:=hR x hx ht hr hδx₁
  refine ⟨hd,?_ ,fun Z A=>?_,fun a b c=>?_⟩
  · rw [nativeIKRadialRate_eq_one5 S hx,abs_one]
    exact hC₁.trans (le_max_left _ _)
  · refine ⟨fun k i=>?_,fun k i=>?_,fun k i=>?_⟩
    · change |(S.r_fn (proj4 x))^1 * frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x)
        (nativeRadialTensor5 S x) k i|≤_
      rw [pow_one]
      exact (hL k i).trans (le_max_left _ _)
    · change |(S.r_fn (proj4 x))^1 * frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x)
        (nativeRadialDerivTensor5 S (stationaryChartMetric5 Ω₁ Ω₂ g) x) k i|≤_
      rw [pow_one]
      exact (hdL k i).trans (le_max_left _ _)
    · change |(S.r_fn (proj4 x))^1 * frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x)
        (nativeRadialDeriv2Tensor5 S (stationaryChartMetric5 Ω₁ Ω₂ g) x) k i|≤_
      rw [pow_one]
      exact (hddL k i).trans (le_max_left _ _)
  · have hρ : calR5 S g x≠0:=div_ne_zero (abs_pos.mp hr) (collingFactor5_pos S g x).ne'
    rw [nativeStationaryBoost_connection5 D ⟨hx,hρ⟩,stationaryChart_time_zero5 Ω₁ Ω₂ ht]
    exact (hC x hx ht hr hδx₂ a b c).trans (le_max_right _ _)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
