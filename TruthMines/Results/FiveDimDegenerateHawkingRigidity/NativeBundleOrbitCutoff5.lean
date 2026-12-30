/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleOrbitZeroMode5

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive UnadaptedReslicing

/-- Actual cutoff extension in any mixed tensor rank. A cutoff that
vanishes near the singular hypersurface makes the localized stationary
boost smooth on the whole collar. The bare boost need not extend. -/
theorem nativeOrbitWeightedFrame_smoothOn5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {m : ℕ∞} {w : Vec5→ℝ} (hw : ContDiffOn ℝ m w (nativeNonzeroCalibratedDomain5 S g))
    (hcut : ∀ x∈S.collarDomain5,calR5 S g x=0 → w =ᶠ[𝓝 x] (fun _=>0))
    {n : ℕ} {T : Vec5→IKTensor5 n}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)
    (k : Fin 5) (i : Fin n→Fin 5) :
    ContDiffOn ℝ m (fun z=>w z*frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z) k i)
      S.collarDomain5 := by
  intro x hx
  by_cases hρ : calR5 S g x=0
  · have he : (fun z=>w z*frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z) k i) =ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [hcut x hx hρ] with z hz
      rw [hz,zero_mul]
    exact ((contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq he).contDiffWithinAt
  · let U := nativeNonzeroCalibratedDomain5 S g
    have hU : IsOpen U := nativeNonzeroCalibratedDomain_open5 D
    have hxU : x∈U := ⟨hx,hρ⟩
    have ht := frameTensor_smooth5 (nativeStationaryBoost_smooth5 D)
      (fun z hz=>nativeStationaryBoost_det_ne5 D hz)
      (fun p q=>(hT p q).mono (fun _ hz=>hz.1)) k i
    exact ((hw.mul (ht.of_le (WithTop.coe_le_coe.mpr (le_top : m ≤ ⊤)))).contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt

theorem nativeOrbitWeighted13_smoothOn5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {m : ℕ∞} {w : Vec5→ℝ} (hw : ContDiffOn ℝ m w (nativeNonzeroCalibratedDomain5 S g))
    (hcut : ∀ x∈S.collarDomain5,calR5 S g x=0 → w =ᶠ[𝓝 x] (fun _=>0))
    {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ ∞ (fun z=>F z i j k l) S.collarDomain5)
    (i j k l : Fin 5) :
    ContDiffOn ℝ m (fun z=>nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w F z i j k l) S.collarDomain5 :=
  nativeOrbitWeightedFrame_smoothOn5 D hw hcut (T:=ikTensorField13_5 F)
    (fun p q=>hF p (q 0) (q 1) (q 2)) i ![j,k,l]

theorem nativeOrbitWeighted11_smoothOn5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {m : ℕ∞} {w : Vec5→ℝ} (hw : ContDiffOn ℝ m w (nativeNonzeroCalibratedDomain5 S g))
    (hcut : ∀ x∈S.collarDomain5,calR5 S g x=0 → w =ᶠ[𝓝 x] (fun _=>0))
    {M : Vec5→Fin 5→Fin 5→ℝ}
    (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) S.collarDomain5)
    (i j : Fin 5) :
    ContDiffOn ℝ m (fun z=>nativeOrbitWeighted11_5 S g Ω₁ Ω₂ w M z i j) S.collarDomain5 :=
  nativeOrbitWeightedFrame_smoothOn5 D hw hcut
    (T:=fun z p (q : Fin 1→Fin 5)=>M z p (q 0)) (fun p q=>hM p (q 0)) i ![j]

/-- The localized physical Lie-derived curvature itself has the
finite regularity of the cutoff, without a smooth bare boost. -/
theorem nativeOrbitWeightedLie_smoothOn5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {m : ℕ∞} {w : Vec5→ℝ} (hw : ContDiffOn ℝ m w (nativeNonzeroCalibratedDomain5 S g))
    (hcut : ∀ x∈S.collarDomain5,calR5 S g x=0 → w =ᶠ[𝓝 x] (fun _=>0))
    {R : Tensor13Field5}
    (hR : ∀ i j k l,ContDiffOn ℝ ∞ (fun z=>R z i j k l) S.collarDomain5)
    (a b : ℝ) (i j k l : Fin 5) :
    ContDiffOn ℝ m (fun z=>nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w
      (lieDeriv13_5 (torusLinGen5 a b) R) z i j k l) S.collarDomain5 :=
  nativeOrbitWeighted13_smoothOn5 D hw hcut
    (lieDeriv13_smooth5 S.isOpen_collarDomain5 hR (contDiff_torusLinGen5 a b).contDiffOn) i j k l

/-- The actual four-slot deformation correction obeys the same
finite-order cutoff extension. -/
theorem nativeOrbitWeightedCorrection_smoothOn5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {m : ℕ∞} {w : Vec5→ℝ} (hw : ContDiffOn ℝ m w (nativeNonzeroCalibratedDomain5 S g))
    (hcut : ∀ x∈S.collarDomain5,calR5 S g x=0 → w =ᶠ[𝓝 x] (fun _=>0))
    {M : Vec5→Fin 5→Fin 5→ℝ}
    (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) S.collarDomain5)
    {R : Tensor13Field5}
    (hR : ∀ i j k l,ContDiffOn ℝ ∞ (fun z=>R z i j k l) S.collarDomain5)
    (i j k l : Fin 5) :
    ContDiffOn ℝ m (fun z=>nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w
      (endomorphAct13_5 M R) z i j k l) S.collarDomain5 := by
  apply nativeOrbitWeighted13_smoothOn5 D hw hcut
  intro p q r s
  unfold endomorphAct13_5
  exact (((ContDiffOn.sum fun l _=>(hM p l).mul (hR l q r s)).sub
    (ContDiffOn.sum fun l _=>(hM l q).mul (hR p l r s))).sub
    (ContDiffOn.sum fun l _=>(hM l r).mul (hR p q l s))).sub
    (ContDiffOn.sum fun l _=>(hM l s).mul (hR p q r l))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
