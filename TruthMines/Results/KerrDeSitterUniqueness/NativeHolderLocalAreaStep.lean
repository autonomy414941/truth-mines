/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBorderFredholm
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderLocalReconstructedBranch
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderFirstLawTangent
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAreaBranchBounds
import Mathlib.Tactic

/-! # The actual local upward-area step

At the non-model background, the genuine Fredholm derivative and the
smooth tangent rigidity give an inverse. The actual implicit curve
then consists of reconstructed frozen exteriors. Its right area has
the precise negative first-law derivative, giving a strict local
increase of the prescribed left area and decrease of the right area.
The tangent regularity entrance is discharged by the separate
linear four-row bootstrap. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
local notation "V" => ((Fin 4→Y)×(Fin 4→ℝ))

theorem nativeHolder_local_area_step_of_smooth_tangents (hm:3≤m)(hα:0<α)(ha:α<1)
    (S:Space)(T:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)
    (hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)(hJ:T.J≠0)
    (hgap:S.horizonAreaLeft<S.horizonAreaRight)
    (hReg:∀ v:D,
      ((fderiv ℝ (holderUnknownMap (m:=m) C hα ha.le S.Λ T.J
        (nativeHolderFields (n:=m+2) ha.le S T 0) S.horizonAreaLeft)
        (nativeHolderFields (n:=m+2) ha.le S T,(S.μ⁻¹,0))) v).1=0→
      ∀i,ContDiff ℝ ∞ (v.1 i:OrbitPlane→ℝ)):
    ∃ S':Space,S'.Λ=S.Λ∧
      (∀x∈Ioo (0:ℝ) Real.pi,S'.komarAngularMomentumSlice x=T.J)∧
      S.horizonAreaLeft<S'.horizonAreaLeft∧
      S'.horizonAreaLeft<S'.horizonAreaRight∧
      S'.horizonAreaRight<S.horizonAreaRight:=by
  let u₀:Fin 4→X:=nativeHolderFields (n:=m+2) ha.le S T
  let z₀:D:=(u₀,(S.μ⁻¹,0))
  let A₀:=S.horizonAreaLeft
  let L:D→L[ℝ]V:=fderiv ℝ (holderUnknownMap C hα ha.le S.Λ T.J (u₀ 0) A₀) z₀
  have hr(p:OrbitPlane):u₀ 0 p=(nativeRegularFields S T).r p:=
    (nativeHolderFields_values (n:=m+2) ha.le S T p).1
  have ha0(p:OrbitPlane):u₀ 1 p=(nativeRegularFields S T).a p:=
    (nativeHolderFields_values (n:=m+2) ha.le S T p).2.1
  have hz:∀j,(u₀,S.μ⁻¹)∈holderCornerDomain (m:=m) (C j) ha.le:=
    fun j=>holderCornerDomain_background (m:=m) (C j) ha.le hr ha0 rfl
  have hker:L.ker=⊥:=by
    apply eq_bot_iff.mpr
    intro v hv
    change v=0
    have hL:L v=0:=hv
    have hs:=hReg v (congrArg Prod.fst hL)
    exact nativeHolderAugmentedMap_smoothTangent_kernel (m:=m) hα ha.le S T C hn hidx hJ v hs hL
  have hInv:L.IsInvertible:=
    holderUnknownMap_invertible_of_ker_zero C hα ha S.Λ T.J (u₀ 0) A₀ u₀
      (inv_pos.mpr S.μ_pos) hz hker
  obtain ⟨ψ,hψ,he,hB⟩:=nativeHolder_local_reconstructed_branch hm hα ha S T C hInv
  have hzero:∀ᶠ a in 𝓝 A₀,holderAugmentedMap C hα ha.le S.Λ T.J (u₀ 0) (ψ a,a)=0:=
    hB.mono (fun _ h=>h.2.2.1)
  have htan:L (deriv ψ A₀)=areaBorderDirection (m:=m) (α:=α):=
    holderUnknownMap_branch_tangent C hα ha.le S.Λ T.J (u₀ 0) z₀ A₀ ψ hψ he hz hzero
  have vs:∀i,ContDiff ℝ ∞ ((deriv ψ A₀).1 i:OrbitPlane→ℝ):=
    hReg (deriv ψ A₀) (congrArg Prod.fst htan)
  let B:ℝ→ℝ:=fun a=>holderHorizonArea ha.le Real.pi ((ψ a).1 1) ((ψ a).1 2)
  have hB0:B A₀=S.horizonAreaRight:=by
    unfold B A₀
    rw [he]
    exact (nativeHolderArea_eq_areas (n:=m+2) ha.le S T).2
  have hBder:HasDerivAt B
      (-surfaceGravityProfile S (0,0)/surfaceGravityProfile S (Real.pi,0)) A₀:=
    (nativeHolderBranch_firstLaw (m:=m) hα ha.le S T C ψ hψ he hzero vs).2
  have hd:-surfaceGravityProfile S (0,0)/surfaceGravityProfile S (Real.pi,0)<0:=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (surfaceGravityProfile_pos S (0,0)))
      (surfaceGravityProfile_pos S (Real.pi,0))
  have hgap':A₀<B A₀:=by rw [hB0]; exact hgap
  have hs:=strict_area_step_of_negative_rate hgap' hBder hd
  obtain ⟨a,hGood,hStrict⟩:=((hB.filter_mono nhdsWithin_le_nhds).and hs).exists
  obtain ⟨_,_,_,_,_,hrec⟩:=hGood
  obtain ⟨S',_,hΛ,_,_,_,hJ',hleft,hright⟩:=hrec
  refine ⟨S',hΛ,hJ',?_,?_,?_⟩
  · rw [hleft]; exact hStrict.1
  · rw [hleft,hright]; exact hStrict.2.1
  · rw [hright,←hB0]; exact hStrict.2.2

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
