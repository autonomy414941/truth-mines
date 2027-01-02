/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderReconstruction
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderNonlinearPromotion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderImplicitBranch
import Mathlib.Tactic

/-! # The actual reconstructed local branch

The finite nonlinear zero equation eliminates the corner coefficients.
The genuine four-row regularity promotion then supplies smooth fields
at every point of the local implicit branch, including the four
corners. These are reconstructed as members of the frozen spacetime
type, rather than as assumed families of proof records. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))

variable {F₀:RegularTrialFields}{μ₀:ℝ}
variable (C:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ)

theorem holderAugmentedZero_reconstruct_chart (hm:3≤m)(hα:0<α)(ha:α<1)
    (Λ J:ℝ)(hΛ:0<Λ)(r₀:X)(u:Fin 4→X){k:ℝ}(hk:0<k)(β:Fin 3→ℝ)(area:ℝ)
    (hz:∀j,(u,k)∈holderCornerDomain (m:=m) (C j) ha.le)
    (hzero:holderAugmentedMap C hα ha.le Λ J r₀ ((u,(k,β)),area)=0):
    β=0∧(∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ))∧
      rectangleIntegralCLM (u 0)=rectangleIntegralCLM r₀∧
      ∃ S:Space,S.μ=k⁻¹∧S.Λ=Λ∧
        S.u₀=(fun p=>Real.exp (u 0 p-u 1 p))∧S.v₀=(fun p=>Real.exp (u 1 p))∧
        S.a=(u 2:OrbitPlane→ℝ)∧
        (∀x∈Ioo (0:ℝ) Real.pi,S.komarAngularMomentumSlice x=J)∧
        S.horizonAreaLeft=area∧
        S.horizonAreaRight=holderHorizonArea ha.le Real.pi (u 1) (u 2)∧
        ∃ T:GlobalTwist S,T.J=J∧nativeHolderFields (n:=m+2) ha.le S T=u:=by
  obtain ⟨hβ,hQ,hR,hB⟩:=holderAugmentedMap_eliminate C hm hα ha Λ J r₀ u hk β area hz hzero
  have hs:∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ):=
    holderRegularResidual_contDiff_infty hα ha Λ J hk u hR
  have hmean:=congrFun hB 2
  change rectangleIntegralCLM (u 0-r₀)=0 at hmean
  rw [map_sub,sub_eq_zero] at hmean
  exact ⟨hβ,hs,hmean,holderZero_reconstruct_chart hα ha.le Λ J hΛ r₀ u hk area hs hR hB hQ⟩

theorem holderAugmentedZero_reconstruct (hm:3≤m)(hα:0<α)(ha:α<1)
    (Λ J:ℝ)(hΛ:0<Λ)(r₀:X)(u:Fin 4→X){k:ℝ}(hk:0<k)(β:Fin 3→ℝ)(area:ℝ)
    (hz:∀j,(u,k)∈holderCornerDomain (m:=m) (C j) ha.le)
    (hzero:holderAugmentedMap C hα ha.le Λ J r₀ ((u,(k,β)),area)=0):
    β=0∧(∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ))∧
      ∃ S:Space,S.μ=k⁻¹∧S.Λ=Λ∧
        S.u₀=(fun p=>Real.exp (u 0 p-u 1 p))∧S.v₀=(fun p=>Real.exp (u 1 p))∧
        S.a=(u 2:OrbitPlane→ℝ)∧
        (∀x∈Ioo (0:ℝ) Real.pi,S.komarAngularMomentumSlice x=J)∧
        S.horizonAreaLeft=area∧
        S.horizonAreaRight=holderHorizonArea ha.le Real.pi (u 1) (u 2):=by
  obtain ⟨hβ,hs,_,S,hμ,hΛ',hU,hV,hA,hJ,hL,hR,_⟩:=
    holderAugmentedZero_reconstruct_chart C hm hα ha Λ J hΛ r₀ u hk β area hz hzero
  exact ⟨hβ,hs,S,hμ,hΛ',hU,hV,hA,hJ,hL,hR⟩

omit C in
theorem nativeHolder_local_reconstructed_chart_branch (hm:3≤m)(hα:0<α)(ha:α<1)
    (S:Space)(T₀:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T₀) S.μ j.succ)
    (hInv:(fderiv ℝ
      (holderUnknownMap (m:=m) C hα ha.le S.Λ T₀.J
        (nativeHolderFields (n:=m+2) ha.le S T₀ 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha.le S T₀,(S.μ⁻¹,0))).IsInvertible):
    let u₀:=nativeHolderFields (n:=m+2) ha.le S T₀
    ∃ ψ:ℝ→D,ContDiffAt ℝ ∞ ψ S.horizonAreaLeft∧
      ψ S.horizonAreaLeft=(u₀,(S.μ⁻¹,0))∧
      (∀ᶠ a in 𝓝 S.horizonAreaLeft,
        0<(ψ a).2.1∧
        (∀j,((ψ a).1,(ψ a).2.1)∈holderCornerDomain (m:=m) (C j) ha.le)∧
        holderAugmentedMap C hα ha.le S.Λ T₀.J (u₀ 0) (ψ a,a)=0∧
        (ψ a).2.2=0∧(∀i,ContDiff ℝ ∞ ((ψ a).1 i:OrbitPlane→ℝ))∧
        rectangleIntegralCLM ((ψ a).1 0)=rectangleIntegralCLM (u₀ 0)∧
        ∃ S':Space,S'.μ=(ψ a).2.1⁻¹∧S'.Λ=S.Λ∧
          S'.u₀=(fun p=>Real.exp ((ψ a).1 0 p-(ψ a).1 1 p))∧
          S'.v₀=(fun p=>Real.exp ((ψ a).1 1 p))∧
          S'.a=((ψ a).1 2:OrbitPlane→ℝ)∧
          (∀x∈Ioo (0:ℝ) Real.pi,S'.komarAngularMomentumSlice x=T₀.J)∧
          S'.horizonAreaLeft=a∧
          S'.horizonAreaRight=holderHorizonArea ha.le Real.pi ((ψ a).1 1) ((ψ a).1 2)∧
          ∃ T':GlobalTwist S',T'.J=T₀.J∧nativeHolderFields (n:=m+2) ha.le S' T'=(ψ a).1):=by
  let u₀:=nativeHolderFields (n:=m+2) ha.le S T₀
  obtain ⟨ψ,hs,he,hψ⟩:=nativeHolder_local_branch hα ha.le S T₀ C hInv
  refine ⟨ψ,hs,he,?_⟩
  filter_upwards [hψ] with a h
  have H:=holderAugmentedZero_reconstruct_chart C hm hα ha S.Λ T₀.J S.Λ_pos (u₀ 0)
    (ψ a).1 h.1 (ψ a).2.2 a h.2.1 h.2.2
  exact ⟨h.1,h.2.1,h.2.2,H⟩

omit C in
theorem nativeHolder_local_reconstructed_branch (hm:3≤m)(hα:0<α)(ha:α<1)
    (S:Space)(T₀:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T₀) S.μ j.succ)
    (hInv:(fderiv ℝ
      (holderUnknownMap (m:=m) C hα ha.le S.Λ T₀.J
        (nativeHolderFields (n:=m+2) ha.le S T₀ 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha.le S T₀,(S.μ⁻¹,0))).IsInvertible):
    let u₀:=nativeHolderFields (n:=m+2) ha.le S T₀
    ∃ ψ:ℝ→D,ContDiffAt ℝ ∞ ψ S.horizonAreaLeft∧
      ψ S.horizonAreaLeft=(u₀,(S.μ⁻¹,0))∧
      (∀ᶠ a in 𝓝 S.horizonAreaLeft,
        0<(ψ a).2.1∧
        (∀j,((ψ a).1,(ψ a).2.1)∈holderCornerDomain (m:=m) (C j) ha.le)∧
        holderAugmentedMap C hα ha.le S.Λ T₀.J (u₀ 0) (ψ a,a)=0∧
        (ψ a).2.2=0∧(∀i,ContDiff ℝ ∞ ((ψ a).1 i:OrbitPlane→ℝ))∧
        ∃ S':Space,S'.μ=(ψ a).2.1⁻¹∧S'.Λ=S.Λ∧
          S'.u₀=(fun p=>Real.exp ((ψ a).1 0 p-(ψ a).1 1 p))∧
          S'.v₀=(fun p=>Real.exp ((ψ a).1 1 p))∧
          S'.a=((ψ a).1 2:OrbitPlane→ℝ)∧
          (∀x∈Ioo (0:ℝ) Real.pi,S'.komarAngularMomentumSlice x=T₀.J)∧
          S'.horizonAreaLeft=a∧
          S'.horizonAreaRight=holderHorizonArea ha.le Real.pi ((ψ a).1 1) ((ψ a).1 2)):=by
  obtain ⟨ψ,hψ,he,hB⟩:=nativeHolder_local_reconstructed_chart_branch hm hα ha S T₀ C hInv
  refine ⟨ψ,hψ,he,?_⟩
  filter_upwards [hB] with a h
  obtain ⟨hpos,hz,hzero,hβ,hs,_,S',hμ,hΛ,hU,hV,hA,hJ,hL,hR,_⟩:=h
  exact ⟨hpos,hz,hzero,hβ,hs,S',hμ,hΛ,hU,hV,hA,hJ,hL,hR⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
