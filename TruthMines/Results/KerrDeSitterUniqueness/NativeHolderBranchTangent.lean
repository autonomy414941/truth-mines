/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderImplicitBranch
import Mathlib.Tactic

/-! # The actual inhomogeneous tangent of a prescribed-area branch

Differentiating the vanishing augmented equation with respect to the
prescribed area produces exactly one nonzero scalar border entry.
There is no assumed differentiable family of spacetime proof records. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter
open scoped NNReal ContDiff Topology Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
local notation "T" => ((Fin 4→Y)×(Fin 4→ℝ))

variable {F₀:RegularTrialFields}{μ₀:ℝ}
variable (C:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ)

def areaBorderDirection : T:=(0,![0,0,0,1])

theorem holderUnknownMap_of_area_zero (hα:0<α)(ha:α≤1)(Λ J:ℝ)(r₀:X)
    (z:D)(a a₀:ℝ)(hzero:holderAugmentedMap C hα ha Λ J r₀ (z,a)=0):
    holderUnknownMap C hα ha Λ J r₀ a₀ z=(a-a₀)•areaBorderDirection (m:=m) (α:=α):=by
  have hR:=congrArg Prod.fst hzero
  have hB:=congrArg Prod.snd hzero
  change holderBoundaryRows ha r₀ (z.1,a)=0 at hB
  apply Prod.ext
  · change (holderAugmentedMap C hα ha Λ J r₀ (z,a)).1=_
    rw [hR]
    simp [areaBorderDirection]
  · change holderBoundaryRows ha r₀ (z.1,a₀)=_
    funext i
    have e:=congrFun hB i
    fin_cases i <;>
      simp [holderBoundaryRows,areaBorderDirection] at e ⊢
    all_goals linarith

theorem holderUnknownMap_branch_tangent (hα:0<α)(ha:α≤1)(Λ J:ℝ)(r₀:X)
    (z₀:D)(a₀:ℝ)(ψ:ℝ→D)
    (hψ:ContDiffAt ℝ ∞ ψ a₀)(he:ψ a₀=z₀)
    (hz:∀j,(z₀.1,z₀.2.1)∈holderCornerDomain (m:=m) (C j) ha)
    (hzero:∀ᶠ a in 𝓝 a₀,holderAugmentedMap C hα ha Λ J r₀ (ψ a,a)=0):
    (fderiv ℝ (holderUnknownMap C hα ha Λ J r₀ a₀) z₀) (deriv ψ a₀)=
      areaBorderDirection (m:=m) (α:=α):=by
  let F:=holderUnknownMap (m:=m) C hα ha Λ J r₀ a₀
  have hF:DifferentiableAt ℝ F z₀:=
    (holderUnknownMap_smoothAt C hα ha Λ J r₀ a₀ hz).differentiableAt (by simp)
  have hF':HasFDerivAt F (fderiv ℝ F z₀) (ψ a₀):=he.symm ▸ hF.hasFDerivAt
  have hD:HasDerivAt (F∘ψ) ((fderiv ℝ F z₀) (deriv ψ a₀)) a₀:=
    hF'.comp_hasDerivAt a₀ (hψ.differentiableAt (by simp)).hasDerivAt
  let e:T:=areaBorderDirection
  have hs:HasDerivAt (fun a:ℝ=>(a-a₀)•e) e a₀:=by
    simpa using ((hasDerivAt_id a₀).sub_const a₀).smul_const e
  have eq:(F∘ψ)=ᶠ[𝓝 a₀] (fun a:ℝ=>(a-a₀)•e):=by
    filter_upwards [hzero] with a h
    exact holderUnknownMap_of_area_zero C hα ha Λ J r₀ (ψ a) a a₀ h
  exact hD.unique (hs.congr_of_eventuallyEq eq)

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
