/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.PeriodicCompactInclusion
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularOperator
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic

/-! # The compact four-field lower-order inclusion

The nonlinear first-order terms use the actual one-derivative lower
Holder space. Taking the four native components does not change compactness. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter
open scoped NNReal Topology ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "Z" => EvenPeriodic2 (m+1) α

def lowerFields (ha:α≤1):(Fin 4→X)→L[ℝ](Fin 4→Z):=
  ContinuousLinearMap.pi fun i =>(evenPeriodicLowerCLM (m:=m+1) (n:=m+2)
    (Nat.le_succ (m+1)) ha).comp (ContinuousLinearMap.proj i)

@[simp] theorem lowerFields_apply (ha:α≤1)(u:Fin 4→X)(i:Fin 4)(p:ℝ×ℝ):
    lowerFields ha u i p=u i p:=
  evenPeriodicLowerCLM_apply (Nat.le_succ (m+1)) ha (u i) p

theorem lowerFields_compact (hα:0<α)(ha:α<1):
    IsCompactOperator (lowerFields (m:=m) ha.le):=by
  let L:X→L[ℝ]Z:=evenPeriodicLowerCLM (Nat.le_succ (m+1)) ha.le
  have hc:IsCompactOperator L:=isCompactOperator_evenPeriodicLowerCLM
    (show m+1<m+2 by omega) hα ha
  have hp(i:Fin 4):IsCompactOperator (L ∘ (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _:Fin 4=>X) i)):=by
    let pr:(Fin 4→X)→L[ℝ]X:=ContinuousLinearMap.proj i
    exact hc.comp_clm pr
  choose K hK hk using hp
  refine ⟨Set.pi univ K,isCompact_univ_pi hK,?_⟩
  have h:∀ᶠ u in 𝓝 (0:Fin 4→X),∀i:Fin 4,L (u i)∈K i:=
    Filter.eventually_all.mpr hk
  filter_upwards [h] with u hu
  exact fun i _=>hu i

def lowerToScalar (ha:α≤1):Z→L[ℝ]Y:=
  evenPeriodicLowerCLM (Nat.le_succ m) ha

@[simp] theorem lowerToScalar_apply (ha:α≤1)(v:Z)(p:ℝ×ℝ):
    lowerToScalar ha v p=v p:=evenPeriodicLowerCLM_apply (Nat.le_succ m) ha v p

theorem lowerToScalar_comp_eq (ha:α≤1):
    (lowerToScalar (m:=m) ha).comp (evenPeriodicLowerCLM (Nat.le_succ (m+1)) ha)=
      angularInclusionCLM ha:=by
  apply ContinuousLinearMap.ext
  intro u
  apply EvenPeriodic2.ext
  intro p
  simp only [ContinuousLinearMap.comp_apply,lowerToScalar_apply,evenPeriodicLowerCLM_apply,
    angularInclusionCLM_apply]

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
