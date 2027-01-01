/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderFieldFredholm
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBorderDerivative
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderImplicitBranch
public import TruthMines.Core.OperatorTheory.Fredholm.FiniteBorder
import Mathlib.Tactic

/-! # Index zero of the actual four-field, four-parameter border

The unmodified field block has Fredholm index zero. The scalar
reciprocal modulus and three corner coefficients have total dimension
four, exactly matching the two axes, time normalization, and prescribed
area constraints. Hence the actual full derivative has index zero,
independently of the separate infinitesimal injectivity proof. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open scoped NNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Core.OperatorTheory.Fredholm
open ContinuousLinearMap

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "A" => (Fin 4→X)
local notation "B" => (Fin 4→Y)
local notation "S" => (ℝ×(Fin 3→ℝ))
local notation "T" => (Fin 4→ℝ)

theorem holderBorder_fredholm_index_zero_of_field
    (L:(A×S)→L[ℝ](B×T))
    (hf:(holderDerivativeFieldBlock L).IsFredholm)
    (hi:(holderDerivativeFieldBlock L).index=0):
    L.IsFredholm∧L.index=0:=by
  let a:=holderDerivativeFieldBlock L
  let b: S→L[ℝ]B:=(fst ℝ B T).comp (L.comp (inr ℝ A S))
  let c: A→L[ℝ]T:=(snd ℝ B T).comp (L.comp (inl ℝ A S))
  let d: S→L[ℝ]T:=(snd ℝ B T).comp (L.comp (inr ℝ A S))
  have hL:L=finiteBorderCLM a b c d:=by
    apply ContinuousLinearMap.ext
    intro z
    rcases z with ⟨x,s⟩
    have H:L (x,s)=L (x,0)+L (0,s):=by
      rw [←map_add]
      congr 1
      simp
    rw [H,finiteBorderCLM_apply]
    rfl
  have hd:Module.finrank ℝ S=Module.finrank ℝ T:=by
    simp [Module.finrank_prod]
  have h:=finiteBorder_fredholm_index a b c d hf
  have hi':a.index=0:=hi
  rw [←hL,hi',hd] at h
  exact ⟨h.1,by simpa using h.2⟩

variable {F₀:RegularTrialFields}{μ₀:ℝ}
variable (C:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ)

theorem holderUnknownMap_fredholm_index_zero (hα:0<α)(ha:α<1)(Λ J:ℝ)(r₀:X)
    (area:ℝ)(u₀:A){k₀:ℝ}(hk:0<k₀)
    (hz:∀j,(u₀,k₀)∈holderCornerDomain (m:=m) (C j) ha.le):
    let L:=fderiv ℝ (holderUnknownMap C hα ha.le Λ J r₀ area) (u₀,(k₀,0))
    L.IsFredholm∧L.index=0:=by
  let L:=fderiv ℝ (holderUnknownMap C hα ha.le Λ J r₀ area) (u₀,(k₀,0))
  have H:holderDerivativeFieldBlock L=
      fderiv ℝ (fun u:A=>holderRegularResidual hα ha.le Λ J (u,k₀)) u₀:=
    holderDerivativeFieldBlock_eq C hα ha.le Λ J r₀ area u₀ k₀ hz
  have F:=holderField_fredholm_index_zero hα ha hk Λ J u₀
  apply holderBorder_fredholm_index_zero_of_field L <;> rw [H]
  · exact F.1
  · exact F.2

theorem holderUnknownMap_invertible_of_ker_zero (hα:0<α)(ha:α<1)(Λ J:ℝ)(r₀:X)
    (area:ℝ)(u₀:A){k₀:ℝ}(hk:0<k₀)
    (hz:∀j,(u₀,k₀)∈holderCornerDomain (m:=m) (C j) ha.le)
    (hker:(fderiv ℝ (holderUnknownMap C hα ha.le Λ J r₀ area) (u₀,(k₀,0))).ker=⊥):
    (fderiv ℝ (holderUnknownMap C hα ha.le Λ J r₀ area) (u₀,(k₀,0))).IsInvertible:=by
  let L:=fderiv ℝ (holderUnknownMap C hα ha.le Λ J r₀ area) (u₀,(k₀,0))
  obtain ⟨hF,hI⟩:=holderUnknownMap_fredholm_index_zero C hα ha Λ J r₀ area u₀ hk hz
  let e:=equivOfIndexZeroKer L hF hI hker
  have he:(e: (A×S)→L[ℝ](B×T))=L:=rfl
  change L.IsInvertible
  rw [←he]
  exact ContinuousLinearMap.isInvertible_equiv

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
