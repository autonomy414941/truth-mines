/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGlobalHorizonIndex
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAllBackgroundInverse

/-! # The bordered derivative at nonzero spin

The cap argument supplies the native index condition of the all-
background kernel and Fredholm theorem. No absence-of-model
assumption is needed, including in the equal-area case. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}

theorem nativeHolder_bordered_invertible_nonzeroSpin (hα:0<α)(ha:α<1)
    (S:Space)(T:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)
    (hJ:T.J≠0):
    (fderiv ℝ (holderUnknownMap (m:=m) C hα ha.le S.Λ T.J
      (nativeHolderFields (n:=m+2) ha.le S T 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha.le S T,(S.μ⁻¹,0))).IsInvertible:=by
  have hT:actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  exact nativeHolder_bordered_invertible_all hα ha S T C
    (nativeHorizonIndexAtMostOne S (by rw [hT];exact hJ)) hJ

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
end
