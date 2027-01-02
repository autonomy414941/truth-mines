/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderLinearPromotion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBorderFredholm
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderImplicitBranch
import Mathlib.Tactic

/-! # Genuine bordered inverse and unique local reduced branch at all backgrounds

The true Fredholm derivative, regularity of every kernel vector, and
the actual all-background kernel theorem give the inverse also on
the explicit model locus, including the longitudinal Kerr–Nariai
case. The implicit graph is unique in a neighborhood of the actual
bounded-Hölder unknowns, not just an existence curve.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
local notation "V" => ((Fin 4→Y)×(Fin 4→ℝ))

/-- The actual bordered derivative is a continuous linear isomorphism
at any native background with the true index bound and nonzero spin. -/
theorem nativeHolder_bordered_invertible_all (hα:0<α)(ha:α<1)
    (S:Space)(T:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)
    (hidx:HorizonIndexAtMostOne S)(hJ:T.J≠0):
    (fderiv ℝ
      (holderUnknownMap (m:=m) C hα ha.le S.Λ T.J
        (nativeHolderFields (n:=m+2) ha.le S T 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha.le S T,(S.μ⁻¹,0))).IsInvertible:=by
  let u₀:Fin 4→X:=nativeHolderFields (n:=m+2) ha.le S T
  let z₀:D:=(u₀,(S.μ⁻¹,0))
  let A₀:=S.horizonAreaLeft
  let L:D→L[ℝ]V:=fderiv ℝ (holderUnknownMap C hα ha.le S.Λ T.J (u₀ 0) A₀) z₀
  have hr(p:OrbitPlane):u₀ 0 p=(nativeRegularFields S T).r p:=
    (nativeHolderFields_values (n:=m+2) ha.le S T p).1
  have hav(p:OrbitPlane):u₀ 1 p=(nativeRegularFields S T).a p:=
    (nativeHolderFields_values (n:=m+2) ha.le S T p).2.1
  have hz:∀j,(u₀,S.μ⁻¹)∈holderCornerDomain (m:=m) (C j) ha.le:=
    fun j=>holderCornerDomain_background (m:=m) (C j) ha.le hr hav rfl
  have hker:L.ker=⊥:=by
    apply eq_bot_iff.mpr
    intro v hv
    change v=0
    have hL:L v=0:=hv
    have hs:=nativeHolder_fieldBorder_contDiff_infty (m:=m) hα ha S T C v (congrArg Prod.fst hL)
    exact nativeHolderAugmentedMap_smoothTangent_kernel_all (m:=m) hα ha.le S T C hidx hJ v hs hL
  exact holderUnknownMap_invertible_of_ker_zero C hα ha S.Λ T.J (u₀ 0) A₀ u₀
      (inv_pos.mpr S.μ_pos) hz hker

/-- In true reduced coordinates the fixed-spin, fixed-cosmological
constant solution locus is locally the unique implicit area graph.
The actual normalizations and open corner domain are those of the
native augmented map. -/
theorem nativeHolder_unique_area_branch_all (hα:0<α)(ha:α<1)
    (S:Space)(T:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)
    (hidx:HorizonIndexAtMostOne S)(hJ:T.J≠0):
    let u₀:=nativeHolderFields (n:=m+2) ha.le S T
    ∃ ψ:ℝ→D,ContDiffAt ℝ ∞ ψ S.horizonAreaLeft∧
      ψ S.horizonAreaLeft=(u₀,(S.μ⁻¹,0))∧
      (∀ᶠ a in 𝓝 S.horizonAreaLeft,
        0<(ψ a).2.1∧
        (∀j,((ψ a).1,(ψ a).2.1)∈holderCornerDomain (m:=m) (C j) ha.le)∧
        holderAugmentedMap C hα ha.le S.Λ T.J (u₀ 0) (ψ a,a)=0)∧
      (∀ᶠ w in 𝓝 ((u₀,(S.μ⁻¹,0)),S.horizonAreaLeft),
        holderAugmentedMap C hα ha.le S.Λ T.J (u₀ 0) w=0↔ψ w.2=w.1):=
  nativeHolder_local_unique_branch hα ha.le S T C
    (nativeHolder_bordered_invertible_all (m:=m) hα ha S T C hidx hJ)

/-- On the actual longitudinal branch the index condition itself is
a consequence of the vanishing graph Jacobi potential. -/
theorem nativeHolder_bordered_invertible_longitudinal (hα:0<α)(ha:α<1)
    (S:Space)(T:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)
    (hLong:NativeLongitudinal S T)(hJ:T.J≠0):
    (fderiv ℝ (holderUnknownMap (m:=m) C hα ha.le S.Λ T.J
      (nativeHolderFields (n:=m+2) ha.le S T 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha.le S T,(S.μ⁻¹,0))).IsInvertible:=
  nativeHolder_bordered_invertible_all hα ha S T C (nativeLongitudinal_indexAtMostOne S T hLong) hJ

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
end
