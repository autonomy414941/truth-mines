/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualGoodWindowRestart

/-! The maximal good affine interval of the genuine native minimum
family has complete spatial product time. All bounded-window and
restart conditions are now consequences of the represented fields
and of the actual minimizing meridian. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}

/-- Spatial product time of the actual anchored native family
covers the whole real line. The good affine interval itself need
not be the whole real line. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.complete_product_time
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    let I:=anchoredGoodTimeSet (N.GoodSliceAt 0)
    AnchoredGoodInterval (N.GoodSliceAt 0) I∧
      StrictMonoOn N.productTimeCoordinate I∧N.productTimeCoordinate '' I=univ:=by
  intro I
  have init:∃I,AnchoredGoodInterval (N.GoodSliceAt 0) I:=
    ⟨Ioo (-N.δ) N.δ,N.initial_good_interval hη ha0⟩
  have good:AnchoredGoodInterval (N.GoodSliceAt 0) I:=anchoredGoodTimeSet_good init
  exact anchoredGoodTimeSet_surjective_of_positive_derivative init
    (fun t ht=>N.good_interval_time_derivative good ht)
    (N.good_bounded_window hΛ hJ hδ₀ hδπ hη)
    (N.good_bounded_restart hΛ hJ hδ₀ hδπ hη hηπ ha0)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
