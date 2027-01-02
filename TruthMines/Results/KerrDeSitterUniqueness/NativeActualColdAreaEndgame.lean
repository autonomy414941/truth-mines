/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCompleteSplitRawEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeConditionalColdAreaEndgame
import Mathlib.Tactic

/-! The minimum in the actual represented translated family has
the cold area. The complete same-native immersed product provides
the four real split equations, without any assumed global spatial
cover. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem actualTranslatedCylinderLimitFamily_cold_area
    {η Λ J a0 A δ₀:ℝ}(K:FixedSpinAreaLevels Λ J)
    (hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0<a0)
    (hFamily:(ActualTranslatedCylinderLimitFamily η Λ J a0 A).Nonempty):
    ∃v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A,
      finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (0,0) (0,Real.pi)≤2*K.c:=by
  obtain ⟨M⟩:=actualTranslatedCylinderLimitFamily_minimum_meridian K.lambdaPos K.spinNe hδ₀ hδπ hη hηπ ha0 hFamily
  obtain ⟨H,_,_,_⟩:=M.exists_open_meridian K.lambdaPos K.spinNe hδ₀ hδπ hη hηπ ha0.le
  obtain ⟨N⟩:=H.exists_native_minimum_flow K.lambdaPos K.spinNe hδ₀ hδπ hη hηπ ha0.le
  obtain ⟨D⟩:=N.actual_complete_split_profiles K.lambdaPos K.spinNe hδ₀ hδπ hη hηπ ha0.le
  have eq:=D.cold_radius K hη ha0.le
  refine ⟨H.minimum.v,H.minimum.member,?_⟩
  change translatedCylinderPoleDistance J H.minimum.v≤2*K.c
  rw [H.minimum.D_distance]
  change H.minimum.D/2=K.c at eq
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
