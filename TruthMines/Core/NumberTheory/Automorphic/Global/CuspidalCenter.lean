/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalHilbert

/-! # Positive split center and the full adelic right action -/
@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Matrix Set Topology MeasureTheory
open scoped ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The full adelic action on the split-centrally trivial summand. -/
def centrallyTrivialRegular (hn : 0 < n) (μ : Measure (normOneGL n K))
    [μ.IsHaarMeasure] : AdelicGL n K →* (normOneL2 n μ →L[ℂ] normOneL2 n μ) :=
  (normOneRightRegular μ).comp (normOneProjection (K := K) hn)

theorem centrallyTrivialRegular_unitary (hn : 0 < n)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] (g : AdelicGL n K) :
    (centrallyTrivialRegular hn μ g).adjoint = centrallyTrivialRegular hn μ g⁻¹ := by
  simpa only [centrallyTrivialRegular,MonoidHom.comp_apply,map_inv] using
    normOneRightRegular_unitary μ (normOneProjection (K := K) hn g)

theorem centrallyTrivialRegular_strongContinuous (hn : 0 < n)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] (f : normOneL2 n μ) :
    Continuous fun g : AdelicGL n K => centrallyTrivialRegular hn μ g f :=
  (normOneRightRegular_strongContinuous μ f).comp (continuous_normOneProjection hn)

end TruthMines.Core.NumberTheory.Automorphic.Global
