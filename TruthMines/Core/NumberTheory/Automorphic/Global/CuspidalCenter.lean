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

/-- The norm-one projection is a homomorphism precisely because the chosen
section is central. It splits the whole group, not the determinant-one group. -/
def normOneProjection (hn : 0 < n) (w : InfinitePlace K) : AdelicGL n K →* normOneGL n K where
  toFun := normOnePart hn w
  map_one' := by
    apply Subtype.ext
    change (1 : AdelicGL n K) * (splitCenter n w (Real.log (determinantModulus n K 1)))⁻¹ = 1
    simp [splitCenter]
  map_mul' g h := by
    apply Subtype.ext
    change g*h*(splitCenter n w (Real.log (determinantModulus n K (g*h))))⁻¹ =
      (g * (splitCenter n w (Real.log (determinantModulus n K g)))⁻¹) *
      (h * (splitCenter n w (Real.log (determinantModulus n K h)))⁻¹)
    rw [map_mul, Real.log_mul (determinantModulus_pos _).ne' (determinantModulus_pos _).ne',
      splitCenter_add, _root_.mul_inv_rev]
    let x := splitCenter n w (Real.log (determinantModulus n K g))
    let y := splitCenter n w (Real.log (determinantModulus n K h))
    have hx (t : AdelicGL n K) : Commute x t := archDilation_central _ _ _ t
    change g * h * (y⁻¹ * x⁻¹) = g * x⁻¹ * (h * y⁻¹)
    rw [mul_assoc g, ← mul_assoc h, ← (hx (h*y⁻¹)).inv_left.eq, mul_assoc g]

theorem continuous_normOneProjection (hn : 0 < n) (w : InfinitePlace K) :
    Continuous (normOneProjection hn w) :=
  continuous_fst.comp (normOneCenterHomeomorph hn w).continuous

@[simp] theorem normOneProjection_normOne (hn : 0 < n) (w : InfinitePlace K) (x : normOneGL n K) :
    normOneProjection hn w x.val = x := by
  apply Subtype.ext
  change x.val * (splitCenter n w (Real.log (determinantModulus n K x.val)))⁻¹ = x.val
  rw [show determinantModulus n K x.val = 1 from x.property]
  simp [splitCenter]

@[simp] theorem normOneProjection_splitCenter (hn : 0 < n) (w : InfinitePlace K) (s : ℝ) :
    normOneProjection hn w (splitCenter n w s) = 1 := by
  apply Subtype.ext
  change splitCenter n w s * (splitCenter n w (Real.log (determinantModulus n K (splitCenter n w s))))⁻¹ = 1
  rw [determinantModulus_splitCenter hn, Real.log_exp, mul_inv_cancel]

/-- The full adelic action on the split-centrally trivial summand. -/
def centrallyTrivialRegular (hn : 0 < n) (w : InfinitePlace K) (μ : Measure (normOneGL n K))
    [μ.IsHaarMeasure] : AdelicGL n K →* (normOneL2 n μ →L[ℂ] normOneL2 n μ) :=
  (normOneRightRegular μ).comp (normOneProjection hn w)

theorem centrallyTrivialRegular_unitary (hn : 0 < n) (w : InfinitePlace K)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] (g : AdelicGL n K) :
    (centrallyTrivialRegular hn w μ g).adjoint = centrallyTrivialRegular hn w μ g⁻¹ := by
  simpa only [centrallyTrivialRegular,MonoidHom.comp_apply,map_inv] using
    normOneRightRegular_unitary μ (normOneProjection hn w g)

theorem centrallyTrivialRegular_strongContinuous (hn : 0 < n) (w : InfinitePlace K)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] (f : normOneL2 n μ) :
    Continuous fun g : AdelicGL n K => centrallyTrivialRegular hn w μ g f :=
  (normOneRightRegular_strongContinuous μ f).comp (continuous_normOneProjection hn w)

end TruthMines.Core.NumberTheory.Automorphic.Global
