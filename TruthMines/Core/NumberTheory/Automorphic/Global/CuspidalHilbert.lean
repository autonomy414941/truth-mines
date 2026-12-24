/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalQuotient
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Metrizable.Urysohn

/-! # The genuine right regular unitary action on the norm-one automorphic quotient -/
@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField MeasureTheory Matrix Topology TopologicalSpace
open scoped ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The actual scalar $L^2$ space of the adelic norm-one automorphic quotient. -/
abbrev normOneL2 (n : ℕ) (μ : Measure (normOneGL n K)) :=
  Lp ℂ 2 (normOneAutomorphicMeasure n μ)

variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]

/-- In inverse-coset coordinates the action on functions is precomposition
by left multiplication with the inverse. -/
def normOneRightEquiv (g : normOneGL n K) : normOneL2 n μ ≃ₗᵢ[ℂ] normOneL2 n μ where
  toFun f := DomMulAct.mk g⁻¹ • f
  invFun f := DomMulAct.mk g • f
  left_inv f := by simp
  right_inv f := by simp
  map_add' f h := DomMulAct.smul_Lp_add _ f h
  map_smul' c f := smul_comm _ c f
  norm_map' := DomMulAct.norm_smul_Lp _

/-- A bounded representation, not just a measurable action. -/
def normOneRightRegular : normOneGL n K →* (normOneL2 n μ →L[ℂ] normOneL2 n μ) where
  toFun g := (normOneRightEquiv μ g).toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := by
    apply ContinuousLinearMap.ext
    intro f
    change DomMulAct.mk (1 : normOneGL n K)⁻¹ • f = f
    simp
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro f
    change DomMulAct.mk (g*h)⁻¹ • f = DomMulAct.mk g⁻¹ • (DomMulAct.mk h⁻¹ • f)
    rw [_root_.mul_inv_rev, DomMulAct.mk_mul]
    let T := ↥(normOneGL n K)
    let : MeasurableConstSMul T (normOneAutomorphicQuotient n K) :=
      ⟨fun u => (continuous_const_smul u).measurable⟩
    let : SMulInvariantMeasure T (normOneAutomorphicQuotient n K) (normOneAutomorphicMeasure n μ) :=
      normOneAutomorphicMeasure_invariant _ _
    let act : MulAction (DomMulAct T) (Lp ℂ 2 (normOneAutomorphicMeasure n μ)) := inferInstance
    exact @SemigroupAction.mul_smul _ _ _ act.toSemigroupAction (DomMulAct.mk g⁻¹) (DomMulAct.mk h⁻¹) f

theorem normOneRightRegular_ae (g : normOneGL n K) (f : normOneL2 n μ) :
    normOneRightRegular μ g f =ᵐ[normOneAutomorphicMeasure n μ] fun q => f (g⁻¹ • q) :=
  DomMulAct.smul_Lp_ae_eq _ _

theorem normOneRightRegular_unitary (g : normOneGL n K) :
    (normOneRightRegular μ g).adjoint = normOneRightRegular μ g⁻¹ := by
  change (normOneRightEquiv μ g).toContinuousLinearEquiv.toContinuousLinearMap.adjoint = _
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro f
  change DomMulAct.mk g • f = DomMulAct.mk g⁻¹⁻¹ • f
  rw [inv_inv]

theorem normOneRightRegular_strongContinuous (f : normOneL2 n μ) :
    Continuous fun g : normOneGL n K => normOneRightRegular μ g f := by
  change Continuous fun g : normOneGL n K => DomMulAct.mk g⁻¹ • f
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : R1Space (normOneAutomorphicQuotient n K) := inferInstance
  have : ContinuousSMul (normOneGL n K) (normOneAutomorphicQuotient n K) := inferInstance
  have : SecondCountableTopology (normOneAutomorphicQuotient n K) := inferInstance
  have : LocallyCompactSpace (normOneAutomorphicQuotient n K) := inferInstance
  have : RegularSpace (normOneAutomorphicQuotient n K) := inferInstance
  have : PseudoMetrizableSpace (normOneAutomorphicQuotient n K) := inferInstance
  have : SigmaCompactSpace (normOneAutomorphicQuotient n K) := inferInstance
  have : (normOneAutomorphicMeasure n μ).InnerRegularCompactLTTop := inferInstance
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

end TruthMines.Core.NumberTheory.Automorphic.Global
