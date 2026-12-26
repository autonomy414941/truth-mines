/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-!
# Spin(3) in an oriented orthonormal frame

The realification of the two-complex-dimensional spin representation is ℍ.
Left multiplication by a pure quaternion gives spatial Clifford multiplication;
right complex scalars commute with this action. This normalization fixes the
factor of one half in the spin lift of a rotation. No spacetime lift is involved.
-/
@[expose] public noncomputable section
open scoped RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.SpinThree
abbrev Spinor := Quaternion ℝ
abbrev Triple := Fin 3 → ℝ

/-- Clifford symbol of the vector with these three frame components. -/
def symbol (v : Triple) : Spinor := ⟨0, v 0, v 1, v 2⟩

/-- The infinitesimal spin rotation corresponding to the axial vector ω. -/
def spinLift (ω : Triple) : Spinor := (1/2 : ℝ) • symbol ω

theorem symbol_mul (u v : Triple) :
    symbol u * symbol v = (-(dotProduct u v) : ℝ) + symbol (crossProduct u v) := by
  ext <;> simp [symbol, cross_apply, dotProduct, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem symbol_anticomm (u v : Triple) :
    symbol u * symbol v + symbol v * symbol u = ((-2 * dotProduct u v : ℝ) : Spinor) := by
  ext <;> simp [symbol, dotProduct, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem symbol_square (u : Triple) :
    symbol u * symbol u = ((-dotProduct u u : ℝ) : Spinor) := by
  ext <;> simp [symbol, dotProduct, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- The negative Euclidean quadratic form, with the standard Riemannian
Clifford convention v² = −|v|². -/
def spatialQuadratic : QuadraticForm ℝ Triple :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 3 => (-1 : ℝ))

/-- The ordinary pure-quaternion symbol is a real linear map. -/
def symbolLinear : Triple →ₗ[ℝ] Spinor where
  toFun := symbol
  map_add' u v := by ext <;> simp [symbol]
  map_smul' r u := by ext <;> simp [symbol]

/-- The symbol extends to the native Mathlib Clifford algebra by its
universal property. This identifies the actual representation rather
than merely assigning matrices to the three preferred generators. -/
def cliffordRepresentation : CliffordAlgebra spatialQuadratic →ₐ[ℝ] Spinor :=
  CliffordAlgebra.lift spatialQuadratic ⟨symbolLinear, by
    intro v
    change symbol v * symbol v = ((spatialQuadratic v : ℝ) : Spinor)
    rw [symbol_square]
    congr 1
    simp [spatialQuadratic,QuadraticMap.weightedSumSquares_apply,
      dotProduct,Fin.sum_univ_three,smul_eq_mul] <;> ring⟩

@[simp] theorem cliffordRepresentation_ι (v : Triple) :
    cliffordRepresentation (CliffordAlgebra.ι spatialQuadratic v) = symbol v :=
  by
    unfold cliffordRepresentation
    rw [CliffordAlgebra.lift_ι_apply] <;> rfl

/-- The three-dimensional quaternionic Clifford representation has
image the full quaternion algebra: scalars and the imaginary symbols
span it. This is the canonical irreducible quaternionic model. -/
theorem cliffordRepresentation_surjective : Function.Surjective cliffordRepresentation := by
  intro q
  let v : Triple := ![q.imI,q.imJ,q.imK]
  refine ⟨algebraMap ℝ (CliffordAlgebra spatialQuadratic) q.re +
      CliffordAlgebra.ι spatialQuadratic v, ?_⟩
  rw [map_add,AlgHom.commutes,cliffordRepresentation_ι]
  ext <;> simp [symbol,v]

/-- The lift intertwines the vector and spin representations of so(3);
in particular its coefficient is fixed by the Clifford connection law. -/
theorem spinLift_symbol_comm (u v : Triple) :
    spinLift u * symbol v - symbol v * spinLift u = symbol (crossProduct u v) := by
  ext <;> simp [spinLift, symbol, cross_apply, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem spinLift_comm (u v : Triple) :
    spinLift u * spinLift v - spinLift v * spinLift u = spinLift (crossProduct u v) := by
  ext <;> simp [spinLift, symbol, cross_apply, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem symbol_skew (v : Triple) (a b : Spinor) :
    ⟪symbol v * a,b⟫ = -⟪a,symbol v * b⟫ := by
  simp [Quaternion.inner_def, symbol, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem spinLift_skew (v : Triple) (a b : Spinor) :
    ⟪spinLift v * a,b⟫ = -⟪a,spinLift v * b⟫ := by
  simp only [spinLift, smul_mul_assoc, real_inner_smul_left, real_inner_smul_right, symbol_skew]
  ring

/-- Curvature contraction in the oriented bivector order (23,31,12).
Pair symmetry, not a choice of Ricci eigenframe, cancels the mixed terms. -/
theorem contract_spin_curvature (F : Fin 3 → Triple)
    (hs : ∀ i j, F i j = F j i) (ψ : Spinor) :
    ((⟨0,1,0,0⟩ : Spinor) * spinLift (F 0) +
     (⟨0,0,1,0⟩ : Spinor) * spinLift (F 1) +
     (⟨0,0,0,1⟩ : Spinor) * spinLift (F 2)) * ψ =
      ((-2 * (F 0 0 + F 1 1 + F 2 2))/4 : ℝ) • ψ := by
  have h₀₁ := hs 0 1
  have h₀₂ := hs 0 2
  have h₁₂ := hs 1 2
  ext <;> simp [spinLift, symbol, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, h₀₁, h₀₂, h₁₂] <;> ring <;> simp
end TruthMines.Core.Geometry.Lorentzian.SpinThree
end
