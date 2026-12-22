module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRham
public import TruthMines.Core.Geometry.Hodge.ChernWeil.WedgeLeibniz
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Exterior algebra of matrix-valued smooth forms

Use genuine matrices of tangent forms, with the geometric wedge replacing
scalar product, and use the degreewise exterior derivative and trace
needed in the Chern–Weil identities.
-/

namespace TruthMines.Core.Geometry.Hodge.SmoothFormMatrix

open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  {ι κ ν : Type*}

/-- Matrix multiplication with the geometric exterior wedge in each summand. -/
public def wedge {k l : ℕ} [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ν (SmoothForm E M l)) :
    Matrix ι ν (SmoothForm E M (k + l)) :=
  Matrix.of (fun i j => ∑ h, (a i h).wedge (b h j))

/-- Each entry of a homogeneous matrix product is a sum of wedges. -/
@[simp] public theorem wedge_apply {k l : ℕ} [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ν (SmoothForm E M l)) (i : ι) (j : ν) :
    wedge a b i j = ∑ h, (a i h).wedge (b h j) := by
  simp [wedge]

omit [FiniteDimensional ℝ E] in
private theorem cast_form_sum {k l : ℕ} (h : k = l) (s : Finset ι) (a : ι → SmoothForm E M k) :
    cast (congrArg (SmoothForm E M) h) (∑ i ∈ s, a i) =
      ∑ i ∈ s, cast (congrArg (SmoothForm E M) h) (a i) := by
  cases h
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual exterior derivative applied entrywise to a matrix of forms. -/
public def exteriorDerivative {k : ℕ} (a : Matrix ι κ (SmoothForm E M k)) :
    Matrix ι κ (SmoothForm E M (k + 1)) :=
  a.map SmoothForm.exteriorDerivative

omit [FiniteDimensional ℝ E] in
/-- Entrywise derivative is the derivative of each form entry. -/
@[simp] public theorem exteriorDerivative_apply {k : ℕ}
    (a : Matrix ι κ (SmoothForm E M k)) (i : ι) (j : κ) :
    exteriorDerivative a i j = (a i j).exteriorDerivative := by
  simp [exteriorDerivative]

omit [FiniteDimensional ℝ E] in
/-- Trace commutes with the exterior derivative. -/
public theorem trace_exteriorDerivative {k : ℕ} [Fintype ι] (a : Matrix ι ι (SmoothForm E M k)) :
    Matrix.trace (exteriorDerivative a) = (Matrix.trace a).exteriorDerivative := by
  change (∑ i : ι, (a i i).exteriorDerivative) = (∑ i : ι, a i i).exteriorDerivative
  exact (_root_.map_sum (SmoothForm.exteriorDerivativeLinear (E := E) (M := M) k)
    (fun i => a i i) Finset.univ).symm

/-- Matrix-valued exterior differentiation satisfies the geometric graded product rule. -/
public theorem exteriorDerivative_wedge {k l : ℕ} [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ν (SmoothForm E M l)) :
    exteriorDerivative (wedge a b) =
      (wedge (exteriorDerivative a) b).map
          (cast (congrArg (SmoothForm E M) (Nat.add_right_comm k 1 l))) +
      ((-1 : ℝ) ^ k) • (wedge a (exteriorDerivative b)).map
          (cast (congrArg (SmoothForm E M) (Nat.add_assoc k l 1).symm)) := by
  apply Matrix.ext
  intro i j
  change (SmoothForm.exteriorDerivativeLinear (k + l)) (∑ h : κ, (a i h).wedge (b h j)) =
    cast (congrArg (SmoothForm E M) (Nat.add_right_comm k 1 l))
        (∑ h : κ, (a i h).exteriorDerivative.wedge (b h j)) +
      ((-1 : ℝ) ^ k) • cast (congrArg (SmoothForm E M) (Nat.add_assoc k l 1).symm)
        (∑ h : κ, (a i h).wedge (b h j).exteriorDerivative)
  rw [map_sum, cast_form_sum (Nat.add_right_comm k 1 l), cast_form_sum (Nat.add_assoc k l 1).symm]
  simp_rw [SmoothForm.exteriorDerivativeLinear_apply, SmoothForm.exteriorDerivative_wedge,
    Finset.sum_add_distrib, Finset.smul_sum]

end

end TruthMines.Core.Geometry.Hodge.SmoothFormMatrix
