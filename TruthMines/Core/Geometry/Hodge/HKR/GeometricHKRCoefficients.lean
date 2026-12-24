module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricDiagonalExt
public import TruthMines.Core.Geometry.Hodge.HKR.GlobalSchemeHKR

/-!
# Coefficient functors in the global geometric HKR comparison

The degree of the ordinary cohomology in the summand indexed by q is
the integer i−q. This convention forces all negative-degree terms to
vanish, rather than interpreting natural subtraction as zero.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped ZeroObject

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

/-- The actual ordinary module-sheaf cohomology term in the cohomological
HKR formula; the input M is arbitrary and need not be quasi-coherent. -/
abbrev diagonalHodgeCohomologyTerm (M : X.Modules) (i q : ℕ) :
    ModuleCat (Γ(X, ⊤)) :=
  ordinarySheafModuleCohomology (ordinaryTensor X (ordinaryPolyDual f q) M)
    ((i : ℤ) - (q : ℤ))

/-- Above total degree i the apparent index q contributes the zero group,
not a zeroth cohomology group. -/
theorem diagonalHodgeCohomologyTerm_eq_zero (M : X.Modules) {i q : ℕ} (h : i < q) :
    diagonalHodgeCohomologyTerm f M i q = 0 := by
  simp only [diagonalHodgeCohomologyTerm, ordinarySheafModuleCohomology]
  rw [ite_eq_right (by omega)]

/-- The target group is a biproduct because its index is finite. This is
the statement type of the comparison, not a definition of geometric Ext. -/
abbrev GeometricHKRComparison (M : X.Modules) (i d : ℕ) :=
  diagonalHochschildExt f M i ≃+ (∀ q : Fin (d + 1), diagonalHodgeCohomologyTerm f M i q.val)

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
