module

public import TruthMines.Core.Geometry.Hodge.HKR.GlobalHochschildExtDecomposition
public import TruthMines.Core.Geometry.Hodge.HKR.ExteriorSheafCoefficientDuality
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricHKRCoefficients

/-! # Global cohomological Hochschild–Kostant–Rosenberg decomposition

For a smooth separated quasi-compact scheme over a characteristic-zero
field the Hochschild Ext of its actual diagonal, with arbitrary module
coefficients, decomposes into the ordinary cohomology groups of the
dual exterior differential forms tensored with those coefficients.
The exterior-degree cutoff is derived from the scheme itself.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

private def exteriorExtSignedCohomology (M : X.Modules) (q : ℕ) (j : ℤ) :
    signedExt.{_,_,u} (ordinaryForms f q) M j ≃+
      ordinarySheafModuleCohomology (ordinaryTensor X (ordinaryPolyDual f q) M) j := by
  unfold signedExt ordinarySheafModuleCohomology
  by_cases h : 0 ≤ j
  · rw [ite_eq_left h, ite_eq_left h]
    exact exteriorSheafExtToCohomology f q M j.toNat
  · rw [ite_eq_right h, ite_eq_right h]
    let Z : ModuleCat (Γ(X, ⊤)) := 0
    letI : Subsingleton Z := ModuleCat.subsingleton_of_isZero (isZero_zero _)
    letI : Unique Z := uniqueOfSubsingleton 0
    exact AddEquiv.ofUnique

/-- The additive global geometric HKR theorem in every cohomological degree
with arbitrary, not necessarily quasi-coherent, module coefficients. Its
source is Ext on the actual scheme fiber square and its target uses the
derived global-sections functor of ordinary scheme modules. -/
@[no_expose] def geometricGlobalHKR [Fact (IsField (baseGlobalSections S))]
    [CharZero (baseGlobalSections S)] [IsSeparated f] [CompactSpace X]
    (M : X.Modules) (i : ℕ) : GeometricHKRComparison f M i (exteriorBound f) :=
  (geometricDiagonalExtDecomposition f M i).trans (AddEquiv.piCongrRight
    (fun q => exteriorExtSignedCohomology f M q.val ((i : ℤ) - (q.val : ℤ))))

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
