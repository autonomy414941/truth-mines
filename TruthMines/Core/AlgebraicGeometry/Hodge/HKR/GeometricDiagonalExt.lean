module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# The geometric diagonal Hochschild cohomology source

Take Ext in the category of all modules on the actual scheme fiber square.
The coefficients are arbitrary module sheaves pushed forward along the actual diagonal.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

variable {X S : Scheme.{u}}

/-- The coefficient on the scheme fiber square is the actual direct image
of the given structure module under the diagonal map. -/
abbrev diagonalPushforward (f : X ⟶ S) : X.Modules ⥤ (pullback f f).Modules :=
  Scheme.Modules.pushforward (pullback.diagonal f)

/-- Geometric Hochschild cohomology as native abelian-category Ext on
the fiber square, with arbitrary (not necessarily quasi-coherent) coefficients. -/
abbrev diagonalHochschildExt (f : X ⟶ S) (M : X.Modules) (i : ℕ) : Type u :=
  Abelian.Ext ((diagonalPushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
    ((diagonalPushforward f).obj M) i

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
