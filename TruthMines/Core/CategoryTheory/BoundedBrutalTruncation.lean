/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.BrutalTruncationSplit
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! The actual split truncation triangle in the bounded-below
homotopy and derived categories. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated HomologicalComplex

namespace TruthMines.Core.CategoryTheory

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex.Plus C) (n : ℤ)

set_option backward.isDefEq.respectTransparency false

/-- The actual bounded-below lower brutal truncation. -/
def brutalGEPlus : CochainComplex.Plus C :=
  ⟨brutalGE K.obj n, n, inferInstance⟩

/-- The actual bounded-below upper brutal truncation inherits any
lower strict support bound from the original complex. -/
def brutalLEPlus : CochainComplex.Plus C := by
  let m := Classical.choose K.property
  let _ : K.obj.IsStrictlyGE m := Classical.choose_spec K.property
  exact ⟨brutalLE K.obj n, m, inferInstance⟩

/-- The actual triangle before localization, formed by the
canonical connecting chain map of the degreewise split sequence. -/
def brutalTruncationTrianglePlusComplex : Triangle (CochainComplex.Plus C) :=
  Triangle.mk
    (ObjectProperty.homMk (brutalGEι K.obj (n+1)) : brutalGEPlus K (n+1) ⟶ K)
    (ObjectProperty.homMk (brutalLEπ K.obj n) : K ⟶ brutalLEPlus K n)
    (ObjectProperty.homMk
      (CochainComplex.homOfDegreewiseSplit (brutalTruncationShortComplex K.obj n)
        (brutalTruncationSplitting K.obj n) ≫
        ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (brutalGEPlus K (n+1))))

/-- Its native localization in the bounded-below homotopy category. -/
def brutalTruncationTrianglePlus : Triangle (HomotopyCategory.Plus C) :=
  (HomotopyCategory.Plus.quotient C).mapTriangle.obj (brutalTruncationTrianglePlusComplex K n)

theorem brutalTruncationTrianglePlus_distinguished :
    brutalTruncationTrianglePlus K n ∈ distTriang _ := by
  change (HomotopyCategory.Plus.ι C).mapTriangle.obj
    (brutalTruncationTrianglePlus K n) ∈ distTriang _
  let T := brutalTruncationTrianglePlusComplex K n
  let I := CochainComplex.Plus.ι C
  let Q := HomotopyCategory.quotient C (.up ℤ)
  let e : I.mapTriangle.obj T ≅ CochainComplex.triangleOfDegreewiseSplit
      (brutalTruncationShortComplex K.obj n) (brutalTruncationSplitting K.obj n) :=
    Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [T,I,brutalTruncationTrianglePlusComplex,brutalTruncationShortComplex])
      (by simp [T,I,brutalTruncationTrianglePlusComplex,brutalTruncationShortComplex])
      (by
        dsimp [T,I,brutalTruncationTrianglePlusComplex]
        simp
        exact Category.comp_id _)
  let e' := ((HomotopyCategory.Plus.quotient C).mapTriangleCompIso
      (HomotopyCategory.Plus.ι C)).symm.app T ≪≫
    (Functor.mapTriangleIso (HomotopyCategory.Plus.quotientCompιIso C)).app T ≪≫
    (I.mapTriangleCompIso Q).app T ≪≫ Q.mapTriangle.mapIso e
  exact isomorphic_distinguished _ (brutalTruncationTriangle_distinguished K.obj n) _ e'

end TruthMines.Core.CategoryTheory
