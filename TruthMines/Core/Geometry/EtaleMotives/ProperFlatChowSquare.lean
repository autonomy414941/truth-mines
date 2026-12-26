/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProperFlatCycleSquare

/-! # Proper pushforward commutes with flat base change on Chow groups

Fulton, *Intersection Theory*, second edition, Proposition 1.7;
Stacks Project, Lemma 42.15.1 (passing to rational equivalence).
The field may have arbitrary characteristic. Neither the fibres nor
the schemes are assumed geometrically reduced or equidimensional.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {P T X Z : Scheme.{u}} {k : Type u} [Field k]
variable {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}

/-- Commutation in any Cartesian presentation. All properties of the
base-changed morphisms, including pure relative dimension, are derived. -/
theorem properFlat_chow_square
    [AlgebraicGeometry.IsNoetherian Z] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian P]
    (sq : IsPullback l s j i) [IsProper i] [LocallyOfFiniteType j]
    [QuasiCompact j] [AlgebraicGeometry.Flat j] (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    {r : ℕ} (hr : FibersOfPureDimension j r) (p : ℤ) :
    letI : IsProper l := MorphismProperty.of_isPullback sq.flip (inferInstance : IsProper i)
    letI : LocallyOfFiniteType s := MorphismProperty.of_isPullback sq (inferInstance : LocallyOfFiniteType j)
    letI : QuasiCompact s := MorphismProperty.of_isPullback sq (inferInstance : QuasiCompact j)
    letI : AlgebraicGeometry.Flat s := MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Flat j)
    (properChowPush l (j ≫ t) (p+r)).comp
      (fieldFlatChowPull s (i ≫ t) (l ≫ j ≫ t) (by simp only [← Category.assoc,sq.w])
        (pureDimension_of_cartesian sq hr) p (p+r) rfl) =
      (fieldFlatChowPull j t (j ≫ t) rfl hr p (p+r) rfl).comp (properChowPush i t p) := by
  let : IsProper l := MorphismProperty.of_isPullback sq.flip (inferInstance : IsProper i)
  let : LocallyOfFiniteType s := MorphismProperty.of_isPullback sq (inferInstance : LocallyOfFiniteType j)
  let : QuasiCompact s := MorphismProperty.of_isPullback sq (inferInstance : QuasiCompact j)
  let : AlgebraicGeometry.Flat s := MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Flat j)
  apply ChowGroup.hom_ext
  intro b
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (properFlat_cycle_square sq t b.val)

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
