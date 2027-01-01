/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NativeVectorFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundleChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalEpimorphism

/-! # The projective bundle of a finite locally free sheaf

This interface assembles the integral Chow equivalence and the positive
quotient line with no choice of global frame. In fact the same local
frame argument proves that every nonnegative twist is a line, without any
field, finiteness or Noetherian hypothesis on the semi-separated base. -/

open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- All nonnegative twists of the relative projectivization are invertible.
No smoothness, reducedness, field or finite-type hypothesis is needed. -/
theorem twist_isLine (n : ℕ) : IsRankOneSchemeModule (twist E d he n) := by
  intro x
  obtain ⟨U,v,y,_,hy⟩ := standardGeneratorCovers E d he x
  let j := chartIn E d he U
  let G := gradedPiece (sectionRing E d U) (sectionModule E d U)
  have hG : IsRankOneSchemeModule (ProjTwist.moduleSheaf G n) :=
    ProjTwist.isLine G (degreeOne E d U) (generator_cover (sectionRing E d U) (sectionModule E d U)) n
  obtain ⟨V,hV,⟨b⟩⟩ := isRankOneSchemeModule_iso (twistOnChart E d he n U).symm hG y
  exact ⟨j ''ᵁ V,⟨y,hV,hy⟩,⟨ProjectiveSpace.openImmersionImageFrame (twist E d he n) j V b⟩⟩

/-- The existing local-freeness API recognizes the positive quotient line. -/
theorem twist_locallyFree (n : ℕ) : SheafOfModules.IsLocallyFree (R := (projectivization E d he).ringCatSheaf) (twist E d he n) :=
  isLocallyFree_of_frames _ 1 ((hasLocalFrames_one _).2 (twist_isLine E d he n))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
