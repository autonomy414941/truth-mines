/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveChangeBase
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveChangeBaseTwistCover

/-! # Pulling relative homogeneous fractions through compatible projective charts

Naturality uses the equality of the actual two homomorphisms on symmetric
algebras, rather than any identifications of choices of trivializations.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomogeneousIdeal
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.ChangeBase
open Relative
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Direct image on a single pair with the target projectivization as common base. -/
def valueOnPair (n : ℕ) (A : Pair f E d) :=
  ProjTwist.pushedMap A.graded A.irrelevant n (chartIn E d h A.target)
    (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed ≫ (map f E d h)) (map_on_chart f E d h A).symm

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.ChangeBase
