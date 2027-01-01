/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AffineConeInFamily
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalTwistDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalPartFunctoriality

/-! # Integral Segre moments of a closed subscheme

Use the whole projective completion with its true positive hyperplane line:
the exceptional divisor of the blowup at infinity, not just P(C) and not a
reduced scheme. Its fundamental cycle keeps all generic multiplicities. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "J" => I.map (infinitySection X)

/-- Over a locally Noetherian ambient scheme the completion is proper over
the closed centre. No properness of the original ambient scheme is assumed. -/
theorem completionProper [IsLocallyNoetherian X] : IsProper (exceptionalToOldCenter I) := by
  let p := ProjectiveSpace.overProjection (Option PUnit.{u+1}) Γ(X,⊤) X.toSpecΓ
  have : IsProper p := by dsimp [p]; infer_instance
  let : IsLocallyNoetherian (projectiveTime X) := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsProper (projection J) := projection_proper _ (fun U ↦ by
    let := IsLocallyNoetherian.component_noetherian U
    exact Ideal.fg_of_isNoetherianRing _)
  let t := I.subschemeι ≫ infinitySection X
  have ht : IsProper (exceptionalToOldCenter I ≫ t) := by
    rw [show exceptionalToOldCenter I ≫ t = _ from (exceptionalToOldCenter_over I).symm]
    let : IsClosedImmersion (divisorInBlowup J) := inferInstanceAs
      (IsClosedImmersion (pullback.fst (projection J) (J).subschemeι))
    infer_instance
  exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated)
    (exceptionalToOldCenter I) t (inferInstanceAs (IsSeparated (I.subschemeι ≫ infinitySection X))) ht

abbrev completionHyperplane := (Scheme.Modules.pullback (divisorInBlowup J)).obj (reesTwist J 1)

theorem completionHyperplane_isLine : IsRankOneSchemeModule (completionHyperplane I) :=
  isRankOneSchemeModule_pullback (divisorInBlowup J) (reesTwistOne_isLine J)

variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]

/-- The qth unsigned hyperplane moment in all dimension degrees.
The resulting action is the geometric one: O(1) enters without a
sign; it is the *dual* convention from signed quotient-Segre operators. -/
def geometricSegreMoment (q : ℕ) : fieldChowFamily (I.subschemeι ≫ s) := by
  let sZ := I.subschemeι ≫ s
  let π := exceptionalToOldCenter I
  letI := noetherianOverField s
  let : IsProper π := completionProper I
  letI := noetherianOverField sZ
  letI := noetherianOverField (π ≫ sZ)
  exact ProjectiveSpace.Graded.push π sZ (π ≫ sZ) rfl
    ((ProjectiveSpace.Graded.cap (π ≫ sZ) (completionHyperplane_isLine I))^[q]
      (fieldFundamentalFamily (π ≫ sZ)))

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
