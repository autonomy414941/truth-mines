/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.ExceptionalCompletionCover
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.StrictHyperplaneMap

/-! # The hyperplane at infinity is the strict exceptional divisor

On the complete affine atlas of the centre, the actual closed immersion
of the boundary in the global exceptional divisor is the homogeneous
quotient S ↦ 0. This comparison is over the global blowup and retains the
entire scheme structure of the boundary (Stacks 42.53(5)--(7)). -/
@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
local notation "J" => I.map (infinitySection X)
local notation "K" => I.ideal U

/-- The global closed boundary pulls back on every affine patch to the
actual projective hyperplane quotient of the completed normal algebra. -/
@[reassoc] theorem strictBoundary_in_completion :
    exceptionalChartInclusion I U ≫ strictExceptionalInclusion I =
      hyperplaneInclusion K ≫ completedConeChart I U := by
  apply (cancel_mono (divisorInBlowup J)).mp
  rw [Category.assoc,strictExceptionalInclusion_over,←Category.assoc,
    exceptionalChartInclusion_toBlowup,Category.assoc,strictInInfinity_chart,←Category.assoc,affineStrictInclusion,
    ←projectivizedNormalMap_embedding (evalRingHom (0:Γ(X,U.val))) _ _ (center_map_eval K)]
  rw [←strictNormal_isHyperplane,completedConeChart]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,exceptionalOnInfinityChart_over]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
