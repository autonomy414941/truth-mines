/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SmoothIntersectionUnit

/-! # Left and right unit on all integral Chow groups
The point generators come from their actual reduced integral closures. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
  [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
  [AlgebraicGeometry.IsNoetherian X]
local instance unitSquareNoeth : AlgebraicGeometry.IsNoetherian (pullback s s) :=
  noetherianOverField (pullback.fst s s ≫ s)

/-- Right unit, including reducible smooth schemes and arbitrary singular
supports over fields that are not algebraically closed. -/
theorem intersection_right_unit (p : ℤ) (a : ChowGroup (.ofField s) p) :
    intersectionAt s d p d p (p+d) rfl rfl a (smoothFundamentalClass s d) = a := by
  let F := (diagonalPull s d p (p+d) rfl).comp ((chowExterior s s p d).flip (smoothFundamentalClass s d))
  have h : F = AddMonoidHom.id _ := by
    apply ChowGroup.hom_ext
    intro c
    refine DFunLike.congr_fun (degreeHom_ext_on_points (.ofField s) p (F.comp (QuotientAddGroup.mk' _))
      (QuotientAddGroup.mk' _) ?_) c
    intro x hx
    let W := pointClosure X x
    have hw : (CycleDimensionFunction.ofField (W.inclusion≫s)).dim (genericPoint W.carrier) = p := by
      rw [← ofField_onClosed]
      change (CycleDimensionFunction.ofField s).dim ((pointClosure X x).inclusion (genericPoint _)) = p
      rwa [pointClosure_generic]
    let b : degreeCycles (.ofField (W.inclusion≫s)) p := ⟨fundamentalCycle W.carrier,by
      rw [fundamentalCycle_eq_pointBasisOne]
      exact pointBasisOne_mem_degree _ _ _ hw⟩
    have e := pushPointClosure s x p hx
    change properChowPush W.inclusion s p (QuotientAddGroup.mk b) = _ at e
    simp only [AddMonoidHom.comp_apply]
    rw [←e]
    exact intersection_fundamental_proper s d W.inclusion p b rfl
  exact DFunLike.congr_fun h a

/-- Left unit for the same geometric intersection. -/
theorem intersection_left_unit (p : ℤ) (a : ChowGroup (.ofField s) p) :
    intersectionAt s d d p p (p+d) (by omega) rfl (smoothFundamentalClass s d) a = a :=
  (intersection_comm s d d p p (p+d) (by omega) rfl rfl _ _).trans (intersection_right_unit s d p a)

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
