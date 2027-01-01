/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothIntersectionUnit

/-! # Left and right unit on all integral Chow groups
The point generators come from their actual reduced integral closures. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
  [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
  [_root_.AlgebraicGeometry.IsNoetherian X]
local instance unitSquareNoeth : _root_.AlgebraicGeometry.IsNoetherian (pullback s s) :=
  noetherianOverField (pullback.fst s s ≫ s)

/-- Endomorphisms are determined by the pushed fundamental classes of
the integral closed point closures, without a geometric-integrality condition. -/
private theorem endomorphism_eq_on_supports (p : ℤ) (F : ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) p)
    (h : ∀ (x : X) (b : degreeCycles (.ofField ((pointClosure X x).inclusion≫s)) p),
      b.val = fundamentalCycle (pointClosure X x).carrier →
      F (properChowPush (pointClosure X x).inclusion s p (QuotientAddGroup.mk b)) =
        properChowPush (pointClosure X x).inclusion s p (QuotientAddGroup.mk b)) :
    ∀ a, F a = a := by
  have he : F = AddMonoidHom.id _ := by
    apply ChowGroup.hom_ext
    intro c
    refine DFunLike.congr_fun (degreeHom_ext_on_points (.ofField s) p (F.comp (QuotientAddGroup.mk' _))
      (QuotientAddGroup.mk' _) ?_) c
    intro x hx
    let W := pointClosure X x
    have hw : (CycleDimensionFunction.ofField (W.inclusion≫s)).dim (genericPoint W.carrier) = p := by
      rw [←ofField_onClosed W.inclusion s]
      change (CycleDimensionFunction.ofField s).dim ((pointClosure X x).inclusion (genericPoint _)) = p
      rwa [pointClosure_generic]
    let b : degreeCycles (.ofField (W.inclusion≫s)) p := ⟨fundamentalCycle W.carrier,by
      rw [fundamentalCycle_eq_pointBasisOne]
      exact pointBasisOne_mem_degree _ _ _ hw⟩
    have e := pushPointClosure s x p hx
    change properChowPush W.inclusion s p (QuotientAddGroup.mk b) = _ at e
    simp only [AddMonoidHom.comp_apply]
    rw [←e]
    exact h x b rfl
  exact DFunLike.congr_fun he

/-- Bilinearity with a fixed right factor, stated before inserting any
particular geometric cycles. -/
private theorem fixedRightHom (p q r : ℤ) (e : p+q=r+d) (b : ChowGroup (.ofField s) q) :
    ∃ F : ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) r,
      ∀ a, F a = intersectionAt s d p q r (p+q) rfl e a b := by
  let G := diagonalPull s d r (p+q) e
  let E := chowExterior s s p q
  refine ⟨G.comp (E.flip b),?_⟩
  intro a
  exact congrArg G (show E.flip b a = exteriorAt s p q (p+q) rfl a b from rfl)

/-- Right unit, including reducible smooth schemes and arbitrary singular
supports over fields that are not algebraically closed. -/
theorem intersection_right_unit (p : ℤ) (a : ChowGroup (.ofField s) p) :
    intersectionAt s d p d p (p+d) rfl rfl a (smoothFundamentalClass s d) = a := by
  obtain ⟨F,H⟩ := fixedRightHom s d p d p rfl (smoothFundamentalClass s d)
  rw [←H]
  refine endomorphism_eq_on_supports s p F ?_ a
  intro x b hb
  rw [H]
  exact intersection_fundamental_proper s d (pointClosure X x).inclusion p b hb

/-- Left unit for the same geometric intersection. -/
theorem intersection_left_unit (p : ℤ) (a : ChowGroup (.ofField s) p) :
    intersectionAt s d d p p (p+d) (by omega) rfl (smoothFundamentalClass s d) a = a :=
  (intersection_comm s d d p p (p+d) (by omega) rfl rfl _ _).trans (intersection_right_unit s d p a)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
