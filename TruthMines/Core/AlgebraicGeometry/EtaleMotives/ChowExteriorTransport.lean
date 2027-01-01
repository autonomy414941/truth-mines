/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowExterior

/-! # Compatible indices for the exterior product
Parenthesisation and addition of the integer degrees do not change cycle
representatives. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
@[expose] public noncomputable section
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [LocallyOfFiniteType t] [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian (pullback s t)]

/-- The true exterior product in any propositionally equal sum degree. -/
def exteriorAtField (p q n : ℤ) (hn : n=p+q)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField t) q) :
    ChowGroup (.ofField (pullback.fst s t ≫ s)) n := by
  subst n
  exact chowExterior s t p q x y

theorem exteriorAtField_mk (p q n : ℤ) (hn : n=p+q)
    (a : degreeCycles (.ofField s) p) (b : degreeCycles (.ofField t) q) :
    exteriorAtField s t p q n hn ((QuotientAddGroup.mk' _) a) ((QuotientAddGroup.mk' _) b) =
      QuotientAddGroup.mk (⟨exteriorCycle s t a.val b.val,hn.symm ▸ (gradedExteriorCycle s t p q a b).property⟩ :
        degreeCycles (.ofField (pullback.fst s t ≫ s)) n) := by
  subst n
  rfl

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
