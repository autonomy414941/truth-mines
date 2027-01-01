/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysinChern
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernLineNormalization
/-! # The geometric refined operator on Chow families
In each integer degree the map is the original refined intersection. The top
Chern compatibility identifies its action on genuine Cartier hyperplane
operators in particular; neither regularity nor flatness of the test is needed. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
open Projectivization Projectivization.Relative ProjectiveSpace ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (hr : LocallyRegularSequence I r) (s : Y ⟶ Spec (.of k))
  [_root_.AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "j" => (I.comap f).subschemeι
attribute [local instance] NormalDeformation.centerNoetherian

def gysinFamily : fieldChowFamily s →+ fieldChowFamily (j ≫ s) where
  toFun a p := refinedGysin f I r hr s p (a (p+r))
  map_zero' := by funext p; exact map_zero _
  map_add' a b := by funext p; exact map_add _ _ _

theorem topAt_evaluate {T : Scheme.{u}} (G : T.Modules) (a : T ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a] (d : ℕ) (h : HasLocalFrames G d)
    (p n : ℤ) (hn : n=p+d) (x : fieldChowFamily a) :
    topAt G a d h p n hn (x n) = chowChernFamily G a d h d x p := by
  have eq : p=n-d := by omega
  subst p
  exact chowChern_evaluate G a d h d n x

/-- The normalization via the zero section is natural on whole Chow families. -/
theorem gysinFamily_top (G : Y.Modules) (d : ℕ) (h : HasLocalFrames G d) (x : fieldChowFamily s) :
    gysinFamily f I r hr s (chowChernFamily G s d h d x) =
      chowChernFamily ((Scheme.Modules.pullback j).obj G) (j ≫ s) d (HasLocalFrames.pullback j h) d
        (gysinFamily f I r hr s x) := by
  funext p
  change refinedGysin f I r hr s p (chowChernFamily G s d h d x (p+r)) = _
  rw [← topAt_evaluate G s d h (p+r) ((p+d)+r) (by omega) x,
      refinedGysin_topChern]
  exact topAt_evaluate _ (j ≫ s) d (HasLocalFrames.pullback j h) p (p+d) rfl (gysinFamily f I r hr s x)

/-- In rank one this is precisely the actual Cartier cap, not multiplication
by a class whose compatibility with that cap is assumed. -/
theorem gysinFamily_cap {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    Function.Semiconj (gysinFamily f I r hr s) (Graded.cap s hM)
      (Graded.cap (j ≫ s) (isRankOneSchemeModule_pullback j hM)) := by
  intro x
  let h := (hasLocalFrames_one M).mpr hM
  simpa only [chowChernFamily_line] using gysinFamily_top f I r hr s M 1 h x
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
