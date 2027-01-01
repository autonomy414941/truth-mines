/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CompatibleFlatChowPull
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SeparatedChowCap

/-! # Simultaneously graded geometric operations for a polarized bundle

Explicit structure maps keep Chow groups identical in Cartesian diagrams;
integer grades are evaluated by the underlying proper push, flat pull and
first Chern operator, with no truncation of the Chow groups. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
namespace Graded
universe u
variable {k : Type u} [Field k] {Y X : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian X]

abbrev Family {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] :=
  (p : ℤ) → ChowGroup (.ofField s) p

def push (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : f ≫ s = t) : Family t →+ Family s where
  toFun a p := ChowPush.properChowPushOver f s t e p (a p)
  map_zero' := by funext p; exact map_zero _
  map_add' a b := by funext p; exact map_add _ _ _

def pull (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [Flat f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : f ≫ s = t) {r : ℕ} (h : FibersOfPureDimension f r) :
    Family s →+ Family t where
  toFun a p := fieldFlatChowPull f s t e h (p-r) p (by omega) (a (p-r))
  map_zero' := by funext p; exact map_zero _
  map_add' a b := by funext p; exact map_add _ _ _

theorem pull_apply (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (e : f ≫ s = t) {r : ℕ} (h : FibersOfPureDimension f r) (p q : ℤ) (eq : p=q+r) (a : Family s) :
    pull f s t e h a p = fieldFlatChowPull f s t e h q p eq (a q) := by
  have he : q = p-r := by omega
  subst q; rfl

def cap (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
    {M : X.Modules} (h : IsRankOneSchemeModule M) : Family s →+ Family s where
  toFun a p := separatedChowCap s p h (a (p+1))
  map_zero' := by funext p; exact map_zero _
  map_add' a b := by funext p; exact map_add _ _ _

def restrict (f : Y ⟶ X) [IsOpenImmersion f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : f ≫ s = t) : Family s →+ Family t :=
  pull f s t e (pureDimension_openOverField f s)

theorem restrict_apply (f : Y ⟶ X) [IsOpenImmersion f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (p : ℤ) (a : Family s) :
    restrict f s (f ≫ s) rfl a p = fieldOpenChowRestrict s f p (a p) := by
  rw [restrict,pull_apply _ _ _ _ _ p p (by simp),fieldFlatChowPull_open]

theorem cap_iso (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
    {M N : X.Modules} (e : M ≅ N) (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    cap s hM = cap s hN := by
  ext a p
  exact DFunLike.congr_fun (separatedChowCap_iso s p e hM hN) (a (p+1))

theorem push_cap (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
    (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t] (e : f ≫ s = t)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) (a : Family t) :
    push f s t e (cap t (isRankOneSchemeModule_pullback f hM) a) = cap s hM (push f s t e a) := by
  subst t
  funext p
  exact DFunLike.congr_fun (ChowPush.proper_separatedChowCap f s p hM) (a (p+1))

theorem pull_cap (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s] (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    [IsSeparated t] (e : f ≫ s = t) {r : ℕ} (hr : FibersOfPureDimension f r)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) (a : Family s) :
    cap t (isRankOneSchemeModule_pullback f hM) (pull f s t e hr a) = pull f s t e hr (cap s hM a) := by
  subst t
  funext p
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, p = q+r := ⟨p-r,by omega⟩
  change separatedChowCap _ (q+r) _ (pull f s (f ≫ s) rfl hr a ((q+r)+1)) = _
  rw [pull_apply _ _ _ _ _ ((q+r)+1) (q+1) (by omega),pull_apply _ _ _ _ _ (q+r) q rfl]
  exact DFunLike.congr_fun (ChowPush.flat_separatedChowCap f s hr q hM) (a (q+1))

end Graded
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
