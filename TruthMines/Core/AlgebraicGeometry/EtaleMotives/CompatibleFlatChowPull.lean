/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPullGeneration
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowLocalization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatFiberComposition

/-! # Pullback on intrinsically graded Chow groups

The specified structure map and target dimension allow pullbacks to be
composed and compared with open restriction without casts in applications.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {T X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

def fiberPullGradedCompatible (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (g : T ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (e : j ≫ f = g) {r : ℕ} (hr : FibersOfPureDimension j r) (p t : ℤ) (et : t = p+r) :
    degreeCycles (.ofField f) p →+ degreeCycles (.ofField g) t where
  toFun a := ⟨fiberPullCycle j a.val, by
    rw [← ofField_congr e,et]
    exact fiberPullCycle_mem_degree j f hr p a⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)

/-- Flat pullback in compatible intrinsic field gradings. -/
def fieldFlatChowPull (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (g : T ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (e : j ≫ f = g) {r : ℕ} (hr : FibersOfPureDimension j r) (p t : ℤ) (et : t = p+r) :
    ChowGroup (.ofField f) p →+ ChowGroup (.ofField g) t :=
  QuotientAddGroup.map _ _ (fiberPullGradedCompatible j f g e hr p t et) (by
    intro b hb
    apply (mem_relationCycles_iff _ _ _).mp
    change fiberPullCycle j b.val ∈ relationCycles (.ofField g) t
    rw [← ofField_congr e,et]
    exact fiberPullCycle_relation j f hr p ((mem_relationCycles_iff _ _ _).mpr hb))

@[simp] theorem fieldFlatChowPull_mk (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (g : T ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (e : j ≫ f = g) {r : ℕ} (hr : FibersOfPureDimension j r) (p t : ℤ) (et : t = p+r)
    (a : degreeCycles (.ofField f) p) :
    fieldFlatChowPull j f g e hr p t et (QuotientAddGroup.mk' _ a) =
      QuotientAddGroup.mk' _ (fiberPullGradedCompatible j f g e hr p t et a) := rfl

theorem fieldFlatChowPull_comp (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (i : X ⟶ Y) [LocallyOfFiniteType i] [QuasiCompact i] [_root_.AlgebraicGeometry.Flat i]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] {r s : ℕ} (hi : FibersOfPureDimension i r)
    (hj : FibersOfPureDimension j s) (p : ℤ) :
    fieldFlatChowPull (j ≫ i) f (j ≫ i ≫ f) (Category.assoc ..) (FibersOfPureDimension.comp j i hi hj) p (p+(r+s : ℕ)) rfl =
      (fieldFlatChowPull j (i ≫ f) (j ≫ i ≫ f) rfl hj (p+r) (p+(r+s : ℕ)) (by push_cast; abel)).comp
      (fieldFlatChowPull i f (i ≫ f) rfl hi p (p+r) rfl) := by
  apply AddMonoidHom.ext; intro a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (fiberPullCycle_comp j i b.val)

theorem fieldFlatChowPull_open (j : T ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (p : ℤ) :
    fieldFlatChowPull j f (j ≫ f) rfl (pureDimension_openOverField j f) p p (by simp) = fieldOpenChowRestrict f j p := by
  apply AddMonoidHom.ext; intro a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  ext x
  exact fiberPullCycle_apply_open j _ x

theorem fieldFlatChowPull_id (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (p : ℤ) :
    fieldFlatChowPull (𝟙 X) f f (Category.id_comp f) (pureDimension_openOverField (𝟙 X) f) p p (by simp) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext; intro a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  ext x
  exact fiberPullCycle_apply_open (𝟙 X) _ x

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
