/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.CompatibleFlatChowPull

/-! # The closed/open localization ladder for flat Chow pullback

The squares are genuine Cartesian squares of schemes. Closed vertical maps
may be nonreduced and the flat horizontal maps need not have integral fibres.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {T Y P Z : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian Y]
  [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian Z]
variable {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ Y} {i : Z ⟶ Y} (sq : IsPullback l s j i)
variable [LocallyOfFiniteType j] [QuasiCompact j] [LocallyOfFiniteType s] [QuasiCompact s]

include sq in
theorem fiberPullCycle_restrict_square [IsOpenImmersion l] [IsOpenImmersion i] (a : AlgebraicCycle Y ℤ) :
    cycleRestrict (X := P) (Y := T) ⟨l,l.isOpenEmbedding.injective⟩ (fiberPullCycle j a) =
      fiberPullCycle s (cycleRestrict (X := Z) (Y := Y) ⟨i,i.isOpenEmbedding.injective⟩ a) := by
  ext x
  have he : j (l x) = i (s x) := congrArg (fun b : P ⟶ Y ↦ b x) sq.w
  have h := fiberPointCycle_square sq (s x) (s.asFiber x)
  have h' : fiberPointCycle s (s x) x = fiberPointCycle j (i (s x)) (l x) :=
    (congrArg (fun t ↦ fiberPointCycle s (s x) t = fiberPointCycle j (i (s x)) (l t))
      (s.fiberι_asFiber x)).mp h
  rw [cycleRestrict_apply,fiberPullCycle_at,fiberPullCycle_at,cycleRestrict_apply]
  change a (j (l x)) * fiberPointCycle j (j (l x)) (l x) = a (i (s x)) * fiberPointCycle s (s x) x
  rw [he,h']

include sq in
theorem flatSquare_over (f : Y ⟶ Spec (.of k)) : s ≫ i ≫ f = l ≫ j ≫ f := by
  rw [← Category.assoc,sq.w.symm,Category.assoc]

variable [AlgebraicGeometry.Flat j] [AlgebraicGeometry.Flat s] (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- Closed pushforward commutes with pullback, with intrinsic gradings. -/
theorem fieldFlatChowPull_closed_square [IsClosedImmersion l] [IsClosedImmersion i]
    {r : ℕ} (hr : FibersOfPureDimension j r) (p : ℤ) :
    (fieldFlatChowPull j f (j ≫ f) rfl hr p (p+r) rfl).comp (fieldClosedChowPush f i p) =
    (fieldClosedChowPush (j ≫ f) l (p+r)).comp
      (fieldFlatChowPull s (i ≫ f) (l ≫ j ≫ f) (flatSquare_over sq f)
        (FibersOfPureDimension.of_closed_square sq hr) p (p+r) rfl) := by
  apply AddMonoidHom.ext; intro a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (fiberPullCycle_closed_square sq b.val)

/-- Open restriction commutes with pullback in a genuine Cartesian square. -/
theorem fieldFlatChowPull_open_square [IsOpenImmersion l] [IsOpenImmersion i]
    {r : ℕ} (hr : FibersOfPureDimension j r) (p : ℤ) :
    (fieldOpenChowRestrict (j ≫ f) l (p+r)).comp
      (fieldFlatChowPull j f (j ≫ f) rfl hr p (p+r) rfl) =
    (fieldFlatChowPull s (i ≫ f) (l ≫ j ≫ f) (flatSquare_over sq f)
      (FibersOfPureDimension.of_closed_square sq hr) p (p+r) rfl).comp (fieldOpenChowRestrict f i p) := by
  apply AddMonoidHom.ext; intro a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (fiberPullCycle_restrict_square sq b.val)

theorem fieldFlatChowPull_surjective_iff (g : T ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (e : j ≫ f = g) {r : ℕ} (hr : FibersOfPureDimension j r) (p t : ℤ) (ht : t = p+r) :
    Function.Surjective (fieldFlatChowPull j f g e hr p t ht) ↔ Function.Surjective (chowFlatPull j f hr p) := by
  subst g; subst t
  have hh : fieldFlatChowPull j f (j ≫ f) rfl hr p (p+r) rfl = chowFlatPull j f hr p := by
    apply AddMonoidHom.ext; intro a
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    rfl
  rw [hh]

end TruthMines.Core.Geometry.EtaleMotives
