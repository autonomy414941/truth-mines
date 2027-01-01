/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldCycleDimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowLocalization
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! # Chow localization over a field
The grading of each closed and open piece is the actual residue-field
transcendence degree; no supplied dimension, reducedness, irreducibility or
equidimensionality is needed.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {Z U X : Scheme.{u}}

/-- Finite type schemes over a field are Noetherian. -/
theorem noetherianOverField (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [QuasiCompact f] : _root_.AlgebraicGeometry.IsNoetherian X := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian f }

/-- Actual Chow pushforward with intrinsic field gradings on source and target. -/
def fieldClosedChowPush (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (k : ℤ) :
    ChowGroup (.ofField (i ≫ f)) k →+ ChowGroup (.ofField f) k :=
  closedChowPushCompatible i _ _ k (fun z =>
    congrArg (fun D : CycleDimensionFunction Z => D.dim z) (ofField_onClosed i f))

/-- Actual Chow restriction with intrinsic field gradings on source and target. -/
def fieldOpenChowRestrict (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] (k : ℤ) :
    ChowGroup (.ofField f) k →+ ChowGroup (.ofField (j ≫ f)) k :=
  openChowRestrictCompatible j _ _ k (fun u =>
    congrArg (fun D : CycleDimensionFunction U => D.dim u) (ofField_onOpen j f))

/-- Fulton, Proposition 1.8: for any finite type scheme over a field and
every integer degree, closed pushforward followed by open restriction is
exact and the open map is surjective. The ambient dimension function is
constructed, and its two restrictions agree with the intrinsic gradings
by `ofField_onClosed` and `ofField_onOpen`. -/
theorem chow_localization_over_field (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [QuasiCompact f] (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [IsOpenImmersion j] (hc : Set.range i = (Set.range j)ᶜ) (k : ℤ) :
    letI := noetherianOverField f
    letI := noetherian_of_immersion i
    letI := noetherian_of_immersion j
    Function.Exact (fieldClosedChowPush f i k) (fieldOpenChowRestrict f j k) ∧
      Function.Surjective (fieldOpenChowRestrict f j k) := by
  let := noetherianOverField f
  let := noetherian_of_immersion i
  let := noetherian_of_immersion j
  exact chow_localization_compatible i j hc (.ofField f) k _ _ _ _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
