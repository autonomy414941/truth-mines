/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.FieldCycleDimension
public import TruthMines.Core.Geometry.EtaleMotives.ChowLocalization
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! # Chow localization over a field
The grading of each closed and open piece is the actual residue-field
transcendence degree; no supplied dimension, reducedness, irreducibility or
equidimensionality is needed.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory

namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {Z U X : Scheme.{u}}

/-- Finite type schemes over a field are Noetherian. -/
theorem noetherianOverField (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [QuasiCompact f] : AlgebraicGeometry.IsNoetherian X := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian f }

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
    let δ := CycleDimensionFunction.ofField f
    Function.Exact (closedChowPush i δ k) (openChowRestrict j δ k) ∧
      Function.Surjective (openChowRestrict j δ k) := by
  let := noetherianOverField f
  let := noetherian_of_immersion i
  let := noetherian_of_immersion j
  exact chow_localization i j hc (.ofField f) k

end TruthMines.Core.Geometry.EtaleMotives
