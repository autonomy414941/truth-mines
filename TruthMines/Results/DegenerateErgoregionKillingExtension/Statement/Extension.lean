module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.Statement.Defs

/-!
# Global Ergoregion Killing Extension Output Structure

Defines `GlobalErgoregionKillingExtension4`, shared by `Statement.lean` and
`ErgosurfaceFlatChart4.lean`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-- Outcome of global smooth (`C^∞`) rotational Killing continuation across the closed ergoregion
`{x ∈ E | g_x(T, T) ≥ 0}` of `S : RotatingDegenerateVacuumExterior4`. -/
structure GlobalErgoregionKillingExtension4 (S : RotatingDegenerateVacuumExterior4) where
  W_col' : Set Vec3
  W_ext : Set Vec3
  Z : VecField4
  Φ : ℝ → Vec4 → Vec4
  W_col'_open : IsOpen W_col'
  W_col'_sub : W_col' ⊆ S.W_col
  horizon_sub_W_col' : S.horizonSection3 ⊆ W_col'
  W_ext_open : IsOpen W_ext
  W_ext_connected : IsConnected W_ext
  W_ext_sub_Q : W_ext ⊆ S.Q
  collar_sub_ext : W_col' ∩ S.Q ⊆ W_ext
  closed_ergoregion_sub_ext :
    S.closedErgoregion ⊆ stationaryCylinder4 W_ext
  periodic_flow :
    IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W_ext)
  agrees_on_collar :
    ∀ x ∈ stationaryCylinder4 (W_col' ∩ S.Q), Z x = S.Z_col x
  circularity :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W_ext)
  spacelike_and_orbit_area_pos_on_open_ergoregion :
    ∀ x ∈ S.openErgoregion,
      0 < killingNorm4 Z S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g x ∧
      Z x ≠ 0
  everywhere_locally_timelike_killing :
    ∀ p ∈ S.exteriorDomain,
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0

end TruthMines.DegenerateErgoregionKillingExtension
