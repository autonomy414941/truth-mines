module

public import TruthMines.DegenerateErgoregionKillingExtension.CollarNullConvexity
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionOpticalBounds4

/-!
# Global Smooth (`C^∞`) Ergoregion and Ergosurface Rotational Killing Extension under `NT`

Propagates the local periodic rotational Killing vector field `Z_col` from the validated
degenerate (`κ = 0`) collar package `DegenerateCollarConvexityPackage4 S` across the entire open
ergoregion `{x ∈ E | g_x(T, T) > 0}` and across the entire ergosurface `{x ∈ E | g_x(T, T) = 0}`
without assuming real analyticity:

* **Axis-Evaluated Papapetrou–Carter Circularity**: Vanishing of both twist contractions on any
  connected stationary extension domain `U ⊇ π⁻¹(C₊)` via evaluation at a collar symmetry-axis
  point `x_ax ∈ π⁻¹(C₊)` with `Z_col(x_ax) = 0` (replacing bifurcation-sphere evaluation on `S₀`).
* **Local `T`-Null-Convex Killing Unique Continuation & Gluing**: Pointwise divergence Carleman
  estimate on `C_0^∞(B_{ε¹⁰}(p₀))` coupled to geodesic-frame transport ODEs along `Ȳ`.
* **Maximal Extension, Positive-Reach Photon-Surface Boundary, and Ergosurface Reflection**:
  Zorn maximal pair `(H, Z)` in the open ergoregion; positive-reach exterior normal cone and
  semiconvex `q_opt`-chord rigidity forcing `∂H ∩ {g(T, T) > 0}` to be a smooth timelike photon
  surface; 2D Lorentzian leaf reflection across `E₀ = {g(T, T) = 0}` forcing `H = ∅`; and strict
  `T`-null-convex extension of `-g(T, T)` across `E₀`, yielding a connected stationary open
  extension domain `U_ext ⊇ (U'_col ∩ E) ∪ {x ∈ E | g_x(T, T) ≥ 0}` and global local-timelike
  Killing coverage at every point of `E`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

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

/-- Given a validated degenerate (`κ = 0`) collar convexity package on `S`, the local rotational
Killing vector field `S.Z_col` extends uniquely to a smooth (`C^∞`) effective `2π`-periodic
Killing vector field across a connected stationary open neighborhood of the entire closed
ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`, yielding local timelike Killing coverage at every point
of `E`. -/
theorem ergoregion_killing_extension_of_collar_package
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) :
    Nonempty (GlobalErgoregionKillingExtension4 S) := by
  sorry

end TruthMines.DegenerateErgoregionKillingExtension
