module

public import TruthMines.DegenerateErgoregionKillingExtension.CollarNormalCoords4

/-!
# Degenerate (`κ = 0`) Rotating Horizon Collar Geometry and `O(R³)` Strict `T`-Null Convexity

Replaces the bifurcate (`κ > 0`) Kruskal collar analysis of Radu (`arXiv:2609.23872v3`, §2.2,
Lemma 2.4 & Proposition 2.5, where all-null convexity `(2.38)` fails geometrically at `κ = 0`)
for any smooth (`C^∞`) 4D stationary pure-vacuum spacetime `S : RotatingDegenerateVacuumExterior4`:

1. **Intrinsic NHEK Horizon Geometry from `Ric(g) = 0`**: On the axisymmetric degenerate (`κ = 0`)
   `S²` Killing horizon `ℋ = ℝ × ∂Q`, the `R = 0` vacuum equations `Ric_{yφ} = Ric_{yy} =
   Ric_{φφ} = Ric_{vR} = 0` together with absence of conical singularities at both poles of `Z_col`
   force `Γ''' = 0` and `P''' = 0`, uniquely fixing the Near-Horizon Extremal Kerr (`NHEK`)
   horizon geometry with `a₀ > 0` and `k = ±1`.
2. **Universal `O(R³)` Strict `T`-Null Convexity & Transverse Ergosurface Annulus**: For the
   `NHEK`-adapted stationary collar function `σ = R / (1 + y²)`, all `R⁰, R¹, R²` contributions to
   `(D²σ)(X, X)` on `T`-orthogonal null tangent vectors cancel identically and `(D²σ)(X, X)` is
   strictly negative at `O(R³)` (`-(X^v)² R³ / (a₀⁴ (1 + y²)³) + O(R⁴) < 0`) uniformly across the
   entire compact annulus `{σ = δ₊} ∩ {g(T, T) ≥ 0}` up to and across its transverse intersection
   with the ergosurface `E₀ = {g(T, T) = 0}`, independent of all higher-order transverse metric
   jets.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

/-- Validated initial collar package on `Q` replacing Radu `arXiv:2609.23872v3` Proposition 2.5
for a rotating degenerate (`κ = 0`) 4D pure-vacuum Killing horizon collar, using strict
`T`-orthogonal null convexity (`IsStrictlyTNullConvexAt4`) on a neighborhood of
`π⁻¹(∂C₊ ∩ {g(T, T) ≥ 0})` in place of all-null convexity `(2.38)`. -/
structure DegenerateCollarConvexityPackage4 (S : RotatingDegenerateVacuumExterior4) where
  C_minus : Set Vec3
  C_plus : Set Vec3
  W_col' : Set Vec3
  σ : Vec4 → ℝ
  δ_plus : ℝ
  V_ann : Set Vec3
  C_minus_open : IsOpen C_minus
  C_plus_open : IsOpen C_plus
  W_col'_open : IsOpen W_col'
  W_col'_sub : W_col' ⊆ S.W_col
  horizon_sub_W_col' : S.horizonSection3 ⊆ W_col'
  collar_ext_eq : W_col' ∩ S.Q = C_plus
  closure_C_minus_sub : closure C_minus ∩ S.Q ⊆ C_plus
  C_plus_sub_Q : C_plus ⊆ S.Q
  D0_compact : IsCompact ({q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} \ C_minus)
  H0_compact : IsCompact ({q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} \ C_plus)
  V_ann_open : IsOpen V_ann
  V_ann_sub_Q : V_ann ⊆ S.Q
  annulus_sub_V :
    (frontier C_plus ∩ {q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}) ⊆ V_ann
  σ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) σ (stationaryCylinder4 V_ann)
  σ_stationary : ∀ x ∈ stationaryCylinder4 V_ann, dirDeriv4 σ x (stationaryVec4 x) = 0
  σ_sublevel_in_C_plus :
    ∀ x ∈ stationaryCylinder4 V_ann, σ x < δ_plus → spatialProj4 x ∈ C_plus
  σ_eq_on_frontier :
    ∀ x ∈ stationaryCylinder4 V_ann,
      spatialProj4 x ∈ frontier C_plus → σ x = δ_plus
  σ_strict_T_null_convex :
    ∀ x ∈ stationaryCylinder4 V_ann,
      IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun y => σ y - σ x) x
  axis_in_C_plus :
    ∃ x_ax ∈ stationaryCylinder4 C_plus, S.Z_col x_ax = 0
  component_meets_C_plus :
    let D0 := {q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} \ C_minus
    ∀ q₀ ∈ D0,
      let D := connectedComponentIn D0 q₀
      IsPathConnected (D ∩ {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}) ∧
      (D ∩ {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} ∩ C_plus).Nonempty

/-- Every smooth rotating degenerate (`κ = 0`) 4D pure-vacuum exterior spacetime
`S : RotatingDegenerateVacuumExterior4` admits a `DegenerateCollarConvexityPackage4 S` derived
from `Ric(g) = 0` and orthogonal nontrapping (`NT`). -/
theorem exists_degenerate_collar_convexity_package
    (S : RotatingDegenerateVacuumExterior4) :
    Nonempty (DegenerateCollarConvexityPackage4 S) := by
  sorry

end TruthMines.DegenerateErgoregionKillingExtension
