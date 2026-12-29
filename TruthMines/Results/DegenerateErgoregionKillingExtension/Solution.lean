module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.Statement
import TruthMines.Results.DegenerateErgoregionKillingExtension.Main

/-!
# Proof of Degenerate Ergoregion Killing Extension

Proves `Claim.degenerate_collar_ergoregion_killing_extension` and
`Claim.extremal_kerr_orthogonal_nontrapping` by delegating to the migrated theorems in
`Main.lean` and `ExtremalKerrNontrapping.lean`.
-/

namespace TruthMines.Results.DegenerateErgoregionKillingExtension

/-- **Global Smooth (`C^∞`) Ergoregion & Ergosurface Rotational Killing Extension from a Rotating
Degenerate (`κ = 0`) 4D Vacuum Horizon Collar under Orthogonal Nontrapping (`NT`)**:
for every `S : RotatingDegenerateVacuumExterior4`, the local horizon-collar rotational Killing
field `S.Z_col` (restricted to an open sub-collar `ℝ × (W_col' ∩ Q)` with `H₃ ⊆ W_col' ⊆ W_col`)
extends to a smooth effective `2π`-periodic Killing vector field across a
connected stationary open neighborhood of the closed ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`, with
Papapetrou–Carter circularity, nonvanishing orbit-area invariant `W[T, Z] > 0` across the open
ergoregion, and smooth local timelike Killing coverage at every point of `E` (instantiated
unconditionally on all 4D extremal Kerr exteriors `|a| = M > 0` via
`extremalKerrRotatingDegenerateExterior4`). -/
public theorem degenerate_collar_ergoregion_killing_extension :
    Claim.degenerate_collar_ergoregion_killing_extension :=
  TruthMines.DegenerateErgoregionKillingExtension.degenerate_collar_ergoregion_killing_extension

/-- Every 4D extremal Kerr exterior (`M > 0`, `|a| = M`) unconditionally satisfies Radu's
orthogonal nontrapping property (`NT`, `arXiv:2609.23872v3`, Assumption `NT`, p. 5). -/
public theorem extremal_kerr_orthogonal_nontrapping :
    Claim.extremal_kerr_orthogonal_nontrapping :=
  fun hM ha => TruthMines.DegenerateErgoregionKillingExtension.extremal_kerr_orthogonal_nontrapping hM ha

end TruthMines.Results.DegenerateErgoregionKillingExtension
