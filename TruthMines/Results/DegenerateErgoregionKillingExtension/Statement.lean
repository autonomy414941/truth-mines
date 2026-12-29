module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.Statement.Defs
public import TruthMines.Results.DegenerateErgoregionKillingExtension.Statement.Extension

/-!
# Statements for Degenerate Ergoregion Killing Extension

Declares `Claim.degenerate_collar_ergoregion_killing_extension` and
`Claim.extremal_kerr_orthogonal_nontrapping`, matching the original theorem statements verbatim.
-/

@[expose] public section

namespace TruthMines.Results.DegenerateErgoregionKillingExtension

open TruthMines.DegenerateErgoregionKillingExtension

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
def Claim.degenerate_collar_ergoregion_killing_extension : Prop :=
  ∀ (S : RotatingDegenerateVacuumExterior4),
    Nonempty (GlobalErgoregionKillingExtension4 S)

/-- Every 4D extremal Kerr exterior (`M > 0`, `|a| = M`) unconditionally satisfies Radu's
orthogonal nontrapping property (`NT`, `arXiv:2609.23872v3`, Assumption `NT`, p. 5). -/
def Claim.extremal_kerr_orthogonal_nontrapping : Prop :=
  ∀ {M a : ℝ} (_hM : 0 < M) (_ha : |a| = M),
    SatisfiesOrthogonalNontrapping4 (kerrSchildKerrMetric4 M a) (extremalKerrExterior3 M)

end TruthMines.Results.DegenerateErgoregionKillingExtension
