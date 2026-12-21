module

public import TruthMines.DegenerateErgoregionKillingExtension.ExtremalKerrNontrapping
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionContinuation

/-!
# Global Smooth (`C^∞`) Ergoregion Rotational Killing Extension from Rotating Degenerate (`κ = 0`) 4D Vacuum Horizons and Extremal Kerr Orthogonal Nontrapping

Main entry point for `TruthMines.DegenerateErgoregionKillingExtension`, advancing the smooth
(`C^∞`, non-analytic) four-dimensional stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`) black hole
uniqueness frontier into the degenerate/extremal (`κ = 0`) rotating regime left open by
Radu (`arXiv:2609.23872v3`, Dec 2026, Theorem 1.2, Proposition 5.2, and Lemma 2.3) and
Huang–Li–Li–Zhu (`arXiv:2611.16853v1`, Nov 2026, §1.3, p. 5):

1. **Unconditional Orthogonal Nontrapping (`NT`) on All 4D Extremal Kerr Exteriors**
   (`extremal_kerr_orthogonal_nontrapping`, `ExtremalKerrNontrapping.lean`):
   For every mass `M > 0` and spin `a ∈ ℝ` with `|a| = M`, the 4D Kerr–Schild extremal Kerr
   exterior `(E_EK(M), g_EK(M, a), T)` satisfies Radu's orthogonal nontrapping condition (`NT`),
   extending `arXiv:2609.23872v3` Lemma 2.3 from sub-extremal (`|a| < M`) to extremal (`|a| = M`)
   Kerr exteriors and furnishing a concrete non-vacuity witness
   (`extremalKerrRotatingDegenerateExterior4`).
2. **Global Smooth (`C^∞`) Ergoregion & Ergosurface Rotational Killing Extension from Any
   Rotating Degenerate (`κ = 0`) 4D Vacuum Horizon Collar under `NT`**
   (`degenerate_collar_ergoregion_killing_extension`):
   In any smooth (`C^∞`, non-analytic) 4D stationary pure-vacuum exterior spacetime
   `S : RotatingDegenerateVacuumExterior4` satisfying orthogonal nontrapping (`NT`) and adjoined
   to a rotating degenerate (`κ = 0`) `S²` Killing horizon collar `(U_col, Z_col, Ω_rot ≠ 0)`,
   `Z_col` extends to a smooth effective `2π`-periodic Killing vector field `Z` across a connected
   stationary open neighborhood of the entire closed ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`,
   satisfying Papapetrou–Carter circularity, `W[T, Z] > 0` and `Z ≠ 0` across `{g(T, T) > 0}`, and
   providing a smooth locally timelike Killing vector field around every point of `E`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.DegenerateErgoregionKillingExtension

/-- **Global Smooth (`C^∞`) Ergoregion & Ergosurface Rotational Killing Extension from a Rotating
Degenerate (`κ = 0`) 4D Vacuum Horizon Collar under Orthogonal Nontrapping (`NT`)**:
for every `S : RotatingDegenerateVacuumExterior4`, the local horizon-collar rotational Killing
field `S.Z_col` extends to a smooth effective `2π`-periodic Killing vector field across a
connected stationary open neighborhood of the closed ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`, with
Papapetrou–Carter circularity, nonvanishing orbit-area invariant `W[T, Z] > 0` across the open
ergoregion, and smooth local timelike Killing coverage at every point of `E` (instantiated
unconditionally on all 4D extremal Kerr exteriors `|a| = M > 0` via
`extremalKerrRotatingDegenerateExterior4`). -/
theorem degenerate_collar_ergoregion_killing_extension
    (S : RotatingDegenerateVacuumExterior4) :
    Nonempty (GlobalErgoregionKillingExtension4 S) := by
  obtain ⟨P⟩ := exists_degenerate_collar_convexity_package S
  exact ergoregion_killing_extension_of_collar_package S P

end TruthMines.DegenerateErgoregionKillingExtension
