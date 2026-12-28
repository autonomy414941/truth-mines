module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.ExtremalKerrNontrapping
public import TruthMines.Results.DegenerateErgoregionKillingExtension.ErgoregionContinuation

/-!
# Global Smooth (`C^∞`) Ergoregion Rotational Killing Extension from Rotating Degenerate (`κ = 0`) 4D Vacuum Horizons

Main entry point for `TruthMines.DegenerateErgoregionKillingExtension`, advancing the smooth
(`C^∞`, non-analytic) four-dimensional stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`) black hole
symmetry-extension problem into the degenerate/extremal (`κ = 0`) rotating regime under orthogonal
nontrapping (`NT`), beyond the non-degenerate bifurcate (`κ ≠ 0`) horizon hypotheses of
Radu (`arXiv:2609.23872v3`, Dec 2026, Theorem 1.2 on the open ergoregion `{g(T, T) > 0}`,
Proposition 5.2 crossing the ergosurface `{g(T, T) = 0}` and continuing across `{g(T, T) < 0}`,
and Theorem 1.1, under `NT`) and
Alexakis (`arXiv:2612.32747v1`, Dec 2026, Theorems 1.1–1.2, allowing multiple horizon components
without `NT` for `κ ≠ 0`, assuming throughout the paper the absence of ergoregion islands, p. 6,
together with condition `(E)`, requiring `g⁻¹(dX, dX) ≠ 0` for `X = g(T, T)`—i.e., a spacelike
gradient—on the exterior ergosurface, pp. 6–7), and toward the smooth degenerate rotating
uniqueness problem noted in
Huang–Li–Li–Zhu (`arXiv:2611.16853v1`, Nov 2026, §1.3, p. 5):

* **Main Theorem (`degenerate_collar_ergoregion_killing_extension`)**:
  In any smooth (`C^∞`, non-analytic) 4D stationary pure-vacuum exterior spacetime
  `S : RotatingDegenerateVacuumExterior4`—with stationary product chart `E = ℝ × Q`, outer
  asymptotic timelikeness in `Ψ₃_inv`, and smooth temporal function `ϑ` satisfying `T(ϑ) = 1` and
  timelike gradient (playing the role of `GR`, cf. Radu `arXiv:2609.23872v3`, Prop. 2.1, eq. `(2.3)`),
  orthogonal nontrapping (`NT`), and a connected rotating degenerate (`κ = 0`) `S²` Killing
  horizon collar `(U_col, Z_col, Ω_rot ≠ 0)`—`Z_col` (restricted to an open sub-collar
  `ℝ × (W_col' ∩ Q)` with `H₃ ⊆ W_col' ⊆ W_col`) extends to a smooth effective `2π`-periodic
  Killing vector field `Z` across a connected stationary open neighborhood of the entire closed
  ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`, satisfying Papapetrou–Carter circularity, `W[T, Z] > 0`
  and `Z ≠ 0` across `{g(T, T) > 0}`, and providing a smooth locally timelike Killing vector field
  around every point of `E`.
* **Verified Non-Vacuity Witness on All 4D Extremal Kerr Exteriors**
  (`extremalKerrRotatingDegenerateExterior4` and `extremalKerrRotatingDegenerateExterior4_fields`,
  backed by `extremal_kerr_orthogonal_nontrapping` in `ExtremalKerrNontrapping.lean`):
  Every 4D Kerr–Schild extremal Kerr exterior (`M > 0`, `|a| = M`) satisfies all smooth Einstein
  vacuum, orthogonal nontrapping (`NT`, extending `arXiv:2609.23872v3` Lemma 2.3 from `|a| < M`
  to `|a| = M`), and rotating degenerate (`κ = 0`, `Ω_rot = a / (2 M²)`) Killing horizon collar
  hypotheses of `RotatingDegenerateVacuumExterior4`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.DegenerateErgoregionKillingExtension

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
theorem degenerate_collar_ergoregion_killing_extension
    (S : RotatingDegenerateVacuumExterior4) :
    Nonempty (GlobalErgoregionKillingExtension4 S) := by
  obtain ⟨P⟩ := exists_degenerate_collar_convexity_package S
  exact ergoregion_killing_extension_of_collar_package S P

end TruthMines.DegenerateErgoregionKillingExtension
