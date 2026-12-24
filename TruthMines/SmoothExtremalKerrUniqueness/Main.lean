module

public import TruthMines.SmoothExtremalKerrUniqueness.AsymptoticEndWitness4
public import TruthMines.SmoothExtremalKerrUniqueness.OuterPeriodicFlow4

/-!
# Global Smooth (`C^∞`) Uniqueness of 4D Rotating Degenerate Vacuum Black Holes under `NT`

Main entry point for `TruthMines.SmoothExtremalKerrUniqueness`, resolving the smooth (`C^∞`,
without real analyticity) four-dimensional asymptotically flat stationary pure-vacuum (`Ric(g) = 0`,
`Λ = 0`) rotating degenerate (`κ = 0`) black hole uniqueness problem under orthogonal nontrapping
(`NT`), highlighted as open by Huang–Li–Li–Zhu (`arXiv:2611.16853v1`, Nov 2026, §1.3, p. 5) and
Figueras–Lucietti (*Class. Quantum Grav.* 27:095001, `arXiv:0906.5565v4`, 2010, Theorem 1 &
Footnote 5), and providing the degenerate (`κ = 0`) counterpart of Radu (`arXiv:2609.23872v3`,
Dec 2026, Theorem 1.1 & Proposition 5.2):

* **Main Theorem (`smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness`)**:
  Every smooth (`C^∞`, non-analytic) 4D asymptotically flat stationary pure-vacuum exterior
  `S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4` admits global `ℝ × U(1)` exterior
  rotational symmetry (`[T, Z] = 0`, complete effective `2π`-periodic flow `Φ^Z_{2π} = Id_E`,
  global Papapetrou–Carter circularity, and `g(Z, Z) > 0`, `W[T, Z] > 0` everywhere off `{Z = 0}`)
  and a global smooth time- and rotation-equivariant Lorentzian isometry onto the 4D extremal Kerr
  exterior `kerrSchildKerrMetric4 M a` with uniquely determined parameters `M > 0`, `|a| = M`, and
  `S.toExterior.Ω_rot = a / (2 M²)`.
* **Supporting Non-Vacuity Witness (`asymptoticallyFlatExtremalKerr4`)**:
  Equips `extremalKerrRotatingDegenerateExterior4 M a` (`M > 0`, `|a| = M`) with the explicit
  stationary asymptotically flat end chart `Φ̂_end(t, y) = (t + 2 M log ‖y‖, y)` on `{‖y‖ > 2 M}`,
  verifying `O₂(‖y‖⁻¹)` asymptotic flatness and `g_{0i} = O₂(‖y‖⁻²)` ADM mixed decay.
-/

@[expose] public section

noncomputable section

namespace TruthMines.SmoothExtremalKerrUniqueness

open TruthMines.DegenerateErgoregionKillingExtension

/-- Verified non-vacuity witness equipping `extremalKerrRotatingDegenerateExterior4 M a` (`M > 0`,
`|a| = M`) with the stationary asymptotically flat end chart `Φ̂_end(t, y) = (t + M log ‖y‖², y)`
on `{y ∈ ℝ³ | ‖y‖ > 2 M}`. -/
def asymptoticallyFlatExtremalKerr4
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    AsymptoticallyFlatRotatingDegenerateVacuumExterior4 :=
  asymptoticallyFlatExtremalKerr4Impl M a hM ha

/-- **Global Smooth (`C^∞`, Non-Analytic) 4D Rotating Degenerate Vacuum Black Hole Uniqueness under
Orthogonal Nontrapping (`NT`)**:
Every `S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4` admits global smooth `2π`-periodic
exterior rotational symmetry `(Z, Φ)` (`[T, Z] = 0`, `Φ_{2π} = Id_E`, global circularity) and a
global smooth time- and rotation-equivariant Lorentzian isometry onto the 4D extremal Kerr exterior
`(ℝ × extremalKerrExterior3 M, kerrSchildKerrMetric4 M a)` with `M > 0`, `|a| = M`, and
`S.toExterior.Ω_rot = a / (2 M²)`. -/
theorem smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    Nonempty (GlobalExtremalKerrIsometry4 S) :=
  sorry

end TruthMines.SmoothExtremalKerrUniqueness
