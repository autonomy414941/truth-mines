# Smooth (`C^∞`) Ergoregion Rotational Killing Extension from Rotating Degenerate (`κ = 0`) 4D Vacuum Horizons and Extremal Kerr Orthogonal Nontrapping

## Problem & External Literature Context

In the smooth (`C^∞`, without real analyticity) four-dimensional stationary asymptotically flat pure-vacuum (`Ric(g) = 0`, `Λ = 0`) black hole uniqueness problem (Kerr uniqueness / no-hair conjecture), recent breakthroughs treat only **non-degenerate (`κ > 0`, bifurcate)** connected horizons and explicitly leave the **degenerate/extremal (`κ = 0`) rotating** regime open:

- **Radu** (`arXiv:2609.23872v3`, Dec 2026, Theorem 1.2, Proposition 5.2, and Lemma 2.3) proves global extension of the local horizon rotational Killing field `Z` across the open ergoregion `{g(T, T) > 0}` and ergosurface `{g(T, T) = 0}` under orthogonal nontrapping (`NT`), together with `NT` verification in Lemma 2.3 for **non-extremal** Kerr exteriors (`|a| < M`), assuming a smooth bifurcation 2-sphere `S₀` (`SBS`, `κ > 0`). At `κ = 0`, `S₀` and Kruskal flow `(2.48)` do not exist, all-null convexity `(2.38)` of radial level spheres **fails geometrically** even on undistorted extremal Kerr (`D²r(X, X) > 0` along an equatorial null tangent branch), and the bifurcation-sphere evaluation `T ∧ Z|_{S₀} = 0` used in Lemma 3.1 to kill the Papapetrou–Carter twist constants is unavailable because `T ∧ Z ≠ 0` off the poles on a degenerate horizon.
- **Huang, Li, Li, and Zhu** (`arXiv:2611.16853v1`, Nov 2026, §1.3, p. 5) and **Radu** (`arXiv:2610.09729v1`, Oct 2026) likewise assume a bifurcate (`κ > 0`) horizon and highlight smooth degenerate (`κ = 0`) rotating black hole rigidity and uniqueness as an open problem.
- **Separation within Truth Mines**: `#950` (`TruthMines.BlackHoleUniqueness`) establishes two-chart `C^∞(S²)` linearized NHEK transverse classification and constructs axisymmetric multipole-distorted local extremal Kerr collars; `#999` (`TruthMines.RotatingDegenerateHawkingRigidity`) targets *local* thin-collar Hawking symmetry construction at a rotating mean-degenerate horizon without `NT`. The present package takes a smooth rotating degenerate (`κ = 0`) Killing horizon collar `(U_col, Z_col, Ω_rot ≠ 0)` as geometric input and propagates `Z_col` **globally across the entire closed ergoregion `{g(T, T) ≥ 0}`** under `NT`, while proving `NT` unconditionally on all 4D extremal Kerr exteriors (`|a| = M > 0`).

## Main Theorems

1. **`extremal_kerr_orthogonal_nontrapping`** (`ExtremalKerrNontrapping.lean`):
   For every mass `M > 0` and spin `a ∈ ℝ` with `|a| = M`, the 4D Kerr–Schild extremal Kerr exterior `(E_EK(M), g_EK(M, a), T)` unconditionally satisfies `SatisfiesOrthogonalNontrapping4` (`NT`), extending `arXiv:2609.23872v3` Lemma 2.3 from `|a| < M` to `|a| = M` in global Cartesian coordinates without spherical chart singularities and providing the concrete witness `extremalKerrRotatingDegenerateExterior4`.
2. **`degenerate_collar_ergoregion_killing_extension`** (`Main.lean`):
   For every smooth (`C^∞`, non-analytic) 4D stationary pure-vacuum exterior spacetime `S : RotatingDegenerateVacuumExterior4`, the local collar Killing field `S.Z_col` extends to a smooth effective `2π`-periodic Killing vector field `Z` across a connected stationary open neighborhood of the entire closed ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`, satisfying Papapetrou–Carter circularity, `W[T, Z] > 0` and `Z ≠ 0` across `{g(T, T) > 0}`, and providing a smooth locally timelike Killing vector field around every point of `E`.

## Module Structure

- `Defs.lean`: Exact 4D smooth Lorentzian pure-vacuum (`Ric(g) = 0`) definitions, covariant derivatives and Hessians, Papapetrou–Carter circularity 4-forms, affine geodesics and `SatisfiesOrthogonalNontrapping4`, `RotatingDegenerateVacuumExterior4`, and global Cartesian Kerr–Schild extremal Kerr (`|a| = M > 0`).
- `ExtremalKerrNontrapping.lean`: Global Cartesian Carter identity `R_mom² + (r - M)² K_cart = M² L_z²`, radial momentum concavity `dR_mom / dt = -(r - M) K_cart / Σ < 0`, unconditional proof of `extremal_kerr_orthogonal_nontrapping`, and `extremalKerrRotatingDegenerateExterior4`.
- `CollarNullConvexity.lean`: Intrinsic derivation of the NHEK horizon geometry (`Γ''' = P''' = 0`) from `Ric(g)|_{R=0} = 0` and polar conical regularity, plus universal `O(R³)` strict `T`-orthogonal null convexity of `σ = R / (1 + y²)` and transverse ergosurface annulus geometry.
- `ErgoregionContinuation.lean`: Axis-evaluated Papapetrou–Carter circularity, local `T`-null-convex Carleman Killing continuation, positive-reach photon-surface boundary rigidity under `NT`, 2D leaf reflection at `E₀ = {g(T, T) = 0}`, and global local-timelike Killing coverage across `E`.
- `Main.lean`: Assembly of `degenerate_collar_ergoregion_killing_extension`.
