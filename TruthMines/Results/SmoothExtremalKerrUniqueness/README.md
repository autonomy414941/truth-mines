# Global Smooth (`C^∞`, Non-Analytic) Uniqueness of 4D Rotating Degenerate Vacuum Black Holes under `NT` and a Two-Sided Smooth Killing Collar

Lean 4 formalization (`Statement.lean`, `Solution.lean`, and supporting proof modules) of global
smooth (`C^∞`, without real analyticity) uniqueness of 4D asymptotically flat stationary
pure-vacuum (`Ric(g) = 0`, `Λ = 0`) rotating degenerate (`κ = 0`) black hole exteriors under
orthogonal nontrapping (`NT`) and a two-sided smooth `2π`-periodic Killing collar, building on
`TruthMines.Results.DegenerateErgoregionKillingExtension` and
`TruthMines.Core.Geometry.Lorentzian.Ernst.{ErnstEquations,MazurDivergence}`.

## Closest Known Literature & Exact Mathematical Delta

1. **Y. Huang, J. Li, J. Li, and X.-P. Zhu** (`arXiv:2611.16853v1`, Nov 12, 2026, Theorem 1.1 &
   §1.3, p. 5) establish smooth (`C^∞`, non-analytic) sub-extremal Kerr uniqueness for a single
   **non-degenerate (`κ > 0`, bifurcate)** rotating vacuum black hole by combining the classical
   Harrison transformation with A. F. Radu's small-ADM-angular-momentum rigidity (`arXiv:2610.09729`,
   Oct 2026) and a MOTS area-charge inequality recovering Ionescu–Klainerman's (`Invent. Math.`
   175:35–102, 2009) bifurcation-sphere identities, and explicitly state (§1.3, p. 5):
   *"It is still interesting to study uniqueness of degenerate rotating black hole without
   analyticity assumption."*
   At `κ = 0`, their proof breaks down structurally: no `T`-tangent bifurcation `2`-sphere `S`
   exists (`T = K + Ω_rot Z ∉ T S` on every spacelike cross-section `S ⊂ H⁺`, while the
   maximal-slice collar barrier `2 κ M` collapses at `κ = 0`), and the bifurcation-point positivity
   factor `2 Re((1 - σ(p))⁻¹) - 1 = 4 κ / d₀ > 0` (`arXiv:2611.16853v1`, p. 28) vanishes at `κ = 0`.
2. **A. F. Radu** (`arXiv:2609.23872v3`, Sep–Dec 2026, Theorem 1.1 & Proposition 5.2) and
   **S. Alexakis** (`arXiv:2612.32747v1`, Dec 20, 2026, Theorems 1.1–1.2 & Corollary 1.1) establish
   smooth symmetry extension and sub-extremal Kerr uniqueness for **non-degenerate bifurcate
   (`κ > 0`)** event horizons (under `NT` in Radu; under Condition `(E)`, requiring `g⁻¹(dX, dX) ≠ 0`
   for `X = g(T, T)` on the exterior ergosurface, pp. 6–7, and absence of ergoregion islands in
   Alexakis), invoking Müller zum Hagen's (1970) harmonic-coordinate real-analyticity theorem,
   Chruściel's (1997) analytic ADM-boost completeness theorem, and the `κ > 0` Carter–Robinson
   theorem.
3. **Q. Han, M. Khuri, G. Weinstein, and J. Xiong** (`arXiv:2608.23325`, Aug 2026, Theorem 1.1 &
   Proposition 2.2(ii)) and **P. Figueras and J. Lucietti** (*Class. Quantum Grav.* 27:095001,
   `arXiv:0906.5565v4`, 2010, Theorem 1 & Footnote 5; see also Amsel–Horowitz–Marolf–Roberts
   *Phys. Rev. D* 81:024033, 2010, and Chruściel–Nguyen *Ann. Henri Poincaré* 11:585–609, 2010)
   assume global `ℝ × U(1)` axisymmetry from the outset (with HKWX ruling out multi-horizon
   configurations under global axisymmetry).
4. **Y. Zhou** (`arXiv:2611.11495v2`, Dec 2026, Theorems 1.1–1.2) establishes local two-sided
   horizon-germ rigidity under a spacelike-graph condition forcing `Λ > 0` (slowly rotating Nariai /
   Kerr–de Sitter). **J. Lucietti** (*Gen. Relativ. Gravit.* **58**:79, Jul 2026,
   `10.1007/s10714-026-03584-5`) posed the pure-vacuum `κ = 0` local horizon uniqueness question,
   and in 4D pure vacuum (`Λ = 0`) local horizon rigidity fails without global exterior boundary
   conditions (`TruthMines.Results.BlackHoleUniqueness`), so global asymptotically flat exterior geometry
   and global symmetry/Ernst continuation are genuinely required for uniqueness.

## Pure-`C^∞` Two-Stage Proof Architecture

1. **Stage I — Pure-`C^∞` Global Exterior Rotational Symmetry (`GlobalSmoothExteriorAxisymmetry4`)**:
   - Starts from `TruthMines.Results.DegenerateErgoregionKillingExtension.degenerate_collar_ergoregion_killing_extension`,
     providing the smooth `2π`-periodic Killing extension `(G.Z, G.Φ)` across a connected open
     neighborhood `G.W_ext` of `S.closedErgoregion = {g(T, T) ≥ 0}` and local timelike Killing
     coverage `(V_p, K_p)` at every `p ∈ E`.
   - Continues Killing germs across `{g(T, T) < 0}` by vacuous strict `T`-null convexity on
     concentric Euclidean balls (`local_killing_extension_of_strict_T_null_convex`), and across
     local timelike-Killing charts `(V_p, K_p)` via finite-dimensional companion-matrix reduction on
     the 20-component Killing 1-jet space (`1 ≤ m ≤ 20`, `CoupledWaveCarleman4.lean`,
     `CoupledFlowbox4.lean`, `TimelikeKillingCarleman4.lean` and
     `ChartKillingExtension4.lean`, eliminating `∂_0` derivatives from the principal part in
     `K_p`-adapted coordinates so the `3 × 3` Schur-complement inverse block `(g^{ij}) = h⁻¹ ≻ 0`
     yields a 3D elliptic Carleman system without Müller zum Hagen real analyticity). Radial-fiber
     homotopy monodromy on `Q = Ψ₃ '' exteriorBall3 1` (`ExteriorMonodromy4.lean`) produces a unique
     global smooth Killing field `Z` on `E` with `[T, Z] = 0` and global Papapetrou–Carter
     circularity.
   - Conserves `h(Z₃, Z₃)` on `{g(T, T) < 0}` for the positive-definite Kaluza–Klein quotient
     metric `h_{ij} = g_{ij} - g_{0i} g_{0j} / g_{00}` (`h_{ij} = δ_{ij} + O(r⁻¹)` at infinity)
     while `G.W_ext` traps inner orbits, yielding global completeness of `Φ^Z` and `Φ^Z_{2π} = Id_E`
     (`OuterPeriodicFlow4.lean`). Using `S.temporal_function` (and `NT`-backed ergosurface gradient
     nonvanishing on `{g(T, T) = 0}`), closed causal `Z`-orbits and `Z = c T` (`c ≠ 0`) are
     excluded, establishing `Z(x) ≠ 0 ↔ g(Z, Z) > 0 ↔ W[T, Z] > 0` across all of `E` and confining
     the symmetry axis `{Z = 0}` to `{g(T, T) < 0}` (`AxisAndOrbitPositivity4.lean`).
2. **Stage II — Critical-Point-Free Covariant Mazur Pullback & Global Extremal Kerr Isometry
   (`GlobalExtremalKerrIsometry4`)**:
   - Applies the chart pullback laws in `WeylOneFormPullbacks4.lean` to the asymptotic end
     (`OuterAlignedAsymptotics4.lean`) and the rotating horizon collar (`WeylAxialTwist4.lean`).
     The axial twist and the Weyl coordinate use the same corotating frame on the horizon.
   - Unlike `TruthMines.Core.Geometry.Lorentzian.Ernst.KerrWeylUnique` (which assumes a pre-existing
     global Weyl chart with `dρ ≠ 0`), constructs `ρ = √(W[T, Z])` and its smooth global Weyl
     conjugate `z_Weyl : Q → ℝ` (`dz_Weyl = -⋆_q dρ`, smooth across the 1D geodesic-normal axis
     `A₃ = {Z = 0}` with `dz_Weyl|_{A₃} ≠ 0` forcing `A₃ = Γ_- ⊔ Γ_+` bijectively onto `(-∞, 0)` and
     `(0, ∞)`, and `z_Weyl → 0` uniformly at `∂Q = H₃`; `WeylConjugate*.lean`).
   - Pulls back the `c = 0` Extremal Kerr Ernst potentials `(ekErnstX M, ekErnstU M a_W)` at
     `(ρ(q), z_Weyl(q))` (`4 M² = U_tot`, `a_W = ±M` calibrated to the NHEK horizon twist difference,
     with physical Kerr–Schild spin `a_KS = ε_z * a_W` accounting for the asymptotic Weyl-axis
     orientation `ε_z ∈ {-1, 1}`; `WeylReferenceErnst4.lean` and
     `WeylGlobalChartAndCorner4.lean`) directly onto `E \ A` without
     assuming `|∇_q ρ|_q² = Λ(q) > 0`.
   - Applies `TruthMines.Core.Geometry.Lorentzian.Ernst.MazurDivergence` (`□_g σ ≥ 0`) with the
     logarithmic barrier `F_ε = σ + ε(log(ρ²) - log K_R)` across the degenerate `(0, 0)` horizon
     corner (`WeylMazurGlobalUniqueness4.lean`) to prove `(X, u₃) = (X_EK, u_EK)(ρ, z_Weyl)` on
     `Q \ A₃`.
   - Recovers frame-dragging `ω = ε_z ω_EK(M, a_W, ρ, z_Weyl)` from `g_{0i} = O(r⁻²)`, fixing
     `Ω_rot = a_KS / (2 M²)` (`M = 1 / (2 |Ω_rot|)`, `a_KS = 1 / (2 Ω_rot)`), and proves
     `Λ = exp(-2 ν_EK(ρ, z_Weyl)) > 0` clopenly across `Q \ A₃`
     (`WeylFrameDragging4.lean`, `WeylRicciDifference4.lean` and
     `ExtremalWeylMetricDetermination4.lean`), making `(ρ, z_Weyl) : (Q \ A₃) / U(1) → (0, ∞) × ℝ`
     a global diffeomorphism via complete commuting Weyl horizontal flows
     (`WeylHorizontalFlow4.lean` and `WeylCylindricalChart4.lean`) and extending the lifted
     4D isometry `Υ` `C^∞`-smoothly across `{Z = 0}` via Bochner stationary normal charts
     (`ExtremalMazurAndIsometry4.lean`).
