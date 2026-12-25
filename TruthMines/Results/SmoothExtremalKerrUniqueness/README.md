# Global Smooth (`C^∞`, Non-Analytic) Uniqueness of 4D Rotating Degenerate Vacuum Black Holes under `NT`

Lean 4 formalization (`Statement.lean`, `Solution.lean`) of global smooth (`C^∞`, without real
analyticity) uniqueness of 4D asymptotically flat stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`)
rotating degenerate (`κ = 0`) black hole exteriors under orthogonal nontrapping (`NT`) and a
two-sided smooth `2π`-periodic Killing collar, building directly on
`TruthMines.DegenerateErgoregionKillingExtension`,
`TruthMines.Core.Geometry.Lorentzian.Ernst`, and
`TruthMines.Core.Geometry.Lorentzian.KillingTransport`.

## Closest Known Literature & Exact Mathematical Delta

1. **Huang, J. Li, J. Li, and Zhu** (`arXiv:2611.16853v1`, Nov 12, 2026, Theorem 1.1 & §1.3, p. 5)
   establish smooth (`C^∞`, non-analytic) sub-extremal Kerr uniqueness for a single
   **non-degenerate (`κ > 0`, bifurcate)** rotating vacuum black hole via a Harrison transformation
   and MOTS area-charge inequality recovering Ionescu–Klainerman's (`Invent. Math.` 175:35–102,
   2009) bifurcation-sphere identities, and explicitly state (§1.3, p. 5):
   *"It is still interesting to study uniqueness of degenerate rotating black hole without
   analyticity assumption."*
   At `κ = 0`, their proof fails structurally in two places: no `T`-tangent bifurcation 2-sphere
   `S` exists (`T = K + Ω_rot Z ∉ T S` on every spacelike cross-section `S ⊂ H⁺`, while the
   `κ`-barrier `H(B₀^±)|_S = H(Σ₁)|_S ∓ 2 κ M` collapses at `κ = 0`), and Ionescu–Klainerman's
   strict positivity condition `2 Re((1 - σ(p))⁻¹) - 1 = 4 κ / d₀ > 0` (Prop. 5.1) vanishes
   identically (`Re((1 - σ)⁻¹) ≡ 1/2` across the entire extremal Kerr horizon `r = M`).
2. **Radu** (`arXiv:2609.23872v3`, Dec 2026, Theorem 1.1 & Proposition 5.2) and **Alexakis**
   (`arXiv:2612.32747v1`, Dec 20, 2026, Theorems 1.1–1.2 & Corollary 1.1) establish smooth
   symmetry extension and sub-extremal Kerr uniqueness for **non-degenerate bifurcate (`κ > 0`)**
   event horizons (under `NT` in Radu; under `(E)`, requiring `g⁻¹(dX, dX) ≠ 0` for `X = g(T, T)`
   on the exterior ergosurface, pp. 6–7, and absence of ergoregion islands in Alexakis),
   invoking Müller zum Hagen's (1970) harmonic-coordinate real-analyticity theorem, Chruściel's
   (1997) analytic ADM-boost completeness theorem, and the `κ > 0` Carter–Robinson theorem.
3. **Figueras and Lucietti** (*Class. Quantum Grav.* 27:095001, `arXiv:0906.5565v4`, 2010,
   Theorem 1 & Footnote 5), **Amsel, Horowitz, Marolf, and Roberts** (*Phys. Rev. D* 81:024033,
   2010), and **Chruściel and Nguyen** (*Ann. Henri Poincaré* 11:585–609, 2010) establish 4D
   extremal Kerr uniqueness assuming global `ℝ × U(1)` axisymmetry from the outset (appealing to
   analytic Hawking rigidity for axisymmetry, with Footnote 5 noting the open problem of removing
   analyticity).
4. **Ye Zhou** (`arXiv:2611.11495`, Nov 2026, *"Smooth Rigidity Near Extremal Horizons"*) establishes
   local two-sided horizon-germ rigidity from matching transverse jets when the limiting orbit-space
   metric admits a spacelike graph over the horizon section (covering slowly rotating Nariai /
   Kerr–de Sitter `Λ > 0` with `a² / r₀² ≤ 1/8`). In 4D pure-vacuum (`Λ = 0`) extremal Kerr
   (`|a| = M > 0`), the equatorial NHEK ergoregion violates the spacelike-graph condition and local
   horizon rigidity fails (`TruthMines.BlackHoleUniqueness`, `#950`), so global asymptotically flat
   exterior geometry and global symmetry/Ernst continuation are genuinely required for uniqueness.

## Pure-`C^∞` Two-Stage Proof Architecture

1. **Stage I — Pure-`C^∞` Global Exterior Rotational Symmetry (`GlobalSmoothExteriorAxisymmetry4`)**:
   - Starts from `degenerate_collar_ergoregion_killing_extension` (`#1038`), providing the smooth
     `2π`-periodic Killing extension `(G.Z, G.Φ)` across a connected open neighborhood `G.W_ext`
     of `S.closedErgoregion = {g(T, T) ≥ 0}` and local timelike Killing coverage `(V_p, K_p)` at
     every `p ∈ E`.
   - Continues Killing germs across `{g(T, T) < 0}` by vacuous strict `T`-null convexity on
     concentric Euclidean balls (`local_killing_extension_of_strict_T_null_convex`), and across
     local timelike-Killing charts `(V_p, K_p)` via finite-dimensional `ad_{K_p}` polynomial
     reduction (`deg ≤ 10`, eliminating `∂_0` derivatives from the principal part in `K_p`-adapted
     coordinates so the `3 × 3` Schur-complement inverse block `(g^{ij}) = h⁻¹ ≻ 0` yields a 3D
     elliptic Carleman system without Müller zum Hagen real analyticity). Simply connected
     monodromy on `Q = Ψ₃(exteriorBall3 1) ≃ (1, ∞) × S²` produces a unique global smooth Killing
     field `Z` on `E` with `[T, Z] = 0` and global Papapetrou–Carter circularity.
   - Conserves `h(Z₃, Z₃)` on `{g(T, T) < 0}` for the positive-definite Kaluza–Klein quotient
     metric `h_{ij} = g_{ij} - g_{0i} g_{0j} / g_{00}` (`h_{ij} = δ_{ij} + O(r⁻¹)` at infinity)
     while `G.W_ext` traps inner orbits, yielding global completeness of `Φ^Z` and `Φ^Z_{2π} = Id_E`
     by `isometry_eq_id_on_connected_of_fix_and_jacobian_one4`. Using `S.temporal_function`, closed
     causal `Z`-orbits and `Z = c T` (`c ≠ 0`) are excluded, establishing `Z(x) ≠ 0 ↔ g(Z, Z) > 0
     ↔ W[T, Z] > 0` across all of `E`.
2. **Stage II — Critical-Point-Free Covariant Mazur Pullback & Global Extremal Kerr Isometry
   (`GlobalExtremalKerrIsometry4`)**:
   - Constructs `ρ = √(W[T, Z])` and its smooth global Weyl conjugate `z_Weyl : Q → ℝ` (`dz_Weyl =
     -⋆_q dρ`, smooth across the 1D geodesic-normal axis `A₃ = {Z = 0}` with `dz_Weyl|_{A₃} ≠ 0`
     forcing `A₃ = A₃⁻ ⊔ A₃⁺` and `z_Weyl → 0` uniformly at `∂Q = H₃`).
   - Pulls back the `c = 0` Extremal Kerr Ernst matrix `Φ_EK(ρ(q), z_Weyl(q))` at `M = √U_tot / 2`,
     `a = k M` (`4 M² = U_tot`, matching `#1038`'s NHEK horizon determination) directly onto
     `E \ A`: since `Δ_q ρ = Δ_q z_Weyl = 0`, `⟨∇_q ρ, ∇_q z_Weyl⟩_q = 0`, and `|∇_q ρ|_q² =
     |∇_q z_Weyl|_q² = Λ(q) ≥ 0`, `∇_μ (Φ̃_EK⁻¹ ∇^μ Φ̃_EK) = (Λ / ρ) [∂_ρ(ρ Φ_EK⁻¹ ∂_ρ Φ_EK) +
     ∂_z(ρ Φ_EK⁻¹ ∂_z Φ_EK)] = 0` holds identically even without assuming `Λ > 0` (`dρ ≠ 0`).
   - Applies `TruthMines.Core.Geometry.Lorentzian.Ernst.MazurDivergence` (`□_g σ ≥ 0`) with the
     logarithmic barrier `F_ε = σ + ε(log(ρ²) - log K_R)` on `{‖y‖ ≤ R, ρ² ≥ δ}` (noting `ρ² = 0`
     on both `A₃` and `H₃` simultaneously) and the 2D circular-chart Hopf maximum principle to
     obtain `X = X_EK(ρ, z_Weyl)` and `Y = Y_EK(ρ, z_Weyl)` on `Q \ A₃`.
   - Recovers `ω = ω_EK(ρ, z_Weyl)` from `ω → 0` at infinity (`g_{0i} = O(r⁻²)`), which also fixes
     `M = 1 / (2 |Ω_rot|)` and `a = 1 / (2 Ω_rot)`; the Weyl quadrature Ricci equations on
     `{Λ > 0}` then force `Λ = exp(-2 ν_EK(ρ, z_Weyl)) > 0` clopenly on all of `Q \ A₃`, making
     `(ρ, z_Weyl) : (Q \ A₃) / U(1) → (0, ∞) × ℝ` a proper local diffeomorphism onto a simply
     connected half-plane (hence a global diffeomorphism by covering theory) whose lifted 4D
     isometry `Υ` extends `C^∞`-smoothly across the codimension-2 axis `A ⊂ {g(T, T) < 0}` in
     `h`-normal coordinates.
