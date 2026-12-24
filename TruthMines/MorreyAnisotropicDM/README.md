# Sharp Quasiconvexity and Cone Separation for the Two-Parameter Anisotropic Chiral Dacorogna–Marcellini Energy on `ℝ^{2×2}`

## Problem & External Literature Context

Morrey's 1952 planar quasiconvexity problem (C. B. Morrey Jr., *Pacific J. Math.* 2(1), 25–53, 1952) asks whether rank-one convexity implies Morrey quasiconvexity on `ℝ^{2×2}`. Within the benchmark class of homogeneous quartic polynomials admitting a non-polyconvex rank-one convex gap (B. Dacorogna & P. Marcellini, 1988; J.-J. Alibert & B. Dacorogna, 1992):

- **Bruno & Pasqualotto** (*Quasiconvexity for the Dacorogna–Marcellini Energy*, `arXiv:2608.06367`, Aug 2026, Theorems 1–2) proved `Quasiconvex ↔ RankOneConvex` (`|γ| ≤ 2 / √3`) for the classical one-parameter `SO(2) × SO(2)`-invariant Dacorogna–Marcellini family `f_γ(X) = ‖X‖_F² (‖X‖_F² - 2 γ det X)` and hence for all `SO(2) × SO(2)`-invariant homogeneous quartics on `ℝ^{2×2}` (a 3-dimensional space). See also **Agazzi, Bruno, Pasqualotto, et al.** (`arXiv:2608.12298`, Aug 2026) in higher dimensions and **Gammer** (`arXiv:2611.35338`, Nov 2026) on sum-of-squares rank-one convexity cones.
- Public Lean 4 formalization `vltanh/lean4-morrey` (Apache-2.0; independently developed and not used here) formalizes rotation-invariant `p`-homogeneous planar energies (`SO(2) × SO(2)` invariance).
- Beyond two-sided `SO(2) × SO(2)` invariance, physical planar vector-field energies `∫ W(∇u) dx` (`u : ℝ² → ℝ²`) invariant under simultaneous frame conjugation `X ↦ Q X Qᵀ` (`Q ∈ O(2)`) naturally weight divergence `(div u)² = (X₀₀ + X₁₁)²` and curl `(curl u)² = (X₁₀ - X₀₁)²` asymmetrically by `1 ± α`. This package introduces and resolves the two-parameter chiral/divergence-curl anisotropic Dacorogna–Marcellini family
  `anisoDM α γ X = (1 / 4) Q_α(X) (Q_α(X) - 4 γ det X)`,
  where `Q_α(X) = (1 + α) (X₀₀ + X₁₁)² + (1 - α) (X₁₀ - X₀₁)² + (X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`, for all `|α| ≤ 1` and `γ ∈ ℝ`.

## Main Theorems

- **`quasiconvex_anisoDM_iff_rankOneConvex`**, **`quasiconvex_anisoDM_iff`**, and **`rankOneConvex_anisoDM_iff`** (`Statement.lean`):
  For all `|α| ≤ 1` and `γ ∈ ℝ`,
  `Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0`.
  At `α = 0` (`anisoDM_zero`), this recovers `3 γ² ≤ 4` (`|γ| ≤ 2 / √3`); for `α ≠ 0`, `anisoDM α γ` breaks `SO(2) × SO(2)` invariance (`anisoDM_not_biSO2_invariant`) and exhibits an asymmetric sharp interval `[γ_RC⁻(α), γ_RC⁺(α)]`.
- **`not_polyconvex_anisoDM`** (`Basic.lean`) and **`quasiconvex_not_polyconvex_at_sharp_boundary`** (`Statement.lean`):
  Whenever `|α| ≤ 1` and `1 - |α| < γ ∨ γ < -1`, `anisoDM α γ` is not polyconvex. For every `|α| < 1`, `1 - |α| < sharpGammaPlus α` strictly (`one_sub_abs_lt_sharpGammaPlus`), yielding a non-empty quasiconvex non-polyconvex regime `(1 - |α|, sharpGammaPlus α]` reaching the exact rank-one convexity boundary.
- **`anisoDM_eq_anisoBoundaryIso_add_rem`** and **`not_in_biGL2_isotropic_plus_polyconvex_cone`** (`ConeSeparation.lean`):
  For every `|α| < 1` with `α ≠ 0`, `anisoDM α (sharpGammaPlus α)` cannot be decomposed as `∑ k, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k) + g X` for any finite family of rank-one convex `SO(2) × SO(2)`-invariant homogeneous quartics, arbitrary matrices `L k, R k ∈ ℝ^{2×2}`, and polyconvex `g : Mat2 → ℝ`, proving that the new quasiconvex extreme rays are genuinely irreducible to linear/affine reparametrizations of the isotropic Dacorogna–Marcellini cone modulo polyconvexity.
- **`Quasiconvex.rankOneConvex`** (`QCImpRC.lean`):
  For every continuous `f : ℝ^{2×2} → ℝ`, Morrey quasiconvexity against `C¹` test maps compactly supported in `(0, 1)²` implies rank-one convexity.

## Module Architecture (8 Submodules)

- `Basic.lean`: Core definitions (`Mat2`, `unitSquare`, `jac`, `rankOne`, `Quasiconvex`, `RankOneConvex`, `Polyconvex`, `anisoDM`, `sharpGammaPlus`, `isotropicQuartic`), `O(2)` frame isotropy, chiral `α ↦ -α` rotation duality, breaking of `SO(2) × SO(2)` invariance, and `not_polyconvex_anisoDM`.
- `AlgebraicFoundations.lean`: Exact second-derivative convexity criterion for real univariate quartics, `Polyconvex.rankOneConvex`, and necessity `rankOneConvex_anisoDM_imp_threshold` via targeted rank-one line discriminant factorization.
- `QCImpRC.lean`: General `Quasiconvex.rankOneConvex` for continuous `f : Mat2 → ℝ` via smooth `1`-periodic arcsine-modulated waves, Fubini phase averaging on `(0, 1)²`, and dyadic midpoint convexity.
- `PutinarCertificateData.lean`: Zero-import pure-kernel (`decide +kernel`) verification of the 14 exact integer `L Lᵀ` + symmetric diagonally-dominant preordering Gram certificates (`all14PSD_ok`) and the 660-monomial calibration polynomial identity (`identity660_ok`).
- `PutinarCertificate.lean`: Real evaluation bridge for `PutinarCertificateData`, soundness of the 14 PSD blocks, 7 planar curl-free scalar-Jacobian null Lagrangians (expanded into 11 explicit polynomial `(Φ, Ψ)` pairs), and conformal `SO(2)` half-angle lifting (`pointwise_calibrated_dissipation_nonneg`).
- `HeatFlow.lean`: Periodic 2D trigonometric-polynomial heat semigroup (`∂_t = Δ`), vanishing of the 11 scalar-Jacobian null Lagrangians on `(0, 1)²`, monotone energy dissipation, cosine-power trigonometric convolution (`((1 + cos(2π s)) / 2)^N / Z_N`) with uniform `C¹` Jacobian approximation, and chiral extension to `|α| ≤ 1` (`threshold_imp_quasiconvex_anisoDM`).
- `ConeSeparation.lean`: Singular-value characterization of `SO(2) × SO(2)`-invariant quartics, explicit isotropic-plus-remainder decomposition `anisoDM_eq_anisoBoundaryIso_add_rem`, rank-2 trace-free restriction, and `not_in_biGL2_isotropic_plus_polyconvex_cone`.
- `Statement.lean` (and root `TruthMines/MorreyAnisotropicDM.lean`): Top-level equivalence and sharp-boundary non-polyconvexity theorems.
