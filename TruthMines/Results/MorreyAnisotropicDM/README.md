# Divergence/Curl-Anisotropic Dacorogna–Marcellini Energies on `ℝ^{2×2}`

This package introduces the two-parameter physical-`O(2)`-invariant, divergence/curl-anisotropic
Dacorogna–Marcellini quartic family on `ℝ^{2×2}`,
`anisoDM α γ X = (1 / 4) Q_α(X) (Q_α(X) - 4 γ det X)` with
`Q_α(X) = (1 + α) (X₀₀ + X₁₁)² + (1 - α) (X₁₀ - X₀₁)² + (X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`,
and resolves its Morrey quasiconvexity equivalence ([Morrey 1952](https://doi.org/10.2140/pjm.1952.2.25)),
its non-polyconvex upper-boundary regime, and its separation along `0 < |α| < 1` from linear
matrix pullbacks of `SO(2) × SO(2)`-invariant rank-one convex quartics modulo polyconvex functions.

At `α = 0`, `anisoDM 0 γ` reduces to the classical `SO(2) × SO(2)`-invariant Dacorogna–Marcellini
energy `‖X‖_F² (‖X‖_F² - 2 γ det X)` settled in [Bruno and Pasqualotto (`arXiv:2608.06367`,
Theorem 1)](https://arxiv.org/abs/2608.06367) (see also [Agazzi, Bruno, Guerra, and Pasqualotto
(`arXiv:2609.28311`, Theorem 1 and Corollary 2)](https://arxiv.org/abs/2609.28311) for the
truncated-determinant and Burkholder integrands, and [Vu-Le (`vltanh/lean4-morrey`, Theorem A)](https://github.com/vltanh/lean4-morrey)
for two-sided rotation-invariant positively `p`-homogeneous integrands). For `α ≠ 0`, `anisoDM α γ`
breaks independent two-sided `SO(2) × SO(2)` invariance while preserving simultaneous planar `O(2)`
conjugation `X ↦ Q X Qᵀ`. Whereas [Bruno and Pasqualotto (`arXiv:2608.06367`, §2)](https://arxiv.org/abs/2608.06367)
evolve compactly supported perturbations under the heat equation on `ℝ²`, the quasiconvexity
sufficiency proof here adapts their heat-flow dissipation plus exact state-space two-form
calibration strategy to a periodic trigonometric-polynomial formulation on `[0, 1]²`, certified by
a 14-block exact integer Schmüdgen-type preordering SOS certificate.

## Headline Claims (`Statement.lean` and `Solution.lean`)

- `rankOneConvex_anisoDM_iff`, `quasiconvex_anisoDM_iff`, `quasiconvex_anisoDM_iff_rankOneConvex`:
  For all `|α| ≤ 1` and `γ ∈ ℝ`,
  `Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ) ↔ 3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0`.
- `quasiconvex_not_polyconvex_at_sharp_boundary`:
  For every `|α| < 1`, at the upper boundary `γ = sharpGammaPlus α`, `anisoDM α γ` is Morrey
  quasiconvex and rank-one convex yet not polyconvex.
- `not_in_biGL2_isotropic_plus_polyconvex_cone`:
  For every `|α| < 1` with `α ≠ 0`, `anisoDM α (sharpGammaPlus α)` cannot be written as a finite
  sum `∑ k, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k) + g X` of linear matrix pullbacks
  (`L k, R k ∈ ℝ^{2×2}`, singular or nonsingular) of rank-one convex `SO(2) × SO(2)`-invariant
  homogeneous quartics (using the three-coefficient representation
  `c₁ ‖X‖_F⁴ + c₂ ‖X‖_F² det X + c₃ (det X)²` established in
  [Bruno and Pasqualotto, Appendix A](https://arxiv.org/pdf/2608.06367#page=10)) plus a polyconvex
  function `g : ℝ^{2×2} → ℝ`.

## Module Structure

- `Statement.lean`: Definitions (`Quasiconvex`, `RankOneConvex`, `Polyconvex`, `anisoDM`,
  `sharpGammaPlus`, `isotropicQuartic`) and `Claim.* : Prop` specifications.
- `Solution.lean`: Public proofs of all `Claim.*` propositions.
- `Basic.lean`, `AlgebraicFoundations.lean`: Sign-flip duality, non-polyconvexity bound
  `not_polyconvex_anisoDM`, Radau quartic convexity criterion, and rank-one necessity.
- `QCImpRC.lean`: General continuous `Quasiconvex → RankOneConvex` proof on `ℝ^{2×2}`.
- `CertificateData.lean`, `SchmudgenCertificate.lean`: Kernel-checked 14-block preordering SOS
  certificate (`all14PSD_ok`, `identity660_ok`, verifying a scaled integer `L Lᵀ` contribution plus
  a symmetric diagonally dominant residual `M - scale • L Lᵀ`) and pointwise calibrated dissipation
  nonnegativity.
- `HeatFlow.lean`: Periodic cosine-power mollification and heat-flow monotonicity proof of
  `threshold_imp_quasiconvex_anisoDM`.
- `ConeSeparation.lean`: Positive-anisotropy sign reduction and trace-free critical-orbit rigidity
  proof of `not_in_biGL2_isotropic_plus_polyconvex_cone_proof`.
