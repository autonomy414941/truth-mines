# Symmetric Morrey Equivalence and `SQC \ PCS` Classification for `O(2)`-Invariant Homogeneous Quartic Strain Energies on `ℝ^{2×2}_Sym`

## Overview

This package formulates and resolves the planar symmetric (linearized-elasticity) Morrey equivalence
`SQC ↔ SRC`, the exact symmetric-polyconvexity (`SPC`) classification across all `(a, b, c) ∈ ℝ³`,
and the exact polyconvexity-at-symmetric-matrices (`PCS`) classification within `SQC` for the class
of `O(2)`-conjugation-invariant homogeneous quartic polynomials on `2 × 2` real symmetric matrices
`ℝ^{2×2}_Sym`. This settles the `O(2)`-invariant homogeneous quartic case of the general
two-dimensional symmetric Morrey question posed in
[Gammer (`arXiv:2611.35338`, Section 5.2)](https://arxiv.org/abs/2611.35338) (the general
inhomogeneous / non-`O(2)`-invariant 2D symmetric Morrey problem remains open).

In three dimensions (`ℝ^{3×3}_Sym`), symmetric rank-one convexity fails to imply symmetric
quasiconvexity: [Conti, Dolzmann, and Dondl (`arXiv:2610.31886`, Theorem 2.1)](https://arxiv.org/abs/2610.31886)
construct an explicit inhomogeneous quartic polynomial on `ℝ^{3×3}_Sym` that is `SRC` yet not `SQC`,
and [Gammer (`arXiv:2610.35216`, Theorem 1.4)](https://arxiv.org/abs/2610.35216) constructs a smooth
`C^∞` `SRC` function on `ℝ^{3×3}_Sym` with globally bounded Hessian that is not `SQC` via cutoff and
extension from a quartic polynomial seed on a three-dimensional subspace (`Lemma 5.1`; compare also
[Agazzi, Bruno, Guerra, and Pasqualotto (`arXiv:2608.12298`)](https://arxiv.org/abs/2608.12298)
for scalar-potential Hessian fields on `ℝ^{3×3}_Sym`). Moreover,
[Gammer (`arXiv:2610.35216`, Theorem 1.1)](https://arxiv.org/abs/2610.35216) separated symmetric
quasiconvexity (`SQC`) from polyconvexity at symmetric matrices (`PCS`) in dimensions `n ≥ 2` via
the implicit symmetric quasiconvex envelope of the squared distance to a three-point set. On
`ℝ^{2×2}_Sym`, [Guerra (`arXiv:2608.23388`, Theorem 1.1 and Corollary 1.3)](https://arxiv.org/abs/2608.23388)
established *Hessian quasiconvexity* (`HQC`, tested against scalar-potential Hessians `D² u` via
Morse theory) for a separating integrand `L` and for the `p`-homogeneous symmetric Burkholder
functional `B_p` (`1 < p < ∞`); as noted in
[Boussaid, Kreisbeck, and Schlömerkemper (`arXiv:1806.06434`, Remark 2.3(b))](https://arxiv.org/abs/1806.06434)
and [Gammer (`arXiv:2610.35216`, Section 2)](https://arxiv.org/abs/2610.35216), `HQC` is strictly
weaker than `SQC` (tested against symmetrized vector gradients `ε(φ)`).

For `O(2)`-invariant homogeneous quartic strain energies
`W_{a, b, c}(S) = a (Tr S)⁴ + b (Tr S)² det S + c (det S)²` on `ℝ^{2×2}_Sym`, their full-gradient
lifts `(W_{a, b, c} ∘ symPart)(X)` on `ℝ^{2×2}` vanish on skew rotations such as `rot90` while
taking non-zero values on `I₂` whenever `16 a + 4 b + c ≠ 0`, even though `‖rot90‖_F² = 2 = ‖I₂‖_F²`
and `det rot90 = 1 = det I₂`. Thus `W_{a, b, c} ∘ symPart` breaks two-sided `SO(2) × SO(2)`
invariance (`c₁ ‖X‖_F⁴ + c₂ ‖X‖_F² det X + c₃ (det X)²` in
[Bruno and Pasqualotto (`arXiv:2608.06367`)](https://arxiv.org/abs/2608.06367) and
[`vltanh/lean4-morrey`](https://github.com/vltanh/lean4-morrey)); likewise in `anisoDM α γ`, for
`α = 1` and `γ ≠ 0` the factor `Q_1(X) - 4 γ det X` varies with the skew part `ω = X₁₀ - X₀₁`
through `det X` (e.g. `anisoDM 1 γ (I₂ + s rot90) = 16 - 8 γ (1 + s²)`), while `anisoDM 1 0` is a
single nonnegative convex ray `(1 / 4) Q_1(X)²`. Along the extreme boundary arc
`E_t(S) = (3 t² / 8) (Tr S)⁴ - t (Tr S)² det S + (1 - t) (det S)²` (`t ∈ [1/3, 2/3]`, non-convex for
`1/3 < t < 2/3`), evolving periodic Jacobian perturbations under the vector heat equation `∂_t = Δ`
and calibrating by a four-parameter polynomial combination of periodic Jacobian null Lagrangians
yields a state-space form that is independent of the basepoint skew value `ω = X₁₀ - X₀₁` and
`SO(2)`-conjugation-invariant; on the rotated diagonal slice `shearOff X' = 0`, the curl-free jet
compatibility relations `D₁ 0 1 = D₂ 0 0` and `D₁ 1 1 = D₂ 1 0` (`IsCurlFreeJet`) combine the
curl-derivative contributions of null-Lagrangian pairs `8` and `10` with the symmetric-Hessian
dissipation so that the calibrated dissipation decouples into two positive Bernstein-polynomial SOS
blocks on `[1/3, 2/3]`.

## Headline Claims (`Statement.lean` and `Solution.lean`)

- `symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant`:
  For every `O(2)`-conjugation-invariant homogeneous degree-4 polynomial `W` on `ℝ^{2×2}_Sym`,
  `SymmetricQuasiconvex W ↔ SymmetricRankOneConvex W`.
- `symmetricRankOneConvex_symStrainQuartic_iff`, `symmetricQuasiconvex_symStrainQuartic_iff`:
  For all `a, b, c ∈ ℝ`, both `SymmetricRankOneConvex (symStrainQuartic a b c)` and
  `SymmetricQuasiconvex (symStrainQuartic a b c)` (equivalently `Quasiconvex (symStrainQuarticLift a b c)`)
  hold if and only if `SymStrainSRCRegion a b c`:
  `0 ≤ a ∧ b ≤ 0 ∧ 0 ≤ c ∧ 2 b + c ≤ 0 ∧ 3 b² ≤ 8 a (c - b) ∧ (b + 2 c ≤ 0 → b² - 8 b c - 2 c² ≤ 36 a c)`.
- `symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff`:
  For all `a, b, c ∈ ℝ`, `SymmetricPolyconvex (symStrainQuartic a b c)` (defined as Ball
  polyconvexity of `W ∘ symPart` following [Boussaid, Kreisbeck, and Schlömerkemper
  (`arXiv:1806.06434`, Definition 2.1 and Proposition 2.2)](https://arxiv.org/abs/1806.06434) and
  [Gammer (`arXiv:2610.35216`, Definition 2.2 and Lemma 2.3(ii))](https://arxiv.org/abs/2610.35216),
  and evaluating in closed semi-algebraic form the general 2D symmetric-polyconvexity criterion of
  [Boussaid et al. (`arXiv:1806.06434`, Theorem 4.1)](https://arxiv.org/abs/1806.06434) on `W_{a, b, c}`)
  holds if and only if `SymStrainSRCRegion a b c ∧ 0 ≤ 16 a + 4 b + c`; moreover, within `SQC`,
  `PolyconvexAtSym (symStrainQuartic a b c) ↔ 0 ≤ 16 a + 4 b + c`. In particular, every `(a, b, c)`
  in the relatively open subcone `SymStrainSRCRegion a b c ∧ 16 a + 4 b + c < 0` (which has nonempty
  interior in `ℝ³` and contains the extreme boundary arc `E_t` for `1/3 < t < 1/2`—for instance, the
  boundary witness `(a, b, c) = (3, -20, 30) = 50 · E_{2/5}` with `W(I₂) = -2 < 0` and the strict
  interior witness `(a, b, c) = (31, -200, 300)` with `W(I₂) = -4 < 0`) defines an explicit
  `O(2)`-invariant homogeneous quartic polynomial in `SQC \ PCS`.

## Module Structure

- `Statement.lean`: Definitions (`IsSymMat2`, `IsOrthogonalMat2`, `symPart`, `symGrad`,
  `symRankOne`, `SymmetricQuasiconvex`, `SymmetricRankOneConvex`, `SymmetricPolyconvex`,
  `PolyconvexAtSym`, `IsO2InvariantSymQuarticPoly`, `symStrainQuartic`, `symStrainQuarticLift`,
  `SymStrainSRCRegion`) and the four `Claim.* : Prop` targets.
- `Basic.lean`: Equivalences `SymmetricQuasiconvex W ↔ Quasiconvex (W ∘ symPart)` and
  `SymmetricRankOneConvex W ↔ RankOneConvex (W ∘ symPart)`, explicit `SO(2)` spectral
  diagonalization on `ℝ^{2×2}_Sym`, and the coordinate-free polynomial classification
  `exists_symStrainQuartic_of_isO2Invariant`.
- `HeatFlowCertificate.lean`: Exact Bernstein-basis SOS certificate `heatFlowDiagBlock_nonneg` for
  calibrated periodic heat-flow dissipation on `t ∈ [1/3, 2/3]` and weighted SOS decomposition
  (with six nonnegative polynomial groups) `polyconvex_extremeLift_subgradient_nonneg` for the
  polyconvexity supporting-hyperplane inequality on `t ∈ [1/2, 2/3]`.
- `HeatFlow.lean`: Shared `(A, B, C)` directional-derivative and continuity helpers, `SO(2)`
  equivariance and basepoint-skew independence of the calibrated dissipation of
  `extremeSymStrainQuarticLift t`, diagonal-slice decoupling under curl-free jet compatibility
  (`IsCurlFreeJet`), and application of the general periodic heat-flow bridge
  `quasiconvex_of_anisoNullPair_heatFlow` consolidated in `MorreyAnisotropicDM/HeatFlow.lean`.
- `AlgebraicClassification.lean`: Convex sub-cone `b + 2 c ≤ 0`, cone decomposition onto `(Tr X)⁴`
  and `E_t` (`t ∈ [1/3, 2/3]`), sharp symmetrized rank-one necessity (`SymmetricRankOneConvex →
  SymStrainSRCRegion`), `sSup` polyconvex envelope construction (`t ∈ [1/2, 2/3]`), and two-step
  symmetric `(S, det S)`-Jensen obstruction around `(I₂, 1)` when `16 a + 4 b + c < 0`.
- `Solution.lean`: Exports the four `public theorem`s matching `Claim.*` in 1-to-1 bijection.
