# Symmetric Morrey Equivalence and `SQC \ PCS` Classification for `O(2)`-Invariant Homogeneous Quartic Strain Energies on `ℝ^{2×2}_Sym`

## Overview

This package formulates and resolves the planar symmetric (linearized-elasticity) Morrey equivalence
`SQC ↔ SRC` together with the exact symmetric-polyconvexity (`SPC`) and polyconvexity-at-symmetric-
matrices (`PCS`) classification across the entire class of `O(2)`-conjugation-invariant homogeneous
quartic polynomials on `2 × 2` real symmetric matrices `ℝ^{2×2}_Sym`. This settles the
`O(2)`-invariant homogeneous quartic case of the general two-dimensional symmetric Morrey question
noted in [Gammer (`arXiv:2611.35338`, Section 5.2)](https://arxiv.org/abs/2611.35338) (the general
inhomogeneous / non-`O(2)`-invariant 2D symmetric Morrey problem remains open).

In three dimensions (`ℝ^{3×3}_Sym`), symmetric rank-one convexity fails to imply symmetric
quasiconvexity for inhomogeneous quartic integrands; see
[Conti, Dolzmann, and Dondl (`arXiv:2610.31886`)](https://arxiv.org/abs/2610.31886) and
[Gammer (`arXiv:2610.35216`, Theorem 1.4 and Lemma 5.1)](https://arxiv.org/abs/2610.35216) (compare
also [Agazzi, Bruno, Guerra, and Pasqualotto (`arXiv:2608.12298`)](https://arxiv.org/abs/2608.12298)
for scalar-potential Hessian fields on `ℝ^{3×3}_Sym`). Moreover,
[Gammer (`arXiv:2610.35216`, Theorem 1.1)](https://arxiv.org/abs/2610.35216) separated symmetric
quasiconvexity (`SQC`) from polyconvexity at symmetric matrices (`PCS`) in dimensions `n ≥ 2` via
the implicit symmetric quasiconvex envelope of the squared distance to a three-point set, while
[Guerra (`arXiv:2608.23388`, Theorem 1)](https://arxiv.org/abs/2608.23388) resolved symmetric
quasiconvexity of the 1-homogeneous planar Burkholder functional `(p/2 |Tr A| - |A|) |A|^{p-1}` via
Saint-Venant compatibility (`curl curl e(u) = 0`) and harmonic test fields.

For `O(2)`-invariant homogeneous quartic strain energies
`W_{a, b, c}(S) = a (Tr S)⁴ + b (Tr S)² det S + c (det S)²` on `ℝ^{2×2}_Sym`, their full-gradient
lifts `(W_{a, b, c} ∘ symPart)(X)` on `ℝ^{2×2}` vanish on skew rotations such as `rot90` while
taking non-zero values on `I₂` whenever `16 a + 4 b + c ≠ 0`, even though `‖rot90‖_F² = 2 = ‖I₂‖_F²`
and `det rot90 = 1 = det I₂`. Thus `W_{a, b, c} ∘ symPart` breaks two-sided `SO(2) × SO(2)`
invariance (`c₁ ‖X‖_F⁴ + c₂ ‖X‖_F² det X + c₃ (det X)²` in
[Bruno and Pasqualotto (`arXiv:2608.06367`)](https://arxiv.org/abs/2608.06367) and
[`vltanh/lean4-morrey`](https://github.com/vltanh/lean4-morrey)) and also depends degenerately on
the curl/skew coordinate `ω = X₁₀ - X₀₁` (outside `anisoDM α γ` with `|α| < 1`). Along the extreme
boundary arc `E_t(S) = (3 t² / 8) (Tr S)⁴ - t (Tr S)² det S + (1 - t) (det S)²` (`t ∈ [1/3, 2/3]`),
evolving periodic Jacobian perturbations under the vector heat equation `∂_t = Δ` and calibrating by
a four-parameter polynomial combination of periodic Jacobian null Lagrangians cancels all
skew-spin terms `(∂₁ ω, ∂₂ ω)` identically and decouples into positive Bernstein-polynomial sums of
squares on `[1/3, 2/3]`.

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
  (`arXiv:1806.06434`, Definition 1.1 and Theorem 4.1)](https://arxiv.org/abs/1806.06434) and
  [Gammer (`arXiv:2610.35216`, Definition 2.2 and Lemma 2.3)](https://arxiv.org/abs/2610.35216))
  holds if and only if `SymStrainSRCRegion a b c ∧ 0 ≤ 16 a + 4 b + c`; moreover, within `SQC`,
  `PolyconvexAtSym (symStrainQuartic a b c) ↔ 0 ≤ 16 a + 4 b + c`. In particular, every `(a, b, c)`
  in the open cone `SymStrainSRCRegion a b c ∧ 16 a + 4 b + c < 0` (corresponding on the extreme arc
  `E_t` to `1/3 < t < 1/2`, e.g. `(a, b, c) = (1/4, -1, 1)` where `W(I₂) = -3 < 0`) is an explicit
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
  calibrated periodic heat-flow dissipation on `t ∈ [1/3, 2/3]` and 6-square polyconvexity
  subgradient identity `polyconvex_extremeLift_subgradient_nonneg` on `t ∈ [1/2, 2/3]`.
- `HeatFlow.lean`: `SO(2)` equivariance of `extremeSymStrainQuarticLift t`, exact cancellation of
  skew-gradient terms `(∂₁ ω, ∂₂ ω)`, diagonal-slice reduction, and application of the general
  periodic heat-flow bridge `quasiconvex_of_anisoNullPair_heatFlow` consolidated in
  `MorreyAnisotropicDM/HeatFlow.lean`.
- `AlgebraicClassification.lean`: Convex sub-cone `b + 2 c ≤ 0`, cone decomposition onto `(Tr X)⁴`
  and `E_t` (`t ∈ [1/3, 2/3]`), sharp symmetrized rank-one necessity (`SymmetricRankOneConvex →
  SymStrainSRCRegion`), `sSup` polyconvex envelope construction (`t ∈ [1/2, 2/3]`), and two-step
  symmetric `(S, det S)`-Jensen obstruction around `(I₂, 1)` when `16 a + 4 b + c < 0`.
- `Solution.lean`: Exports the four `public theorem`s matching `Claim.*` in 1-to-1 bijection.
