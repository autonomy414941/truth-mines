# Planar Quasiconvex Quartic Energies (`ℝ^{2×2}` and `ℝ^{2×2}_Sym`)

Unified Lean 4 formalization of planar Morrey quasiconvexity equivalences, calibrated periodic
heat-flow dissipation certificates, and polyconvexity cone separations for two physical-`O(2)`-invariant
homogeneous quartic families in two spatial dimensions:

1. **Divergence/Curl-Anisotropic Dacorogna–Marcellini Energies on `ℝ^{2×2}`** (`anisoDM α γ`):
   - For all `|α| ≤ 1` and `γ ∈ ℝ`,
     `Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ) ↔ 3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0`,
     recovering the classical `SO(2) × SO(2)`-invariant Dacorogna–Marcellini theorem of Bruno and
     Pasqualotto (`arXiv:2608.06367v1`, Theorem 1) at `α = 0`.
   - For every `|α| < 1`, the upper boundary `γ = sharpGammaPlus α` is Morrey quasiconvex and
     rank-one convex yet not polyconvex.
   - For every `0 < |α| < 1`, `anisoDM α (sharpGammaPlus α)` lies strictly outside the cone generated
     by finite sums of linear matrix pullbacks `X ↦ L_k X R_k` of rank-one convex
     `SO(2) × SO(2)`-invariant homogeneous quartics plus polyconvex functions.
2. **`O(2)`-Invariant Homogeneous Quartic Strain Energies on `ℝ^{2×2}_Sym`** (`symStrainQuartic a b c`):
   - Coordinate-free planar symmetric Morrey equivalence
     `SymmetricQuasiconvex W ↔ SymmetricRankOneConvex W` for every `O(2)`-conjugation-invariant
     homogeneous degree-4 polynomial `W` on `ℝ^{2×2}_Sym`, settling the `O(2)`-invariant homogeneous
     quartic case of Gammer (`arXiv:2611.35338v1`, Section 5.2).
   - Closed-form semi-algebraic characterization `SymStrainSRCRegion a b c` of both `SRC` and `SQC`
     across all `(a, b, c) ∈ ℝ³`.
   - Closed-form semi-algebraic characterizations of symmetric polyconvexity (`SPC`,
     Boussaid–Kreisbeck–Schlömerkemper 2019) across all `(a, b, c) ∈ ℝ³` and of polyconvexity at
     symmetric matrices (`PCS`, Gammer `arXiv:2610.35216v1`) within `SQC` via `0 ≤ 16 a + 4 b + c`,
     exhibiting the nonempty-interior cone `SymStrainSRCRegion a b c ∧ 16 a + 4 b + c < 0` in
     `SQC \ PCS`.

## Modules and Public Declarations

| Declaration(s) | Module | Summary |
| --- | --- | --- |
| `Mat2`, `unitSquare`, `jac`, `rankOne`, `Quasiconvex`, `RankOneConvex`, `Polyconvex`, `divTrace`, `curlSkew`, `shearNormSq`, `frobNormSq`, `anisoQuad`, `anisoDM`, `sharpGammaPlus`, `isotropicQuartic`, `IsSymMat2`, `IsOrthogonalMat2`, `symPart`, `symGrad`, `symRankOne`, `SymmetricQuasiconvex`, `SymmetricRankOneConvex`, `SymmetricPolyconvex`, `PolyconvexAtSym`, `IsO2InvariantSymQuarticPoly`, `symStrainQuartic`, `symStrainQuarticLift`, `SymStrainSRCRegion` | `Statement` | Public matrix-calculus, convexity, anisotropic Dacorogna–Marcellini, and linearized-elasticity strain definitions. |
| `Claim.rankOneConvex_anisoDM_iff`, `Claim.quasiconvex_anisoDM_iff`, `Claim.quasiconvex_anisoDM_iff_rankOneConvex`, `Claim.quasiconvex_not_polyconvex_at_sharp_boundary`, `Claim.not_in_biGL2_isotropic_plus_polyconvex_cone` (and matching theorems) | `Statement`, `Theorem` (`Proof/CertificateData`, `Proof/Anisotropic`) | Sharp `QC ↔ RC` threshold, 14-block preordering SOS periodic heat-flow proof, boundary non-polyconvexity, and `GL(2)` pullback cone separation for `anisoDM α γ`. |
| `Claim.symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant`, `Claim.symmetricRankOneConvex_symStrainQuartic_iff`, `Claim.symmetricQuasiconvex_symStrainQuartic_iff`, `Claim.symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff` (and matching theorems) | `Statement`, `Theorem` (`Proof/Anisotropic`, `Proof/Symmetric`) | Planar symmetric Morrey equivalence `SQC ↔ SRC` on `ℝ^{2×2}_Sym`, Bernstein-basis heat-flow proof on the extreme arc `E_t`, and closed-form `SPC` / `PCS` classifications. |

## References

- C. B. Morrey Jr., *Quasi-convexity and the lower semicontinuity of multiple integrals*, Pacific J.
  Math. 2 (1952), 25–53 (`doi:10.2140/pjm.1952.2.25`).
- O. Boussaid, C. Kreisbeck, and A. Schlömerkemper, *Characterizations of symmetric polyconvexity*,
  Arch. Ration. Mech. Anal. 234 (2019), 417–451 (`doi:10.1007/s00205-019-01395-4`,
  `arXiv:1806.06434v1`).
- G. Bruno and F. Pasqualotto, *Quasiconvexity for the Dacorogna–Marcellini Energy*
  (`arXiv:2608.06367v1`), Theorems 1–2 and Appendix A.
- F. Gammer, *On the symmetric Morrey problem in three dimensions* (`arXiv:2610.35216v1`),
  Theorems 1.1 and 1.4.
- F. Gammer, *Sum-of-squares rank-one convexity: a semidefinite approach to Morrey's problem*
  (`arXiv:2611.35338v1`), Section 5.2.
