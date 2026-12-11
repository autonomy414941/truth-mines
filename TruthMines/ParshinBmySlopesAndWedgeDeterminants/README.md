# ParshinBmySlopesAndWedgeDeterminants

Pure-kernel Lean 4 analysis of the local nodal Arakelov slope invariants
(`Parshin.SchemeSetting.rho`, `nu`, `tau`, `BoundsWith`) and global pluricanonical exterior-power /
$\mathrm{SL}_n(\mathbb{C})$ $L^{2/m}$ determinant degree architecture (`wedgeIndex`, `wedgeNorm`,
`detDegree`, `DegreeIdentities`) in Levent Alpöge's December 2026 `BogomolovMiyaokaYau.lean`
release (lines 167–299).

## Modules

- `ParshinNodalSlopeEnvelope.lean`:
  1. **Hodge-index variational characterization (`bmyRho_isLeast_quadratic`,
     `bmyRho_concaveOn_Ici`, `bmyRho_subadditive`, `bmyRho_lipschitz_nonneg`)**: proves that
     `bmyRho g s = if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1)^2 / (3 * s)` is the exact
     minimum (`IsLeast`) of `(2g - 2)(1 - y) + 3 s y^2` over `y ∈ [0, 1]`, yielding concavity,
     subadditivity, monotonicity, and `3`-Lipschitz continuity on `[0, ∞)`.
  2. **Strict `(g ≥ 2)` ceiling and `tau → nu` dominance reduction in `BoundsWith`
     (`bmyRho_lt_two_mul_genus_sub_two`, `bmyRho_nodeReciprocalSum_lt_min`,
     `bmy_tau_bounds_imply_nu_bounds`)**: proves `bmyRho g s < 2g - 2` and
     `((2g + 1) / (g - 1)) * bmyRho g s < 4g + 2` for `g ≥ 2`, strict sharpening over
     `min(2g - 2, 3 ν)` for thick or high-multiplicity nodal fibres, and non-weakening implication
     from Clauses 3 & 4 (`tau`) to Clauses 1 & 2 (`nu`) of `BogomolovMiyaokaYau.BoundsWith`.
  3. **Low-genus `(g ≤ 1)` degeneracy (`bmyRho_genus_one_eq_zero`,
     `bmyRho_genus_zero_eq_and_lt_neg_two`)**: proves `bmyRho 1 s = 0` identically for `s ≥ 0` and
     `bmyRho 0 s = -2 - 1 / (3 s) < -2` for `s > 0`.
- `SlWedgeQuasiNormAndLatticeIndex.lean`:
  1. **Exterior-power `alpogeWedgeIndex` = lattice quotient cardinality over `𝓞 E`
     (`alpogeWedgeIndex_eq_natCard_quotient_det`,
     `alpogeWedgeIndex_ringOfIntegers_eq_lattice_quotient_card`)**: proves
     `alpogeWedgeIndex (𝓞 E) ξ ≠ 0`,
     `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))`, and
     `(alpogeWedgeIndex (𝓞 E) ξ : ℝ) = ∏ σ : E →+* ℂ, ‖σ (b.det ξ)‖` over arbitrary number fields.
  2. **Complex Hadamard determinant inequality & $L^{2/m}$ quasi-norm positivity
     (`complex_hadamard_det_sq_le`, `bmyAbstractWedgeNorm_ge_of_euclidean_lower_bound`)**: proves
     `‖A.det‖^2 ≤ ∏_i ∑_j ‖A_{i,j}‖^2` on `M_n(ℂ)` and `(δ₀ : ℝ≥0∞)^n ≤ bmyAbstractWedgeNorm μ 1 m s`
     across all `m ≥ 1` (including `m ≥ 3` where `2 / m < 1`).
  3. **Measure-scaling law, $\mathrm{SL}_n(\mathbb{C})$ determinant covariance, and `detDegree`
     frame invariance (`bmyAbstractWedgeNorm_scale`, `bmyAbstractWedgeNorm_matrix_transform`,
     `bmyAbstractDetDegree_frame_change`)**: proves
     `bmyAbstractDetDegree E μ m 1 ξ' s' = bmyAbstractDetDegree E μ m a ξ s + [E : ℚ] * (n * m / 2 * Real.log a)`.
- `Questions.lean`: registers three settled theorems and the non-free Steinitz projective
  `𝓞 E`-lattice open frontier question (`ProjectiveDedekindWedgeIndexQuotientIdentity`).
