# ParshinBmySlopesAndWedgeDeterminants

Pure-kernel Lean 4 analysis of the local nodal Arakelov slope invariants
(`Parshin.SchemeSetting.rho`, `nu`, `tau`, `BoundsWith`) and the **free-`𝓞 E`-lattice /
fixed-measure-space** algebraic and archimedean determinant identities motivated by
`wedgeIndex`, `wedgeNorm`, and `detDegree` in Levent Alpöge's December 2026
`BogomolovMiyaokaYau.lean` release (lines 167–299).

## Modules

- `ParshinNodalSlopeEnvelope.lean`:
  1. **Hodge-index variational characterization (`bmyRho_isLeast_quadratic`,
     `bmyRho_concaveOn_Ici`, `bmyRho_subadditive`, `bmyRho_lipschitz_nonneg`)**: proves that
     `bmyRho g s = if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1)^2 / (3 * s)` is the exact
     minimum (`IsLeast`) of `(2g - 2)(1 - y) + 3 s y^2` over `y ∈ [0, 1]`, yielding concavity,
     subadditivity, monotonicity, and `3`-Lipschitz continuity on `[0, ∞)`.
  2. **Capped comparison for `ℕ∞`/`sInf` local-model infima `nu`/`tau` and `BoundsWith` reduction
     (`bmyLocalNu_and_tau_of_isEmpty`, `bmyLocalTau_nonneg_and_le_cap`,
     `bmy_tau_infima_imply_nu_bounds`, `bmy_curried_tau_infima_imply_nu_bounds`,
     `bmyRho_nodeReciprocalSum_lt_min`)**: proves `bmyRho g s < 2g - 2` and
     `((2g + 1) / (g - 1)) * bmyRho g s < 4g + 2` for `g ≥ 2`, strict sharpening over
     `min(2g - 2, 3 ν)` for thick or high-multiplicity nodal fibres, the capped infimum inequality
     `0 ≤ bmyLocalTau ≤ ((min ((2g - 2 : ℕ) : ℕ∞) (3 * bmyLocalNu)).toNat : ℝ) ≤ 2g - 2` across
     all local-model families (including empty model families where `nu = ⊤` and `tau = 2g - 2`),
     and the derivation of the two coarse `nu` bounds of `BogomolovMiyaokaYau.BoundsWith` from the
     two refined `tau` bounds with the **same** additive constant `A` (`∑ᶠ` sums).
  3. **Low-genus `(g ≤ 1)` degeneracy (`bmyRho_genus_one_eq_zero`,
     `bmyRho_genus_zero_eq_and_lt_neg_two`)**: proves `bmyRho 1 s = 0` identically for `s ≥ 0` and
     `bmyRho 0 s = -2 - 1 / (3 s) < -2` for `s > 0`.
- `SlWedgeQuasiNormAndLatticeIndex.lean` (strictly scoped to **free `𝓞 E`-lattices** with an
  explicit global `𝓞 E`-basis `b : Module.Basis (Fin n) (𝓞 E) M` and a **fixed measure space**
  `(Ω, μ σ)` corresponding to a fixed coordinate):
  1. **Free-lattice exterior-power `alpogeWedgeIndex` = lattice quotient cardinality over `𝓞 E`
     (`alpogeWedgeIndex_eq_natCard_quotient_det`,
     `alpogeWedgeIndex_ringOfIntegers_eq_lattice_quotient_card`)**: for every number field `E`,
     free `𝓞 E`-module `(M, b)`, and `𝓞 E`-linearly independent `ξ : Fin n → M`, proves
     `alpogeWedgeIndex (𝓞 E) ξ ≠ 0`,
     `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))`, and
     `(alpogeWedgeIndex (𝓞 E) ξ : ℝ) = ∏ σ : E →+* ℂ, ‖σ (b.det ξ)‖`.
  2. **Complex Hadamard determinant inequality & conditional $L^{2/m}$ quasi-norm lower bound
     (`complex_hadamard_det_sq_le`, `bmyAbstractWedgeNorm_ge_of_euclidean_lower_bound`)**: proves
     `‖A.det‖^2 ≤ ∏_i ∑_j ‖A_{i,j}‖^2` on `M_n(ℂ)`, implying `(δ₀ : ℝ≥0∞)^n ≤ bmyAbstractWedgeNorm μ 1 m s`
     across all `m ≥ 1` (including `m ≥ 3`, `2 / m < 1`) whenever `s` satisfies a Euclidean lower
     bound `(bmyAbstractIntegral μ 1 m s c)^{m/2} ≥ δ₀ ‖c‖₂` on a fixed measure space `(Ω, μ)`.
  3. **Fixed-measure scaling, $\mathrm{SL}_n(\mathbb{C})$ determinant covariance, and free-lattice
     rational-frame (`\mathrm{GL}_n(E)`) `bmyAbstractDetDegree` invariance
     (`bmyAbstractWedgeNorm_scale`, `bmyAbstractWedgeNorm_matrix_transform`,
     `freeLatticeTransitionMatrix_coord_and_det`, `bmyAbstractDetDegree_free_lattice_frames`,
     `bmyAbstractDetDegree_frame_change`)**: for any two `𝓞 E`-linearly independent tuples
     `ξ, ξ' : Fin n → M` in a free `𝓞 E`-lattice `(M, b)` (related over `E` by
     `freeLatticeTransitionMatrix E b ξ ξ' ∈ GL_n(E)`, requiring no integral change matrix) and
     assumed positive finite `bmyAbstractWedgeNorm (μ σ) 1 m (s σ)` on a fixed measure space
     `(Ω, μ σ)` (fixed coordinate), proves
     `bmyAbstractDetDegree E μ m 1 ξ' s' = bmyAbstractDetDegree E μ m a ξ s + [E : ℚ] * (n * m / 2 * Real.log a)`.
     (Non-free projective `IsFrame` modules over `h_E > 1`, unconditional scheme-theoretic
     finiteness/positivity of `BogomolovMiyaokaYau.wedgeNorm`, and coordinate changes `t → t'` are
     outside the scope of these theorems.)
- `Questions.lean`: registers the three settled theorems and the non-free Steinitz projective
  `𝓞 E`-lattice open frontier question (`ProjectiveDedekindWedgeIndexQuotientIdentity`).
