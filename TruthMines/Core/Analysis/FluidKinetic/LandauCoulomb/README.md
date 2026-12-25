# 3D Landau–Coulomb collision operator foundations

Machine-checked foundations for the 3D spatially homogeneous Landau–Coulomb collision operator
across the full physical potential range `γ ∈ [-3, 1]` (including true Coulomb interactions
`γ = -3`, moderately soft potentials `γ ∈ (-3, 0)`, Maxwell molecules `γ = 0`, and hard
potentials `γ ∈ (0, 1]`), building on `FluidKinetic/Maxwellian.lean`,
`FluidKinetic/HydrodynamicFields.lean`, and `Analysis/CompactTests.lean`.

## Modules

| Module | Contents |
| --- | --- |
| `Matrix.lean` | 3D Landau matrix `a_{ij}(z) = ‖z‖^γ (‖z‖² δ_{ij} - z_i z_j)`, symmetry, PSD, Lagrange/cross-product identities, orthogonal projection form, exact kernel `ℝ ∙ z` (`z ≠ 0`), trace `2 ‖z‖^(γ+2)`, homogeneity, `O(3)` invariance, exact Fréchet derivatives, divergence `∑_j ∂_j a_{ij}(z) = -2 ‖z‖^γ z_i`, drift divergence `∑_i ∂_i b_i(z) = -2 (γ + 3) ‖z‖^γ` (vanishing for Coulomb `γ = -3`), global `C¹` regularity for `γ ≥ 0`, and dyadic-shell local integrability for `γ ∈ [-3, 1]`. |
| `WeakOperator.lean` | Weak 3D Landau pairing `⟨Q_L^γ(f, f), φ⟩`, flux antisymmetry, equivalence with the logarithmic weak form and divergence-form pairing, exact conservation of mass, momentum, kinetic energy, and all affine-plus-quadratic collision invariants, plus Galilean (translation) and `O(3)` invariance. |
| `HTheorem.lean` | Non-negativity of the entropy dissipation density and functional `D_L^γ(f)` (in both `ℝ` and `ℝ≥0∞`), Landau's `H`-theorem `⟨Q_L^γ(f, f), log f⟩ = -D_L^γ(f) ≤ 0`, collinear-difference affine lemma, exact equilibrium characterization `D_L^γ(f) = 0 ↔ f = localMaxwellian f` for all `γ : ℝ` and integrable strictly positive `C¹` densities, and `landau_equilibrium_tfae`. |
| `Coercivity.lean` | Macroscopic functionals (`energy`, `entropy`, `weightedFisherInfo`, `fisherInfo`, `relativeFisherInfo`), explicit `C¹` cubic-Hermite radial cutoff and integration by parts via `CompactTests.IsC1TestOn.integral_mul_fderiv`, uniform entropy non-concentration on `B_R \ S`, cylinder and slab measure bounds in `ℝ³`, Desvillettes–Villani (2000, Part I, Prop. 4) anisotropic and isotropic matrix coercivity (`lintegral` and Bochner forms), weighted covariance eigenvalue lower bound, and weighted cross-component Cauchy–Schwarz helper. |
| `FisherCoercivity.lean` | Unconditional weighted Fisher-information coercivity for soft and Coulomb potentials `γ ∈ [-3, 0]` (`dv_fisher_coercivity_soft_coulomb`, no fourth-moment assumption), exact divergence-form expansion and coercivity for hard potentials `γ ∈ [0, 1]` (`landau_dissipation_eq_convolved_sub_drift`, `dv_fisher_coercivity_hard`), and the sharp zero-deficit relative Fisher-information bound for Maxwell molecules `γ = 0` (`relativeFisherInfo_eq_integral_log_ratio`, `dv_maxwell_fisher_coercivity`, Desvillettes–Villani 2000, Part II, Thm. 1). |
| `Witnesses.lean` | Concrete non-vacuous witnesses: standard Gaussian Maxwellian `stdGaussian` (`D_L^γ = 0`, `relativeFisherInfo = 0`, instantiating Prop. 4) and anisotropic Gaussian `anisoGaussian` (`0 < D_L^γ`, `0 < relativeFisherInfo`, `anisoGaussian ≠ localMaxwellian anisoGaussian`), verifying all hypotheses of `dv_fisher_coercivity_soft_coulomb` (including `γ = -3`), `dv_fisher_coercivity_hard` (`γ ∈ [0, 1]`), and `dv_maxwell_fisher_coercivity` (`γ = 0`). |

## Main theorems

* `landauMatrix_posSemidef`, `mem_ker_landauMatrix_iff`, `landauMatrix_trace_of_ne_zero`,
  `sum_partial_landauMatrix`, `sum_partial_landauDrift`, `sum_partial_landauDrift_coulomb`,
  `integrableOn_landauMatrix_entry_ball`, `integrableOn_landauDrift_coord_ball` (`Matrix.lean`).
* `landauWeakPairing_collisionInvariant`, `landauWeakPairing_const`, `landauWeakPairing_coord`,
  `landauWeakPairing_norm_sq`, `landauWeakPairing_eq_neg_integral_flux`,
  `landauWeakPairing_translate`, `landauWeakPairing_linearIsometryEquiv` (`WeakOperator.lean`).
* `landau_h_theorem`, `landauEntropyDissipationENN_eq_zero_iff`,
  `landauEntropyDissipation_eq_zero_iff`, `landau_equilibrium_tfae` (`HTheorem.lean`).
* `dv_matrix_coercivity_anisotropic_lintegral`, `dv_matrix_coercivity_isotropic_lintegral`,
  `dv_matrix_coercivity_anisotropic`, `dv_matrix_coercivity_isotropic`,
  `covMatrix_eigenvalue_ge` (`Coercivity.lean`).
* `dv_fisher_coercivity_soft_coulomb`, `landau_dissipation_eq_convolved_sub_drift`,
  `dv_fisher_coercivity_hard`, `relativeFisherInfo_eq_integral_log_ratio`,
  `dv_maxwell_fisher_coercivity` (`FisherCoercivity.lean`).
* `landauEntropyDissipation_stdGaussian`, `stdGaussian_coercivity_witness`,
  `landauEntropyDissipation_anisoGaussian_pos`, `anisoGaussian_coulomb_witness`,
  `anisoGaussian_soft_coulomb_witness`, `anisoGaussian_hard_witness`,
  `anisoGaussian_maxwell_witness` (`Witnesses.lean`).

## Scope and hypotheses

* **Matrix coercivity (`dv_matrix_coercivity_*`)** requires only `f ≥ 0`, integrability of `f`,
  `‖v‖² f`, and `f log f`, positive mass lower bound `M₀ ≤ mass f`, energy upper bound
  `energy f ≤ E₀`, and entropy upper bound `entropy f ≤ H₀`; no smoothness or strict positivity is
  assumed.
* **Equilibrium characterization (`landau_equilibrium_tfae`)** and **Fisher coercivity** are proved
  for strictly positive `C¹` densities on `ℝ³` with explicit integrability assumptions on the
  involved moments, Fisher information, and dissipation density. Extending these statements to weak
  `H¹` / nonnegative distributional solutions via regularization is outside the scope of this
  foundation directory.
* **Soft and Coulomb Fisher bound (`dv_fisher_coercivity_soft_coulomb`)** uses the bounded smooth
  weight `η(w) = (1 + ‖w‖²)^(-3/2)` and the inequality `‖v - w‖^γ ≥ 2^(γ/2) ω(v) η(w)`, avoiding
  any fourth-moment assumption or diagonal singularity cut-off. Note that this controls the
  weighted Fisher information `∫ (1 + ‖v‖²)^(γ/2) ‖∇f‖² / f dv` with explicit `(M₀, M₁, E₀, H₀, γ)`
  constants (Proposition 4 / weighted `H¹` coercivity), rather than Desvillettes's (2015) sharp
  zero-deficit Coulomb `L^3_{-3}` estimate with relative entropy deficit.
* All theorems are proved unconditionally using only the standard Lean kernel axioms
  `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

## References

* L. D. Landau, *Die kinetische Gleichung für den Fall Coulombscher Wechselwirkung*,
  Phys. Z. Sowjetunion 10 (1936), 154–164.
* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard
  potentials, Part I: Existence, uniqueness and smoothness*, Comm. Partial Differential Equations
  25 (2000), 179–259.
* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard
  potentials, Part II: H-theorem and applications*, Comm. Partial Differential Equations
  25 (2000), 261–298.
* C. Villani, *A review of mathematical topics in collisional kinetic theory*, in Handbook of
  Mathematical Fluid Dynamics, Vol. I, North-Holland, 2002.
* L. Desvillettes, *Entropy dissipation estimates for the Landau equation in the Coulomb case and
  applications*, J. Funct. Anal. 269 (2015), 1359–1403.
