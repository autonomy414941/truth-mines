import TruthMines.Frontier
import TruthMines.AngularGaussianModes.SphereExtrema

/-!
# Named Question and Frontier for the ESAG Modes and Stationary Sets Classification

This module bundles and registers the end-to-end Lean 4 formalization of the main theorem and
supercritical refutation of Paine–Preston–Tsagris–Wood (2018) Proposition 1(ii) from
`experiments/angular-gaussian-modes/README.md`:

* `AngularGaussianModesClassification`:
  For every dimension `d ≥ 2`, positive mean norm `α > 0`, unit mean axis `e ∈ S^{d-1}`, and
  symmetric positive definite covariance matrix `V` satisfying `V e = e` and `det V = 1`
  (`IsESAGParams α e V`), with the true radial-integral ESAG density `esagDensity α e V` and
  true radial-moment critical thresholds `criticalThreshold d (±α) = H_d(±α)`:
  - **(a) Threshold ordering** (`criticalThreshold_bounds`):
    `0 < H_d(-α) < 1 < H_d(α)`.
  - **(b) Global unimodality / no spurious local extrema** (`isMaxOn_of_isLocalMaxOn`,
    `isMinOn_of_isLocalMinOn`):
    every local maximum of `esagDensity α e V` on `unitSphere d` is a global maximum, and every
    local minimum of `esagDensity α e V` on `unitSphere d` is a global minimum.
  - **(c) Complete classification of maximizer and minimizer sets**
    (`maximizers_eq_northPole_iff`, `maximizers_eq_latitudeSphere_of_gt`,
    `minimizers_eq_southPole_iff`, `minimizers_eq_latitudeSphere_of_lt`):
    * the set of global maximizers equals `{e}` iff `ρ_max ≤ H_d(α)`, and whenever `ρ_max > H_d(α)`
      equals a unique northern latitude sphere `latitudeSphere V e ρ_max t` (`t ∈ (0, 1)`);
    * the set of global minimizers equals `{-e}` iff `ρ_min ≥ H_d(-α)`, and whenever
      `ρ_min < H_d(-α)` equals a unique southern latitude sphere `latitudeSphere V e ρ_min t`
      (`t ∈ (-1, 0)`).
  - **(d) Unconditional non-minimality at `e` and full supercritical saddle refutation**
    (`northPole_not_isLocalMinOn`, `northPole_saddle_of_supercritical`):
    the north pole `e` is never a local minimum on `unitSphere d` under `det V = 1`, and throughout
    the supercritical regime `ρ_max > H_d(α)` it is a saddle point — neither a local minimum nor a
    local maximum — with both strictly higher and strictly lower points on `unitSphere d`
    arbitrarily close to `e`, refuting Paine–Preston–Tsagris–Wood (2018) Proposition 1(ii).

Scope note:
- Formalizes the full `α > 0`, `det V = 1` theorem (parts (a)–(d)) in every dimension `d ≥ 2`,
  including both equality boundary cases `ρ_max = H_d(α)` and `ρ_min = H_d(-α)` and the dual
  supercritical southern saddle (`southPole_saddle_of_supercritical`).
- The zero-mean (`μ = 0`) remark, intrinsic Riemannian Hessian inertia counts `(n_< + 1, n_>, m - 1)`
  / `(n_<, n_> + 1, m - 1)`, explicit fourth-order expansion at equality, non-unit-determinant
  example `V = diag(4, 4, 1)`, and concrete numerical examples `V_3, V_4` from
  `experiments/angular-gaussian-modes/README.md` are not formalized separately here; all local and
  global extremality conclusions (including the equality cases) are proved directly via exact
  meridian monotonicity and explicit continuous curves on `S^{d-1}`.
-/

namespace TruthMines.AngularGaussianModes

/-- Complete bundled statement of the ESAG threshold ordering, global unimodality, complete
classification of all local and global extrema on `S^{d-1}`, and full supercritical saddle
refutation of Paine–Preston–Tsagris–Wood (2018) Proposition 1(ii). -/
def AngularGaussianModesClassificationStatement : Prop :=
  ∀ (d : ℕ) (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ),
    IsESAGParams α e V →
      -- (a) Critical threshold ordering: 0 < H_d(-α) < 1 < H_d(α)
      (0 < criticalThreshold d (-α) ∧
        criticalThreshold d (-α) < 1 ∧
        1 < criticalThreshold d α) ∧
      -- (b) Every local maximum is global, and every local minimum is global
      ((∀ y ∈ unitSphere d,
          IsLocalMaxOn (esagDensity α e V) (unitSphere d) y →
            IsMaxOn (esagDensity α e V) (unitSphere d) y) ∧
        (∀ y ∈ unitSphere d,
          IsLocalMinOn (esagDensity α e V) (unitSphere d) y →
            IsMinOn (esagDensity α e V) (unitSphere d) y)) ∧
      -- (c) Complete classification of maximizer and minimizer sets
      (({y ∈ unitSphere d | IsMaxOn (esagDensity α e V) (unitSphere d) y} = {e} ↔
          maxTransverseEigval V e ≤ criticalThreshold d α) ∧
        (criticalThreshold d α < maxTransverseEigval V e →
          ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
            {y ∈ unitSphere d | IsMaxOn (esagDensity α e V) (unitSphere d) y} =
              latitudeSphere V e (maxTransverseEigval V e) t) ∧
        ({y ∈ unitSphere d | IsMinOn (esagDensity α e V) (unitSphere d) y} = {-e} ↔
          criticalThreshold d (-α) ≤ minTransverseEigval V e) ∧
        (minTransverseEigval V e < criticalThreshold d (-α) →
          ∃! t : ℝ, t ∈ Set.Ioo (-1 : ℝ) 0 ∧
            {y ∈ unitSphere d | IsMinOn (esagDensity α e V) (unitSphere d) y} =
              latitudeSphere V e (minTransverseEigval V e) t)) ∧
      -- (d) Unconditional non-minimality at e and full supercritical saddle refutation
      (¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) e ∧
        (criticalThreshold d α < maxTransverseEigval V e →
          ¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) e ∧
          ¬ IsLocalMaxOn (esagDensity α e V) (unitSphere d) e ∧
          ∀ ε > 0,
            (∃ y₁ ∈ unitSphere d, dist y₁ e < ε ∧ esagDensity α e V e < esagDensity α e V y₁) ∧
            (∃ y₂ ∈ unitSphere d, dist y₂ e < ε ∧ esagDensity α e V y₂ < esagDensity α e V e)))

/-- Complete proof of `AngularGaussianModesClassificationStatement`. -/
theorem angularGaussianModes_classification :
    AngularGaussianModesClassificationStatement := by
  intro d α e V hp
  exact ⟨criticalThreshold_bounds hp.dim_ge_two hp.alpha_pos,
    ⟨isMaxOn_of_isLocalMaxOn hp, isMinOn_of_isLocalMinOn hp⟩,
    ⟨maximizers_eq_northPole_iff hp,
      maximizers_eq_latitudeSphere_of_gt hp,
      minimizers_eq_southPole_iff hp,
      minimizers_eq_latitudeSphere_of_lt hp⟩,
    ⟨(northPole_not_isLocalMinOn hp).1, northPole_saddle_of_supercritical hp⟩⟩

/-! ## Settled questions -/

/-- **Modes and Extrema Classification of the Elliptically Symmetric Angular Gaussian (ESAG)
Distribution and Supercritical Refutation of Paine–Preston–Tsagris–Wood (2018) Proposition 1(ii)**:
for every dimension `d ≥ 2`, `α > 0`, unit axis `e`, and symmetric positive definite covariance
`V` with `V e = e` and `det V = 1`, the critical thresholds satisfy `0 < H_d(-α) < 1 < H_d(α)`;
every local maximum (resp. minimum) of the ESAG surface density on `S^{d-1}` is global; the
maximizers are `{e}` iff `ρ_max ≤ H_d(α)` and otherwise a unique northern latitude sphere over the
top transverse eigenspace; the minimizers are `{-e}` iff `ρ_min ≥ H_d(-α)` and otherwise a unique
southern latitude sphere over the bottom transverse eigenspace; and `e` is never a local minimum,
becoming a saddle point throughout the entire supercritical regime `ρ_max > H_d(α)`.
Settled by `angularGaussianModes_classification`. -/
@[open_question, search_keys "angular Gaussian" "ESAG" "elliptically symmetric angular Gaussian" "Paine Preston Tsagris Wood" "unimodality" "directional statistics" "spherical modes"]
def AngularGaussianModesClassification : Prop :=
  AngularGaussianModesClassificationStatement

/-- Proof of `AngularGaussianModesClassification` from `angularGaussianModes_classification`. -/
theorem angularGaussianModesClassification_proved :
    AngularGaussianModesClassification :=
  angularGaussianModes_classification

end TruthMines.AngularGaussianModes
