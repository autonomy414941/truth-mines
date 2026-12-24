module

public import TruthMines.MorreyAnisotropicDM.Basic
public import TruthMines.MorreyAnisotropicDM.AlgebraicFoundations
public import TruthMines.MorreyAnisotropicDM.QCImpRC
public import TruthMines.MorreyAnisotropicDM.PutinarCertificate
public import TruthMines.MorreyAnisotropicDM.HeatFlow
public import TruthMines.MorreyAnisotropicDM.ConeSeparation

/-!
# Sharp Rank-One Convexity and Morrey Quasiconvexity Equivalence for the Two-Parameter Anisotropic Chiral Dacorogna–Marcellini Energy on `ℝ^{2×2}`

This module assembles the main theorems resolving Morrey's 1952 equivalence (`Quasiconvex ↔
RankOneConvex`) and strict non-polyconvex cone separation across the two-parameter physical-`O(2)`-
isotropic, chiral/divergence-curl anisotropic Dacorogna–Marcellini quartic family on `ℝ^{2×2}`:
`anisoDM α γ X = (1 / 4) Q_α(X) (Q_α(X) - 4 γ det X)`,
where `Q_α(X) = (1 + α) (X₀₀ + X₁₁)² + (1 - α) (X₁₀ - X₀₁)² + (X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`.

## Main Theorems

1. **Sharp Two-Parameter Algebraic & Structural Equivalence (`rankOneConvex_anisoDM_iff`,
   `quasiconvex_anisoDM_iff`, `quasiconvex_anisoDM_iff_rankOneConvex`):**
   For every `α ∈ [-1, 1]` and every `γ ∈ ℝ`,
   `Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ) ↔ 3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0`.
   At `α = 0` (`anisoDM_zero`), `anisoDM 0 γ X = ‖X‖_F² (‖X‖_F² - 2 γ det X)` and the criterion
   reduces to `3 γ² ≤ 4` (`|γ| ≤ 2 / √3`; Bruno–Pasqualotto `arXiv:2608.06367`, Theorem 1).
   For `α ≠ 0`, `anisoDM α γ` breaks independent two-sided `SO(2) × SO(2)` invariance
   (`anisoDM_not_biSO2_invariant`) while preserving physical planar `O(2)` frame conjugation
   (`anisoDM_conj_orthogonal`), and its sharp rank-one convexity and quasiconvexity interval
   `[γ_RC⁻(α), γ_RC⁺(α)]` with `γ_RC^±(α) = (-|α| ± √(α² - 12 |α| + 12)) / 3` is strictly
   asymmetric in `±γ`.

2. **Sharp Non-Polyconvex Quasiconvex Regime (`not_polyconvex_anisoDM` and
   `quasiconvex_not_polyconvex_at_sharp_boundary`):**
   Whenever `|α| ≤ 1` and `1 - |α| < γ` (or `γ < -1`), `anisoDM α γ` is not polyconvex. Since
   `1 - |α| < sharpGammaPlus α` strictly for every `|α| < 1` (`one_sub_abs_lt_sharpGammaPlus`),
   every anisotropy `α ∈ (-1, 1)` admits a non-empty regime `(1 - |α|, sharpGammaPlus α]` of
   Morrey-quasiconvex, rank-one convex, non-polyconvex quartic energies reaching the exact
   rank-one convexity boundary.

3. **Strict Separation from the `GL(2) × GL(2)`-Orbit Cone of Isotropic Quartics Plus Polyconvex
   Functions (`anisoDM_eq_anisoBoundaryIso_add_rem` and
   `not_in_biGL2_isotropic_plus_polyconvex_cone`, re-exported from `ConeSeparation`):**
   For every `|α| < 1` with `α ≠ 0`, the sharp boundary energy `anisoDM α (sharpGammaPlus α)`
   cannot be represented as `∑ k, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k) + g X`
   for any finite family of rank-one convex `SO(2) × SO(2)`-invariant homogeneous quartics,
   arbitrary `2 × 2` matrices `L k, R k` (singular or nonsingular), and polyconvex `g : Mat2 → ℝ`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MorreyAnisotropicDM

/-- Sharp rank-one convexity criterion for `anisoDM α γ` across `α ∈ [-1, 1]` and `γ ∈ ℝ`. -/
theorem rankOneConvex_anisoDM_iff {α : ℝ} (hα : |α| ≤ 1) (γ : ℝ) :
    RankOneConvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0 :=
  ⟨rankOneConvex_anisoDM_imp_threshold hα, fun hbd =>
    Quasiconvex.rankOneConvex (continuous_anisoDM α γ)
      (threshold_imp_quasiconvex_anisoDM hα hbd)⟩

/-- Explicit algebraic characterization of Morrey quasiconvexity for `anisoDM α γ` across the
two-parameter continuum `α ∈ [-1, 1]`, `γ ∈ ℝ`. -/
theorem quasiconvex_anisoDM_iff {α : ℝ} (hα : |α| ≤ 1) (γ : ℝ) :
    Quasiconvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0 :=
  ⟨fun hqc => rankOneConvex_anisoDM_imp_threshold hα
    (Quasiconvex.rankOneConvex (continuous_anisoDM α γ) hqc),
   threshold_imp_quasiconvex_anisoDM hα⟩

/-- Sharp Morrey Quasiconvexity `↔` Rank-One Convexity equivalence for the two-parameter
anisotropic chiral Dacorogna–Marcellini family `anisoDM α γ` (`|α| ≤ 1`, `γ ∈ ℝ`). -/
theorem quasiconvex_anisoDM_iff_rankOneConvex {α : ℝ} (hα : |α| ≤ 1) (γ : ℝ) :
    Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ) :=
  (quasiconvex_anisoDM_iff hα γ).trans (rankOneConvex_anisoDM_iff hα γ).symm

/-- For every anisotropy `α ∈ (-1, 1)`, at the exact sharp rank-one convexity boundary
`γ = sharpGammaPlus α`, `anisoDM α γ` is Morrey quasiconvex and rank-one convex yet strictly not
polyconvex. -/
theorem quasiconvex_not_polyconvex_at_sharp_boundary {α : ℝ} (hα : |α| < 1) :
    Quasiconvex (anisoDM α (sharpGammaPlus α)) ∧
      RankOneConvex (anisoDM α (sharpGammaPlus α)) ∧
      ¬ Polyconvex (anisoDM α (sharpGammaPlus α)) := by
  obtain ⟨hgt, heq⟩ := one_sub_abs_lt_sharpGammaPlus hα
  have hle : |α| ≤ 1 := le_of_lt hα
  refine ⟨(quasiconvex_anisoDM_iff hle _).mpr (le_of_eq heq),
    (rankOneConvex_anisoDM_iff hle _).mpr (le_of_eq heq),
    not_polyconvex_anisoDM hle (Or.inl hgt)⟩

end TruthMines.MorreyAnisotropicDM
