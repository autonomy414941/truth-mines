import TruthMines.PolyaEigenvalueConjecture.ConvexNeumannRatioAndCountingBounds

/-!
# Named Questions and Frontier for Pólya's Eigenvalue Conjecture and Convex Neumann Bounds

The spectral statements quantify over data satisfying the Kröger, Payne–Weinberger,
Filonov and Szegő–Weinberger inequalities in `ConvexNeumannDomain`. The three-dimensional
application requires the supplied Bessel parameter to equal π.
-/

set_option autoImplicit false

namespace TruthMines.PolyaEigenvalueConjecture

/-! ## Settled questions -/

/-- **Sharpened `(8 j_d / π)²` Convex Neumann Eigenvalue Ratio Bounds (`∀ d ≥ 2, k ≥ l ≥ 2`)**:
Every model `D : ConvexNeumannDomain d` satisfies both
`(π / (16 j_d))² (k / l)^{2 / d} μ_l ≤ μ_k ≤ (8 j_d / π)² (k / l)² μ_l` and
`μ_{l + ⌈l / 2⌉} ≤ (8 j_d / π)² μ_l`. -/
def SharpenedConvexNeumannRatioBounds : Prop :=
  ∀ {d : ℕ} (D : ConvexNeumannDomain d),
    (∀ {l : ℕ}, 2 ≤ l →
      D.spec.eig (l + (l + 1) / 2 - 1) ≤
        (8 * D.besselZero / Real.pi) ^ 2 * D.spec.eig (l - 1)) ∧
    (∀ {l k : ℕ}, 2 ≤ l → l ≤ k →
      (Real.pi / (16 * D.besselZero)) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ (2 / (d : ℝ)) *
          D.spec.eig (l - 1) ≤ D.spec.eig (k - 1) ∧
      D.spec.eig (k - 1) ≤
        (8 * D.besselZero / Real.pi) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ 2 * D.spec.eig (l - 1))

theorem sharpenedConvexNeumannRatioBounds_proved : SharpenedConvexNeumannRatioBounds := by
  intro d D
  obtain ⟨hhalf, hup⟩ := convex_neumann_sharpened_upper_ratio_bounds D
  exact ⟨hhalf, fun hl hlk => ⟨convex_neumann_lower_ratio_bound D hl hlk, hup hl hlk⟩⟩

/-- **Exact `ζ(3)` / `π²` Multi-Scale Convex Neumann Counting Bound (`∀ d ≥ 2`)**:
Every model `D : ConvexNeumannDomain d` satisfies the multi-scale
Neumann counting bound with factor `forestNeumannCountingFactor d j_d`, strictly exceeding both
Kröger's `2 / (d + 2)` and the single-cut `(1 - u_d / 2)⁻¹ (2 / (d + 2))` bound across all `d ≥ 2`. -/
def MultiScaleConvexNeumannCountingBound : Prop :=
  ∀ {d : ℕ} (D : ConvexNeumannDomain d),
    SatisfiesNeumannPolyaScaled D.spec (forestNeumannCountingFactor d D.besselZero) ∧
    (1 / (1 - (Real.pi / (12 * D.besselZero)) ^ 2 / 2)) * krogerFactor d <
      forestNeumannCountingFactor d D.besselZero

theorem multiScaleConvexNeumannCountingBound_proved : MultiScaleConvexNeumannCountingBound :=
  fun D => ⟨convex_neumann_forest_counting_bound D,
    (forestNeumannCountingFactor_gt_singleCut_and_kroger D).2⟩

/-- **Three-Dimensional Convex Neumann Counting Constant Above `141 / 350 > 576 / 1435 > 2 / 5`**:
In dimension `d = 3` (`Complex.besselJ (1 / 2) π = 0`, `j_3 = π`), the verified multi-scale
convex Neumann counting constant strictly exceeds `141 / 350` (`0.402857...`), improving `576 / 1435`
(`0.401393...`) and Kröger's `2 / 5 = 0.4`. -/
def ThreeDimConvexNeumannCountingRecord : Prop :=
  Complex.besselJ (1 / 2 : ℂ) (Real.pi : ℂ) = 0 ∧
  (141 : ℝ) / 350 < forestNeumannCountingFactor 3 Real.pi ∧
  ∀ (D : ConvexNeumannDomain 3), D.besselZero = Real.pi →
    SatisfiesNeumannPolyaScaled D.spec (forestNeumannCountingFactor 3 Real.pi)

theorem threeDimConvexNeumannCountingRecord_proved : ThreeDimConvexNeumannCountingRecord := by
  obtain ⟨hb, _, _, _, h141, _⟩ := threeDim_forestNeumannCountingFactor_bounds
  exact ⟨hb, h141, fun D hpi => hpi ▸ convex_neumann_forest_counting_bound D⟩

/-! ## Open next questions in the vein -/

/-- **Pólya's Neumann Eigenvalue Conjecture for Convex Domains (`∀ d ≥ 2`)**:
Does every model `D : ConvexNeumannDomain d` satisfy
`N⁻(λ) ≥ C_W(d) |Ω| λ^{d / 2}` for all `λ > 0` (`α = 1`)? -/
def ConvexNeumannPolyaConjecture : Prop :=
  ∀ {d : ℕ} (D : ConvexNeumannDomain d), SatisfiesNeumannPolya D.spec

/-- **Funano's Dimension-Free Consecutive Neumann Eigenvalue Ratio Conjecture (`arXiv:2305.04398`)**:
Does there exist an absolute dimension-independent constant `C > 0` such that every
model `D : ConvexNeumannDomain d` (`d ≥ 2`) and every `l ≥ 2` satisfies
`μ_{l + 1} ≤ C μ_l` (`D.spec.eig l ≤ C * D.spec.eig (l - 1)`)? -/
def FunanoDimensionFreeNeumannRatioConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (D : ConvexNeumannDomain d) {l : ℕ}, 2 ≤ l →
    D.spec.eig l ≤ C * D.spec.eig (l - 1)

/-- **Sharp Convex Neumann Index-Doubling Constant Conjecture (`C = 9` Needle Lower Bound)**:
Does every model `D : ConvexNeumannDomain d` (`d ≥ 2`) satisfy
`μ_{2 l} ≤ 9 μ_l` for all `l ≥ 2` (attained in the thin-box limit at `l = 2`)? -/
def SharpConvexNeumannDoublingConjecture : Prop :=
  ∀ {d : ℕ} (D : ConvexNeumannDomain d) {l : ℕ}, 2 ≤ l →
    D.spec.eig (2 * l - 1) ≤ 9 * D.spec.eig (l - 1)

end TruthMines.PolyaEigenvalueConjecture
