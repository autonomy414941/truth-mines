import TruthMines.Frontier
import TruthMines.PolyaEigenvalueConjecture.MethodBarriers

/-!
# Named Questions and Frontier for Pólya's Eigenvalue Conjecture and Convex Neumann Bounds

For a bounded Euclidean domain `Ω ⊂ ℝ^d` (`d ≥ 2`) of volume `|Ω|`, Weyl (1911) proved that both
the Dirichlet eigenvalue counting function `N_D(Ω; λ) = #{k : λ_k(Ω) ≤ λ}` and the Neumann
eigenvalue counting function `N_N(Ω; λ) = #{k : μ_k(Ω) ≤ λ}` obey the phase-space asymptotic
`C_W(d) |Ω| λ^{d / 2}` as `λ → ∞`, where `C_W(d) = ω_d / (2π)^d`. Pólya (1961) proved
`N_D(Ω; λ) ≤ C_W(d) |Ω| λ^{d / 2}` and `N_N(Ω; λ) ≥ C_W(d) |Ω| λ^{d / 2}` for plane-covering
tiling domains and conjectured that both inequalities hold for every bounded domain `Ω ⊂ ℝ^d`.

For general bounded domains, the standing universal bounds are the Berezin–Li–Yau Riesz-`1` bound
(yielding `N_D(Ω; λ) ≤ ((d + 2) / d)^{d / 2} C_W(d) |Ω| λ^{d / 2}`) and Kröger's (1992) Neumann
counting bound `N_N(Ω; λ) ≥ (2 / (d + 2)) C_W(d) |Ω| λ^{d / 2}`. For general convex domains in
dimensions `d ≥ 3`, Pólya's conjecture remains open (Filonov–Levitin–Polterovich–Sher 2023 settled
Euclidean balls, and Filonov 2025 obtained `(π / (√3 j_2²)) C_W(2) |Ω| λ` for planar convex
domains).

This module registers our pure-kernel Lean 4 settled theorems and open frontier conjectures:

* **Sharpened Two-Sided `O(d²)` Convex Neumann Eigenvalue Ratio Bounds**:
  `(π / (16 j_d))² (k / l)^{2 / d} μ_l ≤ μ_k ≤ (8 j_d / π)² (k / l)² μ_l` and
  `μ_{l + ⌈l / 2⌉} ≤ (8 j_d / π)² μ_l` for all `k ≥ l ≥ 2` and `d ≥ 2`, reducing the `(12 j_d / π)²`
  upper constant (`144` in `d = 3`) of `experiments/neumann-counting-convex-domains` to
  `(8 j_d / π)²` (`64` in `d = 3`).
* **Exact `ζ(3)` / `π²` Multi-Scale Convex Neumann Counting Bound**:
  `N⁻(λ) ≥ (1 / (1 - (2 ζ(3) - π² / 3 + 1) (π / (4 j_d))²)) (2 / (d + 2)) C_W(d) |Ω| λ^{d / 2}`
  for all `d ≥ 2` and `λ > 0` (`> 141 / 350 > 576 / 1435 > 2 / 5` in `d = 3`).
* **Laptev Cartesian-Product Preservation** for Dirichlet Pólya and `α`-scaled Neumann bounds.
* **Open Frontier Conjectures**: Pólya's Dirichlet Conjecture, Pólya's Convex Neumann Conjecture,
  and Funano's Dimension-Free Convex Neumann Ratio Conjecture.
-/

set_option autoImplicit false

namespace TruthMines.PolyaEigenvalueConjecture

/-! ## Settled questions -/

/-- **Sharpened `(8 j_d / π)²` Convex Neumann Eigenvalue Ratio Bounds (`∀ d ≥ 2, k ≥ l ≥ 2`)**:
Every nonempty bounded convex open domain `D : ConvexNeumannDomain d` satisfies both
`(π / (16 j_d))² (k / l)^{2 / d} μ_l ≤ μ_k ≤ (8 j_d / π)² (k / l)² μ_l` and
`μ_{l + ⌈l / 2⌉} ≤ (8 j_d / π)² μ_l`. -/
@[open_question, search_keys "Polya eigenvalue conjecture" "convex Neumann eigenvalue ratios" "(8 j_d / pi)^2" "Funano ratio bound" "Nearest-Neighbor Forest"]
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
Every nonempty bounded convex open domain `D : ConvexNeumannDomain d` satisfies the multi-scale
Neumann counting bound with factor `forestNeumannCountingFactor d j_d`, strictly exceeding both
Kröger's `2 / (d + 2)` and the single-cut `(1 - u_d / 2)⁻¹ (2 / (d + 2))` bound across all `d ≥ 2`. -/
@[open_question, search_keys "Neumann counting function" "Kroger bound 2/(d+2)" "2 zeta(3) - pi^2/3 + 1" "convex domain eigenvalues" "Polya Neumann bound"]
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
@[open_question, search_keys "3D convex Neumann counting constant" "141/350" "576/1435" "Kroger 2/5" "besselJ 1/2 pi"]
def ThreeDimConvexNeumannCountingRecord : Prop :=
  Complex.besselJ (1 / 2 : ℂ) (Real.pi : ℂ) = 0 ∧
  (141 : ℝ) / 350 < forestNeumannCountingFactor 3 Real.pi ∧
  ∀ (D : ConvexNeumannDomain 3), D.besselZero = Real.pi →
    SatisfiesNeumannPolyaScaled D.spec (forestNeumannCountingFactor 3 Real.pi)

theorem threeDimConvexNeumannCountingRecord_proved : ThreeDimConvexNeumannCountingRecord := by
  obtain ⟨hb, _, _, _, h141, _⟩ := threeDim_forestNeumannCountingFactor_bounds
  exact ⟨hb, h141, fun D hpi => hpi ▸ convex_neumann_forest_counting_bound D⟩

/-- **Laptev (1997) Cartesian-Product Preservation of Dirichlet Pólya (`d₁ ≥ 2`)**:
The Cartesian product of any Dirichlet-Pólya spectrum in dimension `d₁ ≥ 2` with any spectrum
satisfying the Riesz-`1` Berezin–Li–Yau inequality satisfies Dirichlet Pólya in dimension
`d₁ + d₂`. -/
@[open_question, search_keys "Laptev 1997 product theorem" "Dirichlet Polya conjecture" "Aizenman Lieb Riesz means" "Berezin Li Yau"]
def LaptevCartesianProductDirichletPolya : Prop :=
  ∀ {S₁ S₂ Sprod : DiscreteSpectrum},
    IsCartesianProductSpectrum S₁ S₂ Sprod →
    2 ≤ S₁.dim → 0 < S₁.eig 0 →
    SatisfiesDirichletPolya S₁ →
    (∀ μ > 0, rieszMean S₂ 1 μ ≤
      krogerFactor S₂.dim * weylConstant S₂.dim * S₂.vol * μ ^ (1 + (S₂.dim : ℝ) / 2)) →
    SatisfiesDirichletPolya Sprod

theorem laptevCartesianProductDirichletPolya_proved : LaptevCartesianProductDirichletPolya :=
  fun hprod hd₁ hpos hP₁ hBLY₂ => laptev_product_dirichlet_polya hprod hd₁ hpos hP₁ hBLY₂

/-! ## Open next questions in the vein -/

/-- **Pólya's Neumann Eigenvalue Conjecture for Convex Domains (`∀ d ≥ 2`)**:
Does every nonempty bounded convex open domain `D : ConvexNeumannDomain d` satisfy
`N⁻(λ) ≥ C_W(d) |Ω| λ^{d / 2}` for all `λ > 0` (`α = 1`)? -/
@[open_question, search_keys "Polya Neumann eigenvalue conjecture" "convex domains" "Weyl constant" "strictCountingFn"]
def ConvexNeumannPolyaConjecture : Prop :=
  ∀ {d : ℕ} (D : ConvexNeumannDomain d), SatisfiesNeumannPolya D.spec

/-- **Funano's Dimension-Free Consecutive Neumann Eigenvalue Ratio Conjecture (`arXiv:2305.04398`)**:
Does there exist an absolute dimension-independent constant `C > 0` such that every nonempty
bounded convex open domain `D : ConvexNeumannDomain d` (`d ≥ 2`) and every `l ≥ 2` satisfies
`μ_{l + 1} ≤ C μ_l` (`D.spec.eig l ≤ C * D.spec.eig (l - 1)`)? -/
@[open_question, search_keys "Funano conjecture" "dimension-free eigenvalue ratio" "mu_{k+1}/mu_k" "convex Neumann Laplacian"]
def FunanoDimensionFreeNeumannRatioConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (D : ConvexNeumannDomain d) {l : ℕ}, 2 ≤ l →
    D.spec.eig l ≤ C * D.spec.eig (l - 1)

/-- **Sharp Convex Neumann Index-Doubling Constant Conjecture (`C = 9` Needle Lower Bound)**:
Does every nonempty bounded convex open domain `D : ConvexNeumannDomain d` (`d ≥ 2`) satisfy
`μ_{2 l} ≤ 9 μ_l` for all `l ≥ 2` (attained in the thin-box limit at `l = 2`)? -/
@[open_question, search_keys "convex Neumann doubling constant" "mu_{2l}/mu_l <= 9" "thin box needle" "Neumann eigenvalue growth"]
def SharpConvexNeumannDoublingConjecture : Prop :=
  ∀ {d : ℕ} (D : ConvexNeumannDomain d) {l : ℕ}, 2 ≤ l →
    D.spec.eig (2 * l - 1) ≤ 9 * D.spec.eig (l - 1)

end TruthMines.PolyaEigenvalueConjecture
