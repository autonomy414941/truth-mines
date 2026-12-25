module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TruthMines.Results.RMQuarticDivisibility.Statement

/-!
# Exterior-Form and Quartic-Invariant Model for Abelian Fourfolds with Real Multiplication

This file sets up the exact exterior-algebraic and surface-model definitions from K. Saller,
*The semiregularity step in Markman's approach to Weil classes for quartic CM fields*
(`DOI: 10.5281/zenodo.23682740`, Sections 2, 5, and 6), covering **all** real quadratic fields `F`,
**all** nondegenerate `F`-bilinear alternating forms `E` on `F⁴`, and **all** full `ℤ`-lattices
`Λ ⊂ F⁴` (without assuming `𝓞_F`-stability, order-stability, or local splitting):

* `qConj`: canonical nontrivial `ℚ`-automorphism `x ↦ Tr_{F/ℚ}(x) - x` of a quadratic field `F`.
* `RMFourfoldLattice F`: a nondegenerate `F`-bilinear alternating form `E` on `F⁴` together with
  two distinct real embeddings `σ₁, σ₂ : F →+* ℝ` and an arbitrary full `ℤ`-lattice `Λ ⊂ F⁴`
  equipped with a `ℚ`-basis `b : Fin 8 → (Fin 4 → F)` of `F⁴` generating `Λ` over `ℤ`.
* `extWedge`, `extPow2`, `theta₁`, `theta₂`, `varpi`: real exterior wedge product and powers
  so that `Θ_k(u, v) = σ_k(E(u, v))` and `ϖ = (Θ₁² ∧ Θ₂²)(b₀, …, b₇)` follow Saller §§2, 5.
* `HermitianModelClass F`: the 9-dimensional `ℚ`-space `R` of `3 × 3` `qConj`-Hermitian matrices
  `x_{ij} ∈ F` (`x_{ji} = qConj x_{ij}`), representing `c = ∑_{0 ≤ i, j ≤ 2} σ₁(x_{ij}) Θ₁^i ∧ Θ₂^j`,
  with degreewise exterior integrality `IsIntegralOn` (`c ∈ L_R(Λ)` in `⋀^{ev} Λ*`).
* `surfaceEndomorphism`, `mukaiSelfPairing`, `quarticInvariant`: Saller's `4 × 4` surface-model
  operator `ε(c)` (`§6, p. 33`), Euler characteristic `χ(c) = (ϖ / 4) tr(ε(c)²)` (`Lemma 6.3`),
  and quartic invariant `Π(c) = (ϖ² / 4) det(ε(c))`.
* `quartic_determinant_polar_identity`: real polynomial/rational identity valid for arbitrary real
  parameters with `W ≠ 0`, expressing `Π(c) / 4` as `(r z - λ - ∫ L ∧ U) D(C)` plus two
  `D`-polarizations `[C, G - z E₀ - r E₁]_D` and `[E₀, E₁]_D`. Specializing this real identity to
  an exterior-integral class `c ∈ L_R(Λ)` yields an integer-linear combination of pure degree-four
  `D`-values once `ExteriorBridge.lean` (`poincare_dual_bridge_core`) proves `r, z, λ, ∫ L ∧ U ∈ ℤ`
  and `E₀, E₁, G ∈ L_R⁴(Λ)`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.RMQuarticDivisibility

open scoped BigOperators Matrix


/-! ### Kernel-Verified Polynomial Value-Ideal Decomposition -/

/-- Exact degree-`4` quadratic form `D_W(a₁, a₂, b) = W (a₁ a₂ - b²)` and its bilinear polarization
`[P, Q]_{D_W} = D_W(P + Q) - D_W(P) - D_W(Q)`. -/
def quadD (W a₁ a₂ b : ℝ) : ℝ :=
  W * (a₁ * a₂ - b ^ 2)

def polarD (W x₁ x₂ y z₁ z₂ w : ℝ) : ℝ :=
  quadD W (x₁ + z₁) (x₂ + z₂) (y + w) - quadD W x₁ x₂ y - quadD W z₁ z₂ w

private lemma det_fin_four_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  norm_num
  ring

/-- **Real algebraic quartic determinant-polarization identity**: for arbitrary real parameters
with `W ≠ 0`, `Π(c)` equals `4` times `(r z - λ - ∫ L ∧ U) D(C)` plus the two `D`-polarizations
`[C, G - z E₀ - r E₁]_D` and `[E₀, E₁]_D`, where `λ = W b²` and `∫ L ∧ U = 2 (g₁ h₂ + g₂ h₁)`.
For general real parameters the scalar `r z - λ - ∫ L ∧ U` need not be an integer; integrality of
the scalar and exterior integrality of `E₀`, `E₁`, and `G` for `c ∈ L_R(Λ)` are established
separately in `ExteriorBridge.lean` (`poincare_dual_bridge_core`). -/
theorem quartic_determinant_polar_identity
    (W r z a₁ a₂ b g₁ g₂ h₁ h₂ : ℝ) (hW : W ≠ 0) :
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      !![r,  g₁, g₂, b;
         g₁, a₁, b,  h₁ / W;
         g₂, b,  a₂, h₂ / W;
         b,  h₁ / W, h₂ / W, z / W]
    let varpi := 4 * W
    let Pi := (varpi ^ 2 / 4) * Matrix.det (S * HermitianModelClass.surfacePairingMatrix)
    let k₁ := a₁ * h₂ + 2 * b * h₁
    let k₂ := a₂ * h₁ + 2 * b * h₂
    let E0_1 := g₁ ^ 2
    let E0_2 := g₂ ^ 2
    let E0_b := g₁ * g₂
    let E1_1 := h₁ ^ 2 / W
    let E1_2 := h₂ ^ 2 / W
    let E1_b := h₁ * h₂ / W
    let G_1 := 2 * g₁ * k₁
    let G_2 := 2 * g₂ * k₂
    let G_b := g₁ * k₂ + g₂ * k₁
    let lam := W * b ^ 2
    let intLU := 2 * (g₁ * h₂ + g₂ * h₁)
    Pi = 4 * ((r * z - lam - intLU) * quadD W a₁ a₂ b +
      polarD W a₁ a₂ b (G_1 - z * E0_1 - r * E1_1) (G_2 - z * E0_2 - r * E1_2)
        (G_b - z * E0_b - r * E1_b) +
      polarD W E0_1 E0_2 E0_b E1_1 E1_2 E1_b) := by
  intro S varpi Pi k₁ k₂ E0_1 E0_2 E0_b E1_1 E1_2 E1_b G_1 G_2 G_b lam intLU
  have hbp : Matrix.det HermitianModelClass.surfacePairingMatrix = 1 := by
    rw [det_fin_four_expand]
    simp [HermitianModelClass.surfacePairingMatrix]
  dsimp only [Pi, varpi]
  rw [Matrix.det_mul, hbp, mul_one, det_fin_four_expand]
  dsimp only [S, quadD, polarD, k₁, k₂, E0_1, E0_2, E0_b, E1_1, E1_2, E1_b, G_1, G_2, G_b,
    lam, intLU]
  simp
  field_simp [hW]
  ring

end TruthMines.Results.RMQuarticDivisibility
