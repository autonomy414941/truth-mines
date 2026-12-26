module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.QuarticFKM

/-!
# Statements for Minimal Hypersurface Eigenvalues and the Quartic `(1, k)` FKM Second Eigenvalue

Defines the unconditional claim `Claim.quarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum`
resolving the Solomon second-eigenvalue question (`λ_next(M_{1,k}^{2k+2}) = 2n = 4(k + 1)`) for
the entire infinite `(1, k)` quartic Ferus–Karcher–Münzner minimal hypersurface family
`M_{1,k}^{2k+2} ⊂ S^{2k+3}` (`∀ k ≥ 1`) and determining its exact low Laplace–Beltrami spectrum
up to `2n`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-- **Unconditional Second Distinct Positive Eigenvalue (`λ_next = 4(k + 1) = 2n`) and Low
Laplace–Beltrami Spectrum of the Infinite Quartic `(1, k)` Ferus–Karcher–Münzner Minimal
Hypersurface Family (`M_{1,k}^{2k+2} ⊂ S^{2k+3}`, `∀ k ≥ 1`, New for All `k ≥ 2`)**:
For every `k ≥ 1`, on `quarticFKM1k k hk : EmbeddedMinimalSphereHypersurface (2 * k + 2)` under the
unconditional coarea Riemannian surface measure `minimalSurfaceRiemannianIntegral`:
- supporting formalizations of the known variational first positive eigenvalue
  `trueFirstEigenvalue (quarticFKM1k k hk) = 2k + 2` and ambient-`C²` first-eigenspace
  characterization `ker(Δ_{M_{1,k}} + (2k + 2)) = V_X` with unique coordinate coefficients
  `∃! c : Fin (2 * k + 4) → ℝ` (Takagi 1976; Muto–Ohnita–Urakawa 1984; Tang–Yan 2013 Theorem 1.1);
- **main new advance**: exact variational second distinct positive eigenvalue
  `secondDistinctEigenvalue (quarticFKM1k k hk) = 4(k + 1) = 2n`, attained by the non-zero Clifford
  quadratic eigenfunctions `fkmQ0 k` and `fkmQ1 k` solving `Δ_{M_{1,k}} Q + 4(k + 1) Q = 0`
  everywhere on `M_{1,k}^{2k+2}` (resolving the Solomon second-eigenvalue question for all `k ≥ 1`,
  new for all `k ≥ 2`, and giving partial progress toward J. Ge's Problem 2, `arXiv:1910.12229v1`);
- ambient-`C²` PDE eigenvalue spectrum gap trichotomy
  `λ = 0 ∨ λ = 2k + 2 ∨ 4(k + 1) ≤ λ` for every non-zero eigenfunction represented by a global `C²`
  ambient extension `f : TwiceDiffAmbientFunction (2 * k + 4)`. -/
def Claim.quarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k),
    trueFirstEigenvalue (quarticFKM1k k hk) = ((2 * k + 2 : ℕ) : ℝ) ∧
    ((∀ f : TwiceDiffAmbientFunction (2 * k + 4),
        (∀ p : (quarticFKM1k k hk).carrier,
          minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi f p.1 +
            ((2 * k + 2 : ℕ) : ℝ) * f.val p.1 = 0) →
        ∃! c : Fin (2 * k + 4) → ℝ,
          ∀ p : (quarticFKM1k k hk).carrier, f.val p.1 = ∑ a : Fin (2 * k + 4), c a * p.1 a) ∧
     (∀ (c : Fin (2 * k + 4) → ℝ) (p : (quarticFKM1k k hk).carrier),
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (ambientLinearFunction c) p.1 +
          ((2 * k + 2 : ℕ) : ℝ) * (ambientLinearFunction c).val p.1 = 0)) ∧
    secondDistinctEigenvalue (quarticFKM1k k hk) = 4 * ((k : ℝ) + 1) ∧
    ((∀ x : Fin (2 * k + 4) → ℝ, vecNormSq x = 1 → (quarticFKM1k k hk).Phi.val x = 0 →
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (fkmQ0 k) x +
          (4 * ((k : ℝ) + 1)) * (fkmQ0 k).val x = 0) ∧
     (∀ x : Fin (2 * k + 4) → ℝ, vecNormSq x = 1 → (quarticFKM1k k hk).Phi.val x = 0 →
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (fkmQ1 k) x +
          (4 * ((k : ℝ) + 1)) * (fkmQ1 k).val x = 0) ∧
     (∃ p : (quarticFKM1k k hk).carrier, (fkmQ0 k).val p.1 ≠ 0) ∧
     (∃ p : (quarticFKM1k k hk).carrier, (fkmQ1 k).val p.1 ≠ 0)) ∧
    (∀ (f : TwiceDiffAmbientFunction (2 * k + 4)) (lam : ℝ),
      (∃ p : (quarticFKM1k k hk).carrier, f.val p.1 ≠ 0) →
      (∀ p : (quarticFKM1k k hk).carrier,
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi f p.1 + lam * f.val p.1 = 0) →
      lam = 0 ∨ lam = ((2 * k + 2 : ℕ) : ℝ) ∨ 4 * ((k : ℝ) + 1) ≤ lam)

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
