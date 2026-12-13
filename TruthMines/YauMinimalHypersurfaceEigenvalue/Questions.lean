import TruthMines.Frontier
import TruthMines.YauMinimalHypersurfaceEigenvalue.QuarticFKMInfiniteFamilySpectrum

/-!
# Named Questions and Frontier for Minimal Hypersurface Eigenvalues and the Quartic `(1, k)` FKM Second Eigenvalue

Registers the general open **Yau First Eigenvalue Conjecture** (S.-T. Yau 1982, Problem 100:
`λ₁(Σ^m) = m` for every closed connected embedded minimal hypersurface `Σ^m ⊂ S^{m+1}`) as the sole
`@[open_question]` declaration, together with the unconditional pure-kernel theorem
`QuarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum` resolving the **Solomon second-eigenvalue
question** (`λ_next(M_{1,k}^{2k+2}) = 2n = 4(k + 1)`) for the entire infinite `(1, k)` quartic
Ferus–Karcher–Münzner minimal hypersurface family `M_{1,k}^{2k+2} ⊂ S^{2k+3}` (`∀ k ≥ 1`, new in the
literature for all `k ≥ 2`) and providing partial progress toward **J. Ge's Problem 2**
(`arXiv:1910.12229v1`, 2019, p. 3) by determining the exact low Laplace–Beltrami spectrum up to `2n`:

* **Open frontier conjecture (`@[open_question]`)**:
  - `YauMinimalHypersurfaceFirstEigenvalueConjecture`: Yau's 1982 First Eigenvalue Conjecture
    `λ₁(Σ^m) = m` across **general** (variable-`|A|`) closed connected embedded `C²` minimal
    hypersurfaces `Σ^m ⊂ S^{m+1}`.
    (*Literature note*: For minimal isoparametric hypersurfaces, Yau's conjecture `λ₁(M^n) = n`
    with multiplicity `n + 2` is completely settled in the literature—for the homogeneous `(1, k)`
    quartic family via R. Takagi, *J. Differential Geom.* 11 (1976), 225–233 and H. Muto,
    Y. Ohnita, and H. Urakawa, *Tohoku Math. J.* 36 (1984), 253–267, and for `g = 4` with
    `min(m₁, m₂) ≥ 2` without classification by Z. Tang and W. Yan, *J. Differential Geom.* 94
    (2013), 521–540, Theorem 1.1, Remark 1.1, and Theorem 1.2; Ruihan Chen, `arXiv:2611.26893v2`
    (December 2026), Theorem 1.1 proves `λ₁(Σ^m) = m` under constant scalar curvature / constant
    `|A|²`.)
* **Settled unconditional pure-kernel advance (`QuarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum`)**:
  - **Headline new result — Solomon's second distinct positive eigenvalue `λ_next = 2n` for all
    `k ≥ 2` (proved uniformly for all `k ≥ 1`, partial progress on Ge's Problem 2)**:
    B. Solomon (*Math. Ann.* 293 (1992), 387–398) proved that `2n` is an eigenvalue of `Δ_M` on
    every `g = 4` minimal isoparametric hypersurface `M^n ⊂ S^{n+1}`. In **Problem 2** of
    `arXiv:1910.12229v1` (2019, p. 3; cf. J. Ge and Z. Tang, `arXiv:1709.07235`), J. Ge asked for
    the full Laplace spectrum of minimal isoparametric hypersurfaces and specifically highlighted in
    the discussion following Problem 2 whether `2n` is the **second distinct positive eigenvalue**
    `λ_next(M^n) = 2n` (i.e., absence of eigenvalues in `(n, 2n)`). Previously, in the `(1, k)`
    quartic FKM family `M_{1,k}^{2k+2} ⊂ S^{2k+3}`, `λ_next = 2n` was proved only for `k = 1`
    (`M_{1,1}^4 ⊂ S^5`, G. Ball, J. Madnick, and U. Semmelmann, `arXiv:2310.19404v3`, 2023) and
    remained open for all `k ≥ 2`. Using the unconditional `C²` tubular coarea Riemannian surface
    measure `minimalSurfaceRiemannianIntegral`, we prove across all `k ≥ 1`:
    - `secondDistinctEigenvalue (quarticFKM1k k hk) = 4(k + 1) = 2n`
      (`quarticFKM1k_secondDistinctEigenvalue`), attained by the non-zero Clifford quadratic forms
      `fkmQ0 k` and `fkmQ1 k` solving `Δ_{M_{1,k}} Q + 4(k + 1) Q = 0` everywhere on `M_{1,k}^{2k+2}`
      (`quarticFKM1k_clifford_quadratics_eigenfunctions`);
    - supporting machine-checked formalizations of the known first eigenvalue
      `trueFirstEigenvalue (quarticFKM1k k hk) = 2k + 2` (`quarticFKM1k_trueFirstEigenvalue`) and
      ambient-`C²` first-eigenspace characterization `ker(Δ_{M_{1,k}} + (2k + 2)) = V_X` of
      multiplicity `2k + 4 = n + 2` (`quarticFKM1k_first_eigenspace_eq_coord_span`; Takagi 1976,
      Muto–Ohnita–Urakawa 1984), which are needed by the `λ_next = 2n` proof to certify that
      orthogonality to `V_X` in `secondDistinctEigenvalue` coincides with orthogonality to the full
      `λ₁`-eigenspace;
    - ambient-`C²` PDE eigenvalue spectrum gap trichotomy
      `λ = 0 ∨ λ = 2k + 2 ∨ 4(k + 1) ≤ λ` (`quarticFKM1k_eigenvalue_spectrum_gap`) for every
      non-zero eigenfunction represented by a global `C²` ambient extension
      `f : TwiceDiffAmbientFunction (2 * k + 4)` (leaving the higher spectrum above `2n` in Ge's
      Problem 2 open).
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Open Frontier Conjecture -/

/-- **Yau's First Eigenvalue Conjecture (S.-T. Yau 1982, Problem 100)**:
For every dimension `m ≥ 2` and every general (variable-`|A|`) closed connected embedded minimal
hypersurface `Σ^m ⊂ S^{m+1}` (`S : EmbeddedMinimalSphereHypersurface m`), every nonconstant `C²`
eigenfunction `f` on `Σ^m` (`Δ_Σ f + λ f = 0` on `Σ^m` with `λ > 0`) satisfies `(m : ℝ) ≤ λ`
(so that together with `takahashi_coordinate_eigenvalue_identity`, `λ₁(Σ^m) = m`). -/
@[open_question, search_keys "Yau first eigenvalue conjecture" "embedded minimal hypersurface unit sphere" "Ferus Karcher Munzner isoparametric spectrum" "Solomon second eigenvalue 2n" "Ge Open Problem 2 isoparametric"]
def YauMinimalHypersurfaceFirstEigenvalueConjecture : Prop :=
  ∀ (m : ℕ) (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2)) (lam : ℝ),
    0 < lam →
    (∃ x y : Fin (m + 2) → ℝ,
      vecNormSq x = 1 ∧ S.Phi.val x = 0 ∧
      vecNormSq y = 1 ∧ S.Phi.val y = 0 ∧ f.val x ≠ f.val y) →
    (∀ x : Fin (m + 2) → ℝ,
      vecNormSq x = 1 → S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami S.Phi f x + lam * f.val x = 0) →
    (m : ℝ) ≤ lam

/-! ## Section 2: Settled Unconditional Pure-Kernel Advance -/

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
def QuarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum : Prop :=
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

theorem quarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum_proved :
    QuarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum :=
  fun k hk =>
    ⟨quarticFKM1k_trueFirstEigenvalue k hk,
     quarticFKM1k_first_eigenspace_eq_coord_span k hk,
     quarticFKM1k_secondDistinctEigenvalue k hk,
     quarticFKM1k_clifford_quadratics_eigenfunctions k hk,
     fun f lam hne heig => quarticFKM1k_eigenvalue_spectrum_gap k hk f lam hne heig⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
