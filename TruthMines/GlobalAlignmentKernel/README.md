# Global Alignment Kernel PSD Characterization and Gaussian Counterexample

This directory contains a zero-`sorry`, zero-`native_decide` Lean 4 formalization of the main PSD
equivalence theorem and the explicit four-word Gaussian rational certificate from
`experiments/global-alignment-kernel/README.md`:

1. **Core definitions and alignment path DP** (`Defs.lean`): defines nonempty words
   `NonemptyWord α` (length `≥ 1`), explicit alignment paths `AlignmentPath m n` on the discrete
   grid with steps `(1, 0)`, `(0, 1)`, and `(1, 1)` visiting each cell once (`cells_nodup`), the
   true path-sum global alignment kernel `globalAlignmentKernel k u v` (no proxy), local kernels
   `IsLocalKernel k`, the geometric-divisibility transform `geomTransform k x y = k x y / (1 + k x y)`,
   finite Gram-matrix PSD (`IsKernelPSD`), canonical `Fintype (AlignmentPath m n)`, symmetry, the
   exact dynamic-programming recurrence, and the exact 3-path formula on length-2 words
   (`globalAlignmentKernel_pairWord`).
2. **Word stretches and Equations (1)–(2)** (`Stretches.lean`): defines nondecreasing surjections
   `Stretch m L : Fin (L + 1) → Fin (m + 1)`, proves their Pascal bijection and exact cardinality
   `Fintype.card (Stretch m L) = Nat.choose L m`, and establishes **Equation (1)**
   (`hasSum_stretchSum`: `K(u, v) = ∑_L S_L(u, v)`) and **Equation (2)** (`hasSum_constWord`:
   `K(x^{m+1}, y^{n+1}) = ∑_ℓ C(ℓ, m) C(ℓ, n) h(x, y)^{ℓ + 1}`) by strong induction via an
   elementary geometric-recurrence `HasSum` lemma.
3. **Sufficiency and specialization** (`PositiveDefinite.lean`): proves elementary finite real
   PSD Gram factorization (`psd_gram_factorization`), **3 → 1**
   (`isKernelPSD_globalAlignmentKernel_of_geomTransform`: geometric divisibility implies PSD on all
   nonempty words), and **1 → 2** (`isKernelPSD_constWord_of_globalAlignmentKernel`: restriction to
   constant words mixing lengths).
4. **Converse and complete equivalence** (`Converse.lean`): proves **2 → 3**
   (`isKernelPSD_geomTransform_of_constWord`) via an elementary binomial-truncation induction
   without complex analysis or Hilbert-space machinery, assembling the universe-polymorphic
   three-way equivalence `globalAlignmentKernel_psd_equiv` (`(1 ↔ 2) ∧ (2 ↔ 3)`).
5. **All-bandwidth Gaussian counterexample** (`GaussianCounterexample.lean`): defines the
   squared-Euclidean Gaussian local kernel `gaussianKernel γ x y = exp(-(x - y)^2 / (2 * γ))` and
   proves that for **every** `γ > 0`, the four length-2 words `w_i = (s i, s (i + 5))` with
   `s = sqrt(2 γ log(16 / 15))` (`i = 0, 1, 2, 3`) and weights `v = (1, -3, 3, -1)` satisfy exact
   stationary Gram entries (`q = 15 / 16`), `-21 / 1000 < v^T G v < -1 / 50`,
   `¬ IsKernelPSD (globalAlignmentKernel (gaussianKernel γ))`, and strictly positive two-word
   principal determinants on all six pairs `i ≠ j`.
6. **Frontier registration** (`Questions.lean`): bundles the complete characterization and
   all-bandwidth Gaussian counterexample into `globalAlignmentKernel_psd_characterization` and
   registers the settled `@[open_question]` declaration `GlobalAlignmentKernelPSDCharacterization`
   for `#frontier`.

**Priority and scope note** (matching `experiments/global-alignment-kernel/README.md`):
- Sufficiency (`3 → 1`) by word stretching is due to Cuturi, Vert, Birkenes, and Matsui (2007,
  Theorem 1). Cuturi (2011, §3.2) named condition 3 *geometric divisibility* and showed that
  positive semidefiniteness of `k` alone can fail to give a PSD alignment kernel.
- Blondel, Mensch, and Vert (2021, Appendix B.5) conjectured positive definiteness of the
  squared-Euclidean global alignment kernel while already establishing failure of geometric
  divisibility for the Gaussian. The description of a public repository created on July 31, 2026
  announced a negative squared-Euclidean soft-DTW divergence (its public Git tree was empty and it
  had no releases when checked on December 5, 2026), which would already imply Gaussian
  indefiniteness. We make no priority claim for Gaussian indefiniteness itself; the contributions
  formalized here are the general converse criterion (`2 → 3`) and the explicit four-word rational
  certificate. All six two-word principal determinants in this certificate are positive, leaving the
  sign of the divergence for general pairs unresolved.
- The remarks in `experiments/global-alignment-kernel/README.md` on one-letter minimality and the
  Fourier/Bochner analysis of general nonconstant two-letter translate families are not formalized
  here.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Verification

Build and audit all six modules from the repository root:

```bash
lake build TruthMines.GlobalAlignmentKernel.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --allow-no-theorems --timeout 900 --json TruthMines/GlobalAlignmentKernel/*.lean
python3 -E -B -O experiments/global-alignment-kernel/verify.py
python3 -E -B -O experiments/global-alignment-kernel/independent.py
```
