import TruthMines.Frontier
import TruthMines.GlobalAlignmentKernel.Converse
import TruthMines.GlobalAlignmentKernel.GaussianCounterexample

/-!
# Named Question and Frontier for the Global Alignment Kernel PSD Characterization

This module bundles and registers the Lean 4 formalization of the main PSD equivalence theorem and
the explicit four-word Gaussian rational certificate from
`experiments/global-alignment-kernel/README.md`:

* `GlobalAlignmentKernelPSDCharacterization`:
  1. **Complete necessary and sufficient PSD characterization** (`globalAlignmentKernel_psd_equiv`):
     for every alphabet `α` and every symmetric nonnegative local kernel `k : α → α → ℝ`, the
     following three conditions are equivalent for the true path-sum global alignment kernel
     `globalAlignmentKernel k` on nonempty words `NonemptyWord α`:
     - (a) `globalAlignmentKernel k` is positive semidefinite on all nonempty words `NonemptyWord α`;
     - (b) `globalAlignmentKernel k` is positive semidefinite on all constant words `constWord x m`
       (mixing arbitrary positive lengths `m + 1 ≥ 1` in the same Gram matrix);
     - (c) the geometric-divisibility transform `geomTransform k x y = k x y / (1 + k x y)` is
       positive semidefinite on `α`.
     (Note: `globalAlignmentKernel_psd_equiv` in `Converse.lean` is fully universe-polymorphic over
     `α : Type*`; the `@[open_question]` proposition below quantifies over `α : Type` to satisfy
     `#frontier`'s monomorphic `Prop` interface.)
  2. **Explicit four-word Gaussian counterexample for every positive bandwidth `γ > 0`**
     (`not_isKernelPSD_globalAlignmentKernel_gaussian`, `gaussianWitness_quadraticForm_bounds`,
     `gaussianWitness_two_word_det_pos`): for the squared-Euclidean Gaussian local kernel
     `gaussianKernel γ x y = exp(-(x - y)^2 / (2 * γ))`, the four length-2 words
     `gaussianWitnessWord γ i = (s i, s (i + 5))` (`s = sqrt(2 γ log(16 / 15))`, `i = 0, 1, 2, 3`)
     and weights `v = (1, -3, 3, -1)` satisfy `-21 / 1000 < v^T G v < -1 / 50`, refuting positive
     semidefiniteness of `globalAlignmentKernel (gaussianKernel γ)` for every `γ > 0`, while all
     six two-word principal determinants of this 4-word witness remain strictly positive.

Priority and scope note (matching `experiments/global-alignment-kernel/README.md`):
- Cuturi, Vert, Birkenes, and Matsui (2007, Theorem 1) proved sufficiency (`3 → 1`) by word
  stretching. Cuturi (2011, §3.2) named condition 3 *geometric divisibility* and showed that
  positive semidefiniteness of `k` alone can fail to give a PSD alignment kernel.
- Blondel, Mensch, and Vert (2021, Appendix B.5) conjectured positive definiteness of the
  squared-Euclidean global alignment kernel while already establishing failure of geometric
  divisibility for the Gaussian. A public repository description created on July 31, 2026 announced
  a negative squared-Euclidean soft-DTW divergence (its public Git tree was empty with no releases
  when checked on December 5, 2026), which would already imply Gaussian indefiniteness. We make no
  priority claim for Gaussian indefiniteness itself; the contributions formalized here are the
  general converse criterion (`2 → 3`) and the explicit four-word rational certificate (whose six
  two-word principal determinants are all positive, leaving the sign of the divergence for general
  pairs unresolved).
- The remarks in `experiments/global-alignment-kernel/README.md` on one-letter minimality and the
  Fourier/Bochner analysis of general nonconstant two-letter translate families are not formalized
  here.
-/

open scoped BigOperators

namespace TruthMines.GlobalAlignmentKernel

/-- Complete bundled statement of the Global Alignment Kernel PSD characterization and the
all-bandwidth four-word Gaussian counterexample. -/
def GlobalAlignmentKernelPSDCharacterizationStatement : Prop :=
  -- (1) Complete 3-way equivalence on arbitrary alphabets and symmetric nonnegative local kernels
  (∀ (α : Type) (k : α → α → ℝ), IsLocalKernel k →
    (IsKernelPSD (globalAlignmentKernel k) ↔
      IsKernelPSD (fun p q : α × ℕ ↦
        globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2))) ∧
    (IsKernelPSD (fun p q : α × ℕ ↦
        globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2)) ↔
      IsKernelPSD (geomTransform k))) ∧
  -- (2) All-positive-bandwidth Gaussian counterexample: explicit 4-word length-2 witness with
  -- quadratic form in (-21/1000, -1/50), non-PSD kernel, and all 6 two-word determinants > 0
  (∀ γ : ℝ, 0 < γ →
    (-21 / 1000 : ℝ) <
      (∑ i : Fin 4, ∑ j : Fin 4,
        gaussianWitnessWeight i * gaussianWitnessWeight j *
          globalAlignmentKernel (gaussianKernel γ)
            (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) ∧
    (∑ i : Fin 4, ∑ j : Fin 4,
      gaussianWitnessWeight i * gaussianWitnessWeight j *
        globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) < (-1 / 50 : ℝ) ∧
    ¬ IsKernelPSD (globalAlignmentKernel (gaussianKernel γ)) ∧
    (∀ i j : Fin 4, i ≠ j →
      (globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ i) (gaussianWitnessWord γ j)) ^ 2 <
        globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ i) (gaussianWitnessWord γ i) *
        globalAlignmentKernel (gaussianKernel γ)
          (gaussianWitnessWord γ j) (gaussianWitnessWord γ j)))

/-- Complete proof of `GlobalAlignmentKernelPSDCharacterizationStatement`. -/
theorem globalAlignmentKernel_psd_characterization :
    GlobalAlignmentKernelPSDCharacterizationStatement := by
  refine ⟨fun _ _ hk ↦ globalAlignmentKernel_psd_equiv hk, fun γ hγ ↦ ?_⟩
  have ⟨hlb, hub⟩ := gaussianWitness_quadraticForm_bounds hγ
  exact ⟨hlb, hub, not_isKernelPSD_globalAlignmentKernel_gaussian hγ,
    fun _ _ hij ↦ gaussianWitness_two_word_det_pos hγ hij⟩

/-! ## Settled questions -/

/-- **PSD Characterization of the Global Alignment Kernel and All-Bandwidth Four-Word Gaussian
Certificate** (proving the general converse to Cuturi–Vert–Birkenes–Matsui 2007 Theorem 1 and
verifying an explicit 4-word length-2 rational certificate for the non-PSDness of the
squared-Euclidean Gaussian global alignment kernel at every `γ > 0`, without claiming priority for
Gaussian indefiniteness itself): for any symmetric nonnegative local kernel `k : α → α → ℝ`, the
path-sum global alignment kernel `K` is PSD on all nonempty words iff `K` is PSD on all constant
words (mixing lengths) iff `h = k / (1 + k)` is PSD on `α`; and for every `γ > 0`, the Gaussian
local kernel `k_γ(x, y) = exp(-(x - y)^2 / (2 γ))` admits 4 length-2 words `(s i, s (i + 5))`
(`s = sqrt(2 γ log(16 / 15))`) with third-difference weights `(1, -3, 3, -1)` whose Gram quadratic
form lies strictly in `(-21 / 1000, -1 / 50)` while all six two-word principal determinants remain
strictly positive. See the priority and scope note above for exact attribution and bounds.
Settled by `globalAlignmentKernel_psd_characterization`. -/
@[open_question, search_keys "global alignment kernel" "positive semidefinite" "geometric divisibility" "Cuturi" "Blondel Mensch Vert" "soft-DTW" "Gaussian counterexample"]
def GlobalAlignmentKernelPSDCharacterization : Prop :=
  GlobalAlignmentKernelPSDCharacterizationStatement

/-- Proof of `GlobalAlignmentKernelPSDCharacterization` from
`globalAlignmentKernel_psd_characterization`. -/
theorem globalAlignmentKernelPSDCharacterization_proved :
    GlobalAlignmentKernelPSDCharacterization :=
  globalAlignmentKernel_psd_characterization

end TruthMines.GlobalAlignmentKernel
