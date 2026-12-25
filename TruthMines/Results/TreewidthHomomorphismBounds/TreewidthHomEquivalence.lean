module

public import TruthMines.Results.TreewidthHomomorphismBounds.Defs
public import TruthMines.Results.TreewidthHomomorphismBounds.HomomorphismSoundness
public import TruthMines.Results.TreewidthHomomorphismBounds.SubspaceClosureBound

/-!
# `log n`-Free `2^{O_k(n^{k-1})}` Witness-Order Upper Bounds for Bounded-Treewidth Homomorphism Distinguishability

Establishes the quantitative Dvořák–Weisfeiler–Leman equivalence with a `log n`-free exponential
upper bound `|V(H)| ≤ k^{12 n^{k-1}} = 2^{(12 log₂ k) n^{k-1}} = 2^{O_k(n^{k-1})}` across all
dimensions `k ≥ 2` for both vertex-colored (`ColoredGraph`) and uncolored (`SimpleGraph`) finite
simple graphs of order at most `n`:

* **Vertex-colored graphs (`k ≥ 2`)**: removes the logarithmic factor in the exponent of
  Radu Curticapean, Mingjun Liu, Daniel Neuen, and Tim Seppelt (*"Lower Bounds for the
  Weisfeiler–Leman Algorithm via Implicit Parity Systems"*, `lax-119563`, draft, Nov. 2026:
  `2^{O_k(n^{k-1} log n)}`). For every fixed `k ≥ 3`, `k^{12 n^{k-1}} = 2^{O_k(n^{k-1})}` matches
  their `2^{Ω_k(n^{k-1})}` colored lower bound (`Lax119563.WitnessLowerBound`) up to a `k`-dependent
  constant factor in the exponent across infinitely many graph orders `n`, and for `k = 2` improves
  the colored upper bound from `2^{O(n log n)}` to `2^{12 n} = 2^{O(n)}`.
* **Uncolored simple graphs (`k ≥ 2`)**: improves both Tim Seppelt's *MFCS 2024* Theorem 13
  homomorphism-tensor span bound `max{(k + 1)^{2 C n^{k+1}}, 2 C n^{k+1}} = 2^{O_k(n^{k+1})}` (for
  `(k + 1)`-recognizability index `C`) and the `2^{O_k(n^{k-1} log n)}` uncolored bound of
  Curticapean, Liu, Neuen, and Seppelt (`Lax119563.UncoloredWitnessUpperBound`) to
  `k^{12 n^{k-1}} = 2^{O_k(n^{k-1})}` (giving `2^{12 n} = 2^{O(n)}` at `k = 2`), and for every fixed
  `k ≥ 3` narrows the uncolored exponent range relative to the lower bounds of Moritz Lichter and
  Harry Vinall-Smeeth (`arXiv:2611.03579`, Nov. 2026, Theorems 1 and 85: `2^{Ω(n^{k/2})}` on
  infinitely many orders) from `[n^{k/2}, n^{k-1} log n]` to `[n^{k/2}, n^{k-1}]`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TreewidthHomomorphismBounds

/-- `log n`-free quantitative Dvořák–Weisfeiler–Leman equivalence for vertex-colored finite simple
graphs under `(k + 1)`-extension-augmented `k`-WL (`k ≥ 2`), with witnessing graph order bounded
by `twLogFreeWitnessBound n k = k^{12 n^{k-1}}`. -/
theorem coloredKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le_aux
    {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (h₁ : Fintype.card V₁ ≤ n) (h₂ : Fintype.card V₂ ≤ n) :
    coloredKwlDistinguishable k G₁ G₂ ↔
      ∃ (m : ℕ) (H : ColoredGraph (Fin m)),
        HasTreewidthAtMost k H.graph ∧ m ≤ twLogFreeWitnessBound n k ∧
          coloredHomCount H G₁ ≠ coloredHomCount H G₂ := by
  constructor
  · exact exists_colored_treewidth_witness_of_distinguishable hk G₁ G₂ h₁ h₂
  · rintro ⟨m, H, htw, _, hne⟩
    by_contra hind
    exact hne (coloredHomCount_eq_of_not_coloredKwlDistinguishable (by omega : 1 ≤ k)
      G₁ G₂ H htw hind)

/-- `log n`-free quantitative Dvořák–Weisfeiler–Leman equivalence for vertex-colored finite simple
graphs under pure tuple-replacement `k`-WL (`k ≥ 2`), with witnessing graph order bounded by
`twLogFreeWitnessBound n k = k^{12 n^{k-1}}`. -/
theorem coloredPureKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le_aux
    {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (h₁ : Fintype.card V₁ ≤ n) (h₂ : Fintype.card V₂ ≤ n) :
    coloredPureKwlDistinguishable k G₁ G₂ ↔
      ∃ (m : ℕ) (H : ColoredGraph (Fin m)),
        HasTreewidthAtMost k H.graph ∧ m ≤ twLogFreeWitnessBound n k ∧
          coloredHomCount H G₁ ≠ coloredHomCount H G₂ := by
  rw [← coloredKwlDistinguishable_iff_coloredPureKwlDistinguishable hk]
  exact coloredKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le_aux hk G₁ G₂ h₁ h₂

/-- `log n`-free quantitative Dvořák–Weisfeiler–Leman equivalence for uncolored finite simple
graphs under `(k + 1)`-extension-augmented `k`-WL (`k ≥ 2`), with witnessing graph order bounded
by `twLogFreeWitnessBound n k = k^{12 n^{k-1}}`. -/
theorem kwlDistinguishable_iff_exists_treewidth_hom_ne_le_aux
    {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h₁ : Fintype.card V₁ ≤ n) (h₂ : Fintype.card V₂ ≤ n) :
    kwlDistinguishable k G₁ G₂ ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        HasTreewidthAtMost k H ∧ m ≤ twLogFreeWitnessBound n k ∧
          homCount H G₁ ≠ homCount H G₂ := by
  constructor
  · exact exists_uncolored_treewidth_witness_of_distinguishable hk G₁ G₂ h₁ h₂
  · rintro ⟨m, H, htw, _, hne⟩
    by_contra hind
    exact hne (homCount_eq_of_not_kwlDistinguishable (by omega : 1 ≤ k) G₁ G₂ H htw hind)

/-- `log n`-free quantitative Dvořák–Weisfeiler–Leman equivalence for uncolored finite simple
graphs under pure tuple-replacement `k`-WL (`k ≥ 2`), with witnessing graph order bounded by
`twLogFreeWitnessBound n k = k^{12 n^{k-1}}`. -/
theorem pureKwlDistinguishable_iff_exists_treewidth_hom_ne_le_aux
    {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h₁ : Fintype.card V₁ ≤ n) (h₂ : Fintype.card V₂ ≤ n) :
    pureKwlDistinguishable k G₁ G₂ ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        HasTreewidthAtMost k H ∧ m ≤ twLogFreeWitnessBound n k ∧
          homCount H G₁ ≠ homCount H G₂ := by
  rw [← kwlDistinguishable_iff_pureKwlDistinguishable hk]
  exact kwlDistinguishable_iff_exists_treewidth_hom_ne_le_aux hk G₁ G₂ h₁ h₂

end TruthMines.Results.TreewidthHomomorphismBounds
