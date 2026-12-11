import TruthMines.Frontier
import TruthMines.GracefulSupertreeLeafCompression.LeadingLeafCompression

/-!
# Named Questions and Frontier for the Graceful Tree Conjecture and Graceful Supertrees

This module registers settled reductions, height-ordered leading-leaf compression bounds, and open
problems around the **Ringel–Kotzig Graceful Tree Conjecture** (1963; Rosa 1967; Golomb 1972) and
the **Graceful Supertree Embedding Problem** (`s(T)`, Acharya 1982; Sethuraman–Ragukumar–Slater
2017; Van Bussel 2002; Barrientos–Krop 2017; Okechukwu `arXiv:2611.01340v1`, October 2026).
-/

set_option autoImplicit false

namespace TruthMines.GracefulSupertreeLeafCompression

/-! ## Settled questions -/

/-- **Equivalence of the Graceful Tree Conjecture with `s(T) = m` and Range-Relaxed Sandwich**:
For every finite tree `T` on `m + 1` vertices, `T` embeds into a graceful supertree of `m` edges if
and only if `T` itself admits a graceful labeling; moreover, every graceful supertree of size `M`
restricts to a range-relaxed graceful labeling of span `M`, and every range-relaxed graceful
labeling of span `M` satisfies `|E(T)| ≤ M` (`m ≤ grac(T) ≤ s(T)`). -/
@[open_question, search_keys "graceful-tree-conjecture" "2611.01340" "graceful supertree equivalence"]
def GracefulSupertreeConjectureEquivalence : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m : ℕ),
    T.IsTree → Fintype.card V = m + 1 →
    (HasGracefulSupertreeOfSize T m ↔ ∃ f : V → Fin (m + 1), IsGracefulLabeling T m f)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (M : ℕ),
    HasGracefulSupertreeOfSize T M →
    ∃ f : V → ℕ, IsRangeRelaxedGraceful T M f ∧ T.edgeFinset.card ≤ M)

theorem gracefulSupertreeConjectureEquivalence_proved :
    GracefulSupertreeConjectureEquivalence :=
  ⟨fun _ _ _ _ _ _ hT hV => hasGracefulSupertreeOfSize_iff_graceful_of_isTree hT hV,
   fun _ _ _ _ _ _ hS =>
    let ⟨f, hf⟩ := exists_rangeRelaxedGraceful_of_gracefulSupertree hS
    ⟨f, hf, edgeCard_le_of_isRangeRelaxedGraceful hf⟩⟩

/-- **Height-Ordered Leading-Leaf Compression, Parity-Boundary Telescoping, Caterpillar Collapse,
Lobster `(3m - D) / 2` Bound, and Acyclic Host-Window Separation**:
In every height-ordered BFS level system `S` of height `h ≥ 1`, compressing the `jf(i)` leading
leaves out of every intermediate level `1 ≤ i < h` produces a span
`M(S) = 2m + 1 - h - t_h - ∑_{i = 1}^{h - 1} jf(i)` satisfying:
1. `m ≤ M(S) ≤ 2m + 1 - h - t_h` (strictly smaller than Okechukwu's `2m + 1 - h - t_h` bound
   whenever `0 < ∑_{i = 1}^{h - 1} jf(i)`),
2. exact parity-boundary telescoping `(levelPos(h - 1) + t_{h - 1} - 1) + (levelPos h + t_h - 1) =
   M(S)`,
3. exact `M(S) = m` collapse across all caterpillar level systems (`jf(i) = t_i - 1`),
4. `M(S) = 2m + 2 - L - h ≤ (3m - h) / 2` across all diameter-endpoint lobster level systems, and
5. strict acyclic host-window bounds `levelPos i + t_i ≤ rawHost < M(S) + 1 - levelPos(i + 1)` for
   every auxiliary index `(i, j)` (`1 ≤ i < h`, `jf(i) < j < t_i`). -/
@[open_question, search_keys "2611.01340" "graceful supertrees" "leading leaf compression"]
def LeadingLeafCompressedSpanAndAcyclicHostBounds : Prop :=
  ∀ (h : ℕ) (S : HeightOrderedLevelSystem h),
    (S.edgeCount ≤ S.compressedSpan ∧ S.compressedSpan ≤ S.okechukwuSpan) ∧
    ((S.levelPos (h - 1) + S.t (h - 1) - 1) + (S.levelPos h + S.t h - 1) = S.compressedSpan) ∧
    ((∀ i : ℕ, 1 ≤ i → i < h → S.jf i = S.t i - 1) → S.compressedSpan = S.edgeCount) ∧
    (∀ totalLeaves : ℕ,
      totalLeaves = 1 + S.leadingLeafSaving + S.t h →
      S.edgeCount + 4 ≤ 2 * totalLeaves + h →
      S.compressedSpan = 2 * S.edgeCount + 2 - totalLeaves - h ∧
        S.compressedSpan ≤ (3 * S.edgeCount - h) / 2) ∧
    (∀ i j : ℕ, i < h → S.jf i < j → j < S.t i →
      S.levelPos i + S.t i ≤ S.levelPos i + S.t i + S.childPrefix i j - 1 ∧
      S.levelPos i + S.t i + S.childPrefix i j - 1 < S.compressedSpan + 1 - S.levelPos (i + 1))

theorem leadingLeafCompressedSpanAndAcyclicHostBounds_proved :
    LeadingLeafCompressedSpanAndAcyclicHostBounds :=
  fun _ S =>
    ⟨S.compressedSpan_bounds,
     S.parity_endpoint_sum_eq_compressedSpan,
     fun hcat => S.compressedSpan_eq_edgeCount_of_caterpillar_levels hcat,
     fun _ hL hlob => S.compressedSpan_lobster_bound hL hlob,
     fun _ _ hi hj1 hj2 => S.host_raw_strict_acyclic_window hi hj1 hj2⟩

/-! ## Open questions and active Stage-2 frontier -/

/-- **Ringel–Kotzig Graceful Tree Conjecture** (Ringel 1963; Rosa 1967):
Every finite tree `T` on `m + 1` vertices admits a graceful labeling `f : V → Fin (m + 1)`. -/
@[open_question, search_keys "graceful-tree-conjecture" "Ringel-Kotzig graceful tree conjecture"]
def RingelKotzigGracefulTreeConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m : ℕ),
    T.IsTree → Fintype.card V = m + 1 →
    ∃ f : V → Fin (m + 1), IsGracefulLabeling T m f

/-- **Okechukwu's Lobster Graceful Supertree Question (`s(T) ≤ ⌊(3m - diam(T)) / 2⌋`)**
(`arXiv:2611.01340v1`, Section 5; upgrading Barrientos and Krop, *Graphs Combin.* 33, 2017,
Theorem 2.4, from range-relaxed labelings to genuine graceful supertrees — our active Stage-2
graph-completion target via `HeightOrderedLevelSystem`):
Does every finite lobster `T` with `m ≥ 1` edges and diameter `D` embed as a subtree of a graceful
tree with at most `(3 * m - D) / 2` edges? -/
@[open_question, search_keys "2611.01340" "graceful supertree lobster" "Barrientos Krop 3m-D"]
def LobsterGracefulSupertreeThreeHalvesQuestion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m D : ℕ),
    IsLobsterGraph T → 1 ≤ m → Fintype.card V = m + 1 → IsGraphDiameter T D →
    ∃ M : ℕ, M ≤ (3 * m - D) / 2 ∧ HasGracefulSupertreeOfSize T M

/-- **Van Bussel–Okechukwu Uniform Sub-`2m` Graceful Supertree Question**
(Van Bussel 2002; Okechukwu `arXiv:2611.01340v1`, Section 5, eq. (16)):
Do there exist rational/integer constants `p < 2 * q` (`1 ≤ q`) and `K : ℕ` such that every finite
tree `T` with `m ≥ 1` edges embeds into a graceful supertree with at most `(p * m) / q + K` edges? -/
@[open_question, search_keys "2611.01340" "van Bussel relaxed graceful" "sub-2m graceful supertree"]
def UniformSubDoubleGracefulSupertreeQuestion : Prop :=
  ∃ p q K : ℕ, 1 ≤ q ∧ p < 2 * q ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m : ℕ),
      T.IsTree → 1 ≤ m → Fintype.card V = m + 1 →
      ∃ M : ℕ, M ≤ (p * m) / q + K ∧ HasGracefulSupertreeOfSize T M

end TruthMines.GracefulSupertreeLeafCompression
