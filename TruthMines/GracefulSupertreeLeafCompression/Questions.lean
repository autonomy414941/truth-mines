import TruthMines.Frontier
import TruthMines.GracefulSupertreeLeafCompression.PrescribedLabelLobsterCounterexample

/-!
# Named Questions and Frontier for the Graceful Tree Conjecture and Graceful Supertrees

This module registers settled reductions, height-ordered leading-leaf graceful supertree theorems,
the free-labeling `(3 * m - D) / 2` graceful supertree size bound for finite lobsters, the
refutation of Okechukwu's (`arXiv:2611.01340v1`, Section 5, p. 9) prescribed-label completion
question for Barrientos–Krop left-layered lobster labelings, and remaining open problems around the
**Ringel–Kotzig Graceful Tree Conjecture** (1963; Rosa 1967; Golomb 1972) and the **Graceful
Supertree Embedding Problem** (`s(T)`, Acharya 1982; Van Bussel 2002; Barrientos–Krop 2017;
Sethuraman–Ragukumar–Slater 2017; Okechukwu `arXiv:2611.01340v1`, October 2026).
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

/-- **In-Span Graceful Supertree Completion for Arbitrary Finite Trees and Exact Caterpillar
Gracefulness**:
1. Every finite tree `T` with `m ≥ 1` edges rooted at `r` embeds into a graceful supertree of exact
   size `M = 2m + 1 - ecc(r) - t_{ecc(r)} - leadingLeafSaving` (and for diameter `D`, `s(T) ≤
   2m - D`, strictly improving Okechukwu's `2m + 1 - ecc(r) - t_{ecc(r)}` bound whenever any
   intermediate BFS level has a leading leaf).
2. Every finite caterpillar `T` on `m + 1` vertices collapses to `s(T) = m` and admits a graceful
   labeling `f : V → Fin (m + 1)` (Rosa 1967). -/
@[open_question, search_keys "2611.01340" "graceful supertree completion" "Rosa caterpillar graceful"]
def HeightOrderedLeadingLeafGracefulSupertreeTheorem : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) (r : V) (m : ℕ)
      (hT : T.IsTree) (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1),
    let hh := rootEccentricity_pos_of_edge_pos hT r hm hcard
    let S := bfsLevelSystem hT r hh
    HasGracefulSupertreeOfSize T S.compressedSpan ∧
      m ≤ S.compressedSpan ∧
      S.compressedSpan = 2 * m + 1 - rootEccentricity T r - S.t (rootEccentricity T r) -
        S.leadingLeafSaving) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) (m D : ℕ),
    T.IsTree → 1 ≤ m → Fintype.card V = m + 1 → IsGraphDiameter T D →
    ∃ M : ℕ, M ≤ 2 * m - D ∧ HasGracefulSupertreeOfSize T M) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m : ℕ),
    IsCaterpillarGraph T → Fintype.card V = m + 1 →
    HasGracefulSupertreeOfSize T m ∧ ∃ f : V → Fin (m + 1), IsGracefulLabeling T m f)

theorem heightOrderedLeadingLeafGracefulSupertreeTheorem_proved :
    HeightOrderedLeadingLeafGracefulSupertreeTheorem :=
  ⟨fun _ _ _ _ r _ hT hm hcard => hasGracefulSupertreeOfSize_bfs_leading_leaf hT r hm hcard,
   fun _ _ _ _ _ _ hT hm hcard hdiam => hasGracefulSupertreeOfSize_two_edges_sub_diam hT hm hcard hdiam,
   fun _ _ _ _ _ _ hcat hcard =>
    ⟨caterpillar_hasGracefulSupertreeOfSize_edges hcat hcard,
     caterpillar_exists_isGracefulLabeling hcat hcard⟩⟩

/-- **Free-Labeling Lobster Graceful Supertree Size Bound (`s(T) ≤ ⌊(3m - diam(T)) / 2⌋`)**:
Every finite lobster `T` with `m ≥ 1` edges and diameter `D` embeds as a subtree of a graceful tree
with at most `(3 * m - D) / 2` edges when the construction is allowed to choose the vertex labels
(`HasGracefulSupertreeOfSize`), matching the range-relaxed span bound of Barrientos and Krop
(*Graphs Combin.* 33, 2017, Theorem 2.4). -/
@[open_question, search_keys "2611.01340" "graceful supertree lobster" "Barrientos Krop 3m-D"]
def LobsterGracefulSupertreeThreeHalvesBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m D : ℕ),
    IsLobsterGraph T → 1 ≤ m → Fintype.card V = m + 1 → IsGraphDiameter T D →
    ∃ M : ℕ, M ≤ (3 * m - D) / 2 ∧ HasGracefulSupertreeOfSize T M

theorem lobsterGracefulSupertreeThreeHalvesBound_proved :
    LobsterGracefulSupertreeThreeHalvesBound :=
  fun _ _ _ _ _ _ _ hlob hm hcard hdiam =>
    lobster_hasGracefulSupertreeOfSize_three_halves hlob hm hcard hdiam

/-- **Okechukwu's Prescribed-Label Barrientos–Krop Lobster Supertree Completion Question**
(Okechukwu `arXiv:2611.01340v1`, Section 5, p. 9; Barrientos and Krop `arXiv:1402.0196`, Theorem
2.2, p. 6):
For every finite lobster `T` with `m ≥ 1` edges and diameter `D` and every valid Barrientos–Krop
left-layered representation `L : LeftLayeredRepresentation T D` whose Theorem 2.2 labeling
`L.bkLabel` is range-relaxed graceful on `{0, ..., m + L.totalExcess}`, does `T` admit an in-span
graceful supertree completion of size `m + L.totalExcess` whose host labeling agrees with
`L.bkLabel` on every original vertex of `T`? (Refuted on the subdivided three-leaf star `S(K_{1,3})`,
where `m = 6`, `D = 4`, and `m + L.totalExcess = (3m - D) / 2 = 7`.) -/
@[open_question, search_keys "2611.01340" "1402.0196" "range-relaxed lobster labelings admit completion to graceful supertrees"]
def OkechukwuPrescribedLobsterSupertreeCompletionQuestion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
      (m D : ℕ) (L : LeftLayeredRepresentation T D),
    IsLobsterGraph T →
    1 ≤ m →
    Fintype.card V = m + 1 →
    IsGraphDiameter T D →
    IsRangeRelaxedGraceful T (m + L.totalExcess) L.bkLabel →
    HasPrescribedGracefulSupertreeOfSize T (m + L.totalExcess) L.bkLabel

theorem okechukwuPrescribedLobsterSupertreeCompletionQuestion_refuted :
    ¬ OkechukwuPrescribedLobsterSupertreeCompletionQuestion := by
  intro hall
  have hspan : 6 + subdividedClawLayered.totalExcess = 7 := by
    rw [subdividedClawLayered_totalExcess_eq]
  have hrr : IsRangeRelaxedGraceful subdividedClawGraph
      (6 + subdividedClawLayered.totalExcess) subdividedClawLayered.bkLabel := by
    rw [hspan]
    exact subdividedClawBkLabel_isRangeRelaxedGraceful
  have hpresc :=
    hall (Fin 7) subdividedClawGraph 6 4 subdividedClawLayered
      subdividedClawGraph_isLobsterGraph (by omega) (Fintype.card_fin 7)
      subdividedClawGraph_isGraphDiameter hrr
  rw [hspan] at hpresc
  exact not_hasPrescribedGracefulSupertreeOfSize_subdividedClaw hpresc

/-! ## Open questions -/

/-- **Ringel–Kotzig Graceful Tree Conjecture** (Ringel 1963; Rosa 1967):
Every finite tree `T` on `m + 1` vertices admits a graceful labeling `f : V → Fin (m + 1)`. -/
@[open_question, search_keys "graceful-tree-conjecture" "Ringel-Kotzig graceful tree conjecture"]
def RingelKotzigGracefulTreeConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m : ℕ),
    T.IsTree → Fintype.card V = m + 1 →
    ∃ f : V → Fin (m + 1), IsGracefulLabeling T m f

/-- **Van Bussel–Okechukwu Uniform Sub-`2m` Graceful Supertree Question**
(Van Bussel 2002; Okechukwu `arXiv:2611.01340v1`, Section 5, eq. (16)):
Do there exist integer constants `p < 2 * q` (`1 ≤ q`) and `K : ℕ` such that every finite tree `T`
with `m ≥ 1` edges embeds into a graceful supertree with at most `(p * m) / q + K` edges? -/
@[open_question, search_keys "2611.01340" "van Bussel relaxed graceful" "sub-2m graceful supertree"]
def UniformSubDoubleGracefulSupertreeQuestion : Prop :=
  ∃ p q K : ℕ, 1 ≤ q ∧ p < 2 * q ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m : ℕ),
      T.IsTree → 1 ≤ m → Fintype.card V = m + 1 →
      ∃ M : ℕ, M ≤ (p * m) / q + K ∧ HasGracefulSupertreeOfSize T M

end TruthMines.GracefulSupertreeLeafCompression
