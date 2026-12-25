module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Dist
public import TruthMines.Results.GracefulSupertreeLeafCompression.Statement.BfsLevelSystem

/-!
# Statements for Graceful Supertree Embeddings, Leading-Leaf Compression, and Lobsters

This module defines graceful labelings, range-relaxed graceful labelings, free- and
prescribed-label graceful supertree embeddings, graph diameter, caterpillars, lobsters, and
Barrientos–Krop left-layered tree representations, and states the five main claims proved in
`Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GracefulSupertreeLeafCompression

/-- Induced absolute edge difference `|f(u) - f(v)|` on an unordered pair `e : Sym2 V`. -/
def edgeLabelDiff {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩

/-- A **range-relaxed graceful labeling** of `G` with span `M` (Van Bussel 2002): an injective
map `f : V → ℕ` taking values in `{0, ..., M}` whose induced edge differences are pairwise
distinct across `G.edgeSet`. -/
def IsRangeRelaxedGraceful {V : Type*} (G : SimpleGraph V) (M : ℕ) (f : V → ℕ) : Prop :=
  Function.Injective f ∧
    (∀ v : V, f v ≤ M) ∧
    Set.InjOn (edgeLabelDiff f) G.edgeSet

/-- A **graceful labeling** of a graph `G` with `M` edges: a bijection `f : V → Fin (M + 1)`
whose edge differences are pairwise distinct on `G.edgeSet` (and, when `|E(G)| = M`, exhaust
`{1, ..., M}`). -/
def IsGracefulLabeling {V : Type*} (G : SimpleGraph V) (M : ℕ) (f : V → Fin (M + 1)) : Prop :=
  Function.Bijective f ∧
    Set.InjOn (edgeLabelDiff (fun v => (f v).val)) G.edgeSet

/-- `T` embeds as a subtree of a graceful tree of `M` edges (`s(T) ≤ M`), where the construction is
free to choose the host vertex labels. -/
def HasGracefulSupertreeOfSize {V : Type*} (T : SimpleGraph V) (M : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
    (_ : DecidableRel H.Adj),
    H.IsTree ∧
      Fintype.card W = M + 1 ∧
      (∃ ι : V → W, Function.Injective ι ∧ ∀ ⦃u v : V⦄, T.Adj u v → H.Adj (ι u) (ι v)) ∧
      ∃ F : W → Fin (M + 1), IsGracefulLabeling H M F

/-- `T` equipped with a prescribed vertex labeling `f : V → ℕ` admits an in-span graceful supertree
completion of `M` edges whose host labeling agrees with `f` on every original vertex of `T`
(Okechukwu `arXiv:2611.01340v1`, §5, p. 9). -/
def HasPrescribedGracefulSupertreeOfSize {V : Type*} (T : SimpleGraph V) (M : ℕ)
    (f : V → ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
    (_ : DecidableRel H.Adj),
    H.IsTree ∧
      Fintype.card W = M + 1 ∧
      ∃ (ι : V → W) (F : W → Fin (M + 1)),
        Function.Injective ι ∧
        (∀ ⦃u v : V⦄, T.Adj u v → H.Adj (ι u) (ι v)) ∧
        IsGracefulLabeling H M F ∧
        ∀ v : V, (F (ι v)).val = f v

/-- `D` is the graph diameter of `G` (`max_{u, v} dist_G(u, v) = D`). -/
def IsGraphDiameter {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  (∃ u v : V, G.dist u v = D) ∧ ∀ u v : V, G.dist u v ≤ D

/-- A **caterpillar** is a tree containing a central path `spine` such that every vertex lies at
distance at most `1` from `spine`. -/
def IsCaterpillarGraph {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧
    ∃ (k : ℕ) (spine : Fin (k + 1) → V),
      Function.Injective spine ∧
      (∀ i : Fin k, T.Adj (spine i.castSucc) (spine i.succ)) ∧
      ∀ v : V, ∃ i : Fin (k + 1), T.dist v (spine i) ≤ 1

/-- A **lobster** is a tree containing a central path `spine` such that every vertex lies at
distance at most `2` from `spine`. -/
def IsLobsterGraph {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧
    ∃ (k : ℕ) (spine : Fin (k + 1) → V),
      Function.Injective spine ∧
      (∀ i : Fin k, T.Adj (spine i.castSucc) (spine i.succ)) ∧
      ∀ v : V, ∃ i : Fin (k + 1), T.dist v (spine i) ≤ 2

/-- Parameter `B = ∑_{j = 0}^{⌊d / 2⌋} (n_{d - 2j} + ex_{d - 2j})` from Barrientos and Krop's
proof of Theorem 2.2 (`arXiv:1402.0196`, p. 6). -/
def barrientosKropBase (d : ℕ) (n ex : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d / 2 + 1), (n (d - 2 * j) + ex (d - 2 * j))

/-- Barrientos and Krop's (`arXiv:1402.0196`, Theorem 2.2, p. 6) level-wise vertex labeling of a
left-layered tree of diameter `d` with level sizes `n` and level excesses `ex`. -/
def barrientosKropLevelLabel (d : ℕ) (n ex : ℕ → ℕ) (level rank : ℕ) : ℕ :=
  if (d - level) % 2 = 0 then
    let i := (d - level) / 2
    (∑ j ∈ Finset.Icc 1 i, (n (d + 2 - 2 * j) + ex (d + 2 - 2 * j))) + n level - 1 - rank
  else
    let i := (d + 1 - level) / 2
    barrientosKropBase d n ex +
      (∑ j ∈ Finset.Icc i ((d + 1) / 2), (n (d + 1 - 2 * j) + ex (d + 1 - 2 * j))) -
      n level + rank

/-- A **Barrientos–Krop left-layered representation** (`arXiv:1402.0196`, Section 2, pp. 4–6) of a
finite tree `T` of diameter `d`. -/
structure LeftLayeredRepresentation {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (d : ℕ) where
  root : V
  levels : ℕ → List V
  ex : ℕ → ℕ
  hpendant_root : (T.neighborFinset root).card = 1 ∧ rootEccentricity T root = d
  hlevel_zero : levels 0 = [root]
  hlevel_gt : ∀ ℓ : ℕ, d < ℓ → levels ℓ = []
  hlevel_nonempty : ∀ ℓ : ℕ, ℓ ≤ d → 1 ≤ (levels ℓ).length
  hlevel_nodup : ∀ ℓ : ℕ, (levels ℓ).Nodup
  hmem_iff_dist : ∀ (ℓ : ℕ) (v : V), v ∈ levels ℓ ↔ T.dist root v = ℓ
  hsibling_order :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ d →
      ∀ (p : V) (a b : Fin (levels ℓ).length),
        isTreeParent T root p ((levels ℓ)[a.val]'a.isLt) →
        isTreeParent T root p ((levels ℓ)[b.val]'b.isLt) →
        (subtreeHeight T root ((levels ℓ)[a.val]'a.isLt) <
            subtreeHeight T root ((levels ℓ)[b.val]'b.isLt) ∨
          (subtreeHeight T root ((levels ℓ)[a.val]'a.isLt) =
              subtreeHeight T root ((levels ℓ)[b.val]'b.isLt) ∧
            (T.neighborFinset ((levels ℓ)[b.val]'b.isLt)).card <
              (T.neighborFinset ((levels ℓ)[a.val]'a.isLt)).card)) →
        a.val < b.val
  hplanar_order :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ d →
      ∀ (pa pb : Fin (levels (ℓ - 1)).length) (ca cb : Fin (levels ℓ).length),
        pa.val < pb.val →
        isTreeParent T root ((levels (ℓ - 1))[pa.val]'pa.isLt) ((levels ℓ)[ca.val]'ca.isLt) →
        isTreeParent T root ((levels (ℓ - 1))[pb.val]'pb.isLt) ((levels ℓ)[cb.val]'cb.isLt) →
        ca.val < cb.val
  hex_zero : ex 0 = 0
  hex_gt : ∀ ℓ : ℕ, d < ℓ → ex ℓ = 0
  hex_zero_of_close :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d →
      (∀ (k : ℕ) (hk : k + 1 < (levels ℓ).length),
        T.dist ((levels ℓ)[k]'(Nat.lt_of_succ_lt hk)) ((levels ℓ)[k + 1]'hk) ≤ 2) →
      ex ℓ = 0
  hex_first_far :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ d →
      ∀ (k : ℕ) (hk : k + 1 < (levels ℓ).length),
        2 < T.dist ((levels ℓ)[k]'(Nat.lt_of_succ_lt hk)) ((levels ℓ)[k + 1]'hk) →
        (∀ (j : ℕ) (hj : j < k),
          T.dist ((levels ℓ)[j]'(lt_trans hj (Nat.lt_of_succ_lt hk)))
            ((levels ℓ)[j + 1]'(lt_trans (Nat.succ_lt_succ hj) hk)) ≤ 2) →
        ∀ (p : Fin (levels (ℓ - 1)).length),
          isTreeParent T root ((levels (ℓ - 1))[p.val]'p.isLt)
            ((levels ℓ)[k]'(Nat.lt_of_succ_lt hk)) →
          ex ℓ = (levels (ℓ - 1)).length - 1 - p.val

namespace LeftLayeredRepresentation

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {d : ℕ}
  (L : LeftLayeredRepresentation T d)

/-- Cardinality `n_ℓ = |L_ℓ|` of level `ℓ`. -/
def levelSize (ℓ : ℕ) : ℕ :=
  (L.levels ℓ).length

/-- Total tree excess `ex(T) = ∑_{ℓ = 0}^d ex_ℓ` (`arXiv:1402.0196`, p. 4). -/
def totalExcess : ℕ :=
  ∑ ℓ ∈ Finset.range (d + 1), L.ex ℓ

/-- Computable level index of `v` in `L` (equal to `T.dist L.root v`). -/
def levelOf (v : V) : ℕ :=
  ((List.range (d + 1)).find? (fun ℓ => decide (v ∈ L.levels ℓ))).getD 0

/-- Left-to-right rank `0 ≤ r < n_ℓ` of `v` within its level `L_{levelOf v}`. -/
def rankOf (v : V) : ℕ :=
  (L.levels (L.levelOf v)).idxOf v

/-- Barrientos and Krop's Theorem 2.2 vertex labeling `V → ℕ` associated to `L`. -/
def bkLabel (v : V) : ℕ :=
  barrientosKropLevelLabel d L.levelSize L.ex (L.levelOf v) (L.rankOf v)

end LeftLayeredRepresentation

namespace Claim

/-- **Equivalence of the Graceful Tree Conjecture with `s(T) = m` and Range-Relaxed Sandwich**:
For every finite tree `T` on `m + 1` vertices, `T` embeds into a graceful supertree of `m` edges if
and only if `T` itself admits a graceful labeling; moreover, every graceful supertree of size `M`
restricts to a range-relaxed graceful labeling of span `M`, and every range-relaxed graceful
labeling of span `M` satisfies `|E(T)| ≤ M` (`m ≤ grac(T) ≤ s(T)`). -/
def gracefulSupertreeConjectureEquivalence_proved : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m : ℕ),
    T.IsTree → Fintype.card V = m + 1 →
    (HasGracefulSupertreeOfSize T m ↔ ∃ f : V → Fin (m + 1), IsGracefulLabeling T m f)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (M : ℕ),
    HasGracefulSupertreeOfSize T M →
    ∃ f : V → ℕ, IsRangeRelaxedGraceful T M f ∧ T.edgeFinset.card ≤ M)

/-- **Height-Ordered Leading-Leaf Compression, Parity-Boundary Telescoping, Caterpillar Collapse,
Lobster `(3m - D) / 2` Bound, and Acyclic Host-Window Separation**. -/
def leadingLeafCompressedSpanAndAcyclicHostBounds_proved : Prop :=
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

/-- **In-Span Graceful Supertree Completion for Arbitrary Finite Trees and Exact Caterpillar
Gracefulness**. -/
def heightOrderedLeadingLeafGracefulSupertreeTheorem_proved : Prop :=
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

/-- **Free-Labeling Lobster Graceful Supertree Size Bound (`s(T) ≤ ⌊(3m - diam(T)) / 2⌋`)**:
Every finite lobster `T` with `m ≥ 1` edges and diameter `D` embeds as a subtree of a graceful tree
with at most `(3 * m - D) / 2` edges when the construction is allowed to choose the vertex labels
(`HasGracefulSupertreeOfSize`), matching the range-relaxed span bound of Barrientos and Krop
(*Graphs Combin.* 33, 2017, Theorem 2.4). -/
def lobsterGracefulSupertreeThreeHalvesBound_proved : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (m D : ℕ),
    IsLobsterGraph T → 1 ≤ m → Fintype.card V = m + 1 → IsGraphDiameter T D →
    ∃ M : ℕ, M ≤ (3 * m - D) / 2 ∧ HasGracefulSupertreeOfSize T M

/-- **Refutation of Okechukwu's Prescribed-Label Barrientos–Krop Lobster Supertree Completion
Question** (Okechukwu `arXiv:2611.01340v1`, Section 5, p. 9; Barrientos and Krop
`arXiv:1402.0196`, Theorem 2.2, p. 6):
It is false that every finite lobster `T` with `m ≥ 1` edges and diameter `D` and every valid
Barrientos–Krop left-layered representation `L : LeftLayeredRepresentation T D` whose Theorem 2.2
labeling `L.bkLabel` is range-relaxed graceful on `{0, ..., m + L.totalExcess}` admits an in-span
graceful supertree completion of size `m + L.totalExcess` agreeing with `L.bkLabel` on every
original vertex of `T`. -/
def okechukwuPrescribedLobsterSupertreeCompletionQuestion_refuted : Prop :=
  ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
      (m D : ℕ) (L : LeftLayeredRepresentation T D),
    IsLobsterGraph T →
    1 ≤ m →
    Fintype.card V = m + 1 →
    IsGraphDiameter T D →
    IsRangeRelaxedGraceful T (m + L.totalExcess) L.bkLabel →
    HasPrescribedGracefulSupertreeOfSize T (m + L.totalExcess) L.bkLabel)

end Claim

end TruthMines.Results.GracefulSupertreeLeafCompression
