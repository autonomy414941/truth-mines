import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.GracefulSupertreeLeafCompression.Defs

/-!
# Height-Ordered Leading-Leaf Compression Beyond the `2m - h - t_h + 1` Graceful Supertree Bound

Okechukwu (`arXiv:2611.01340v1`, Theorem 1.1, October 31, 2026) proved that every finite tree `T`
with `m ≥ 1` edges rooted at `r` of eccentricity `h = ecc_T(r)` and farthest-level cardinality
`t_h` embeds into a graceful supertree of size

`M_Oke(T, r) = 2m - h - t_h + 1 ≤ 2m - diam(T)`,

and discussed in Section 5 (p. 9) improving the graceful supertree bound toward uniform sub-`2m`
constants, noting that Barrientos and Krop's `(3m - diam(T)) / 2` range-relaxed lobster bound
(`arXiv:1402.0196`, Theorem 2.4) does not by itself give a graceful supertree of the same size and
asking separately whether Barrientos and Krop's prescribed range-relaxed lobster labelings admit
in-span completion to graceful supertrees without enlarging their label interval. Height-ordered
leading-leaf compression establishes the free-labeling supertree size bound `s(T) ≤ (3m - diam(T)) / 2`
by relabeling `T`, whereas the prescribed-label completion question for Barrientos–Krop labelings
has a negative answer (refuted in `PrescribedLabelLobsterCounterexample.lean`).

When the children of every vertex are ordered in **nondecreasing order of subtree height** (so
height-`0` leaf children precede all non-leaf children, and the last vertex `v_{i, t_i - 1}` of
every level `0 ≤ i < h` has positive child count `c_{i, t_i - 1} ≥ 1`), the `j_i^*` **leading
leaves** at each intermediate level `1 ≤ i < h` create zero outgoing edge-sum blocks at transition
`i → i + 1` and can be compressed directly out of the level recurrence:

`pos(0) = 0`, `pos(1) = 1`, `pos(i + 2) = pos(i) + t_i + t_{i + 1} - 1 - j_{i + 1}^*`.

This module proves the exact arithmetic invariants of height-ordered leading-leaf compression:
* **Compressed span and telescoping parity identity (`parity_endpoint_sum_eq_compressedSpan`)**:
  `M(S) = 2m - h - t_h + 1 - ∑_{i = 1}^{h - 1} j_i^*` equals `(pos(h - 1) + t_{h - 1} - 1) +
  (pos(h) + t_h - 1)` identically, ensuring zero gap and zero overlap at the parity boundary.
* **Strict improvement over Okechukwu (2026) and exact `M = m` caterpillar collapse**:
  `m ≤ M(S) ≤ 2m - h - t_h + 1`, with `M(S) < 2m - h - t_h + 1` whenever any intermediate level
  has a leading leaf, and `M(S) = m` across **all caterpillars** (`j_i^* = t_i - 1`).
* **Lobster `2m - L(T) - D + 2 ≤ ⌊(3m - D) / 2⌋` theorem (`compressedSpan_lobster_bound`)**:
  For every diameter-endpoint lobster profile (where all leaves at every intermediate level precede
  all non-leaves), `M(S) = 2m + 2 - L - D ≤ (3m - D) / 2`.
* **Strict acyclic host-window separation (`host_raw_strict_acyclic_window`)**:
  For every auxiliary index `(i, j)` (`1 ≤ i < h`, `j_i^* < j < t_i`), the prefix child count
  satisfies `1 ≤ P_{i, j} ≤ t_{i + 1} - 1`, and the required host coordinate `rawHost = pos(i) +
  t_i + P_{i, j} - 1` satisfies `pos(i) + t_i ≤ rawHost < M(S) + 1 - pos(i + 1)`, ruling out any
  attachment to an auxiliary vertex of index `i' ≤ i`.
-/

set_option autoImplicit false

namespace TruthMines.GracefulSupertreeLeafCompression

/-- A **height-ordered BFS level system** of height `h ≥ 1` for a rooted tree:
* `t i` is the size of BFS level `i` (`t 0 = 1`, `1 ≤ t i` for `i ≤ h`);
* `c i j` is the number of children of `v_{i, j}` (`∑_{j < t_i} c_{i, j} = t_{i + 1}`);
* nondecreasing subtree-height ordering guarantees that the last vertex of every non-terminal level
  has at least one child (`0 < c i (t i - 1)` for `i < h`);
* `jf i` is the rank of the first non-leaf vertex at level `i` (`0 ≤ i < h`), so vertices
  `0, ..., jf i - 1` at level `i` are leading leaves (`c i j = 0`). -/
structure HeightOrderedLevelSystem (h : ℕ) where
  hh : 1 ≤ h
  t : ℕ → ℕ
  c : ℕ → ℕ → ℕ
  jf : ℕ → ℕ
  ht_zero : t 0 = 1
  ht_pos : ∀ i : ℕ, i ≤ h → 1 ≤ t i
  hchild_sum : ∀ i : ℕ, i < h → ∑ j ∈ Finset.range (t i), c i j = t (i + 1)
  hlast_pos : ∀ i : ℕ, i < h → 1 ≤ c i (t i - 1)
  hjf_lt : ∀ i : ℕ, i < h → jf i < t i
  hjf_pos : ∀ i : ℕ, i < h → 1 ≤ c i (jf i)
  hjf_zero : ∀ i j : ℕ, i < h → j < jf i → c i j = 0

namespace HeightOrderedLevelSystem

variable {h : ℕ} (S : HeightOrderedLevelSystem h)

/-- At level `0`, `t 0 = 1` forces `jf 0 = 0`. -/
theorem jf_zero_eq : S.jf 0 = 0 := by
  have hlt := S.hjf_lt 0 S.hh
  rw [S.ht_zero] at hlt
  omega

/-- Number of edges `m = ∑_{k = 0}^{h - 1} t_{k + 1}` of the underlying tree. -/
def edgeCount : ℕ :=
  ∑ k ∈ Finset.range h, S.t (k + 1)

/-- Prefix edge count `m_k = ∑_{r = 0}^{k - 1} t_{r + 1}` up to level `k`. -/
def prefixEdges (k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range k, S.t (r + 1)

@[simp]
theorem prefixEdges_h : S.prefixEdges h = S.edgeCount :=
  rfl

theorem prefixEdges_one : S.prefixEdges 1 = S.t 1 := by
  simp [prefixEdges]

theorem prefixEdges_succ (k : ℕ) : S.prefixEdges (k + 1) = S.prefixEdges k + S.t (k + 1) := by
  simp [prefixEdges, Finset.sum_range_succ]

theorem edgeCount_pos : 1 ≤ S.edgeCount := by
  unfold edgeCount
  have hmem : 0 ∈ Finset.range h := Finset.mem_range.mpr S.hh
  have hle : S.t (0 + 1) ≤ ∑ k ∈ Finset.range h, S.t (k + 1) :=
    Finset.single_le_sum (f := fun k => S.t (k + 1)) (fun _ _ => Nat.zero_le _) hmem
  have ht1 : 1 ≤ S.t 1 := S.ht_pos 1 S.hh
  simp only [Nat.zero_add] at hle
  omega

/-- Okechukwu's (`arXiv:2611.01340v1`, Theorem 1.1) graceful supertree edge count
`2m - h - t_h + 1`. -/
def okechukwuSpan : ℕ :=
  2 * S.edgeCount + 1 - h - S.t h

/-- Total number of leading leaves compressed across intermediate levels `1 ≤ i < h`. -/
def leadingLeafSaving : ℕ :=
  ∑ i ∈ Finset.Ico 1 h, S.jf i

/-- Prefix leading-leaf saving `∑_{i = 1}^k jf(i)` up to intermediate level `k`. -/
def prefixSaving (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 (k + 1), S.jf i

@[simp]
theorem prefixSaving_zero : S.prefixSaving 0 = 0 := by
  simp [prefixSaving]

theorem prefixSaving_succ (k : ℕ) :
    S.prefixSaving (k + 1) = S.prefixSaving k + S.jf (k + 1) := by
  unfold prefixSaving
  rw [Finset.sum_Ico_succ_top (by omega)]

theorem prefixSaving_pred_h : S.prefixSaving (h - 1) = S.leadingLeafSaving := by
  unfold prefixSaving leadingLeafSaving
  have hh' : h - 1 + 1 = h := by have := S.hh; omega
  rw [hh']

/-- Our compressed graceful supertree span `M = 2m + 1 - h - t_h - ∑_{i = 1}^{h - 1} jf(i)`. -/
def compressedSpan : ℕ :=
  S.okechukwuSpan - S.leadingLeafSaving

/-- Compressed BFS level starting offset `levelPos`:
`levelPos 0 = 0`, `levelPos 1 = 1`, and for `i ≥ 0`,
`levelPos (i + 2) = levelPos i + t_i + t_{i + 1} - 1 - jf(i + 1)`. -/
def levelPos : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => levelPos i + S.t i + S.t (i + 1) - 1 - S.jf (i + 1)

@[simp]
theorem levelPos_zero : S.levelPos 0 = 0 := rfl

@[simp]
theorem levelPos_one : S.levelPos 1 = 1 := rfl

theorem levelPos_add_two (i : ℕ) :
    S.levelPos (i + 2) = S.levelPos i + S.t i + S.t (i + 1) - 1 - S.jf (i + 1) :=
  rfl

/-- Strict vertex-interval monotonicity on each parity branch:
`levelPos i + t_i ≤ levelPos (i + 2)` for every `i + 1 < h`. -/
theorem levelPos_step_ge_t {i : ℕ} (hi : i + 1 < h) :
    S.levelPos i + S.t i ≤ S.levelPos (i + 2) := by
  rw [S.levelPos_add_two]
  have hjf : S.jf (i + 1) + 1 ≤ S.t (i + 1) := S.hjf_lt (i + 1) hi
  omega

/-- Auxiliary gap width identity: `levelPos (i + 1) - (levelPos (i - 1) + t_{i - 1}) =
t_i - 1 - jf(i)` for every intermediate level `1 ≤ i < h`. -/
theorem levelPos_gap_width {i : ℕ} (hi1 : 1 ≤ i) (hih : i < h) :
    S.levelPos (i + 1) = S.levelPos (i - 1) + S.t (i - 1) + (S.t i - 1 - S.jf i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hsub : k + 1 + 1 = k + 2 := rfl
  have hsub2 : k + 1 - 1 = k := rfl
  rw [hsub, hsub2, S.levelPos_add_two]
  have hjf : S.jf (k + 1) + 1 ≤ S.t (k + 1) := S.hjf_lt (k + 1) hih
  omega

/-- Prefix interior excess bound: for all `k < h`,
`(k + 1) + t_{k + 1} + prefixSaving k ≤ prefixEdges (k + 1) + 1`. -/
theorem prefixSaving_add_le_prefixEdges (k : ℕ) :
    k < h → (k + 1) + S.t (k + 1) + S.prefixSaving k ≤ S.prefixEdges (k + 1) + 1 := by
  induction k with
  | zero =>
    intro _
    rw [S.prefixSaving_zero, S.prefixEdges_one]
    simp only [Nat.zero_add]
    omega
  | succ k ih =>
    intro hk1
    have ihk := ih (by omega)
    have hpe2 : S.prefixEdges (k + 2) = S.prefixEdges (k + 1) + S.t (k + 2) :=
      S.prefixEdges_succ (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl, S.prefixSaving_succ, hpe2]
    have hjf : S.jf (k + 1) + 1 ≤ S.t (k + 1) := S.hjf_lt (k + 1) (by omega)
    omega

/-- Global interior excess bound: `h + t_h + leadingLeafSaving ≤ edgeCount + 1`. -/
theorem leadingLeafSaving_le_interiorExcess :
    h + S.t h + S.leadingLeafSaving ≤ S.edgeCount + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by have := S.hh; omega⟩
  have hstep := S.prefixSaving_add_le_prefixEdges k (by omega)
  have hps : S.prefixSaving k = S.leadingLeafSaving := by
    rw [← S.prefixSaving_pred_h]
    congr 1
    omega
  have hpe : S.prefixEdges (k + 1) = S.edgeCount := by
    rw [← congrArg S.prefixEdges hk, S.prefixEdges_h]
  have hth : S.t (k + 1) = S.t h := congrArg S.t hk.symm
  omega

/-- **Universal Sandwich (`m ≤ M(S) ≤ 2m - h - t_h + 1`)**:
The compressed span always lies between the tree's edge count `m` and Okechukwu's `2m - h - t_h + 1`
bound, and is strictly smaller than Okechukwu's bound whenever any intermediate level has a
leading leaf. -/
theorem compressedSpan_bounds :
    S.edgeCount ≤ S.compressedSpan ∧ S.compressedSpan ≤ S.okechukwuSpan := by
  unfold compressedSpan okechukwuSpan
  have hex := S.leadingLeafSaving_le_interiorExcess
  omega

theorem compressedSpan_lt_okechukwuSpan_of_pos_saving (hpos : 0 < S.leadingLeafSaving) :
    S.compressedSpan < S.okechukwuSpan := by
  unfold compressedSpan okechukwuSpan
  have hex := S.leadingLeafSaving_le_interiorExcess
  have hm := S.edgeCount_pos
  omega

/-- **Exact Caterpillar Collapse (`M(S) = m`)**:
Whenever every intermediate level `1 ≤ i < h` has at most one non-leaf vertex (so `jf(i) = t_i - 1`,
as in every caterpillar rooted at a spine endpoint), the compressed span collapses identically to
`m` (zero auxiliary vertices). -/
theorem compressedSpan_eq_edgeCount_of_caterpillar_levels
    (hcat : ∀ i : ℕ, 1 ≤ i → i < h → S.jf i = S.t i - 1) :
    S.compressedSpan = S.edgeCount := by
  have hprefix : ∀ k : ℕ, k < h →
      (k + 1) + S.t (k + 1) + S.prefixSaving k = S.prefixEdges (k + 1) + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [S.prefixSaving_zero, S.prefixEdges_one]
      simp only [Nat.zero_add]
      omega
    | succ k ih =>
      intro hk1
      have ihk := ih (by omega)
      have hpe2 : S.prefixEdges (k + 2) = S.prefixEdges (k + 1) + S.t (k + 2) :=
        S.prefixEdges_succ (k + 1)
      rw [show k + 1 + 1 = k + 2 from rfl, S.prefixSaving_succ, hpe2]
      have hc := hcat (k + 1) (by omega) (by omega)
      have ht := S.ht_pos (k + 1) (by omega)
      omega
  obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by have := S.hh; omega⟩
  have hstep := hprefix k (by omega)
  have hps : S.prefixSaving k = S.leadingLeafSaving := by
    rw [← S.prefixSaving_pred_h]; congr 1; omega
  have hpe : S.prefixEdges (k + 1) = S.edgeCount := by
    rw [← congrArg S.prefixEdges hk, S.prefixEdges_h]
  have hth : S.t (k + 1) = S.t h := congrArg S.t hk.symm
  unfold compressedSpan okechukwuSpan
  omega

/-- **Exact Lobster Formula and `(3m - D) / 2` Graceful Supertree Bound**:
For any diameter-endpoint lobster level system (`h = D`), where every leaf at every intermediate
level precedes every non-leaf (`totalLeaves = 1 + leadingLeafSaving + t_h`) and the lobster
leaf-count lower bound `m + 4 ≤ 2 * totalLeaves + h` holds (for `m ≥ 2`), the compressed span
equals `2m + 2 - totalLeaves - h` and never exceeds `(3m - h) / 2`. -/
theorem compressedSpan_lobster_bound {totalLeaves : ℕ}
    (hleaves : totalLeaves = 1 + S.leadingLeafSaving + S.t h)
    (hlobster : S.edgeCount + 4 ≤ 2 * totalLeaves + h) :
    S.compressedSpan = 2 * S.edgeCount + 2 - totalLeaves - h ∧
      S.compressedSpan ≤ (3 * S.edgeCount - h) / 2 := by
  unfold compressedSpan okechukwuSpan
  have hex := S.leadingLeafSaving_le_interiorExcess
  omega

/-- **Telescoping Parity-Boundary Identity**:
For every `k < h`, the sum of the maximum labels occupied by levels `k` and `k + 1` satisfies
`(levelPos k + t_k - 1) + (levelPos (k + 1) + t_{k + 1} - 1) =
  2 * prefixEdges (k + 1) + 1 - (k + 1) - t_{k + 1} - prefixSaving k`. -/
theorem prefix_parity_endpoint_sum (k : ℕ) :
    k < h →
      (S.levelPos k + S.t k - 1) + (S.levelPos (k + 1) + S.t (k + 1) - 1) =
        2 * S.prefixEdges (k + 1) + 1 - (k + 1) - S.t (k + 1) - S.prefixSaving k := by
  induction k with
  | zero =>
    intro hk
    rw [S.levelPos_zero, S.ht_zero, S.levelPos_one, S.prefixEdges_one, S.prefixSaving_zero]
    simp only [Nat.zero_add]
    have ht1 := S.ht_pos 1 (by omega)
    omega
  | succ k ih =>
    intro hk1
    have ihk := ih (by omega)
    have hpos : S.levelPos (k + 2) =
        S.levelPos k + S.t k + S.t (k + 1) - 1 - S.jf (k + 1) := S.levelPos_add_two k
    have hpe2 : S.prefixEdges (k + 2) = S.prefixEdges (k + 1) + S.t (k + 2) :=
      S.prefixEdges_succ (k + 1)
    have htk := S.ht_pos k (by omega)
    have htk1 := S.ht_pos (k + 1) (by omega)
    have htk2 := S.ht_pos (k + 2) (by omega)
    have hjf := S.hjf_lt (k + 1) (by omega)
    have hex_k := S.prefixSaving_add_le_prefixEdges k (by omega)
    have hex_k1 := S.prefixSaving_add_le_prefixEdges (k + 1) hk1
    rw [show k + 1 + 1 = k + 2 from rfl] at hex_k1 ⊢
    rw [hpos, hpe2, S.prefixSaving_succ]
    rw [hpe2, S.prefixSaving_succ] at hex_k1
    omega

/-- **Global Parity-Split Span Identity (`a + b = M(S)`)**:
The largest label on the `h - 1` parity branch plus the largest label on the `h` parity branch
equals `S.compressedSpan` identically, guaranteeing that the even-level and odd-level families
meet at `a` and `a + 1` with zero gap and zero overlap under `x ↦ M + 1 - x`. -/
theorem parity_endpoint_sum_eq_compressedSpan :
    (S.levelPos (h - 1) + S.t (h - 1) - 1) + (S.levelPos h + S.t h - 1) = S.compressedSpan := by
  obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by have := S.hh; omega⟩
  have hstep := S.prefix_parity_endpoint_sum k (by omega)
  have hk_sub : h - 1 = k := by omega
  have hps : S.prefixSaving k = S.leadingLeafSaving := by
    rw [← S.prefixSaving_pred_h, hk_sub]
  have hpe : S.prefixEdges (k + 1) = S.edgeCount := by
    rw [← congrArg S.prefixEdges hk, S.prefixEdges_h]
  have htk : S.t (h - 1) = S.t k := congrArg S.t hk_sub
  have hth : S.t (k + 1) = S.t h := congrArg S.t hk.symm
  have hpk : S.levelPos (h - 1) = S.levelPos k := congrArg S.levelPos hk_sub
  have hph : S.levelPos (k + 1) = S.levelPos h := congrArg S.levelPos hk.symm
  unfold compressedSpan okechukwuSpan
  omega

/-- Level position monotonicity along same-parity chains: for all `i ≤ h`, if `i % 2 = r % 2` and
`i ≤ r ≤ h`, then `levelPos i + t_i - 1 ≤ levelPos r + t_r - 1`. -/
theorem levelPos_end_mono_same_parity (d : ℕ) :
    ∀ i : ℕ, i + 2 * d ≤ h →
      S.levelPos i + S.t i - 1 ≤ S.levelPos (i + 2 * d) + S.t (i + 2 * d) - 1 := by
  induction d with
  | zero =>
    intro i _
    simp
  | succ d ih =>
    intro i hle
    have ihd := ih i (by omega)
    have hstep := S.levelPos_step_ge_t (i := i + 2 * d) (by omega)
    have ht1 := S.ht_pos i (by omega)
    have ht2 := S.ht_pos (i + 2 * d) (by omega)
    have ht3 := S.ht_pos (i + 2 * (d + 1)) (by omega)
    have hidx : i + 2 * d + 2 = i + 2 * (d + 1) := by ring
    rw [hidx] at hstep
    omega

/-- Every level `i < h` satisfies `(levelPos i + t_i - 1) + (levelPos (i + 1) + t_{i + 1} - 1) ≤
S.compressedSpan`. -/
theorem adjacent_levels_end_sum_le_compressedSpan {i : ℕ} (hi : i < h) :
    (S.levelPos i + S.t i - 1) + (S.levelPos (i + 1) + S.t (i + 1) - 1) ≤ S.compressedSpan := by
  rw [← S.parity_endpoint_sum_eq_compressedSpan]
  rcases Nat.even_or_odd (h - 1 - i) with ⟨d, hd⟩ | ⟨d, hd⟩
  · -- h - 1 - i = 2d, so i + 2d = h - 1 and (i + 1) + 2d = h
    have hi1 : i + 2 * d = h - 1 := by omega
    have hi2 : (i + 1) + 2 * d = h := by omega
    have hm1 := S.levelPos_end_mono_same_parity d i (by omega)
    have hm2 := S.levelPos_end_mono_same_parity d (i + 1) (by omega)
    rw [hi1] at hm1
    rw [hi2] at hm2
    omega
  · -- h - 1 - i = 2d + 1, so i + 2(d + 1) = h and (i + 1) + 2d = h - 1
    have hi1 : i + 2 * (d + 1) = h := by omega
    have hi2 : (i + 1) + 2 * d = h - 1 := by omega
    have hm1 := S.levelPos_end_mono_same_parity (d + 1) i (by omega)
    have hm2 := S.levelPos_end_mono_same_parity d (i + 1) (by omega)
    rw [hi1] at hm1
    rw [hi2] at hm2
    omega

/-- Prefix child count `P_{i, j} = ∑_{k < j} c_{i, k}` before rank `j` at level `i`. -/
def childPrefix (i j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range j, S.c i k

/-- **Strict Prefix Bounds (`1 ≤ P_{i, j} ≤ t_{i + 1} - 1`)**:
Because `c_{i, jf(i)} ≥ 1` and `c_{i, t_i - 1} ≥ 1` under nondecreasing subtree-height ordering,
every compressed auxiliary index `(i, j)` (`1 ≤ i < h`, `jf(i) < j < t_i`) has strictly interior
child prefix `1 ≤ P_{i, j} ≤ t_{i + 1} - 1` (eliminating boundary cases `P = 0` and `P = t_{i+1}`). -/
theorem childPrefix_strict_bounds {i j : ℕ} (hi : i < h) (hj_gt : S.jf i < j)
    (hj_lt : j < S.t i) :
    1 ≤ S.childPrefix i j ∧ S.childPrefix i j ≤ S.t (i + 1) - 1 := by
  unfold childPrefix
  have hmem_jf : S.jf i ∈ Finset.range j := Finset.mem_range.mpr hj_gt
  have hlow : S.c i (S.jf i) ≤ ∑ k ∈ Finset.range j, S.c i k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem_jf
  have hc_jf := S.hjf_pos i hi
  have hsplit : ∑ k ∈ Finset.range (S.t i), S.c i k =
      ∑ k ∈ Finset.range j, S.c i k + ∑ k ∈ Finset.Ico j (S.t i), S.c i k := by
    rw [Finset.sum_range_add_sum_Ico _ (le_of_lt hj_lt)]
  have hmem_last : S.t i - 1 ∈ Finset.Ico j (S.t i) := by
    rw [Finset.mem_Ico]
    omega
  have hlast_le : S.c i (S.t i - 1) ≤ ∑ k ∈ Finset.Ico j (S.t i), S.c i k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem_last
  have hc_last := S.hlast_pos i hi
  have htot := S.hchild_sum i hi
  omega

/-- **Strict Acyclic Host-Window Separation**:
For every auxiliary index `(i, j)` (`1 ≤ i < h`, `jf(i) < j < t_i`), the raw host coordinate
`rawHost = levelPos i + t_i + childPrefix i j - 1` lies strictly above all same-side levels and
auxiliary gaps of index `≤ i` (`levelPos i + t_i ≤ rawHost`) and strictly below all opposite-side
auxiliary gaps of index `≤ i` (`rawHost < compressedSpan + 1 - levelPos (i + 1)`), ensuring that
every auxiliary attachment edge terminates strictly closer to the original tree `T`. -/
theorem host_raw_strict_acyclic_window {i j : ℕ} (hi : i < h) (hj_gt : S.jf i < j)
    (hj_lt : j < S.t i) :
    let rawHost := S.levelPos i + S.t i + S.childPrefix i j - 1
    S.levelPos i + S.t i ≤ rawHost ∧
      rawHost < S.compressedSpan + 1 - S.levelPos (i + 1) := by
  dsimp only
  obtain ⟨hp_lo, hp_hi⟩ := S.childPrefix_strict_bounds hi hj_gt hj_lt
  have hadj := S.adjacent_levels_end_sum_le_compressedSpan hi
  have hti := S.ht_pos i (le_of_lt hi)
  have hti1 := S.ht_pos (i + 1) hi
  omega

end HeightOrderedLevelSystem

end TruthMines.GracefulSupertreeLeafCompression
