module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Sort

/-!
# Height-Ordered BFS Level Systems for Graceful Supertree Leaf Compression

Public definitions and canonical BFS level-system construction (`HeightOrderedLevelSystem`,
`rootEccentricity`, `bfsLevelSystem`, and `rootEccentricity_pos_of_edge_pos`) required to state
the leading-leaf compression and rooted-tree graceful supertree claims in `Statement.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GracefulSupertreeLeafCompression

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

/-- Number of edges `m = ∑_{k = 0}^{h - 1} t_{k + 1}` of the underlying tree. -/
def edgeCount : ℕ :=
  ∑ k ∈ Finset.range h, S.t (k + 1)

/-- Okechukwu's (`arXiv:2611.01340v1`, Theorem 1.1) graceful supertree edge count
`2m - h - t_h + 1`. -/
def okechukwuSpan : ℕ :=
  2 * S.edgeCount + 1 - h - S.t h

/-- Total number of leading leaves compressed across intermediate levels `1 ≤ i < h`. -/
def leadingLeafSaving : ℕ :=
  ∑ i ∈ Finset.Ico 1 h, S.jf i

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

/-- Prefix child count `P_{i, j} = ∑_{k < j} c_{i, k}` before rank `j` at level `i`. -/
def childPrefix (i j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range j, S.c i k

end HeightOrderedLevelSystem

/-- Directed parent-child relation in `T` rooted at `r`: `u` is the parent of `v` when `T.Adj u v`
and `T.dist r v = T.dist r u + 1`. -/
def isTreeParent {V : Type*} (T : SimpleGraph V) (r u v : V) : Prop :=
  T.Adj u v ∧ T.dist r v = T.dist r u + 1

theorem exists_isTreeParent_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {v : V} (hne : v ≠ r) :
    ∃ u : V, isTreeParent T r u v := by
  have hpos : 0 < T.dist v r := hT.connected.pos_dist_of_ne hne
  obtain ⟨p, _, hp_len⟩ := hT.connected.exists_path_of_dist v r
  cases p with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil] at hp_len
    omega
  | @cons _ u _ hadj q =>
    refine ⟨u, hadj.symm, ?_⟩
    have hle : T.dist u r ≤ q.length := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp_len
    rcases hT.dist_eq_dist_add_one_of_adj r hadj.symm with h1 | h2
    · have hc1 : T.dist v r = T.dist r v := T.dist_comm
      have hc2 : T.dist u r = T.dist r u := T.dist_comm
      omega
    · exact h2

/-- Rooted subtree membership: `x` lies in the `r`-rooted subtree of `u` when `u` lies on the
unique `r`-to-`x` geodesic (`dist r x = dist r u + dist u x`). -/
def inSubtree {V : Type*} (T : SimpleGraph V) (r u x : V) : Prop :=
  T.dist r x = T.dist r u + T.dist u x

theorem inSubtree_refl {V : Type*} (T : SimpleGraph V) (r u : V) : inSubtree T r u u := by
  simp [inSubtree]

theorem inSubtree_root {V : Type*} (T : SimpleGraph V) (r x : V) : inSubtree T r r x := by
  simp [inSubtree]

theorem inSubtree_of_isTreeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u v x : V} (hp : isTreeParent T r u v) (hx : inSubtree T r v x) :
    inSubtree T r u x ∧ T.dist u x = T.dist v x + 1 := by
  unfold inSubtree at hx ⊢
  have huv : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hp.1
  have htri1 : T.dist u x ≤ T.dist u v + T.dist v x := hT.connected.dist_triangle
  have htri2 : T.dist r x ≤ T.dist r u + T.dist u x := hT.connected.dist_triangle
  have hp2 := hp.2
  omega

theorem exists_child_of_inSubtree_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u x : V} (hx : inSubtree T r u x) (hne : u ≠ x) :
    ∃ v : V, isTreeParent T r u v ∧ inSubtree T r v x ∧ T.dist u x = T.dist v x + 1 := by
  have hpos : 0 < T.dist u x := hT.connected.pos_dist_of_ne hne
  obtain ⟨q, _, hq_len⟩ := hT.connected.exists_path_of_dist u x
  cases q with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil] at hq_len
    omega
  | @cons _ v _ hadj q' =>
    have hvx : T.dist v x ≤ q'.length := SimpleGraph.dist_le q'
    simp only [SimpleGraph.Walk.length_cons] at hq_len
    have htri1 : T.dist r x ≤ T.dist r v + T.dist v x := hT.connected.dist_triangle
    have htri2 : T.dist r v ≤ T.dist r u + T.dist u v := hT.connected.dist_triangle
    have huv : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    unfold inSubtree at hx
    refine ⟨v, ⟨hadj, by omega⟩, ?_, by omega⟩
    unfold inSubtree
    omega

open Classical in
/-- Auxiliary distance term `dist u x` when `x` lies in the `r`-rooted subtree of `u`, else `0`. -/
noncomputable def subtreeTerm {V : Type*} (T : SimpleGraph V) (r u x : V) : ℕ :=
  if inSubtree T r u x then T.dist u x else 0

/-- Rooted subtree height `max_{x ∈ subtree(u)} dist(u, x)` of `u` in `T` rooted at `r`. -/
noncomputable def subtreeHeight {V : Type*} [Fintype V] (T : SimpleGraph V) (r u : V) : ℕ :=
  Finset.univ.sup (subtreeTerm T r u)

/-- Eccentricity `max_{x ∈ V} dist(r, x)` of root `r` in `T`. -/
noncomputable def rootEccentricity {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) : ℕ :=
  Finset.univ.sup (T.dist r)

theorem dist_le_rootEccentricity {V : Type*} [Fintype V] (T : SimpleGraph V) (r x : V) :
    T.dist r x ≤ rootEccentricity T r :=
  Finset.le_sup (f := T.dist r) (Finset.mem_univ x)

theorem dist_le_subtreeHeight_of_inSubtree {V : Type*} [Fintype V] {T : SimpleGraph V}
    {r u x : V} (hx : inSubtree T r u x) :
    T.dist u x ≤ subtreeHeight T r u := by
  have hle : subtreeTerm T r u x ≤ subtreeHeight T r u :=
    Finset.le_sup (f := subtreeTerm T r u) (Finset.mem_univ x)
  simpa [subtreeTerm, hx] using hle

theorem exists_inSubtree_dist_eq_subtreeHeight {V : Type*} [Fintype V] (T : SimpleGraph V)
    (r u : V) :
    ∃ x : V, inSubtree T r u x ∧ T.dist u x = subtreeHeight T r u := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩
  obtain ⟨x, _, hx_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V) hne (subtreeTerm T r u)
  change subtreeHeight T r u = subtreeTerm T r u x at hx_eq
  by_cases hsub : inSubtree T r u x
  · refine ⟨x, hsub, ?_⟩
    simpa [subtreeTerm, hsub] using hx_eq.symm
  · refine ⟨u, inSubtree_refl T r u, ?_⟩
    simp only [subtreeTerm, hsub, ↓reduceIte] at hx_eq
    simp [hx_eq]

theorem subtreeHeight_root_eq_eccentricity {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) :
    subtreeHeight T r r = rootEccentricity T r := by
  unfold subtreeHeight rootEccentricity
  refine Finset.sup_congr rfl fun x _ => ?_
  simp [subtreeTerm, inSubtree_root]

theorem subtreeHeight_le_eccentricity_sub_dist {V : Type*} [Fintype V] (T : SimpleGraph V)
    (r u : V) :
    subtreeHeight T r u ≤ rootEccentricity T r - T.dist r u := by
  obtain ⟨x, hx_sub, hx_eq⟩ := exists_inSubtree_dist_eq_subtreeHeight T r u
  have hle := dist_le_rootEccentricity T r x
  unfold inSubtree at hx_sub
  omega

theorem subtreeHeight_child_add_one_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u v : V} (hp : isTreeParent T r u v) :
    subtreeHeight T r v + 1 ≤ subtreeHeight T r u := by
  obtain ⟨x, hx_sub, hx_eq⟩ := exists_inSubtree_dist_eq_subtreeHeight T r v
  obtain ⟨hux_sub, hux_dist⟩ := inSubtree_of_isTreeParent hT hp hx_sub
  have hle := dist_le_subtreeHeight_of_inSubtree hux_sub
  omega

theorem exists_child_subtreeHeight_eq_of_pos {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u : V} (hpos : 1 ≤ subtreeHeight T r u) :
    ∃ v : V, isTreeParent T r u v ∧ subtreeHeight T r u = subtreeHeight T r v + 1 := by
  obtain ⟨x, hx_sub, hx_eq⟩ := exists_inSubtree_dist_eq_subtreeHeight T r u
  have hne : u ≠ x := by
    intro hEq; subst hEq; simp only [SimpleGraph.dist_self] at hx_eq; omega
  obtain ⟨v, hp, hvx_sub, hux_dist⟩ := exists_child_of_inSubtree_ne hT hx_sub hne
  have hle1 := dist_le_subtreeHeight_of_inSubtree hvx_sub
  have hle2 := subtreeHeight_child_add_one_le hT hp
  exact ⟨v, hp, by omega⟩

theorem subtreeHeight_eq_zero_iff_no_child {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u : V} :
    subtreeHeight T r u = 0 ↔ ∀ v : V, ¬ isTreeParent T r u v := by
  constructor
  · intro hz v hp
    have hle := subtreeHeight_child_add_one_le hT hp
    omega
  · intro hno
    by_contra hnz
    obtain ⟨v, hp, _⟩ := exists_child_subtreeHeight_eq_of_pos hT (r := r) (u := u) (by omega)
    exact hno v hp

theorem getLast_append_right {α : Type*} :
    ∀ (l₁ l₂ : List α) (h₂ : l₂ ≠ []),
      (l₁ ++ l₂).getLast (List.append_ne_nil_of_right_ne_nil l₁ h₂) = l₂.getLast h₂
  | [], l₂, h₂ => by simp
  | a :: t, l₂, h₂ => by
    have hne_tl : t ++ l₂ ≠ [] := List.append_ne_nil_of_right_ne_nil t h₂
    simp only [List.cons_append, List.getLast_cons hne_tl]
    exact getLast_append_right t l₂ h₂

theorem pairwise_rel_getLast_of_mem {α : Type*} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) :
    ∀ {l : List α} (_ : l.Pairwise r) (hne : l ≠ []) {x : α},
      x ∈ l → r x (l.getLast hne)
  | [], _, hne, _, _ => absurd rfl hne
  | [_], _, _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact hrefl x
  | a :: b :: t, hl, _, x, hx => by
    obtain ⟨ha_rel, hbt_pw⟩ := List.pairwise_cons.mp hl
    have hbt_ne : b :: t ≠ [] := List.cons_ne_nil b t
    simp only [List.getLast_cons hbt_ne]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha_rel _ (List.getLast_mem hbt_ne)
    · exact pairwise_rel_getLast_of_mem hrefl hbt_pw hbt_ne hxt

open Classical in
/-- Children of `u` in `T` rooted at `r`, sorted in nondecreasing order of `subtreeHeight`. -/
noncomputable def sortedChildren {V : Type*} [Fintype V] (T : SimpleGraph V) (r u : V) :
    List V :=
  ((Finset.univ : Finset V).toList.filter (fun w => decide (isTreeParent T r u w))).mergeSort
    (fun a b => decide (subtreeHeight T r a ≤ subtreeHeight T r b))

theorem mem_sortedChildren_iff {V : Type*} [Fintype V] (T : SimpleGraph V) (r u w : V) :
    w ∈ sortedChildren T r u ↔ isTreeParent T r u w := by
  classical
  simp [sortedChildren]

theorem sortedChildren_pairwise {V : Type*} [Fintype V] (T : SimpleGraph V) (r u : V) :
    (sortedChildren T r u).Pairwise (fun a b => subtreeHeight T r a ≤ subtreeHeight T r b) := by
  classical
  unfold sortedChildren
  have hpw := List.pairwise_mergeSort
    (le := fun a b : V => decide (subtreeHeight T r a ≤ subtreeHeight T r b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    ((Finset.univ : Finset V).toList.filter (fun w => decide (isTreeParent T r u w)))
  exact hpw.imp (fun h => decide_eq_true_eq.mp h)

theorem sortedChildren_eq_nil_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) :
    sortedChildren T r u = [] ↔ subtreeHeight T r u = 0 := by
  rw [subtreeHeight_eq_zero_iff_no_child hT, List.eq_nil_iff_forall_not_mem]
  simp_rw [mem_sortedChildren_iff]

/-- Height-ordered BFS level list at depth `i` from root `r`:
level `0` is `[r]`, and level `i + 1` concatenates `sortedChildren T r u` across `u` in level `i`. -/
noncomputable def bfsLevelList {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) :
    ℕ → List V
  | 0 => [r]
  | i + 1 => (bfsLevelList T r i).flatMap (sortedChildren T r)

theorem mem_bfsLevelList_iff {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) :
    ∀ (i : ℕ) (v : V), v ∈ bfsLevelList T r i ↔ T.dist r v = i
  | 0, v => by
    simp only [bfsLevelList, List.mem_singleton, hT.connected.dist_eq_zero_iff, eq_comm]
  | i + 1, v => by
    simp only [bfsLevelList, List.mem_flatMap, mem_sortedChildren_iff]
    constructor
    · rintro ⟨u, hu_mem, hp⟩
      have hu_dist := (mem_bfsLevelList_iff hT r i u).mp hu_mem
      rw [hp.2, hu_dist]
    · intro hv_dist
      have hne : v ≠ r := by
        intro hEq; subst hEq; simp only [SimpleGraph.dist_self] at hv_dist; omega
      obtain ⟨u, hp⟩ := exists_isTreeParent_of_ne hT r hne
      have hp2 := hp.2
      refine ⟨u, (mem_bfsLevelList_iff hT r i u).mpr ?_, hp⟩
      omega

/-- **Fundamental Height-Ordered BFS Invariant**:
For every level `0 ≤ i ≤ rootEccentricity T r`, `bfsLevelList T r i` is nonempty and its final
vertex has `subtreeHeight = rootEccentricity T r - i`. -/
theorem bfsLevelList_nonempty_and_last_height {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∀ {i : ℕ}, i ≤ rootEccentricity T r →
      ∃ hne : bfsLevelList T r i ≠ [],
        subtreeHeight T r ((bfsLevelList T r i).getLast hne) = rootEccentricity T r - i
  | 0, _ =>
    ⟨List.cons_ne_nil r [], by
      simp [bfsLevelList, subtreeHeight_root_eq_eccentricity]⟩
  | i + 1, hi1 => by
    obtain ⟨hne_i, hlast_i⟩ := bfsLevelList_nonempty_and_last_height hT r (i := i) (by omega)
    set L := bfsLevelList T r i
    set u := L.getLast hne_i
    have hu_dist : T.dist r u = i :=
      (mem_bfsLevelList_iff hT r i u).mp (List.getLast_mem hne_i)
    have hu_pos : 1 ≤ subtreeHeight T r u := by omega
    obtain ⟨w, hpw, hw_eq⟩ := exists_child_subtreeHeight_eq_of_pos hT hu_pos
    have hw_mem : w ∈ sortedChildren T r u := (mem_sortedChildren_iff T r u w).mpr hpw
    have hsc_ne : sortedChildren T r u ≠ [] := List.ne_nil_of_mem hw_mem
    have hsplit : L = L.dropLast ++ [u] := (List.dropLast_append_getLast hne_i).symm
    have hnext_eq : bfsLevelList T r (i + 1) =
        L.dropLast.flatMap (sortedChildren T r) ++ sortedChildren T r u := by
      change L.flatMap (sortedChildren T r) = _
      conv_lhs => rw [hsplit]
      simp [List.flatMap_append]
    have hne_next : bfsLevelList T r (i + 1) ≠ [] := by
      rw [hnext_eq]
      exact List.append_ne_nil_of_right_ne_nil _ hsc_ne
    refine ⟨hne_next, ?_⟩
    have hlast_eq : (bfsLevelList T r (i + 1)).getLast hne_next =
        (sortedChildren T r u).getLast hsc_ne := by
      have h1 : ∀ (l : List V) (hl : l = L.dropLast.flatMap (sortedChildren T r) ++ sortedChildren T r u)
          (hnel : l ≠ []), l.getLast hnel = (sortedChildren T r u).getLast hsc_ne := by
        intro l hl hnel
        subst hl
        exact getLast_append_right _ _ hsc_ne
      exact h1 _ hnext_eq hne_next
    rw [hlast_eq]
    set v_last := (sortedChildren T r u).getLast hsc_ne
    have hge : subtreeHeight T r w ≤ subtreeHeight T r v_last :=
      pairwise_rel_getLast_of_mem (r := fun a b => subtreeHeight T r a ≤ subtreeHeight T r b)
        (fun _ => le_rfl) (sortedChildren_pairwise T r u) hsc_ne hw_mem
    have hv_parent : isTreeParent T r u v_last :=
      (mem_sortedChildren_iff T r u v_last).mp (List.getLast_mem hsc_ne)
    have hv_dist : T.dist r v_last = i + 1 := by rw [hv_parent.2, hu_dist]
    have hle := subtreeHeight_le_eccentricity_sub_dist T r v_last
    rw [hv_dist] at hle
    omega

theorem take_succ_eq_append_getElem {α : Type*} :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length),
      l.take (j + 1) = l.take j ++ [l[j]'hj]
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => by simp
  | a :: t, j + 1, hj => by
    have hjt : j < t.length := by simp only [List.length_cons] at hj; omega
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    rw [take_succ_eq_append_getElem t j hjt]

/-- Size `t_i = (bfsLevelList T r i).length` of BFS level `i`. -/
noncomputable def bfsLevelSize {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) (i : ℕ) : ℕ :=
  (bfsLevelList T r i).length

/-- Child count `c_{i, j}` of the `j`-th vertex in `bfsLevelList T r i` (`0` if `j ≥ t_i`). -/
noncomputable def bfsChildCount {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V)
    (i j : ℕ) : ℕ :=
  if hj : j < (bfsLevelList T r i).length then
    (sortedChildren T r ((bfsLevelList T r i)[j]'hj)).length
  else
    0

/-- Non-leaf index set `{ j < t_i | 1 ≤ c_{i, j} }` at BFS level `i`. -/
noncomputable def bfsNonLeafFinset {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V)
    (i : ℕ) : Finset ℕ :=
  (Finset.range (bfsLevelSize T r i)).filter (fun j => 1 ≤ bfsChildCount T r i j)

/-- First non-leaf index `jf(i)` at BFS level `i` (`0` when `bfsNonLeafFinset` is empty). -/
noncomputable def bfsFirstNonLeaf {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V)
    (i : ℕ) : ℕ :=
  if hne : (bfsNonLeafFinset T r i).Nonempty then
    (bfsNonLeafFinset T r i).min' hne
  else
    0

theorem length_take_flatMap_sortedChildren {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V)
    (i : ℕ) :
    ∀ {j : ℕ}, j ≤ (bfsLevelList T r i).length →
      (((bfsLevelList T r i).take j).flatMap (sortedChildren T r)).length =
        ∑ k ∈ Finset.range j, bfsChildCount T r i k
  | 0, _ => by simp
  | j + 1, hj1 => by
    have hj : j < (bfsLevelList T r i).length := by omega
    rw [take_succ_eq_append_getElem (bfsLevelList T r i) j hj, List.flatMap_append]
    simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [length_take_flatMap_sortedChildren T r i (le_of_lt hj), Finset.sum_range_succ]
    simp [bfsChildCount, hj]

theorem getLast_eq_getElem_sub_one {α : Type*} :
    ∀ (l : List α) (hne : l ≠ []),
      l.getLast hne = l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one)
  | [], hne => absurd rfl hne
  | [a], _ => by simp
  | a :: b :: t, _ => by
    have hne' : b :: t ≠ [] := List.cons_ne_nil b t
    simp only [List.getLast_cons hne']
    rw [getLast_eq_getElem_sub_one (b :: t) hne']
    simp

/-- Canonical `HeightOrderedLevelSystem (rootEccentricity T r)` constructed from a finite tree `T`
rooted at `r` with `1 ≤ rootEccentricity T r`. -/
noncomputable def bfsLevelSystem {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (hh : 1 ≤ rootEccentricity T r) :
    HeightOrderedLevelSystem (rootEccentricity T r) where
  hh := hh
  t := bfsLevelSize T r
  c := bfsChildCount T r
  jf := bfsFirstNonLeaf T r
  ht_zero := by simp [bfsLevelSize, bfsLevelList]
  ht_pos := fun i hi => by
    obtain ⟨hne, _⟩ := bfsLevelList_nonempty_and_last_height hT r hi
    exact List.length_pos_iff.mpr hne
  hchild_sum := fun i _ => by
    have htake := length_take_flatMap_sortedChildren T r i (le_refl (bfsLevelList T r i).length)
    rw [List.take_length] at htake
    exact htake.symm
  hlast_pos := fun i hi => by
    obtain ⟨hne, hlast_h⟩ := bfsLevelList_nonempty_and_last_height hT r (le_of_lt hi)
    have hlen_pos : 1 ≤ (bfsLevelList T r i).length := List.length_pos_iff.mpr hne
    have hidx_lt : (bfsLevelList T r i).length - 1 < (bfsLevelList T r i).length := by omega
    unfold bfsLevelSize bfsChildCount
    simp only [hidx_lt, ↓reduceDIte]
    rw [← getLast_eq_getElem_sub_one (bfsLevelList T r i) hne]
    have hne_sc : sortedChildren T r ((bfsLevelList T r i).getLast hne) ≠ [] := by
      intro hnil
      have hz := (sortedChildren_eq_nil_iff hT r _).mp hnil
      omega
    exact List.length_pos_iff.mpr hne_sc
  hjf_lt := fun i hi => by
    obtain ⟨hne_lvl, hlast_h⟩ := bfsLevelList_nonempty_and_last_height hT r (le_of_lt hi)
    have hlen_pos : 1 ≤ bfsLevelSize T r i := List.length_pos_iff.mpr hne_lvl
    have hlast_pos : 1 ≤ bfsChildCount T r i (bfsLevelSize T r i - 1) := by
      have hidx_lt : (bfsLevelList T r i).length - 1 < (bfsLevelList T r i).length := by
        change bfsLevelSize T r i - 1 < bfsLevelSize T r i; omega
      unfold bfsLevelSize bfsChildCount
      simp only [hidx_lt, ↓reduceDIte]
      rw [← getLast_eq_getElem_sub_one (bfsLevelList T r i) hne_lvl]
      have hne_sc : sortedChildren T r ((bfsLevelList T r i).getLast hne_lvl) ≠ [] := by
        intro hnil
        have hz := (sortedChildren_eq_nil_iff hT r _).mp hnil
        omega
      exact List.length_pos_iff.mpr hne_sc
    have hmem_last : bfsLevelSize T r i - 1 ∈ bfsNonLeafFinset T r i := by
      unfold bfsNonLeafFinset
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlast_pos⟩
    have hne_set : (bfsNonLeafFinset T r i).Nonempty := ⟨_, hmem_last⟩
    unfold bfsFirstNonLeaf
    simp only [hne_set, ↓reduceDIte]
    exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).1
  hjf_pos := fun i hi => by
    obtain ⟨hne_lvl, hlast_h⟩ := bfsLevelList_nonempty_and_last_height hT r (le_of_lt hi)
    have hlen_pos : 1 ≤ bfsLevelSize T r i := List.length_pos_iff.mpr hne_lvl
    have hlast_pos : 1 ≤ bfsChildCount T r i (bfsLevelSize T r i - 1) := by
      have hidx_lt : (bfsLevelList T r i).length - 1 < (bfsLevelList T r i).length := by
        change bfsLevelSize T r i - 1 < bfsLevelSize T r i; omega
      unfold bfsLevelSize bfsChildCount
      simp only [hidx_lt, ↓reduceDIte]
      rw [← getLast_eq_getElem_sub_one (bfsLevelList T r i) hne_lvl]
      have hne_sc : sortedChildren T r ((bfsLevelList T r i).getLast hne_lvl) ≠ [] := by
        intro hnil
        have hz := (sortedChildren_eq_nil_iff hT r _).mp hnil
        omega
      exact List.length_pos_iff.mpr hne_sc
    have hmem_last : bfsLevelSize T r i - 1 ∈ bfsNonLeafFinset T r i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlast_pos⟩
    have hne_set : (bfsNonLeafFinset T r i).Nonempty := ⟨_, hmem_last⟩
    unfold bfsFirstNonLeaf
    simp only [hne_set, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
  hjf_zero := fun i j hi hj_lt => by
    by_contra hnz
    have hpos : 1 ≤ bfsChildCount T r i j := by omega
    have hj_lt_t : j < bfsLevelSize T r i := by
      by_contra hge
      have hz : bfsChildCount T r i j = 0 := by
        unfold bfsChildCount bfsLevelSize at *; simp [show ¬ j < (bfsLevelList T r i).length by omega]
      omega
    have hmem_j : j ∈ bfsNonLeafFinset T r i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt_t, hpos⟩
    have hne_set : (bfsNonLeafFinset T r i).Nonempty := ⟨j, hmem_j⟩
    unfold bfsFirstNonLeaf at hj_lt
    simp only [hne_set, ↓reduceDIte] at hj_lt
    have hle := Finset.min'_le _ j hmem_j
    omega

theorem rootEccentricity_pos_of_edge_pos {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1) :
    1 ≤ rootEccentricity T r := by
  classical
  have hlt : 1 < Fintype.card V := by omega
  obtain ⟨v, hvr⟩ := Fintype.exists_ne_of_one_lt_card hlt r
  have hpos : 0 < T.dist r v := hT.connected.pos_dist_of_ne (Ne.symm hvr)
  have hle := dist_le_rootEccentricity T r v
  omega

end TruthMines.Results.GracefulSupertreeLeafCompression
