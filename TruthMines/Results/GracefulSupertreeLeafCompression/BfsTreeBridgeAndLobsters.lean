module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Max
public import TruthMines.Results.GracefulSupertreeLeafCompression.SupertreeCompletion

/-!
# BFS Subtree-Height Bridge for Arbitrary Trees, Caterpillars, and Lobsters

This module bridges arbitrary finite trees `T : SimpleGraph V` (`T.IsTree`) directly to
`HeightOrderedLevelSystem` and `HeightOrderedTreeRealization` by sorting each vertex's BFS children
in nondecreasing order of rooted subtree height:

* **General Tree Leading-Leaf Supertree Theorem (`hasGracefulSupertreeOfSize_bfs_leading_leaf` and
  `hasGracefulSupertreeOfSize_two_edges_sub_diam`)**:
  Every finite tree `T` with `m ≥ 1` edges rooted at `r` of eccentricity `h ≥ 1` admits a canonical
  height-ordered BFS level realization `bfsTreeRealization hT r hh`, embedding `T` into a graceful
  supertree of exact size `2m + 1 - h - t_h - leadingLeafSaving ≤ 2m - diam(T)` (strictly improving
  Okechukwu `arXiv:2611.01340v1`, Theorem 1.1 whenever any intermediate level has a leading leaf).
* **Unified Diameter-Geodesic Branch-Depth Exclusion (`no_three_branches_beyond_spine_radius`)**:
  In any tree with an injective central path `spine` covering `V` within radius `rad`, no vertex
  `b` admits three edge-disjoint branches of length `≥ rad + 1`.
* **Exact Caterpillar Gracefulness (`caterpillar_exists_isGracefulLabeling`)**:
  For `rad = 1`, every non-leaf vertex of a caterpillar rooted at a diameter endpoint lies on the
  diameter geodesic, collapsing `jf(i) = t_i - 1` and `compressedSpan = m` (Rosa 1967).
* **Free-Labeling Lobster Graceful Supertree Size Bound
  (`lobster_hasGracefulSupertreeOfSize_three_halves`)**:
  For `rad = 2`, every vertex of subtree height `≥ 2` in a lobster rooted at a diameter endpoint
  lies on the diameter geodesic and occupies the final slot of its BFS level, placing all level-`i`
  leaves before all non-leaves (`L = 1 + leadingLeafSaving + t_D`, `m + 4 ≤ 2L + D`) and embedding
  `T` into a graceful supertree of size `2m + 2 - L - D ≤ (3m - D) / 2` via height-ordered
  leading-leaf relabeling (matching the range-relaxed span bound of Barrientos and Krop, 2017,
  Theorem 2.4; see `PrescribedLabelLobsterCounterexample.lean` for the separate prescribed-label
  Barrientos–Krop completion question of Okechukwu `arXiv:2611.01340v1`, §5, p. 9, which has a
  counterexample on the subdivided three-leaf star).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GracefulSupertreeLeafCompression

section TreeMetricAndSubtreeHeight

/-- In a tree `T`, every simple path between `u` and `v` achieves the graph distance `T.dist u v`. -/
theorem tree_length_eq_dist_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p.length = T.dist u v := by
  obtain ⟨q, hq, hq_len⟩ := hT.connected.exists_path_of_dist u v
  rw [(hT.existsUnique_path u v).unique hp hq, hq_len]

theorem isTreeParent_or_symm_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {u v : V} (hadj : T.Adj u v) :
    isTreeParent T r u v ∨ isTreeParent T r v u := by
  rcases hT.dist_eq_dist_add_one_of_adj r hadj with h1 | h2
  · exact Or.inr ⟨hadj.symm, h1⟩
  · exact Or.inl ⟨hadj, h2⟩

theorem isTreeParent_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u₁ u₂ v : V} (h₁ : isTreeParent T r u₁ v) (h₂ : isTreeParent T r u₂ v) :
    u₁ = u₂ := by
  obtain ⟨q₁, _, hq₁_len⟩ := hT.connected.exists_path_of_dist u₁ r
  obtain ⟨q₂, _, hq₂_len⟩ := hT.connected.exists_path_of_dist u₂ r
  let w₁ : T.Walk v r := SimpleGraph.Walk.cons h₁.1.symm q₁
  let w₂ : T.Walk v r := SimpleGraph.Walk.cons h₂.1.symm q₂
  have hw₁_len : w₁.length = T.dist v r := by
    simp only [w₁, SimpleGraph.Walk.length_cons, hq₁_len]
    have hc1 : T.dist v r = T.dist r v := T.dist_comm
    have hc2 : T.dist u₁ r = T.dist r u₁ := T.dist_comm
    have h12 := h₁.2
    omega
  have hw₂_len : w₂.length = T.dist v r := by
    simp only [w₂, SimpleGraph.Walk.length_cons, hq₂_len]
    have hc1 : T.dist v r = T.dist r v := T.dist_comm
    have hc2 : T.dist u₂ r = T.dist r u₂ := T.dist_comm
    have h22 := h₂.2
    omega
  have hw_eq : w₁ = w₂ :=
    (hT.existsUnique_path v r).unique
      (w₁.isPath_of_length_eq_dist hw₁_len)
      (w₂.isPath_of_length_eq_dist hw₂_len)
  simpa [w₁, w₂] using congrArg (fun w => w.getVert 1) hw_eq

/-- **Edge-Bridge Distance Additivity**:
Across any edge `b ~ v` in a tree `T`, if `p` lies on the `v`-side (`dist p b = dist p v + 1`) and
`q` lies on the `b`-side (`dist q v = dist q b + 1`), then `dist p q = dist p b + dist b q`. -/
theorem tree_dist_add_dist_of_adj_sep {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {b v p q : V} (hadj : T.Adj b v)
    (hp : T.dist p b = T.dist p v + 1) (hq : T.dist q v = T.dist q b + 1) :
    T.dist p q = T.dist p b + T.dist b q := by
  classical
  obtain ⟨w₁, hw₁_path, hw₁_len⟩ := hT.connected.exists_path_of_dist v p
  obtain ⟨w₂, hw₂_path, hw₂_len⟩ := hT.connected.exists_path_of_dist b q
  let w₁' : T.Walk b p := SimpleGraph.Walk.cons hadj w₁
  have hw₁'_path : w₁'.IsPath := by
    refine w₁'.isPath_of_length_eq_dist ?_
    simp only [w₁', SimpleGraph.Walk.length_cons, hw₁_len]
    have hc1 : T.dist b p = T.dist p b := T.dist_comm
    have hc2 : T.dist v p = T.dist p v := T.dist_comm
    omega
  let w₂' : T.Walk v q := SimpleGraph.Walk.cons hadj.symm w₂
  have hw₂'_path : w₂'.IsPath := by
    refine w₂'.isPath_of_length_eq_dist ?_
    simp only [w₂', SimpleGraph.Walk.length_cons, hw₂_len]
    have hc1 : T.dist v q = T.dist q v := T.dist_comm
    have hc2 : T.dist b q = T.dist q b := T.dist_comm
    omega
  have hb_not : b ∉ w₁.support := ((SimpleGraph.Walk.cons_isPath_iff hadj w₁).mp hw₁'_path).2
  have hv_not : v ∉ w₂.support := ((SimpleGraph.Walk.cons_isPath_iff hadj.symm w₂).mp hw₂'_path).2
  have hdisj : List.Disjoint w₁.reverse.support w₂.support := by
    intro y hy₁ hy₂
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy₁
    let sub₁ : T.Walk v y := w₁.takeUntil y hy₁
    have hsub₁_sub : sub₁.support ⊆ w₁.support := w₁.support_takeUntil_subset_support hy₁
    have hsub₁_path : sub₁.IsPath :=
      SimpleGraph.Walk.isPath_of_isSubwalk (w₁.isSubwalk_takeUntil hy₁) hw₁_path
    have hb_not_sub : b ∉ sub₁.support := fun hmem => hb_not (hsub₁_sub hmem)
    let r₁ : T.Walk b y := SimpleGraph.Walk.cons hadj sub₁
    have hr₁_path : r₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff hadj sub₁).mpr ⟨hsub₁_path, hb_not_sub⟩
    let r₂ : T.Walk b y := w₂.takeUntil y hy₂
    have hr₂_path : r₂.IsPath :=
      SimpleGraph.Walk.isPath_of_isSubwalk (w₂.isSubwalk_takeUntil hy₂) hw₂_path
    have hr_eq : r₁ = r₂ := (hT.existsUnique_path b y).unique hr₁_path hr₂_path
    have hv_in_r₁ : v ∈ r₁.support := by
      simp only [r₁, SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr sub₁.start_mem_support
    rw [hr_eq] at hv_in_r₁
    exact hv_not (w₂.support_takeUntil_subset_support hy₂ hv_in_r₁)
  let fullWalk : T.Walk p q := w₁.reverse.append w₂'
  have hfull_path : fullWalk.IsPath := by
    rw [SimpleGraph.Walk.isPath_append]
    refine ⟨hw₁_path.reverse, ?_, ?_⟩
    · simpa [w₂'] using hw₂_path
    · simpa [w₂'] using hdisj
  have hlen := tree_length_eq_dist_of_isPath hT hfull_path
  simp only [fullWalk, w₂', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
    SimpleGraph.Walk.length_cons, hw₁_len, hw₂_len] at hlen
  have hvp : T.dist v p = T.dist p v := T.dist_comm
  omega

/-- **Tree Median Existence**:
Every triple of vertices `(a, b, c)` in a tree `T` admits a median vertex `m` lying simultaneously
on the unique paths `a ↔ b`, `a ↔ c`, and `b ↔ c`. -/
theorem exists_tree_median {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (a b c : V) :
    ∃ m : V,
      T.dist a b = T.dist a m + T.dist m b ∧
      T.dist a c = T.dist a m + T.dist m c ∧
      T.dist b c = T.dist b m + T.dist m c := by
  have aux : ∀ d : ℕ, ∀ x : V, T.dist x b = d →
      ∃ m : V,
        T.dist x b = T.dist x m + T.dist m b ∧
        T.dist x c = T.dist x m + T.dist m c ∧
        T.dist b c = T.dist b m + T.dist m c := by
    intro d
    induction d with
    | zero =>
      intro x hx
      have hxb : x = b := (hT.connected.dist_eq_zero_iff).mp hx
      subst hxb
      exact ⟨x, by simp, by simp, by simp⟩
    | succ d ih =>
      intro x hx
      obtain ⟨p, _, hp_len⟩ := hT.connected.exists_path_of_dist x b
      cases p with
      | nil =>
        simp only [SimpleGraph.Walk.length_nil] at hp_len
        omega
      | @cons _ u _ hadj q =>
        have hle_ub : T.dist u b ≤ q.length := SimpleGraph.dist_le q
        simp only [SimpleGraph.Walk.length_cons] at hp_len
        have hbx_comm : T.dist b x = T.dist x b := T.dist_comm
        have hbu_comm : T.dist b u = T.dist u b := T.dist_comm
        have hub : T.dist u b = d := by
          rcases hT.dist_eq_dist_add_one_of_adj b hadj with h1 | h2 <;> omega
        rcases hT.dist_eq_dist_add_one_of_adj c hadj with hcx | hcu
        · -- dist c x = dist c u + 1, step from x to u toward both b and c
          obtain ⟨m, hm1, hm2, hm3⟩ := ih u hub
          have htri1 : T.dist x m ≤ T.dist x u + T.dist u m := hT.connected.dist_triangle
          have htri2 : T.dist x b ≤ T.dist x m + T.dist m b := hT.connected.dist_triangle
          have hxu : T.dist x u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          have hcx_comm : T.dist c x = T.dist x c := T.dist_comm
          have hcu_comm : T.dist c u = T.dist u c := T.dist_comm
          refine ⟨m, by omega, by omega, hm3⟩
        · -- dist c u = dist c x + 1, so x separates b from c across x ~ u
          have hbx : T.dist b x = T.dist b u + 1 := by omega
          have hsep := tree_dist_add_dist_of_adj_sep hT hadj hbx hcu
          have hxc_comm : T.dist x c = T.dist c x := T.dist_comm
          refine ⟨x, by simp, by simp, ?_⟩
          omega
  exact aux (T.dist a b) a rfl

/-- Along any fixed geodesic `r → z` in a tree `T`, at most one vertex lies at a given distance
from `r`. -/
theorem geodesic_unique_at_depth {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r z u₁ u₂ : V}
    (hg₁ : T.dist r z = T.dist r u₁ + T.dist u₁ z)
    (hg₂ : T.dist r z = T.dist r u₂ + T.dist u₂ z)
    (hd : T.dist r u₁ = T.dist r u₂) :
    u₁ = u₂ := by
  obtain ⟨p₁, _, hp₁⟩ := hT.connected.exists_path_of_dist r u₁
  obtain ⟨q₁, _, hq₁⟩ := hT.connected.exists_path_of_dist u₁ z
  obtain ⟨p₂, _, hp₂⟩ := hT.connected.exists_path_of_dist r u₂
  obtain ⟨q₂, _, hq₂⟩ := hT.connected.exists_path_of_dist u₂ z
  let w₁ : T.Walk r z := p₁.append q₁
  let w₂ : T.Walk r z := p₂.append q₂
  have hw₁_len : w₁.length = T.dist r z := by
    simp only [w₁, SimpleGraph.Walk.length_append, hp₁, hq₁]; omega
  have hw₂_len : w₂.length = T.dist r z := by
    simp only [w₂, SimpleGraph.Walk.length_append, hp₂, hq₂]; omega
  have hw_eq : w₁ = w₂ :=
    (hT.existsUnique_path r z).unique
      (w₁.isPath_of_length_eq_dist hw₁_len)
      (w₂.isPath_of_length_eq_dist hw₂_len)
  have hv₁ : w₁.getVert (T.dist r u₁) = u₁ := by
    rw [← hp₁, SimpleGraph.Walk.getVert_append]
    simp
  have hv₂ : w₂.getVert (T.dist r u₂) = u₂ := by
    rw [← hp₂, SimpleGraph.Walk.getVert_append]
    simp
  rw [← hv₁, ← hv₂, hw_eq, hd]

end TreeMetricAndSubtreeHeight

section SortedBfsRealization

theorem nodup_idxOf_getElem {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (j : ℕ) (hj : j < l.length), l.idxOf (l[j]'hj) = j
  | [], _, j, hj => by simp at hj
  | a :: t, hnd, 0, _ => by simp
  | a :: t, hnd, j + 1, hj => by
    obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
    have hjt : j < t.length := by simp only [List.length_cons] at hj; omega
    have hmem : t[j]'hjt ∈ t := List.getElem_mem hjt
    have hne : a ≠ t[j]'hjt := fun h => ha_not (h ▸ hmem)
    simp [hne, nodup_idxOf_getElem ht_nd j hjt]

theorem nodup_flatMap_of_disjoint {α β : Type*} :
    ∀ {l : List α} {f : α → List β},
      l.Nodup →
      (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∈ f b → False) →
      (l.flatMap f).Nodup
  | [], _, _, _, _ => List.Pairwise.nil
  | a :: t, f, hl, hf, hdisj => by
    obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hl
    simp only [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · exact nodup_flatMap_of_disjoint ht_nd
        (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc)
    · intro x hxa y hyt hxy
      subst hxy
      rcases List.mem_flatMap.mp hyt with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun hEq => ha_not (hEq ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hab x hxa hxb

theorem sortedChildren_nodup {V : Type*} [Fintype V] (T : SimpleGraph V) (r u : V) :
    (sortedChildren T r u).Nodup := by
  classical
  unfold sortedChildren
  exact (List.mergeSort_perm _ _).nodup_iff.mpr ((Finset.nodup_toList _).filter _)

theorem bfsLevelList_nodup {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) :
    ∀ i : ℕ, (bfsLevelList T r i).Nodup
  | 0 => List.nodup_singleton r
  | i + 1 =>
    nodup_flatMap_of_disjoint
      (bfsLevelList_nodup hT r i)
      (fun u _ => sortedChildren_nodup T r u)
      (fun _ _ _ _ hne _ h₁ h₂ =>
        hne (isTreeParent_unique hT
          ((mem_sortedChildren_iff T r _ _).mp h₁)
          ((mem_sortedChildren_iff T r _ _).mp h₂)))

theorem eq_take_append_cons_drop {α : Type*} :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length),
      l = l.take j ++ (l[j]'hj :: l.drop (j + 1))
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => by simp
  | a :: t, j + 1, hj => by
    have hjt : j < t.length := by simp only [List.length_cons] at hj; omega
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (a :: ·) (eq_take_append_cons_drop t j hjt)

theorem getElem_append_mid {α : Type*} :
    ∀ (A B C : List α) (r : ℕ) (hr : r < B.length),
      (A ++ (B ++ C))[A.length + r]'(by simp; omega) = B[r]'hr
  | [], B, C, r, hr => by
    have h1 : ∀ (L : List α) (r : ℕ) (hr : r < L.length) (D : List α),
        (L ++ D)[r]'(by simp; omega) = L[r]'hr := by
      intro L
      induction L with
      | nil => intro _ h; simp at h
      | cons x xs ih =>
        intro r hr D
        cases r with
        | zero => simp
        | succ r' =>
          have hr' : r' < xs.length := by simp only [List.length_cons] at hr; omega
          simp only [List.cons_append, List.getElem_cons_succ]
          exact ih r' hr' D
    simpa using h1 B r hr C
  | a :: t, B, C, r, hr => by
    have hidx : (a :: t).length + r = (t.length + r) + 1 := by simp; omega
    have hbound : (t.length + r) + 1 < ((a :: t) ++ (B ++ C)).length := by simp; omega
    have hstep : ((a :: t) ++ (B ++ C))[(a :: t).length + r]'(by simp; omega) =
        ((a :: t) ++ (B ++ C))[(t.length + r) + 1]'hbound := by
      congr 1
    rw [hstep]
    simpa [List.cons_append] using getElem_append_mid t B C r hr

theorem idxOf_lt_and_getElem {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {x : α}, x ∈ l →
      ∃ hlt : l.idxOf x < l.length, l[l.idxOf x]'hlt = x
  | [], _, hx => by simp at hx
  | a :: t, x, hx => by
    by_cases hxa : x = a
    · subst hxa
      refine ⟨by simp, by simp⟩
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      obtain ⟨hlt, heq⟩ := idxOf_lt_and_getElem hxt
      have hax : a ≠ x := Ne.symm hxa
      refine ⟨by simp [hax, hlt], ?_⟩
      simp [hax, heq]

/-- Canonical `HeightOrderedTreeRealization` identifying `T : SimpleGraph V` (`T.IsTree`) with
`bfsLevelSystem hT r hh`. -/
noncomputable def bfsTreeRealization {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (hh : 1 ≤ rootEccentricity T r) :
    HeightOrderedTreeRealization T (bfsLevelSystem hT r hh) where
  hTree := hT
  coord :=
    { toFun := fun v =>
        ⟨⟨T.dist r v, Nat.lt_succ_of_le (dist_le_rootEccentricity T r v)⟩,
         ⟨(bfsLevelList T r (T.dist r v)).idxOf v,
          (idxOf_lt_and_getElem ((mem_bfsLevelList_iff hT r (T.dist r v) v).mpr rfl)).1⟩⟩
      invFun := fun p => (bfsLevelList T r p.1.val)[p.2.val]'p.2.isLt
      left_inv := fun v =>
        (idxOf_lt_and_getElem ((mem_bfsLevelList_iff hT r (T.dist r v) v).mpr rfl)).2
      right_inv := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => by
        set v := (bfsLevelList T r i)[j]'hj
        have hv_mem : v ∈ bfsLevelList T r i := List.getElem_mem hj
        have hv_dist : T.dist r v = i := (mem_bfsLevelList_iff hT r i v).mp hv_mem
        have hv_idx : (bfsLevelList T r i).idxOf v = j :=
          nodup_idxOf_getElem (bfsLevelList_nodup hT r i) j hj
        ext
        · exact hv_dist
        · refine (Fin.heq_ext_iff ?_).mpr ?_
          · exact congrArg (bfsLevelSize T r) hv_dist
          · dsimp only
            have hidx_eq : (bfsLevelList T r (T.dist r v)).idxOf v =
                (bfsLevelList T r i).idxOf v := by rw [hv_dist]
            rw [hidx_eq, hv_idx] }
  hadj_imp := by
    intro u v hadj
    have parent_step : ∀ {x y : V}, isTreeParent T r x y →
        isParentChild (bfsLevelSystem hT r hh)
          ⟨⟨T.dist r x, Nat.lt_succ_of_le (dist_le_rootEccentricity T r x)⟩,
           ⟨(bfsLevelList T r (T.dist r x)).idxOf x,
            (idxOf_lt_and_getElem ((mem_bfsLevelList_iff hT r (T.dist r x) x).mpr rfl)).1⟩⟩
          ⟨⟨T.dist r y, Nat.lt_succ_of_le (dist_le_rootEccentricity T r y)⟩,
           ⟨(bfsLevelList T r (T.dist r y)).idxOf y,
            (idxOf_lt_and_getElem ((mem_bfsLevelList_iff hT r (T.dist r y) y).mpr rfl)).1⟩⟩ := by
      intro x y hxy
      let i := T.dist r x
      have hy_dist : T.dist r y = i + 1 := hxy.2
      have hy_le : T.dist r y ≤ rootEccentricity T r := dist_le_rootEccentricity T r y
      have hi_lt : i < rootEccentricity T r := by omega
      obtain ⟨hj_lt, hj_get⟩ :=
        idxOf_lt_and_getElem ((mem_bfsLevelList_iff hT r i x).mpr rfl)
      let j := (bfsLevelList T r i).idxOf x
      have hy_sc : y ∈ sortedChildren T r ((bfsLevelList T r i)[j]'hj_lt) := by
        dsimp only [j]
        rw [hj_get, mem_sortedChildren_iff]; exact hxy
      obtain ⟨hr_lt, hr_get⟩ := idxOf_lt_and_getElem hy_sc
      let r_in := (sortedChildren T r ((bfsLevelList T r i)[j]'hj_lt)).idxOf y
      have hdecomp : bfsLevelList T r i =
          (bfsLevelList T r i).take j ++
            (((bfsLevelList T r i)[j]'hj_lt) :: (bfsLevelList T r i).drop (j + 1)) :=
        eq_take_append_cons_drop (bfsLevelList T r i) j hj_lt
      let A := ((bfsLevelList T r i).take j).flatMap (sortedChildren T r)
      let B := sortedChildren T r ((bfsLevelList T r i)[j]'hj_lt)
      let C := ((bfsLevelList T r i).drop (j + 1)).flatMap (sortedChildren T r)
      have hL1 : bfsLevelList T r (i + 1) = A ++ (B ++ C) := by
        change (bfsLevelList T r i).flatMap (sortedChildren T r) = _
        conv_lhs => rw [hdecomp]
        rw [List.flatMap_append, List.flatMap_cons]
      have hA_len : A.length = (bfsLevelSystem hT r hh).childPrefix i j := by
        unfold HeightOrderedLevelSystem.childPrefix
        exact length_take_flatMap_sortedChildren T r i (le_of_lt hj_lt)
      have hj_lt' : j < (bfsLevelList T r i).length := hj_lt
      have hB_len : B.length = (bfsLevelSystem hT r hh).c i j := by
        change B.length = bfsChildCount T r i j
        simp [bfsChildCount, hj_lt', B]
      have hr_lt_B : r_in < B.length := hr_lt
      have hL1_len : (bfsLevelList T r (i + 1)).length = A.length + B.length + C.length := by
        rw [hL1]; simp; omega
      have hmid_lt : A.length + r_in < (bfsLevelList T r (i + 1)).length := by omega
      have hget_mid : (bfsLevelList T r (i + 1))[A.length + r_in]'hmid_lt = y := by
        have h1 : ∀ (M : List V) (hM : M = A ++ (B ++ C)) (hm : A.length + r_in < M.length),
            M[A.length + r_in]'hm = y := by
          intro M hM hm; subst hM
          rw [getElem_append_mid A B C r_in hr_lt_B]
          exact hr_get
        exact h1 _ hL1 hmid_lt
      have hidx_y : (bfsLevelList T r (i + 1)).idxOf y = A.length + r_in := by
        have hnd := bfsLevelList_nodup hT r (i + 1)
        have h2 := nodup_idxOf_getElem hnd (A.length + r_in) hmid_lt
        rwa [hget_mid] at h2
      have hidx_y' : (bfsLevelList T r (T.dist r y)).idxOf y = A.length + r_in := by
        rw [hy_dist, hidx_y]
      refine ⟨hi_lt, hy_dist, ?_, ?_⟩
      · dsimp only; rw [hidx_y', ← hA_len]; omega
      · dsimp only; rw [hidx_y', ← hA_len, ← hB_len]; omega
    rcases isTreeParent_or_symm_of_adj hT r hadj with h1 | h2
    · exact Or.inl (parent_step h1)
    · exact Or.inr (parent_step h2)

theorem bfsLevelSystem_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (hh : 1 ≤ rootEccentricity T r)
    {m : ℕ} (hcard : Fintype.card V = m + 1) :
    (bfsLevelSystem hT r hh).edgeCount = m := by
  have h1 : Fintype.card V = Fintype.card (OrigCoord (bfsLevelSystem hT r hh)) :=
    Fintype.card_congr (bfsTreeRealization hT r hh).coord
  rw [hcard, card_origCoord] at h1
  omega

/-- **General Leading-Leaf Graceful Supertree Theorem for Arbitrary Finite Trees**:
Every finite tree `T` on `m + 1` vertices (`m ≥ 1`) rooted at any vertex `r` embeds as a subtree of
a graceful tree of size `(bfsLevelSystem hT r hh).compressedSpan =
2m + 1 - ecc(r) - t_{ecc(r)} - leadingLeafSaving ≤ 2m + 1 - ecc(r) - t_{ecc(r)}`. -/
theorem hasGracefulSupertreeOfSize_bfs_leading_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) :
    let hh := rootEccentricity_pos_of_edge_pos hT r hm hcard
    let S := bfsLevelSystem hT r hh
    HasGracefulSupertreeOfSize T S.compressedSpan ∧
      m ≤ S.compressedSpan ∧
      S.compressedSpan = 2 * m + 1 - rootEccentricity T r - S.t (rootEccentricity T r) -
        S.leadingLeafSaving := by
  intro hh S
  have hm_eq : S.edgeCount = m := bfsLevelSystem_edgeCount hT r hh hcard
  refine ⟨hasGracefulSupertreeOfSize_of_realization S (bfsTreeRealization hT r hh), ?_, ?_⟩
  · rw [← hm_eq]; exact S.compressedSpan_bounds.1
  · unfold HeightOrderedLevelSystem.compressedSpan HeightOrderedLevelSystem.okechukwuSpan
    rw [hm_eq]

/-- **Diameter-Rooted Leading-Leaf Supertree Improvement over Okechukwu (2026)**:
For every finite tree `T` with `m ≥ 1` edges and diameter `D`, `T` embeds into a graceful supertree
of size `M ≤ 2 * m - D` (with `M = 2 * m + 1 - D - t_D - leadingLeafSaving < 2 * m + 1 - D - t_D`
whenever any intermediate BFS level from a diameter endpoint has a leading leaf). -/
theorem hasGracefulSupertreeOfSize_two_edges_sub_diam {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {m D : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (hdiam : IsGraphDiameter T D) :
    ∃ M : ℕ, M ≤ 2 * m - D ∧ HasGracefulSupertreeOfSize T M := by
  obtain ⟨⟨r, z, hrz⟩, hmax⟩ := hdiam
  have hh := rootEccentricity_pos_of_edge_pos hT r hm hcard
  have hecc : rootEccentricity T r = D := by
    apply le_antisymm
    · unfold rootEccentricity
      exact Finset.sup_le fun x _ => hmax r x
    · rw [← hrz]
      exact dist_le_rootEccentricity T r z
  obtain ⟨hgrace, _, hspan⟩ := hasGracefulSupertreeOfSize_bfs_leading_leaf hT r hm hcard
  have hth_pos : 1 ≤ (bfsLevelSystem hT r hh).t (rootEccentricity T r) :=
    (bfsLevelSystem hT r hh).ht_pos _ le_rfl
  refine ⟨(bfsLevelSystem hT r hh).compressedSpan, ?_, hgrace⟩
  omega

end SortedBfsRealization

section CaterpillarsAndLobsters

/-- Every finite nonempty graph possesses a well-defined graph diameter `D`. -/
theorem exists_isGraphDiameter {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ D : ℕ, IsGraphDiameter G D := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  let D := Finset.univ.sup (rootEccentricity G)
  obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne (rootEccentricity G)
  obtain ⟨z, _, hz_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne (G.dist r)
  refine ⟨D, ⟨r, z, ?_⟩, fun u v => ?_⟩
  · have h1 : rootEccentricity G r = G.dist r z := hz_eq
    have h2 : D = rootEccentricity G r := hr_eq
    omega
  · exact le_trans (dist_le_rootEccentricity G u v)
      (Finset.le_sup (f := rootEccentricity G) (Finset.mem_univ u))

/-- Along an injective walk `spine : Fin (k + 1) → V` in a tree `T`, graph distance equals index
distance `Nat.dist i.val j.val`. -/
theorem spine_dist_eq_natDist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} {spine : Fin (k + 1) → V} (hinj : Function.Injective spine)
    (hadj_spine : ∀ i : Fin k, T.Adj (spine i.castSucc) (spine i.succ))
    (i j : Fin (k + 1)) :
    T.dist (spine i) (spine j) = Nat.dist i.val j.val := by
  have seg : ∀ (a b : ℕ) (ha : a < k + 1) (hb : b < k + 1), a ≤ b →
      ∃ p : T.Walk (spine ⟨a, ha⟩) (spine ⟨b, hb⟩),
        p.IsPath ∧ p.length = b - a ∧
        ∀ w ∈ p.support, ∃ t : Fin (k + 1), t.val ≤ b ∧ w = spine t := by
    intro a b
    induction b with
    | zero =>
      intro ha hb hab
      have ha0 : a = 0 := by omega
      subst ha0
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp, ?_⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      exact ⟨⟨0, ha⟩, le_rfl, hw⟩
    | succ b ih =>
      intro ha hb1 hab1
      by_cases heq : a = b + 1
      · subst heq
        refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp, ?_⟩
        intro w hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        exact ⟨⟨b + 1, hb1⟩, le_rfl, hw⟩
      · have hab : a ≤ b := by omega
        have hb : b < k + 1 := by omega
        obtain ⟨p, hp_path, hp_len, hp_supp⟩ := ih ha hb hab
        have hnot_mem : spine ⟨b + 1, hb1⟩ ∉ p.support := by
          intro hmem
          obtain ⟨t, htb, hspine_eq⟩ := hp_supp _ hmem
          have ht_eq : (⟨b + 1, hb1⟩ : Fin (k + 1)) = t := hinj hspine_eq
          have hval : b + 1 = t.val := congrArg Fin.val ht_eq
          omega
        have hstep_adj : T.Adj (spine ⟨b, hb⟩) (spine ⟨b + 1, hb1⟩) :=
          hadj_spine ⟨b, by omega⟩
        refine ⟨p.concat hstep_adj, hp_path.concat hnot_mem hstep_adj, ?_, ?_⟩
        · rw [SimpleGraph.Walk.length_concat, hp_len]; omega
        · intro w hw
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with hw_p | rfl
          · obtain ⟨t, htb, hweq⟩ := hp_supp w hw_p
            exact ⟨t, by omega, hweq⟩
          · exact ⟨⟨b + 1, hb1⟩, le_rfl, rfl⟩
  by_cases hij : i.val ≤ j.val
  · obtain ⟨p, hp_path, hp_len, _⟩ := seg i.val j.val i.isLt j.isLt hij
    have hd := tree_length_eq_dist_of_isPath hT hp_path
    simp only [Fin.eta] at hd
    unfold Nat.dist
    omega
  · obtain ⟨p, hp_path, hp_len, _⟩ := seg j.val i.val j.isLt i.isLt (by omega)
    have hd := tree_length_eq_dist_of_isPath hT hp_path
    simp only [Fin.eta] at hd
    have hc : T.dist (spine i) (spine j) = T.dist (spine j) (spine i) := T.dist_comm
    unfold Nat.dist
    omega

/-- **Unified Three-Branch Radius Exclusion**:
In a tree `T` covered within distance `rad` by an injective path `spine`, no vertex `b` admits
three pairwise `b`-separated vertices `y₁, y₂, y₃` each at distance `≥ rad + 1` from `b`. -/
theorem no_three_branches_beyond_spine_radius {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {k rad : ℕ} {spine : Fin (k + 1) → V} (hinj : Function.Injective spine)
    (hadj_spine : ∀ i : Fin k, T.Adj (spine i.castSucc) (spine i.succ))
    (hcov : ∀ v : V, ∃ i : Fin (k + 1), T.dist v (spine i) ≤ rad)
    {b y₁ y₂ y₃ : V}
    (hd₁ : rad + 1 ≤ T.dist b y₁) (hd₂ : rad + 1 ≤ T.dist b y₂) (hd₃ : rad + 1 ≤ T.dist b y₃)
    (hsep₁₂ : T.dist y₁ y₂ = T.dist y₁ b + T.dist b y₂)
    (hsep₁₃ : T.dist y₁ y₃ = T.dist y₁ b + T.dist b y₃)
    (hsep₂₃ : T.dist y₂ y₃ = T.dist y₂ b + T.dist b y₃) :
    False := by
  have get_branch : ∀ {y : V}, rad + 1 ≤ T.dist b y → ∃ v : V, isTreeParent T y v b := by
    intro y hdy
    have hne : b ≠ y := by
      intro hEq; subst hEq; simp only [SimpleGraph.dist_self] at hdy; omega
    exact exists_isTreeParent_of_ne hT y hne
  obtain ⟨v₁, hv₁⟩ := get_branch hd₁
  obtain ⟨v₂, hv₂⟩ := get_branch hd₂
  obtain ⟨v₃, hv₃⟩ := get_branch hd₃
  have ne_branch : ∀ {ya yb va vb : V},
      isTreeParent T ya va b → isTreeParent T yb vb b →
      T.dist ya yb = T.dist ya b + T.dist b yb → va ≠ vb := by
    intro ya yb va vb ha hb hsep hEq
    subst hEq
    have htri : T.dist ya yb ≤ T.dist ya va + T.dist va yb := hT.connected.dist_triangle
    have ha2 := ha.2
    have hb2 := hb.2
    have hc1 : T.dist yb va = T.dist va yb := T.dist_comm
    have hc2 : T.dist yb b = T.dist b yb := T.dist_comm
    omega
  have hv₁₂ : v₁ ≠ v₂ := ne_branch hv₁ hv₂ hsep₁₂
  have hv₁₃ : v₁ ≠ v₃ := ne_branch hv₁ hv₃ hsep₁₃
  have hv₂₃ : v₂ ≠ v₃ := ne_branch hv₂ hv₃ hsep₂₃
  obtain ⟨i₁, hi₁⟩ := hcov y₁
  obtain ⟨i₂, hi₂⟩ := hcov y₂
  obtain ⟨i₃, hi₃⟩ := hcov y₃
  have spine_on_branch : ∀ {y v s : V},
      isTreeParent T y v b → rad + 1 ≤ T.dist b y → T.dist y s ≤ rad →
      isTreeParent T s v b ∧ 1 ≤ T.dist s b := by
    intro y v s hy hdy hdys
    rcases hT.dist_eq_dist_add_one_of_adj s hy.1.symm with h_sb | h_sv
    · exact ⟨⟨hy.1, h_sb⟩, by omega⟩
    · exfalso
      have hsep := tree_dist_add_dist_of_adj_sep hT hy.1.symm hy.2 h_sv
      have hc : T.dist b y = T.dist y b := T.dist_comm
      omega
  obtain ⟨hs₁, hpos₁⟩ := spine_on_branch hv₁ hd₁ hi₁
  obtain ⟨hs₂, hpos₂⟩ := spine_on_branch hv₂ hd₂ hi₂
  obtain ⟨hs₃, hpos₃⟩ := spine_on_branch hv₃ hd₃ hi₃
  have spine_pair_sep : ∀ {sa sb va vb : V},
      isTreeParent T sa va b → isTreeParent T sb vb b → va ≠ vb →
      T.dist sa sb = T.dist sa b + T.dist b sb := by
    intro sa sb va vb hsa hsb hne_v
    rcases hT.dist_eq_dist_add_one_of_adj sb hsa.1.symm with h_same | h_opp
    · exfalso
      exact hne_v (isTreeParent_unique hT ⟨hsa.1, h_same⟩ hsb)
    · exact tree_dist_add_dist_of_adj_sep hT hsa.1.symm hsa.2 h_opp
  have hd_s₁₂ := spine_pair_sep hs₁ hs₂ hv₁₂
  have hd_s₁₃ := spine_pair_sep hs₁ hs₃ hv₁₃
  have hd_s₂₃ := spine_pair_sep hs₂ hs₃ hv₂₃
  rw [spine_dist_eq_natDist hT hinj hadj_spine] at hd_s₁₂ hd_s₁₃ hd_s₂₃
  have hc2 : T.dist b (spine i₂) = T.dist (spine i₂) b := T.dist_comm
  have hc3 : T.dist b (spine i₃) = T.dist (spine i₃) b := T.dist_comm
  unfold Nat.dist at hd_s₁₂ hd_s₁₃ hd_s₂₃
  omega

/-- **Diameter-Geodesic Localization of Tall Subtrees**:
In a tree `T` covered within distance `rad` by an injective path `spine`, if `r` and `z` achieve
the diameter `D` (`dist r z = D`), then every vertex `u` with `rad ≤ subtreeHeight T r u` lies on
the `r`-to-`z` geodesic (`dist r z = dist r u + dist u z`). -/
theorem subtreeHeight_on_diameter_geodesic_of_gt_radius {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    {k rad : ℕ} {spine : Fin (k + 1) → V} (hinj : Function.Injective spine)
    (hadj_spine : ∀ i : Fin k, T.Adj (spine i.castSucc) (spine i.succ))
    (hcov : ∀ v : V, ∃ i : Fin (k + 1), T.dist v (spine i) ≤ rad)
    {r z : V} {D : ℕ} (hrz : T.dist r z = D) (hmax : ∀ a c : V, T.dist a c ≤ D)
    {u : V} (htall : rad ≤ subtreeHeight T r u) :
    T.dist r z = T.dist r u + T.dist u z := by
  classical
  obtain ⟨x, hux_sub, hux_dist⟩ := exists_inSubtree_dist_eq_subtreeHeight T r u
  unfold inSubtree at hux_sub
  obtain ⟨b, hmed_rz, hmed_rx, hmed_zx⟩ := exists_tree_median hT r z x
  by_cases hle : T.dist r u ≤ T.dist r b
  · obtain ⟨p_ru, hp_ru, hlen_ru⟩ := hT.connected.exists_path_of_dist r u
    obtain ⟨p_ux, hp_ux, hlen_ux⟩ := hT.connected.exists_path_of_dist u x
    obtain ⟨p_rb, hp_rb, hlen_rb⟩ := hT.connected.exists_path_of_dist r b
    obtain ⟨p_bx, hp_bx, hlen_bx⟩ := hT.connected.exists_path_of_dist b x
    let w₁ : T.Walk r x := p_ru.append p_ux
    let w₂ : T.Walk r x := p_rb.append p_bx
    have hw₁_len : w₁.length = T.dist r x := by
      simp only [w₁, SimpleGraph.Walk.length_append, hlen_ru, hlen_ux]; omega
    have hw₂_len : w₂.length = T.dist r x := by
      simp only [w₂, SimpleGraph.Walk.length_append, hlen_rb, hlen_bx]; omega
    have hw_eq : w₁ = w₂ :=
      (hT.existsUnique_path r x).unique
        (w₁.isPath_of_length_eq_dist hw₁_len)
        (w₂.isPath_of_length_eq_dist hw₂_len)
    have hu_get₁ : w₁.getVert (T.dist r u) = u := by
      rw [← hlen_ru, SimpleGraph.Walk.getVert_append]; simp
    have hu_in_rb : u ∈ p_rb.support := by
      rw [← hu_get₁, hw_eq]
      by_cases hlt : T.dist r u < p_rb.length
      · rw [SimpleGraph.Walk.getVert_append]
        simp only [hlt, ↓reduceIte]
        exact p_rb.getVert_mem_support _
      · have heq_len : T.dist r u = p_rb.length := by omega
        rw [heq_len, SimpleGraph.Walk.getVert_append]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
        exact p_rb.end_mem_support
    have hsplit_rb : (p_rb.takeUntil u hu_in_rb).append (p_rb.dropUntil u hu_in_rb) = p_rb :=
      p_rb.take_spec hu_in_rb
    have hsub1 := SimpleGraph.length_eq_dist_of_subwalk hlen_rb (p_rb.isSubwalk_takeUntil hu_in_rb)
    have hsub2 : (p_rb.dropUntil u hu_in_rb).length = T.dist u b := by
      have hp_drop : (p_rb.dropUntil u hu_in_rb).IsPath := by
        have hpw : ((p_rb.takeUntil u hu_in_rb).append (p_rb.dropUntil u hu_in_rb)).IsPath := by
          rwa [hsplit_rb]
        exact SimpleGraph.Walk.IsPath.of_append_right hpw
      exact tree_length_eq_dist_of_isPath hT hp_drop
    have hlen_split := congrArg SimpleGraph.Walk.length hsplit_rb
    rw [SimpleGraph.Walk.length_append, hsub1, hsub2, hlen_rb] at hlen_split
    have htri1 : T.dist r z ≤ T.dist r u + T.dist u z := hT.connected.dist_triangle
    have htri2 : T.dist u z ≤ T.dist u b + T.dist b z := hT.connected.dist_triangle
    omega
  · exfalso
    have hgt : T.dist r b + 1 ≤ T.dist r u := by omega
    have hbx_ge : rad + 1 ≤ T.dist b x := by omega
    have hzx_le : T.dist z x ≤ D := hmax z x
    have hrx_le : T.dist r x ≤ D := hmax r x
    have hzb_comm : T.dist z b = T.dist b z := T.dist_comm
    have hrb_comm : T.dist b r = T.dist r b := T.dist_comm
    have hbr_ge : rad + 1 ≤ T.dist b r := by omega
    have hbz_ge : rad + 1 ≤ T.dist b z := by omega
    exact no_three_branches_beyond_spine_radius hT hinj hadj_spine hcov
      hbr_ge hbz_ge hbx_ge hmed_rz hmed_rx hmed_zx

private theorem pairwise_getElem_of_lt {α : Type*} {r : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise r → ∀ {a b : ℕ} (ha : a < l.length) (hb : b < l.length),
      a < b → r (l[a]'ha) (l[b]'hb)
  | [], _, a, _, ha, _, _ => by simp at ha
  | x :: xs, hpw, 0, b + 1, _, hb, _ => by
    obtain ⟨hx_rel, _⟩ := List.pairwise_cons.mp hpw
    have hbx : b < xs.length := by simp only [List.length_cons] at hb; omega
    exact hx_rel _ (List.getElem_mem hbx)
  | x :: xs, hpw, a + 1, b + 1, ha, hb, hlt => by
    obtain ⟨_, hxs_pw⟩ := List.pairwise_cons.mp hpw
    have hax : a < xs.length := by simp only [List.length_cons] at ha; omega
    have hbx : b < xs.length := by simp only [List.length_cons] at hb; omega
    exact pairwise_getElem_of_lt hxs_pw hax hbx (by omega)

private theorem getElem_append_left_eq {α : Type*} :
    ∀ (A B : List α) (k : ℕ) (hk : k < A.length),
      (A ++ B)[k]'(by simp; omega) = A[k]'hk
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => by simp
  | _ :: xs, B, k + 1, hk => by
    have hkx : k < xs.length := by simp only [List.length_cons] at hk; omega
    simpa [List.cons_append] using getElem_append_left_eq xs B k hkx

private theorem getElem_append_right_eq {α : Type*} :
    ∀ (A B : List α) (k : ℕ) (hk1 : A.length ≤ k) (hk2 : k < (A ++ B).length),
      (A ++ B)[k]'hk2 = B[k - A.length]'(by simp at hk2; omega)
  | [], B, k, _, hk2 => by simp
  | _ :: xs, B, 0, hk1, _ => by simp at hk1
  | _ :: xs, B, k + 1, hk1, hk2 => by
    have hk1' : xs.length ≤ k := by simp only [List.length_cons] at hk1; omega
    have hk2' : k < (xs ++ B).length := by simp only [List.cons_append, List.length_cons] at hk2; omega
    simpa [List.cons_append, Nat.succ_sub_succ_eq_sub] using
      getElem_append_right_eq xs B k hk1' hk2'

private theorem nodup_not_mem_dropLast_getLast {α : Type*} :
    ∀ {l : List α} (_ : l.Nodup) (hne : l ≠ []),
      l.getLast hne ∉ l.dropLast
  | [], _, hne => absurd rfl hne
  | [_], _, _ => by simp
  | a :: b :: t, hnd, _ => by
    obtain ⟨ha_not, hbt_nd⟩ := List.nodup_cons.mp hnd
    have hne' : b :: t ≠ [] := List.cons_ne_nil b t
    simp only [List.dropLast_cons_of_ne_nil hne', List.getLast_cons hne', List.mem_cons, not_or]
    exact ⟨fun hEq => ha_not (hEq ▸ List.getLast_mem hne'),
      nodup_not_mem_dropLast_getLast hbt_nd hne'⟩

theorem bfsChildCount_pos_iff_subtreeHeight_pos {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (i : ℕ) {j : ℕ} (hj : j < (bfsLevelList T r i).length) :
    1 ≤ bfsChildCount T r i j ↔ 1 ≤ subtreeHeight T r ((bfsLevelList T r i)[j]'hj) := by
  unfold bfsChildCount
  simp only [hj, ↓reduceDIte]
  constructor
  · intro hlen
    by_contra hz
    have hnil : sortedChildren T r ((bfsLevelList T r i)[j]'hj) = [] :=
      (sortedChildren_eq_nil_iff hT r _).mpr (by omega)
    rw [hnil] at hlen
    simp at hlen
  · intro hpos
    have hne : sortedChildren T r ((bfsLevelList T r i)[j]'hj) ≠ [] := by
      intro hnil
      have hz := (sortedChildren_eq_nil_iff hT r _).mp hnil
      omega
    exact List.length_pos_iff.mpr hne

/-- **Exact Caterpillar Supertree Collapse (`s(T) = m`)**:
Every finite caterpillar `T` on `m + 1` vertices admits a graceful supertree of size `m`. -/
theorem caterpillar_hasGracefulSupertreeOfSize_edges {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hcat : IsCaterpillarGraph T)
    {m : ℕ} (hcard : Fintype.card V = m + 1) :
    HasGracefulSupertreeOfSize T m := by
  obtain ⟨hT, k, spine, hinj, hadj_spine, hcov⟩ := hcat
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [hasGracefulSupertreeOfSize_iff_graceful_of_isTree hT hcard]
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
    · rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun u v _ => ?_, by rw [hcard, Fintype.card_fin]⟩
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim u v
    · intro e₁ h₁ _ _ _
      rcases e₁ with ⟨u, v⟩
      have hadj : T.Adj u v := h₁
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact False.elim (hadj.ne (Subsingleton.elim u v))
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨D, ⟨r, z, hrz⟩, hmax⟩ := exists_isGraphDiameter T
    have hh := rootEccentricity_pos_of_edge_pos hT r hm_pos hcard
    have hecc : rootEccentricity T r = D := by
      apply le_antisymm
      · exact Finset.sup_le fun x _ => hmax r x
      · rw [← hrz]; exact dist_le_rootEccentricity T r z
    let S := bfsLevelSystem hT r hh
    have hm_eq : S.edgeCount = m := bfsLevelSystem_edgeCount hT r hh hcard
    have hcat_levels : ∀ i : ℕ, 1 ≤ i → i < rootEccentricity T r → S.jf i = S.t i - 1 := by
      intro i _ hi_lt
      have hjf_lt : S.jf i < (bfsLevelList T r i).length := S.hjf_lt i hi_lt
      have ht_pos : 1 ≤ (bfsLevelList T r i).length := S.ht_pos i (le_of_lt hi_lt)
      have hlast_lt : (bfsLevelList T r i).length - 1 < (bfsLevelList T r i).length := by omega
      have h1_pos : 1 ≤ subtreeHeight T r ((bfsLevelList T r i)[S.jf i]'hjf_lt) :=
        (bfsChildCount_pos_iff_subtreeHeight_pos hT r i hjf_lt).mp (S.hjf_pos i hi_lt)
      have h2_pos : 1 ≤ subtreeHeight T r
          ((bfsLevelList T r i)[(bfsLevelList T r i).length - 1]'hlast_lt) :=
        (bfsChildCount_pos_iff_subtreeHeight_pos hT r i hlast_lt).mp (S.hlast_pos i hi_lt)
      set u₁ := (bfsLevelList T r i)[S.jf i]'hjf_lt
      set u₂ := (bfsLevelList T r i)[(bfsLevelList T r i).length - 1]'hlast_lt
      have hd₁ : T.dist r u₁ = i :=
        (mem_bfsLevelList_iff hT r i u₁).mp (List.getElem_mem hjf_lt)
      have hd₂ : T.dist r u₂ = i :=
        (mem_bfsLevelList_iff hT r i u₂).mp (List.getElem_mem hlast_lt)
      have hg₁ := subtreeHeight_on_diameter_geodesic_of_gt_radius hT hinj hadj_spine hcov
        hrz hmax h1_pos
      have hg₂ := subtreeHeight_on_diameter_geodesic_of_gt_radius hT hinj hadj_spine hcov
        hrz hmax h2_pos
      have hu_eq : (bfsLevelList T r i)[S.jf i]'hjf_lt =
          (bfsLevelList T r i)[(bfsLevelList T r i).length - 1]'hlast_lt :=
        geodesic_unique_at_depth hT hg₁ hg₂ (hd₁.trans hd₂.symm)
      have hnd := bfsLevelList_nodup hT r i
      have hidx₁ := nodup_idxOf_getElem hnd (S.jf i) hjf_lt
      have hidx₂ := nodup_idxOf_getElem hnd ((bfsLevelList T r i).length - 1) hlast_lt
      rw [hu_eq] at hidx₁
      exact hidx₁.symm.trans hidx₂
    have hspan_eq : S.compressedSpan = m :=
      (S.compressedSpan_eq_edgeCount_of_caterpillar_levels hcat_levels).trans hm_eq
    rw [← hspan_eq]
    exact hasGracefulSupertreeOfSize_of_realization S (bfsTreeRealization hT r hh)

/-- **Rosa's Caterpillar Gracefulness Theorem (1967)**:
Every finite caterpillar on `m + 1` vertices admits a graceful labeling. -/
theorem caterpillar_exists_isGracefulLabeling {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hcat : IsCaterpillarGraph T)
    {m : ℕ} (hcard : Fintype.card V = m + 1) :
    ∃ f : V → Fin (m + 1), IsGracefulLabeling T m f :=
  (hasGracefulSupertreeOfSize_iff_graceful_of_isTree hcat.1 hcard).mp
    (caterpillar_hasGracefulSupertreeOfSize_edges hcat hcard)

/-- **Lobster Graceful Supertree Size Bound (`s(T) ≤ ⌊(3m - diam(T)) / 2⌋`)**:
Every finite lobster `T` with `m ≥ 1` edges and diameter `D` embeds as a subtree of a graceful tree
with at most `(3 * m - D) / 2` edges via height-ordered leading-leaf relabeling, matching the
range-relaxed span bound of Barrientos and Krop (*Graphs Combin.* 33, 2017, Theorem 2.4) when the
construction is allowed to choose the vertex labels (`HasGracefulSupertreeOfSize`). -/
theorem lobster_hasGracefulSupertreeOfSize_three_halves
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hlob : IsLobsterGraph T) {m D : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (hdiam : IsGraphDiameter T D) :
    ∃ M : ℕ, M ≤ (3 * m - D) / 2 ∧ HasGracefulSupertreeOfSize T M := by
  classical
  obtain ⟨hT, k, spine, hinj, hadj_spine, hcov⟩ := hlob
  obtain ⟨⟨r, z, hrz⟩, hmax⟩ := hdiam
  have hh := rootEccentricity_pos_of_edge_pos hT r hm hcard
  have hecc : rootEccentricity T r = D := by
    apply le_antisymm
    · exact Finset.sup_le fun x _ => hmax r x
    · rw [← hrz]; exact dist_le_rootEccentricity T r z
  let S := bfsLevelSystem hT r hh
  let R := bfsTreeRealization hT r hh
  have hm_eq : S.edgeCount = m := bfsLevelSystem_edgeCount hT r hh hcard
  -- Step 1: At every intermediate level 1 ≤ i < ecc(r), leaves precede non-leaves in bfsLevelList
  have hmono_leaves : ∀ (i : ℕ), 1 ≤ i → i < rootEccentricity T r →
      ∀ {a b : ℕ} (ha : a < (bfsLevelList T r i).length) (hb : b < (bfsLevelList T r i).length),
        a ≤ b →
        1 ≤ subtreeHeight T r ((bfsLevelList T r i)[a]'ha) →
        1 ≤ subtreeHeight T r ((bfsLevelList T r i)[b]'hb) := by
    intro i hi1 hi_lt a b ha hb hab ha_pos
    by_cases hab_eq : a = b
    · subst hab_eq; exact ha_pos
    · have hab_lt : a < b := by omega
      obtain ⟨p_idx, rfl⟩ : ∃ p_idx, i = p_idx + 1 := ⟨i - 1, by omega⟩
      obtain ⟨hne_p, hlast_p⟩ :=
        bfsLevelList_nonempty_and_last_height hT r (i := p_idx) (by omega)
      set Lp := bfsLevelList T r p_idx
      set u_last := Lp.getLast hne_p
      have hu_last_dist : T.dist r u_last = p_idx :=
        (mem_bfsLevelList_iff hT r p_idx u_last).mp (List.getLast_mem hne_p)
      have hu_last_ge2 : 2 ≤ subtreeHeight T r u_last := by omega
      have hu_last_geo := subtreeHeight_on_diameter_geodesic_of_gt_radius hT hinj hadj_spine hcov
        hrz hmax hu_last_ge2
      have hnd_p := bfsLevelList_nodup hT r p_idx
      have hnot_in_drop : u_last ∉ Lp.dropLast := nodup_not_mem_dropLast_getLast hnd_p hne_p
      let A := Lp.dropLast.flatMap (sortedChildren T r)
      let B := sortedChildren T r u_last
      have hsplit_p : Lp = Lp.dropLast ++ [u_last] := (List.dropLast_append_getLast hne_p).symm
      have hLi_eq : bfsLevelList T r (p_idx + 1) = A ++ B := by
        change Lp.flatMap (sortedChildren T r) = _
        conv_lhs => rw [hsplit_p]
        simp [A, B, List.flatMap_append]
      have hA_zero : ∀ w ∈ A, subtreeHeight T r w = 0 := by
        intro w hw
        rcases List.mem_flatMap.mp hw with ⟨p, hp_drop, hwp_sc⟩
        have hp_mem : p ∈ Lp := by
          rw [hsplit_p]; exact List.mem_append_left _ hp_drop
        have hp_ne : p ≠ u_last := fun hEq => hnot_in_drop (hEq ▸ hp_drop)
        have hp_dist : T.dist r p = p_idx := (mem_bfsLevelList_iff hT r p_idx p).mp hp_mem
        have hp_le1 : subtreeHeight T r p ≤ 1 := by
          by_contra hgt1
          have hge2 : 2 ≤ subtreeHeight T r p := by omega
          have hp_geo := subtreeHeight_on_diameter_geodesic_of_gt_radius hT hinj hadj_spine hcov
            hrz hmax hge2
          exact hp_ne (geodesic_unique_at_depth hT hp_geo hu_last_geo (hp_dist.trans hu_last_dist.symm))
        have hparent : isTreeParent T r p w := (mem_sortedChildren_iff T r p w).mp hwp_sc
        have hchild_le := subtreeHeight_child_add_one_le hT hparent
        omega
      have ha_ge_A : A.length ≤ a := by
        by_contra hlt_A
        have ha_lt_A : a < A.length := by omega
        have hgetA : (bfsLevelList T r (p_idx + 1))[a]'ha = A[a]'ha_lt_A := by
          have h1 : ∀ (M : List V) (hM : M = A ++ B) (haM : a < M.length),
              M[a]'haM = A[a]'ha_lt_A := by
            intro M hM haM; subst hM; exact getElem_append_left_eq A B a ha_lt_A
          exact h1 _ hLi_eq ha
        have hz : subtreeHeight T r (A[a]'ha_lt_A) = 0 := hA_zero _ (List.getElem_mem ha_lt_A)
        rw [hgetA] at ha_pos
        omega
      have hb_ge_A : A.length ≤ b := le_trans ha_ge_A (le_of_lt hab_lt)
      have ha_B_lt : a - A.length < B.length := by
        have hlen_eq : (bfsLevelList T r (p_idx + 1)).length = A.length + B.length := by
          rw [hLi_eq, List.length_append]
        omega
      have hb_B_lt : b - A.length < B.length := by
        have hlen_eq : (bfsLevelList T r (p_idx + 1)).length = A.length + B.length := by
          rw [hLi_eq, List.length_append]
        omega
      have hget_a : (bfsLevelList T r (p_idx + 1))[a]'ha = B[a - A.length]'ha_B_lt := by
        have h1 : ∀ (M : List V) (hM : M = A ++ B) (haM : a < M.length),
            M[a]'haM = B[a - A.length]'ha_B_lt := by
          intro M hM haM; subst hM; exact getElem_append_right_eq A B a ha_ge_A haM
        exact h1 _ hLi_eq ha
      have hget_b : (bfsLevelList T r (p_idx + 1))[b]'hb = B[b - A.length]'hb_B_lt := by
        have h1 : ∀ (M : List V) (hM : M = A ++ B) (hbM : b < M.length),
            M[b]'hbM = B[b - A.length]'hb_B_lt := by
          intro M hM hbM; subst hM; exact getElem_append_right_eq A B b hb_ge_A hbM
        exact h1 _ hLi_eq hb
      have hle_B := pairwise_getElem_of_lt (sortedChildren_pairwise T r u_last)
        ha_B_lt hb_B_lt (by omega)
      rw [hget_a] at ha_pos
      rw [hget_b]
      exact le_trans ha_pos hle_B
  -- Step 2: Count F₀ = {v | subtreeHeight v = 0} via OrigCoord S to get L₀ = leadingLeafSaving + t_D
  let F₀ : Finset V := Finset.univ.filter (fun v => subtreeHeight T r v = 0)
  let F₁ : Finset V := Finset.univ.filter (fun v => subtreeHeight T r v = 1)
  let F₂ : Finset V := Finset.univ.filter (fun v => 2 ≤ subtreeHeight T r v)
  let L₀ : ℕ := F₀.card
  let totalLeaves : ℕ := 1 + L₀
  have hF₀_eq_orig :
      F₀.card =
        ((Finset.univ : Finset (OrigCoord S)).filter
          (fun p => subtreeHeight T r (R.coord.symm p) = 0)).card := by
    refine Finset.card_bij (fun v _ => R.coord v) ?_ ?_ ?_
    · intro v hv
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa using hv
    · intro u _ v _ huv
      exact R.coord.injective huv
    · intro p hp
      refine ⟨R.coord.symm p, ?_, R.coord.apply_symm_apply p⟩
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have horig_sigma :
      ((Finset.univ : Finset (OrigCoord S)).filter
        (fun p => subtreeHeight T r (R.coord.symm p) = 0)).card =
      ∑ i : Fin (rootEccentricity T r + 1),
        ((Finset.univ : Finset (Fin (S.t i.val))).filter
          (fun j => subtreeHeight T r ((bfsLevelList T r i.val)[j.val]'j.isLt) = 0)).card := by
    have hbij :
        ((Finset.univ : Finset (OrigCoord S)).filter
          (fun p => subtreeHeight T r (R.coord.symm p) = 0)) =
        (Finset.univ : Finset (Fin (rootEccentricity T r + 1))).sigma
          (fun i => (Finset.univ : Finset (Fin (S.t i.val))).filter
            (fun j => subtreeHeight T r ((bfsLevelList T r i.val)[j.val]'j.isLt) = 0)) := by
      ext ⟨i, j⟩
      simp [R, bfsTreeRealization]
    rw [hbij, Finset.card_sigma]
  let levelLeafCard : ℕ → ℕ := fun i =>
    if hi : i ≤ rootEccentricity T r then
      ((Finset.univ : Finset (Fin (S.t i))).filter
        (fun j => subtreeHeight T r ((bfsLevelList T r i)[j.val]'j.isLt) = 0)).card
    else 0
  have hsum_range :
      ∑ i : Fin (rootEccentricity T r + 1),
        ((Finset.univ : Finset (Fin (S.t i.val))).filter
          (fun j => subtreeHeight T r ((bfsLevelList T r i.val)[j.val]'j.isLt) = 0)).card =
      ∑ i ∈ Finset.range (rootEccentricity T r + 1), levelLeafCard i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val ≤ rootEccentricity T r := Nat.le_of_lt_succ i.isLt
    simp [levelLeafCard, hi]
  have hlevel_zero : levelLeafCard 0 = 0 := by
    have h0 : 0 ≤ rootEccentricity T r := Nat.zero_le _
    simp only [levelLeafCard, h0, ↓reduceDIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, forall_true_left]
    intro j
    have hj0 : j.val = 0 := by
      have hlt := j.isLt
      have ht0 : S.t 0 = 1 := S.ht_zero
      omega
    have hget : (bfsLevelList T r 0)[j.val]'j.isLt = r := by
      simp [bfsLevelList, hj0]
    rw [hget, subtreeHeight_root_eq_eccentricity]
    omega
  have hlevel_top : levelLeafCard (rootEccentricity T r) = S.t (rootEccentricity T r) := by
    simp only [levelLeafCard, le_rfl, ↓reduceDIte]
    have hall : ((Finset.univ : Finset (Fin (S.t (rootEccentricity T r)))).filter
        (fun j => subtreeHeight T r
          ((bfsLevelList T r (rootEccentricity T r))[j.val]'j.isLt) = 0)) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro j _
      set v := (bfsLevelList T r (rootEccentricity T r))[j.val]'j.isLt
      have hv_dist : T.dist r v = rootEccentricity T r :=
        (mem_bfsLevelList_iff hT r _ v).mp (List.getElem_mem j.isLt)
      have hle := subtreeHeight_le_eccentricity_sub_dist T r v
      omega
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hlevel_mid : ∀ i : ℕ, 1 ≤ i → i < rootEccentricity T r → levelLeafCard i = S.jf i := by
    intro i hi1 hi_lt
    have hi_le : i ≤ rootEccentricity T r := le_of_lt hi_lt
    simp only [levelLeafCard, hi_le, ↓reduceDIte]
    have hiff : ∀ j : Fin (S.t i),
        subtreeHeight T r ((bfsLevelList T r i)[j.val]'j.isLt) = 0 ↔ j.val < S.jf i := by
      intro j
      constructor
      · intro hz
        by_contra hge
        have hjf_le : S.jf i ≤ j.val := by omega
        have hjf_lt : S.jf i < (bfsLevelList T r i).length := S.hjf_lt i hi_lt
        have hjf_pos : 1 ≤ subtreeHeight T r ((bfsLevelList T r i)[S.jf i]'hjf_lt) :=
          (bfsChildCount_pos_iff_subtreeHeight_pos hT r i hjf_lt).mp (S.hjf_pos i hi_lt)
        have hj_pos := hmono_leaves i hi1 hi_lt hjf_lt j.isLt hjf_le hjf_pos
        omega
      · intro hlt
        have hc0 : bfsChildCount T r i j.val = 0 := S.hjf_zero i j.val hi_lt hlt
        by_contra hnz
        have hc_pos : 1 ≤ bfsChildCount T r i j.val :=
          (bfsChildCount_pos_iff_subtreeHeight_pos hT r i j.isLt).mpr (by omega)
        omega
    have hbij_jf :
        ((Finset.univ : Finset (Fin (S.t i))).filter
          (fun j => subtreeHeight T r ((bfsLevelList T r i)[j.val]'j.isLt) = 0)).card =
        (Finset.range (S.jf i)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ hEq
        exact Fin.ext hEq
      · intro x hx
        have hx_lt_jf : x < S.jf i := Finset.mem_range.mp hx
        have hjf_lt : S.jf i < S.t i := S.hjf_lt i hi_lt
        refine ⟨⟨x, lt_trans hx_lt_jf hjf_lt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
        exact hx_lt_jf
    rw [hbij_jf, Finset.card_range]
  have hL₀_eq : L₀ = S.leadingLeafSaving + S.t (rootEccentricity T r) := by
    change F₀.card = _
    rw [hF₀_eq_orig, horig_sigma, hsum_range, Finset.sum_range_succ]
    have hsplit0 : Finset.range (rootEccentricity T r) =
        insert 0 (Finset.Ico 1 (rootEccentricity T r)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit0, Finset.sum_insert (by simp), hlevel_zero, zero_add, hlevel_top]
    unfold HeightOrderedLevelSystem.leadingLeafSaving
    congr 1
    exact Finset.sum_congr rfl fun i hi =>
      hlevel_mid i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
  have hleaves_eq : totalLeaves = 1 + S.leadingLeafSaving + S.t (rootEccentricity T r) := by
    dsimp only [totalLeaves]; omega
  -- Step 3: Bound |F₁| ≤ L₀ and |F₂| ≤ D - 1 to obtain m + 4 ≤ 2 * totalLeaves + D
  have hF₁_le : F₁.card ≤ F₀.card := by
    have hex_child : ∀ u ∈ F₁, ∃ w ∈ F₀, isTreeParent T r u w := by
      intro u hu
      have hu1 : subtreeHeight T r u = 1 := (Finset.mem_filter.mp hu).2
      obtain ⟨w, hpw, hw_eq⟩ := exists_child_subtreeHeight_eq_of_pos hT (r := r) (u := u) (by omega)
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩, hpw⟩
    let pickChild : V → V := fun u =>
      if hu : u ∈ F₁ then Classical.choose (hex_child u hu) else u
    refine Finset.card_le_card_of_injOn pickChild ?_ ?_
    · intro u hu
      have hu' : u ∈ F₁ := hu
      have hpc : pickChild u = Classical.choose (hex_child u hu') := by
        simp only [pickChild, hu', ↓reduceDIte]
      change pickChild u ∈ F₀
      rw [hpc]
      exact (Classical.choose_spec (hex_child u hu')).1
    · intro u₁ hu₁ u₂ hu₂ hEq
      have hu₁' : u₁ ∈ F₁ := hu₁
      have hu₂' : u₂ ∈ F₁ := hu₂
      have hpc₁ : pickChild u₁ = Classical.choose (hex_child u₁ hu₁') := by
        simp only [pickChild, hu₁', ↓reduceDIte]
      have hpc₂ : pickChild u₂ = Classical.choose (hex_child u₂ hu₂') := by
        simp only [pickChild, hu₂', ↓reduceDIte]
      have hEq' : Classical.choose (hex_child u₁ hu₁') = Classical.choose (hex_child u₂ hu₂') := by
        rw [← hpc₁, ← hpc₂]; exact hEq
      have hp₁ := (Classical.choose_spec (hex_child u₁ hu₁')).2
      have hp₂ := (Classical.choose_spec (hex_child u₂ hu₂')).2
      rw [hEq'] at hp₁
      exact isTreeParent_unique hT hp₁ hp₂
  have hF₂_le : F₂.card ≤ rootEccentricity T r - 1 := by
    have hmaps : ∀ u ∈ F₂, T.dist r u ∈ Finset.range (rootEccentricity T r - 1) := by
      intro u hu
      have hu2 : 2 ≤ subtreeHeight T r u := (Finset.mem_filter.mp hu).2
      have hle := subtreeHeight_le_eccentricity_sub_dist T r u
      exact Finset.mem_range.mpr (by omega)
    have hinj_dist : ∀ u₁ ∈ F₂, ∀ u₂ ∈ F₂, T.dist r u₁ = T.dist r u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ hd_eq
      have hg₁ := subtreeHeight_on_diameter_geodesic_of_gt_radius hT hinj hadj_spine hcov
        hrz hmax ((Finset.mem_filter.mp hu₁).2)
      have hg₂ := subtreeHeight_on_diameter_geodesic_of_gt_radius hT hinj hadj_spine hcov
        hrz hmax ((Finset.mem_filter.mp hu₂).2)
      exact geodesic_unique_at_depth hT hg₁ hg₂ hd_eq
    have hcard_le := Finset.card_le_card_of_injOn (T.dist r) hmaps hinj_dist
    simpa [Finset.card_range] using hcard_le
  have hpart : Fintype.card V = F₀.card + F₁.card + F₂.card := by
    have hunion1 : Disjoint F₀ F₁ := by
      rw [Finset.disjoint_filter]
      intro v _ h0 h1; omega
    have hunion2 : Disjoint (F₀ ∪ F₁) F₂ := by
      rw [Finset.disjoint_left]
      intro v hv12 hv2
      simp only [F₀, F₁, F₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        at hv12 hv2
      omega
    have hcov_univ : (Finset.univ : Finset V) = (F₀ ∪ F₁) ∪ F₂ := by
      ext v
      simp only [F₀, F₁, F₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      omega
    rw [← Finset.card_univ, hcov_univ, Finset.card_union_of_disjoint hunion2,
      Finset.card_union_of_disjoint hunion1]
  have hlobster_ineq : S.edgeCount + 4 ≤ 2 * totalLeaves + rootEccentricity T r := by
    change _ ≤ 2 * (1 + F₀.card) + _
    omega
  obtain ⟨_, hspan_le⟩ := S.compressedSpan_lobster_bound hleaves_eq hlobster_ineq
  refine ⟨S.compressedSpan, ?_, hasGracefulSupertreeOfSize_of_realization S R⟩
  have hrhs : (3 * S.edgeCount - rootEccentricity T r) / 2 = (3 * m - D) / 2 := by
    rw [hm_eq, hecc]
  exact hrhs ▸ hspan_le

end CaterpillarsAndLobsters

end TruthMines.Results.GracefulSupertreeLeafCompression
