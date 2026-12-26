module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cut-Condition Integral Routing via Bourgain Embedding, Euclidean Projection, and Rounding

Given a finite vertex set `U`, integer edge capacities `cap : Sym2 U → ℕ`, and a finite set of
unit demands `D` satisfying the cut condition `demCut A ≤ capCut A` for every `A : Finset U`,
proves that there exists an integral simple-path routing of all demands in the positive-capacity
graph with edge congestion at most `192 * (Nat.clog 2 (2 * Fintype.card U) + 1) * cap e`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyPoSLogLog

open Finset Real

section GraphAndMetric

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The simple graph of edges with strictly positive capacity. -/
def capGraph (cap : Sym2 U → ℕ) : SimpleGraph U where
  Adj u v := u ≠ v ∧ 0 < cap s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelCapGraph (cap : Sym2 U → ℕ) :
    DecidableRel (capGraph cap).Adj := by
  intro u v
  unfold capGraph
  infer_instance

/-- Edges of a simple path as a `Finset (Sym2 U)`. -/
def simplePathEdges {G : SimpleGraph U} {u v : U} (p : G.Path u v) : Finset (Sym2 U) :=
  p.1.edges.toFinset

/-- Weight of a walk under edge lengths `len : Sym2 U → ℝ`. -/
def walkWeight {G : SimpleGraph U} (len : Sym2 U → ℝ) {u v : U} (w : G.Walk u v) : ℝ :=
  (w.edges.map len).sum

omit [Fintype U] [DecidableEq U] in
lemma walkWeight_nonneg {G : SimpleGraph U} {len : Sym2 U → ℝ} (hlen : ∀ e, 0 ≤ len e)
    {u v : U} (w : G.Walk u v) : 0 ≤ walkWeight len w := by
  unfold walkWeight
  exact List.sum_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; exact hlen e)

omit [Fintype U] [DecidableEq U] in
lemma walkWeight_nil {G : SimpleGraph U} (len : Sym2 U → ℝ) (u : U) :
    walkWeight len (SimpleGraph.Walk.nil (G := G) (u := u)) = 0 := by
  simp [walkWeight]

omit [Fintype U] [DecidableEq U] in
lemma walkWeight_append {G : SimpleGraph U} (len : Sym2 U → ℝ) {u v w : U}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkWeight len (p.append q) = walkWeight len p + walkWeight len q := by
  simp [walkWeight, SimpleGraph.Walk.edges_append]

omit [Fintype U] [DecidableEq U] in
lemma walkWeight_reverse {G : SimpleGraph U} (len : Sym2 U → ℝ) {u v : U}
    (p : G.Walk u v) :
    walkWeight len p.reverse = walkWeight len p := by
  simp [walkWeight, SimpleGraph.Walk.edges_reverse]

omit [Fintype U] in
lemma walkWeight_eq_sum_edges_of_isPath {G : SimpleGraph U} (len : Sym2 U → ℝ)
    {u v : U} (p : G.Path u v) :
    walkWeight len p.1 = ∑ e ∈ simplePathEdges p, len e := by
  unfold walkWeight simplePathEdges
  rw [List.sum_toFinset _ p.2.edges_nodup]

lemma sum_toFinset_le_list_sum {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (l : List α) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [hf a]
    · rw [Finset.sum_insert ha]
      linarith

omit [Fintype U] in
lemma walkWeight_toPath_le {G : SimpleGraph U} {len : Sym2 U → ℝ} (hlen : ∀ e, 0 ≤ len e)
    {u v : U} (w : G.Walk u v) :
    walkWeight len w.toPath.1 ≤ walkWeight len w := by
  rw [walkWeight_eq_sum_edges_of_isPath len w.toPath]
  have hsub : simplePathEdges w.toPath ⊆ w.edges.toFinset := by
    intro e he
    simp only [simplePathEdges, List.mem_toFinset] at he ⊢
    exact SimpleGraph.Walk.edges_bypass_subset_edges w he
  calc ∑ e ∈ simplePathEdges w.toPath, len e
      ≤ ∑ e ∈ w.edges.toFinset, len e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ hlen e)
    _ ≤ walkWeight len w := sum_toFinset_le_list_sum hlen w.edges

/-- Shortest-path distance between reachable vertices in a finite simple graph. -/
noncomputable def pathDist (G : SimpleGraph U) [DecidableRel G.Adj]
    (len : Sym2 U → ℝ) (u v : U) : ℝ :=
  if h : G.Reachable u v then
    have : Nonempty (G.Path u v) := ⟨h.some.toPath⟩
    (Finset.univ : Finset (G.Path u v)).inf' Finset.univ_nonempty (fun p ↦ walkWeight len p.1)
  else 0

lemma pathDist_le_walkWeight {G : SimpleGraph U} [DecidableRel G.Adj]
    {len : Sym2 U → ℝ} (hlen : ∀ e, 0 ≤ len e) {u v : U} (w : G.Walk u v) :
    pathDist G len u v ≤ walkWeight len w := by
  have hr : G.Reachable u v := ⟨w⟩
  have : Nonempty (G.Path u v) := ⟨w.toPath⟩
  simp only [pathDist, hr, ↓reduceDIte]
  calc (Finset.univ : Finset (G.Path u v)).inf' Finset.univ_nonempty (fun p ↦ walkWeight len p.1)
      ≤ walkWeight len w.toPath.1 := Finset.inf'_le _ (Finset.mem_univ w.toPath)
    _ ≤ walkWeight len w := walkWeight_toPath_le hlen w

lemma exists_shortest_path {G : SimpleGraph U} [DecidableRel G.Adj]
    (len : Sym2 U → ℝ) {u v : U} (hr : G.Reachable u v) :
    ∃ p : G.Path u v, walkWeight len p.1 = pathDist G len u v := by
  unfold pathDist
  rw [dite_eq_left hr]
  have : Nonempty (G.Path u v) := ⟨hr.some.toPath⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : G.Path u v ↦ walkWeight len p.1)
  exact ⟨p, hp.symm⟩

lemma pathDist_nonneg {G : SimpleGraph U} [DecidableRel G.Adj]
    {len : Sym2 U → ℝ} (hlen : ∀ e, 0 ≤ len e) (u v : U) :
    0 ≤ pathDist G len u v := by
  unfold pathDist
  split_ifs with hr
  · have : Nonempty (G.Path u v) := ⟨hr.some.toPath⟩
    rw [Finset.le_inf'_iff]
    intro p _
    exact walkWeight_nonneg hlen p.1
  · exact le_rfl

lemma pathDist_self {G : SimpleGraph U} [DecidableRel G.Adj]
    {len : Sym2 U → ℝ} (hlen : ∀ e, 0 ≤ len e) (u : U) :
    pathDist G len u u = 0 := by
  apply le_antisymm
  · calc pathDist G len u u ≤ walkWeight len (SimpleGraph.Walk.nil (G := G) (u := u)) :=
          pathDist_le_walkWeight hlen _
      _ = 0 := walkWeight_nil len u
  · exact pathDist_nonneg hlen u u

lemma pathDist_symm {G : SimpleGraph U} [DecidableRel G.Adj]
    {len : Sym2 U → ℝ} (hlen : ∀ e, 0 ≤ len e) (u v : U) :
    pathDist G len u v = pathDist G len v u := by
  by_cases hr : G.Reachable u v
  · have hr' : G.Reachable v u := hr.symm
    obtain ⟨p, hp⟩ := exists_shortest_path len hr
    obtain ⟨q, hq⟩ := exists_shortest_path len hr'
    apply le_antisymm
    · calc pathDist G len u v ≤ walkWeight len q.1.reverse := pathDist_le_walkWeight hlen _
        _ = walkWeight len q.1 := walkWeight_reverse len q.1
        _ = pathDist G len v u := hq
    · calc pathDist G len v u ≤ walkWeight len p.1.reverse := pathDist_le_walkWeight hlen _
        _ = walkWeight len p.1 := walkWeight_reverse len p.1
        _ = pathDist G len u v := hp
  · have hr' : ¬ G.Reachable v u := fun h ↦ hr h.symm
    simp [pathDist, hr, hr']

lemma pathDist_triangle {G : SimpleGraph U} [DecidableRel G.Adj]
    {len : Sym2 U → ℝ} (hlen : ∀ e, 0 ≤ len e) {u v w : U}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    pathDist G len u w ≤ pathDist G len u v + pathDist G len v w := by
  obtain ⟨p, hp⟩ := exists_shortest_path len huv
  obtain ⟨q, hq⟩ := exists_shortest_path len hvw
  calc pathDist G len u w ≤ walkWeight len (p.1.append q.1) := pathDist_le_walkWeight hlen _
    _ = walkWeight len p.1 + walkWeight len q.1 := walkWeight_append len p.1 q.1
    _ = pathDist G len u v + pathDist G len v w := by rw [hp, hq]

lemma pathDist_le_of_adj {G : SimpleGraph U} [DecidableRel G.Adj]
    {len : Sym2 U → ℝ} (hlen : ∀ e, 0 ≤ len e) {u v : U} (h : G.Adj u v) :
    pathDist G len u v ≤ len s(u, v) := by
  calc pathDist G len u v
      ≤ walkWeight len (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil) :=
        pathDist_le_walkWeight hlen _
    _ = len s(u, v) := by simp [walkWeight]

end GraphAndMetric

section CutCone

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Cut indicator: `1` if `A` separates `u` and `v`, else `0`. -/
def cutInd (A : Finset U) (u v : U) : ℝ :=
  if (u ∈ A) ≠ (v ∈ A) then 1 else 0

omit [Fintype U] in
lemma cutInd_nonneg (A : Finset U) (u v : U) : 0 ≤ cutInd A u v := by
  unfold cutInd; split_ifs <;> norm_num

omit [Fintype U] in
lemma cutInd_symm (A : Finset U) (u v : U) : cutInd A u v = cutInd A v u := by
  unfold cutInd
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv]

/-- 1D cut-cone identity: for any function `f : U → ℝ`, `|f u - f v|` is a nonnegative linear
combination of cut indicators `cutInd {x | f x ≤ r_j} u v`. -/
lemma abs_sub_eq_sum_cuts (f : U → ℝ) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (A : Fin m → Finset U),
      (∀ j, 0 ≤ w j) ∧
      ∀ u v : U, |f u - f v| = ∑ j : Fin m, w j * cutInd (A j) u v := by
  classical
  let vals : List ℝ := (Finset.univ.image f).sort (· ≤ ·)
  have hsorted : vals.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hmem_vals : ∀ u : U, f u ∈ vals := fun u ↦ by
    rw [Finset.mem_sort]
    exact Finset.mem_image_of_mem f (Finset.mem_univ u)
  let m := vals.length - 1
  refine ⟨m,
    fun j ↦ vals.get ⟨j.1 + 1, by omega⟩ - vals.get ⟨j.1, by omega⟩,
    fun j ↦ Finset.univ.filter (fun x ↦ f x ≤ vals.get ⟨j.1, by omega⟩),
    ?_, ?_⟩
  · intro j
    have hle := List.pairwise_iff_get.mp hsorted ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by simp)
    linarith
  · intro u v
    -- Prove for f u ≤ f v first, then use symmetry
    suffices hle : ∀ a b : U, f a ≤ f b →
        f b - f a = ∑ j : Fin m,
          (vals.get ⟨j.1 + 1, by omega⟩ - vals.get ⟨j.1, by omega⟩) *
            cutInd (Finset.univ.filter (fun x ↦ f x ≤ vals.get ⟨j.1, by omega⟩)) a b by
      rcases le_total (f u) (f v) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
        exact hle u v h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        rw [hle v u h]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [cutInd_symm]
    intro a b hab
    obtain ⟨ia, hia⟩ := List.mem_iff_get.mp (hmem_vals a)
    obtain ⟨ib, hib⟩ := List.mem_iff_get.mp (hmem_vals b)
    have hnodup : vals.Nodup := Finset.sort_nodup _ _
    have hstrict : vals.Pairwise (· < ·) := by
      rw [List.pairwise_iff_get] at hsorted ⊢
      intro i j hij
      have hle' := hsorted i j hij
      have hne : vals.get i ≠ vals.get j := fun heq ↦
        ne_of_lt hij (List.Nodup.get_inj_iff hnodup |>.mp heq)
      exact lt_of_le_of_ne hle' hne
    have hiab : ia.1 ≤ ib.1 := by
      by_contra hlt
      push Not at hlt
      have := List.pairwise_iff_get.mp hstrict ib ia hlt
      linarith
    -- On each j : Fin m, cutInd is 1 iff ia.1 ≤ j.1 < ib.1
    have hterm : ∀ j : Fin m,
        cutInd (Finset.univ.filter (fun x ↦ f x ≤ vals.get ⟨j.1, by omega⟩)) a b =
          if ia.1 ≤ j.1 ∧ j.1 < ib.1 then 1 else 0 := by
      intro j
      unfold cutInd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hia, ← hib]
      have ha_iff : vals.get ia ≤ vals.get ⟨j.1, by omega⟩ ↔ ia.1 ≤ j.1 := by
        constructor
        · intro h
          by_contra hgt; push Not at hgt
          have := List.pairwise_iff_get.mp hstrict ⟨j.1, by omega⟩ ia hgt
          linarith
        · intro h
          rcases eq_or_lt_of_le h with heq | hlt
          · have : ia = ⟨j.1, by omega⟩ := Fin.ext heq; rw [this]
          · exact le_of_lt (List.pairwise_iff_get.mp hstrict ia ⟨j.1, by omega⟩ hlt)
      have hb_iff : vals.get ib ≤ vals.get ⟨j.1, by omega⟩ ↔ ib.1 ≤ j.1 := by
        constructor
        · intro h
          by_contra hgt; push Not at hgt
          have := List.pairwise_iff_get.mp hstrict ⟨j.1, by omega⟩ ib hgt
          linarith
        · intro h
          rcases eq_or_lt_of_le h with heq | hlt
          · have : ib = ⟨j.1, by omega⟩ := Fin.ext heq; rw [this]
          · exact le_of_lt (List.pairwise_iff_get.mp hstrict ib ⟨j.1, by omega⟩ hlt)
      have hiff : ((vals.get ia ≤ vals.get ⟨j.1, by omega⟩) ≠ (vals.get ib ≤ vals.get ⟨j.1, by omega⟩)) ↔
          (ia.1 ≤ j.1 ∧ j.1 < ib.1) := by
        rw [ne_eq, propext ha_iff, propext hb_iff]
        constructor
        · intro h
          by_cases h1 : ia.1 ≤ j.1
          · refine ⟨h1, ?_⟩
            by_contra hge
            apply h
            exact propext ⟨fun _ ↦ by omega, fun _ ↦ h1⟩
          · exfalso; apply h
            exact propext ⟨fun h' ↦ absurd h' h1, fun h' ↦ by omega⟩
        · rintro ⟨h1, h2⟩ heq
          have : ib.1 ≤ j.1 := heq ▸ h1
          omega
      simp only [hiff]
    simp_rw [hterm]
    -- Telescope using total function g k = vals.getD k 0
    let g : ℕ → ℝ := fun k ↦ vals.getD k 0
    have hg_eq : ∀ (k : ℕ) (hk : k < vals.length), g k = vals.get ⟨k, hk⟩ := fun k hk ↦ by
      simp [g, List.getD_eq_getElem?_getD, hk]
    have hsum_eq : ∑ j : Fin m,
        (vals.get ⟨j.1 + 1, by omega⟩ - vals.get ⟨j.1, by omega⟩) *
          (if ia.1 ≤ j.1 ∧ j.1 < ib.1 then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.range (ib.1 - ia.1), (g (ia.1 + i + 1) - g (ia.1 + i)) := by
      have h1 : ∑ j : Fin m,
          (vals.get ⟨j.1 + 1, by omega⟩ - vals.get ⟨j.1, by omega⟩) *
            (if ia.1 ≤ j.1 ∧ j.1 < ib.1 then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range m,
            if ia.1 ≤ k ∧ k < ib.1 then g (k + 1) - g k else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hg_eq (j.1 + 1) (by omega), ← hg_eq j.1 (by omega)]
        split_ifs <;> ring
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun k ↦ k - ia.1) (fun i ↦ ia.1 + i) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_filter] at hk; omega
      · intro i _; omega
      · intro k hk; rw [Finset.mem_filter] at hk
        have : ia.1 + (k - ia.1) = k := by omega
        rw [this]
    have htele : ∑ i ∈ Finset.range (ib.1 - ia.1), (g (ia.1 + i + 1) - g (ia.1 + i)) =
        g ib.1 - g ia.1 := by
      have h := Finset.sum_range_sub (fun i ↦ g (ia.1 + i)) (ib.1 - ia.1)
      have hadd : ia.1 + (ib.1 - ia.1) = ib.1 := by omega
      simpa [Nat.add_assoc, hadd] using h
    rw [hsum_eq, htele, hg_eq ib.1 ib.2, hg_eq ia.1 ia.2, hia, hib]

end CutCone

section BourgainEmbedding

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Product Bernoulli weight `p^|S| (1 - p)^(|T| - |S|)` on subsets `S ⊆ T`. -/
def subsetWeightOn (T : Finset U) (p : ℝ) (S : Finset U) : ℝ :=
  p ^ S.card * (1 - p) ^ (T.card - S.card)

omit [Fintype U] [DecidableEq U] in
lemma subsetWeightOn_nonneg {T : Finset U} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset U) :
    0 ≤ subsetWeightOn T p S := by
  unfold subsetWeightOn
  have : 0 ≤ 1 - p := by linarith
  positivity

omit [Fintype U] in
lemma sum_powerset_subsetWeightOn (T : Finset U) (p : ℝ) :
    ∑ S ∈ T.powerset, subsetWeightOn T p S = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [subsetWeightOn]
  | @insert a T ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ T.powerset, subsetWeightOn (insert a T) p S =
          (1 - p) * ∑ S ∈ T.powerset, subsetWeightOn T p S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hScard : S.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        have hsub : (insert a T).card - S.card = (T.card - S.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]; omega
        simp only [subsetWeightOn, hsub, pow_succ]
        ring
      have h2 : ∑ S ∈ T.powerset.image (insert a), subsetWeightOn (insert a T) p S =
          p * ∑ S ∈ T.powerset, subsetWeightOn T p S := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
          simp only [subsetWeightOn, Finset.card_insert_of_notMem ha,
            Finset.card_insert_of_notMem haS, Nat.add_sub_add_right, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun X ↦ X.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))

omit [Fintype U] in
/-- Factoring `subsetWeightOn` over a disjoint union `X ∪ Y`. -/
lemma sum_powerset_disjoint_union {X Y : Finset U} (hXY : Disjoint X Y) (p : ℝ)
    (P : Finset U → Prop) [DecidablePred P] (Q : Finset U → Prop) [DecidablePred Q] :
    ∑ S ∈ (X ∪ Y).powerset.filter (fun S ↦ P (S ∩ X) ∧ Q (S ∩ Y)), subsetWeightOn (X ∪ Y) p S =
      (∑ S₁ ∈ X.powerset.filter P, subsetWeightOn X p S₁) *
      (∑ S₂ ∈ Y.powerset.filter Q, subsetWeightOn Y p S₂) := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun z ↦ z.1 ∪ z.2) (fun S ↦ (S ∩ X, S ∩ Y)) ?_ ?_ ?_ ?_ ?_
  · intro ⟨S₁, S₂⟩ hz
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_filter, Finset.mem_powerset] at hz
    rw [Finset.mem_filter, Finset.mem_powerset]
    have h1 : (S₁ ∪ S₂) ∩ X = S₁ := by
      ext u; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, huX⟩
        · exact h
        · exfalso; exact Finset.disjoint_left.mp hXY huX (hz.2.1 h)
      · intro h; exact ⟨Or.inl h, hz.1.1 h⟩
    have h2 : (S₁ ∪ S₂) ∩ Y = S₂ := by
      ext u; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, huY⟩
        · exfalso; exact Finset.disjoint_left.mp hXY (hz.1.1 h) huY
        · exact h
      · intro h; exact ⟨Or.inr h, hz.2.1 h⟩
    exact ⟨Finset.union_subset_union hz.1.1 hz.2.1, h1.symm ▸ hz.1.2, h2.symm ▸ hz.2.2⟩
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_filter, Finset.mem_powerset]
    exact ⟨⟨Finset.inter_subset_right, hS.2.1⟩, ⟨Finset.inter_subset_right, hS.2.2⟩⟩
  · intro ⟨S₁, S₂⟩ hz
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_filter, Finset.mem_powerset] at hz
    apply Prod.ext
    · ext u; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, huX⟩
        · exact h
        · exfalso; exact Finset.disjoint_left.mp hXY huX (hz.2.1 h)
      · intro h; exact ⟨Or.inl h, hz.1.1 h⟩
    · ext u; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, huY⟩
        · exfalso; exact Finset.disjoint_left.mp hXY (hz.1.1 h) huY
        · exact h
      · intro h; exact ⟨Or.inr h, hz.2.1 h⟩
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu
      rcases Finset.mem_union.mp (hS.1 hu) with hX | hY
      · exact Or.inl ⟨hu, hX⟩
      · exact Or.inr ⟨hu, hY⟩
  · intro ⟨S₁, S₂⟩ hz
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_filter, Finset.mem_powerset] at hz
    have hdisj : Disjoint S₁ S₂ := hXY.mono hz.1.1 hz.2.1
    have hcard : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hXYcard : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hXY
    have hc1 : S₁.card ≤ X.card := Finset.card_le_card hz.1.1
    have hc2 : S₂.card ≤ Y.card := Finset.card_le_card hz.2.1
    have hsub : (X ∪ Y).card - (S₁.card + S₂.card) = (X.card - S₁.card) + (Y.card - S₂.card) := by omega
    simp only [subsetWeightOn, hcard, hsub, pow_add]
    ring

/-- Disjoint hit/miss probability identity under `subsetWeightOn Finset.univ p`. -/
lemma sum_subsetWeight_miss_hit {A B : Finset U} (hAB : Disjoint A B) (p : ℝ) :
    ∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S ↦ Disjoint S A ∧ (S ∩ B).Nonempty),
        subsetWeightOn Finset.univ p S =
      (1 - p) ^ A.card * (1 - (1 - p) ^ B.card) := by
  classical
  let C : Finset U := Finset.univ \ (A ∪ B)
  have hABC : A ∪ B ∪ C = Finset.univ := by
    ext u; simp [C]
  have hdisj_AB_C : Disjoint (A ∪ B) C := Finset.disjoint_sdiff
  have hfilter_eq :
      (Finset.univ : Finset U).powerset.filter (fun S ↦ Disjoint S A ∧ (S ∩ B).Nonempty) =
      ((A ∪ B) ∪ C).powerset.filter
        (fun S ↦ (Disjoint (S ∩ (A ∪ B)) A ∧ ((S ∩ (A ∪ B)) ∩ B).Nonempty) ∧ True) := by
    rw [hABC]
    refine Finset.filter_congr fun S _ ↦ ?_
    simp only [and_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Finset.disjoint_left.mpr (fun u hu huA ↦ Finset.disjoint_left.mp h1 (Finset.mem_inter.mp hu).1 huA), ?_⟩
      rcases h2 with ⟨u, hu⟩
      rw [Finset.mem_inter] at hu
      exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_right A hu.2⟩, hu.2⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Finset.disjoint_left.mpr (fun u huS huA ↦
        Finset.disjoint_left.mp h1 (Finset.mem_inter.mpr ⟨huS, Finset.mem_union_left B huA⟩) huA), ?_⟩
      rcases h2 with ⟨u, hu⟩
      rw [Finset.mem_inter, Finset.mem_inter] at hu
      exact ⟨u, Finset.mem_inter.mpr ⟨hu.1.1, hu.2⟩⟩
  rw [hfilter_eq, ← hABC]
  rw [sum_powerset_disjoint_union hdisj_AB_C p
    (fun S₁ ↦ Disjoint S₁ A ∧ (S₁ ∩ B).Nonempty) (fun _ ↦ True)]
  have hC : ∑ S₂ ∈ C.powerset.filter (fun _ ↦ True), subsetWeightOn C p S₂ = 1 := by
    simp [sum_powerset_subsetWeightOn]
  rw [hC, mul_one]
  -- Now factor A ∪ B
  have hAB_filter :
      (A ∪ B).powerset.filter (fun S ↦ Disjoint S A ∧ (S ∩ B).Nonempty) =
      (A ∪ B).powerset.filter (fun S ↦ (S ∩ A = ∅) ∧ (S ∩ B).Nonempty) := by
    refine Finset.filter_congr fun S _ ↦ ?_
    rw [Finset.disjoint_iff_inter_eq_empty]
  rw [hAB_filter, sum_powerset_disjoint_union hAB p (fun S₁ ↦ S₁ = ∅) (fun S₂ ↦ S₂.Nonempty)]
  have hA : ∑ S₁ ∈ A.powerset.filter (fun S₁ ↦ S₁ = ∅), subsetWeightOn A p S₁ = (1 - p) ^ A.card := by
    have : A.powerset.filter (fun S₁ ↦ S₁ = ∅) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset A, h⟩⟩
    rw [this, Finset.sum_singleton]
    simp [subsetWeightOn]
  have hB : ∑ S₂ ∈ B.powerset.filter (fun S₂ ↦ S₂.Nonempty), subsetWeightOn B p S₂ =
      1 - (1 - p) ^ B.card := by
    have hsplit : B.powerset = insert ∅ (B.powerset.filter (fun S₂ ↦ S₂.Nonempty)) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter,
        Finset.nonempty_iff_ne_empty]
      by_cases hS : S = ∅ <;> simp [hS]
    have hnotmem : (∅ : Finset U) ∉ B.powerset.filter (fun S₂ ↦ S₂.Nonempty) := by simp
    have hsum1 := sum_powerset_subsetWeightOn B p
    rw [hsplit, Finset.sum_insert hnotmem] at hsum1
    have hemp : subsetWeightOn B p ∅ = (1 - p) ^ B.card := by simp [subsetWeightOn]
    linarith
  rw [hA, hB]

/-- Distance from a point `u` to a subset `S : Finset U` under pseudometric `d` (`0` if `S = ∅`). -/
noncomputable def distToSet (d : U → U → ℝ) (S : Finset U) (u : U) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun s ↦ d u s) else 0

omit [Fintype U] [DecidableEq U] in
lemma abs_distToSet_sub_le {d : U → U → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v)
    (hsym : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (S : Finset U) (u v : U) :
    |distToSet d S u - distToSet d S v| ≤ d u v := by
  unfold distToSet
  split_ifs with hS
  · rw [abs_sub_le_iff]
    constructor
    · obtain ⟨s, hs, hval⟩ := Finset.exists_mem_eq_inf' hS (fun s ↦ d v s)
      have hle : S.inf' hS (fun t ↦ d u t) ≤ d u s := Finset.inf'_le _ hs
      have := htri u v s
      linarith
    · obtain ⟨s, hs, hval⟩ := Finset.exists_mem_eq_inf' hS (fun s ↦ d u s)
      have hle : S.inf' hS (fun t ↦ d v t) ≤ d v s := Finset.inf'_le _ hs
      have := htri v u s
      rw [hsym v u] at this
      linarith
  · simp only [sub_self, abs_zero]
    exact hnonneg u v

/-- Elementary bound `(1 - 1 / 2^t) ^ (2^t) ≥ 1 / 8` for `t ≥ 1`. -/
lemma one_sub_inv_two_pow_ge {t : ℕ} (ht : 1 ≤ t) :
    (1 / 8 : ℝ) ≤ (1 - (1 / (2 : ℝ) ^ t)) ^ (2 ^ t) := by
  by_cases ht1 : t = 1
  · subst ht1; norm_num
  · have ht2 : 2 ≤ t := by omega
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ t := by
      have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
      exact_mod_cast this
    have hu_pos : 0 < (1 / (2 : ℝ) ^ t) := by positivity
    have hu_le : (1 / (2 : ℝ) ^ t) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    -- For 0 ≤ u ≤ 1/4, exp(-2 u) ≤ 1 - u (via 1 + 2u ≤ exp(2u) and (1-u)(1+2u) = 1 + u - 2u^2 ≥ 1)
    have hstep : Real.exp (-2 * (1 / (2 : ℝ) ^ t)) ≤ 1 - 1 / (2 : ℝ) ^ t := by
      have hexp : 1 + 2 * (1 / (2 : ℝ) ^ t) ≤ Real.exp (2 * (1 / (2 : ℝ) ^ t)) := by
        linarith [Real.add_one_le_exp (2 * (1 / (2 : ℝ) ^ t))]
      have hprod : 1 ≤ (1 - 1 / (2 : ℝ) ^ t) * (1 + 2 * (1 / (2 : ℝ) ^ t)) := by nlinarith
      have hprod2 : 1 ≤ (1 - 1 / (2 : ℝ) ^ t) * Real.exp (2 * (1 / (2 : ℝ) ^ t)) := by
        have h1u : 0 ≤ 1 - 1 / (2 : ℝ) ^ t := by linarith
        nlinarith
      rw [show (-2 : ℝ) * (1 / (2 : ℝ) ^ t) = -(2 * (1 / (2 : ℝ) ^ t)) by ring, Real.exp_neg]
      have hpos := Real.exp_pos (2 * (1 / (2 : ℝ) ^ t))
      rw [inv_le_iff_one_le_mul₀' hpos]
      simpa [mul_comm] using hprod2
    have hpow_le : Real.exp (-2) ≤ (1 - 1 / (2 : ℝ) ^ t) ^ (2 ^ t) := by
      have h1 : (Real.exp (-2 * (1 / (2 : ℝ) ^ t))) ^ (2 ^ t) ≤
          (1 - 1 / (2 : ℝ) ^ t) ^ (2 ^ t) :=
        pow_le_pow_left₀ (Real.exp_nonneg _) hstep (2 ^ t)
      have h2 : (Real.exp (-2 * (1 / (2 : ℝ) ^ t))) ^ (2 ^ t) = Real.exp (-2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have hne : ((2 : ℝ) ^ t) ≠ 0 := by positivity
        push_cast
        field_simp
      linarith
    have he2 : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he := Real.exp_one_lt_d9
      have hpos := Real.exp_pos 1
      have hpos2 : 0 < Real.exp 1 * Real.exp 1 := by positivity
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hpos2]
      nlinarith
    linarith

/-- Elementary bound `(1 - 1 / 2^t) ^ (2^(t-1)) ≤ 3 / 4` for `t ≥ 1`. -/
lemma one_sub_inv_two_pow_half_le {t : ℕ} (ht : 1 ≤ t) :
    (1 - (1 / (2 : ℝ) ^ t)) ^ (2 ^ (t - 1)) ≤ 3 / 4 := by
  have h1 : 1 - 1 / (2 : ℝ) ^ t ≤ Real.exp (-(1 / (2 : ℝ) ^ t)) := by
    linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ t))]
  have hnonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ t := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have : 1 / (2 : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  have h2 : (1 - 1 / (2 : ℝ) ^ t) ^ (2 ^ (t - 1)) ≤
      (Real.exp (-(1 / (2 : ℝ) ^ t))) ^ (2 ^ (t - 1)) :=
    pow_le_pow_left₀ hnonneg h1 _
  have h3 : (Real.exp (-(1 / (2 : ℝ) ^ t))) ^ (2 ^ (t - 1)) = Real.exp (-(1 / 2 : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have ht_eq : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht_eq, pow_succ]
    push_cast
    have hne : ((2 : ℝ) ^ (t - 1)) ≠ 0 := by positivity
    field_simp
  have h4 : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    -- Equivalent to 16/9 ≤ exp(1), which holds since 2 ≤ exp(1)
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    have heneg : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he
    have hpos := Real.exp_pos (-(1 / 2 : ℝ))
    nlinarith
  linarith

/-- Bourgain lower bound for a single pair `(x, y)` on a finite pseudometric `(U, d)`. -/
lemma bourgain_pair_lower_bound {d : U → U → ℝ}
    (hself : ∀ u, d u u = 0)
    (hnonneg : ∀ u v, 0 ≤ d u v)
    (hsym : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (x y : U) :
    let k := Nat.clog 2 (2 * Fintype.card U) + 1
    (1 / 64 : ℝ) * d x y ≤
      ∑ t ∈ Finset.Icc 1 k,
        ∑ S ∈ (Finset.univ : Finset U).powerset,
          subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
            |distToSet d S x - distToSet d S y| := by
  classical
  intro k
  by_cases hxy0 : d x y = 0
  · rw [hxy0, mul_zero]
    refine Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun S _ ↦ ?_
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hp1 : 1 / (2 : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
    exact mul_nonneg (subsetWeightOn_nonneg (by positivity) hp1 S) (abs_nonneg _)
  have hxy_pos : 0 < d x y := lt_of_le_of_ne (hnonneg x y) (Ne.symm hxy0)
  let cBall : U → ℝ → Finset U := fun u ρ ↦ Finset.univ.filter (fun z ↦ d u z ≤ ρ)
  let oBall : U → ℝ → Finset U := fun u ρ ↦ Finset.univ.filter (fun z ↦ d u z < ρ)
  let Rvals : Finset ℝ :=
    {0, d x y / 2} ∪ Finset.univ.image (fun z ↦ d x z) ∪ Finset.univ.image (fun z ↦ d y z)
  let F : ℕ → Finset ℝ := fun t ↦
    Rvals.filter (fun ρ ↦ 2 ^ t ≤ (cBall x ρ).card ∧ 2 ^ t ≤ (cBall y ρ).card)
  let r : ℕ → ℝ := fun t ↦
    if h : (F t).Nonempty then min (d x y / 2) ((F t).min' h) else d x y / 2
  have hRvals_nonneg : ∀ ρ ∈ Rvals, 0 ≤ ρ := by
    intro ρ hρ
    simp only [Rvals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hρ
    rcases hρ with ((rfl | rfl) | ⟨z, rfl⟩) | ⟨z, rfl⟩
    · exact le_rfl
    · linarith
    · exact hnonneg x z
    · exact hnonneg y z
  have hr0 : r 0 = 0 := by
    have h0mem : (0 : ℝ) ∈ F 0 := by
      simp only [F, Finset.mem_filter, pow_zero]
      refine ⟨by simp [Rvals], ?_, ?_⟩
      · exact Finset.one_le_card.mpr ⟨x, by simp [cBall, hself]⟩
      · exact Finset.one_le_card.mpr ⟨y, by simp [cBall, hself]⟩
    have hne : (F 0).Nonempty := ⟨0, h0mem⟩
    have hmin_le : (F 0).min' hne ≤ 0 := Finset.min'_le _ _ h0mem
    have hmin_ge : 0 ≤ (F 0).min' hne :=
      hRvals_nonneg _ (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
    have hmin0 : (F 0).min' hne = 0 := le_antisymm hmin_le hmin_ge
    simp only [r, dite_eq_left hne, hmin0]
    exact min_eq_right (by linarith)
  have hrk : r k = d x y / 2 := by
    have hemp : F k = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ _ hcond
      have hcard : (cBall x ρ).card ≤ Fintype.card U := Finset.card_le_univ _
      have hpow : 2 * Fintype.card U ≤ 2 ^ k := by
        have h1 : 2 * Fintype.card U ≤ 2 ^ (Nat.clog 2 (2 * Fintype.card U)) :=
          Nat.le_pow_clog (by norm_num) _
        have h2 : 2 ^ (Nat.clog 2 (2 * Fintype.card U)) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        omega
      have hpos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨x⟩
      omega
    simp [r, hemp]
  have hr_le_half : ∀ t, r t ≤ d x y / 2 := by
    intro t; unfold r; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hr_mono : ∀ {a b}, a ≤ b → r a ≤ r b := by
    intro a b hab
    unfold r
    have hsub : F b ⊆ F a := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ ⊢
      have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
      exact ⟨hρ.1, le_trans hpow hρ.2.1, le_trans hpow hρ.2.2⟩
    split_ifs with ha hb hb'
    · exact min_le_min_left _ (Finset.min'_le _ _ (hsub (Finset.min'_mem _ hb)))
    · exact min_le_left _ _
    · exfalso; rcases hb' with ⟨z, hz⟩; exact ha ⟨z, hsub hz⟩
    · exact le_rfl
  -- Step bound for each t ∈ Icc 1 k
  have hstep : ∀ t ∈ Finset.Icc 1 k,
      (1 / 32 : ℝ) * (r t - r (t - 1)) ≤
        ∑ S ∈ (Finset.univ : Finset U).powerset,
          subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
            |distToSet d S x - distToSet d S y| := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht1 : 1 ≤ t := ht.1
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hp1 : 1 / (2 : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
    by_cases hlt : r (t - 1) < r t
    · -- Since r (t - 1) < r t ≤ d x y / 2, F (t - 1) is nonempty and r (t - 1) ∈ F (t - 1)
      have hrprev_lt : r (t - 1) < d x y / 2 := lt_of_lt_of_le hlt (hr_le_half t)
      have hFprev_ne : (F (t - 1)).Nonempty := by
        by_contra h
        simp only [r, h, ↓reduceDIte] at hrprev_lt
        linarith
      have hrprev_eq : r (t - 1) = (F (t - 1)).min' hFprev_ne := by
        simp only [r, hFprev_ne, ↓reduceDIte] at hrprev_lt ⊢
        apply min_eq_right
        by_contra hc
        push Not at hc
        rw [min_eq_left (le_of_lt hc)] at hrprev_lt
        linarith
      have hFprev_mem := Finset.mem_filter.mp (hrprev_eq ▸ Finset.min'_mem (F (t - 1)) hFprev_ne)
      have hcx_prev : 2 ^ (t - 1) ≤ (cBall x (r (t - 1))).card := hFprev_mem.2.1
      have hcy_prev : 2 ^ (t - 1) ≤ (cBall y (r (t - 1))).card := hFprev_mem.2.2
      -- At least one open ball oBall x (r t) or oBall y (r t) has card < 2^t
      have hopen_lt : (oBall x (r t)).card < 2 ^ t ∨ (oBall y (r t)).card < 2 ^ t := by
        by_contra hboth
        push Not at hboth
        have h2pos : 0 < 2 ^ t := by positivity
        have hox_ne : (oBall x (r t)).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le h2pos hboth.1)
        have hoy_ne : (oBall y (r t)).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le h2pos hboth.2)
        set ρ₁ := ((oBall x (r t)).image (fun z ↦ d x z)).max' (hox_ne.image _)
        set ρ₂ := ((oBall y (r t)).image (fun z ↦ d y z)).max' (hoy_ne.image _)
        set ρ := max ρ₁ ρ₂
        have hρ_in_R : ρ ∈ Rvals := by
          rcases max_choice ρ₁ ρ₂ with hρ | hρ
          · rw [show ρ = ρ₁ from hρ]
            have hmem := Finset.max'_mem _ (hox_ne.image (fun z ↦ d x z))
            rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
            rw [show ρ₁ = d x z from hz.symm]; simp [Rvals]
          · rw [show ρ = ρ₂ from hρ]
            have hmem := Finset.max'_mem _ (hoy_ne.image (fun z ↦ d y z))
            rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
            rw [show ρ₂ = d y z from hz.symm]; simp [Rvals]
        have hρ_lt : ρ < r t := by
          apply max_lt
          · have hmem := Finset.max'_mem _ (hox_ne.image (fun z ↦ d x z))
            rcases Finset.mem_image.mp hmem with ⟨z, hz, hval⟩
            rw [show ρ₁ = d x z from hval.symm]; exact (Finset.mem_filter.mp hz).2
          · have hmem := Finset.max'_mem _ (hoy_ne.image (fun z ↦ d y z))
            rcases Finset.mem_image.mp hmem with ⟨z, hz, hval⟩
            rw [show ρ₂ = d y z from hval.symm]; exact (Finset.mem_filter.mp hz).2
        have hρ_in_F : ρ ∈ F t := by
          rw [Finset.mem_filter]
          refine ⟨hρ_in_R, ?_, ?_⟩
          · refine le_trans hboth.1 (Finset.card_le_card fun z hz ↦ ?_)
            rw [Finset.mem_filter] at hz ⊢
            refine ⟨Finset.mem_univ z, le_trans ?_ (le_max_left ρ₁ ρ₂)⟩
            exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr hz))
          · refine le_trans hboth.2 (Finset.card_le_card fun z hz ↦ ?_)
            rw [Finset.mem_filter] at hz ⊢
            refine ⟨Finset.mem_univ z, le_trans ?_ (le_max_right ρ₁ ρ₂)⟩
            exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr hz))
        have hFt_ne : (F t).Nonempty := ⟨ρ, hρ_in_F⟩
        have hrt_le : r t ≤ ρ := by
          simp only [r, dite_eq_left hFt_ne]
          exact le_trans (min_le_right _ _) (Finset.min'_le _ _ hρ_in_F)
        linarith
      -- Symmetric helper: given A = oBall u (r t), B = cBall v (r (t-1)) with d u v = d x y
      have hprob_step : ∀ u v : U, d u v = d x y →
          (oBall u (r t)).card < 2 ^ t → 2 ^ (t - 1) ≤ (cBall v (r (t - 1))).card →
          (1 / 32 : ℝ) * (r t - r (t - 1)) ≤
            ∑ S ∈ (Finset.univ : Finset U).powerset,
              subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
                |distToSet d S u - distToSet d S v| := by
        intro u v huv hAcard hBcard
        set A := oBall u (r t)
        set B := cBall v (r (t - 1))
        have hAB : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          have h1 : d u z < r t := (Finset.mem_filter.mp hzA).2
          have h2 : d v z ≤ r (t - 1) := (Finset.mem_filter.mp hzB).2
          have h3 := htri u z v
          rw [hsym z v, huv] at h3
          have h4 := hr_le_half t
          have h5 := hr_le_half (t - 1)
          linarith
        have hgood : ∀ S ∈ (Finset.univ : Finset U).powerset.filter
            (fun S ↦ Disjoint S A ∧ (S ∩ B).Nonempty),
            r t - r (t - 1) ≤ |distToSet d S u - distToSet d S v| := by
          intro S hS
          rw [Finset.mem_filter] at hS
          rcases hS.2.2 with ⟨b, hb⟩
          rw [Finset.mem_inter] at hb
          have hSne : S.Nonempty := ⟨b, hb.1⟩
          have hu_ge : r t ≤ distToSet d S u := by
            unfold distToSet
            rw [dite_eq_left hSne, Finset.le_inf'_iff]
            intro s hs
            by_contra hlt'
            push Not at hlt'
            exact Finset.disjoint_left.mp hS.2.1 hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt'⟩)
          have hv_le : distToSet d S v ≤ r (t - 1) := by
            unfold distToSet
            rw [dite_eq_left hSne]
            exact le_trans (Finset.inf'_le _ hb.1) (Finset.mem_filter.mp hb.2).2
          have : r t - r (t - 1) ≤ distToSet d S u - distToSet d S v := by linarith
          exact le_trans this (le_abs_self _)
        calc (1 / 32 : ℝ) * (r t - r (t - 1))
            ≤ (1 - 1 / (2 : ℝ) ^ t) ^ A.card * (1 - (1 - 1 / (2 : ℝ) ^ t) ^ B.card) *
                (r t - r (t - 1)) := by
              have h1m_nonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ t := by linarith
              have h1m_le1 : 1 - 1 / (2 : ℝ) ^ t ≤ 1 := by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ t by positivity]
              have hA_pow : (1 / 8 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ t) ^ A.card :=
                le_trans (one_sub_inv_two_pow_ge ht1)
                  (pow_le_pow_of_le_one h1m_nonneg h1m_le1 (le_of_lt hAcard))
              have hB_pow : (1 / 4 : ℝ) ≤ 1 - (1 - 1 / (2 : ℝ) ^ t) ^ B.card := by
                have := le_trans (pow_le_pow_of_le_one h1m_nonneg h1m_le1 hBcard)
                  (one_sub_inv_two_pow_half_le ht1)
                linarith
              have hprod : (1 / 32 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ t) ^ A.card *
                  (1 - (1 - 1 / (2 : ℝ) ^ t) ^ B.card) := by nlinarith
              have hdiff : 0 ≤ r t - r (t - 1) := by linarith
              exact mul_le_mul_of_nonneg_right hprod hdiff
          _ = (∑ S ∈ (Finset.univ : Finset U).powerset.filter
                (fun S ↦ Disjoint S A ∧ (S ∩ B).Nonempty),
                subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S) * (r t - r (t - 1)) := by
              rw [sum_subsetWeight_miss_hit hAB]
          _ = ∑ S ∈ (Finset.univ : Finset U).powerset.filter
                (fun S ↦ Disjoint S A ∧ (S ∩ B).Nonempty),
                subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S * (r t - r (t - 1)) := by
              rw [Finset.sum_mul]
          _ ≤ ∑ S ∈ (Finset.univ : Finset U).powerset.filter
                (fun S ↦ Disjoint S A ∧ (S ∩ B).Nonempty),
                subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
                  |distToSet d S u - distToSet d S v| := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              exact mul_le_mul_of_nonneg_left (hgood S hS) (subsetWeightOn_nonneg (by positivity) hp1 S)
          _ ≤ ∑ S ∈ (Finset.univ : Finset U).powerset,
                subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
                  |distToSet d S u - distToSet d S v| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ ↦ ?_
              exact mul_nonneg (subsetWeightOn_nonneg (by positivity) hp1 S) (abs_nonneg _)
      rcases hopen_lt with hox | hoy
      · exact hprob_step x y rfl hox hcy_prev
      · have hres := hprob_step y x (hsym y x) hoy hcx_prev
        simpa only [abs_sub_comm] using hres
    · -- r (t - 1) = r t, so LHS = 0 ≤ RHS
      have heq : r t = r (t - 1) := le_antisymm (le_of_not_gt hlt) (hr_mono (by omega))
      rw [heq, sub_self, mul_zero]
      refine Finset.sum_nonneg fun S _ ↦ ?_
      exact mul_nonneg (subsetWeightOn_nonneg (by positivity) hp1 S) (abs_nonneg _)
  -- Sum hstep over t ∈ Icc 1 k and telescope
  calc (1 / 64 : ℝ) * d x y
      = (1 / 32 : ℝ) * (r k - r 0) := by rw [hrk, hr0]; ring
    _ = (1 / 32 : ℝ) * ∑ t ∈ Finset.Icc 1 k, (r t - r (t - 1)) := by
        congr 1
        have htele : ∑ t ∈ Finset.Icc 1 k, (r t - r (t - 1)) =
            ∑ i ∈ Finset.range k, (r (i + 1) - r i) := by
          refine Finset.sum_nbij' (fun t ↦ t - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
          · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
          · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
          · intro t ht; rw [Finset.mem_Icc] at ht; omega
          · intro i _; omega
          · intro t ht; rw [Finset.mem_Icc] at ht
            have : t - 1 + 1 = t := by omega
            rw [this]
        rw [htele, Finset.sum_range_sub r k]
    _ = ∑ t ∈ Finset.Icc 1 k, (1 / 32 : ℝ) * (r t - r (t - 1)) := by rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ Finset.Icc 1 k,
          ∑ S ∈ (Finset.univ : Finset U).powerset,
            subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
              |distToSet d S x - distToSet d S y| := Finset.sum_le_sum hstep

end BourgainEmbedding

section Routing

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- All non-diagonal unordered pairs on `U`. -/
def nonDiagSym2 (U : Type*) [Fintype U] [DecidableEq U] : Finset (Sym2 U) :=
  Finset.univ.filter (fun e ↦ ¬ e.IsDiag)

/-- Indicator of whether an unordered pair `e : Sym2 U` crosses the cut `A : Finset U`. -/
def sym2CutInd (A : Finset U) (e : Sym2 U) : ℝ :=
  Sym2.lift ⟨fun u v ↦ cutInd A u v, fun u v ↦ cutInd_symm A u v⟩ e

omit [Fintype U] in
lemma sym2CutInd_mk (A : Finset U) (u v : U) : sym2CutInd A s(u, v) = cutInd A u v := rfl

/-- Lifted symmetric difference `|f u - f v|` on `Sym2 U`. -/
def sym2AbsDiff (f : U → ℝ) (e : Sym2 U) : ℝ :=
  Sym2.lift ⟨fun u v ↦ |f u - f v|, fun u v ↦ abs_sub_comm (f u) (f v)⟩ e

omit [Fintype U] [DecidableEq U] in
lemma sym2AbsDiff_mk (f : U → ℝ) (u v : U) : sym2AbsDiff f s(u, v) = |f u - f v| := rfl

/-- Cut condition: for every cut `A : Finset U`, demand crossing `A` is at most capacity crossing `A`. -/
def SatisfiesCutCondition {D : Type*} [Fintype D]
    (cap : Sym2 U → ℕ) (d1 d2 : D → U) : Prop :=
  ∀ A : Finset U,
    ∑ i : D, cutInd A (d1 i) (d2 i) ≤
      ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * sym2CutInd A e

/-- Under the cut condition, every demand pair `(d1 i, d2 i)` is reachable in `capGraph cap`. -/
lemma reachable_of_cutCondition {D : Type*} [Fintype D]
    {cap : Sym2 U → ℕ} {d1 d2 : D → U}
    (hcut : SatisfiesCutCondition cap d1 d2) (i : D) :
    (capGraph cap).Reachable (d1 i) (d2 i) := by
  classical
  let A : Finset U := Finset.univ.filter (fun x ↦ (capGraph cap).Reachable (d1 i) x)
  have hRHS : ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * sym2CutInd A e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := by
        have := (Finset.mem_filter.mp he).2
        simpa [Sym2.mk_isDiag_iff] using this
      by_cases hcap : cap s(u, v) = 0
      · simp [hcap]
      · have hadj : (capGraph cap).Adj u v := ⟨hne, Nat.pos_of_ne_zero hcap⟩
        have heqv : (u ∈ A) ↔ (v ∈ A) := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hu ↦ hu.trans hadj.reachable, fun hv ↦ hv.trans hadj.symm.reachable⟩
        simp [sym2CutInd_mk, cutInd, heqv]
  have hle := hcut A
  rw [hRHS] at hle
  have hi_le : cutInd A (d1 i) (d2 i) ≤ 0 := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset D), 0 ≤ cutInd A (d1 j) (d2 j) :=
      fun j _ ↦ cutInd_nonneg A _ _
    have := Finset.single_le_sum hnonneg (Finset.mem_univ i)
    linarith
  have hd1 : d1 i ∈ A := by simp [A]
  by_contra hnot
  have hd2 : d2 i ∉ A := by simp [A, hnot]
  have h1 : cutInd A (d1 i) (d2 i) = 1 := by simp [cutInd, hd1, hd2]
  linarith

/-- Bourgain metric inequality: under the cut condition, for any nonnegative edge lengths `len`,
the total shortest-path demand distance is at most `64 * (Nat.clog 2 (2 * |U|) + 1)` times the
capacity-weighted edge length sum. -/
theorem bourgain_cut_metric_ineq {D : Type*} [Fintype D]
    {cap : Sym2 U → ℕ} {d1 d2 : D → U}
    (hcut : SatisfiesCutCondition cap d1 d2)
    (len : Sym2 U → ℝ) (hlen : ∀ e, 0 ≤ len e) :
    let k := Nat.clog 2 (2 * Fintype.card U) + 1
    ∑ i : D, pathDist (capGraph cap) len (d1 i) (d2 i) ≤
      64 * (k : ℝ) * ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e := by
  classical
  intro k
  let M : ℝ := 1 + ∑ e ∈ nonDiagSym2 U, len e
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ e ∈ nonDiagSym2 U, len e := Finset.sum_nonneg fun e _ ↦ hlen e
    linarith
  let d : U → U → ℝ := fun u v ↦
    if (capGraph cap).Reachable u v then pathDist (capGraph cap) len u v else M
  have hpathDist_le_M : ∀ u v : U, pathDist (capGraph cap) len u v ≤ M := by
    intro u v
    by_cases hr : (capGraph cap).Reachable u v
    · obtain ⟨p, hp⟩ := exists_shortest_path (G := capGraph cap) len hr
      rw [← hp, walkWeight_eq_sum_edges_of_isPath]
      have hsub : simplePathEdges p ⊆ nonDiagSym2 U := by
        intro e he
        rw [nonDiagSym2, Finset.mem_filter]
        refine ⟨Finset.mem_univ e, ?_⟩
        have hmem : e ∈ p.1.edges := List.mem_toFinset.mp he
        exact SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.Walk.edges_subset_edgeSet p.1 hmem)
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ hlen e)
      linarith
    · simp only [pathDist, hr, ↓reduceDIte]
      linarith
  have hd_self : ∀ u, d u u = 0 := fun u ↦ by
    simp [d, pathDist_self hlen u]
  have hd_nonneg : ∀ u v, 0 ≤ d u v := fun u v ↦ by
    unfold d; split_ifs
    · exact pathDist_nonneg hlen u v
    · linarith
  have hd_symm : ∀ u v, d u v = d v u := fun u v ↦ by
    unfold d
    have hiff : (capGraph cap).Reachable u v ↔ (capGraph cap).Reachable v u :=
      ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    simp only [hiff]
    split_ifs
    · exact pathDist_symm hlen u v
    · rfl
  have hd_tri : ∀ u v w, d u w ≤ d u v + d v w := fun u v w ↦ by
    by_cases huv : (capGraph cap).Reachable u v
    · by_cases hvw : (capGraph cap).Reachable v w
      · have huw : (capGraph cap).Reachable u w := huv.trans hvw
        simp only [d, huv, hvw, huw, ↓reduceIte]
        exact pathDist_triangle hlen huv hvw
      · have hduw : d u w ≤ M := by
          unfold d; split_ifs
          · exact hpathDist_le_M u w
          · exact le_rfl
        have hduv : 0 ≤ d u v := hd_nonneg u v
        simp only [d, hvw, ↓reduceIte] at *
        linarith
    · have hduw : d u w ≤ M := by
        unfold d; split_ifs
        · exact hpathDist_le_M u w
        · exact le_rfl
      have hdvw : 0 ≤ d v w := hd_nonneg v w
      simp only [d, huv, ↓reduceIte] at *
      linarith
  -- For any subset S, ∑ i |distToSet d S (d1 i) - distToSet d S (d2 i)| ≤ ∑ e (cap e) * len e
  have hS_bound : ∀ S : Finset U,
      ∑ i : D, |distToSet d S (d1 i) - distToSet d S (d2 i)| ≤
        ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e := by
    intro S
    obtain ⟨m, w, A, hw, hdecomp⟩ := abs_sub_eq_sum_cuts (distToSet d S)
    calc ∑ i : D, |distToSet d S (d1 i) - distToSet d S (d2 i)|
        = ∑ i : D, ∑ j : Fin m, w j * cutInd (A j) (d1 i) (d2 i) := by
            refine Finset.sum_congr rfl fun i _ ↦ hdecomp (d1 i) (d2 i)
      _ = ∑ j : Fin m, w j * ∑ i : D, cutInd (A j) (d1 i) (d2 i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
      _ ≤ ∑ j : Fin m, w j * ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * sym2CutInd (A j) e := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcut (A j)) (hw j)
      _ = ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * ∑ j : Fin m, w j * sym2CutInd (A j) e := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * sym2AbsDiff (distToSet d S) e := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            congr 1
            induction e using Sym2.ind with
            | _ u v => exact (hdecomp u v).symm
      _ ≤ ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            induction e using Sym2.ind with
            | _ u v =>
              by_cases hcap0 : cap s(u, v) = 0
              · simp [hcap0]
              · have hne : u ≠ v := by
                  have := (Finset.mem_filter.mp he).2
                  simpa [Sym2.mk_isDiag_iff] using this
                have hadj : (capGraph cap).Adj u v := ⟨hne, Nat.pos_of_ne_zero hcap0⟩
                have hlip : sym2AbsDiff (distToSet d S) s(u, v) ≤ len s(u, v) := by
                  rw [sym2AbsDiff_mk]
                  calc |distToSet d S u - distToSet d S v|
                      ≤ d u v := abs_distToSet_sub_le hd_nonneg hd_symm hd_tri S u v
                    _ = pathDist (capGraph cap) len u v := by simp [d, hadj.reachable]
                    _ ≤ len s(u, v) := pathDist_le_of_adj hlen hadj
                exact mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg _)
  -- Combine lower bound and upper bound
  have hlower : (1 / 64 : ℝ) * ∑ i : D, pathDist (capGraph cap) len (d1 i) (d2 i) ≤
      ∑ t ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset U).powerset,
        subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
          ∑ i : D, |distToSet d S (d1 i) - distToSet d S (d2 i)| := by
    calc (1 / 64 : ℝ) * ∑ i : D, pathDist (capGraph cap) len (d1 i) (d2 i)
        = ∑ i : D, (1 / 64 : ℝ) * d (d1 i) (d2 i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [d, reachable_of_cutCondition hcut i]
      _ ≤ ∑ i : D, ∑ t ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset U).powerset,
            subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
              |distToSet d S (d1 i) - distToSet d S (d2 i)| :=
            Finset.sum_le_sum fun i _ ↦ bourgain_pair_lower_bound hd_self hd_nonneg hd_symm hd_tri (d1 i) (d2 i)
      _ = ∑ t ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset U).powerset,
            subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
              ∑ i : D, |distToSet d S (d1 i) - distToSet d S (d2 i)| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ ↦ by rw [← Finset.mul_sum]
  have hupper : ∑ t ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset U).powerset,
        subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
          ∑ i : D, |distToSet d S (d1 i) - distToSet d S (d2 i)| ≤
      (k : ℝ) * ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e := by
    calc ∑ t ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset U).powerset,
            subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
              ∑ i : D, |distToSet d S (d1 i) - distToSet d S (d2 i)|
        ≤ ∑ t ∈ Finset.Icc 1 k, ∑ S ∈ (Finset.univ : Finset U).powerset,
            subsetWeightOn Finset.univ (1 / (2 : ℝ) ^ t) S *
              ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e := by
            refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun S _ ↦ ?_
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
            have hp1 : 1 / (2 : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
            exact mul_le_mul_of_nonneg_left (hS_bound S) (subsetWeightOn_nonneg (by positivity) hp1 S)
      _ = ∑ _t ∈ Finset.Icc 1 k, ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_mul, sum_powerset_subsetWeightOn, one_mul]
      _ = (k : ℝ) * ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            simp
  linarith

/-- Elementary quadratic convexity bound for `max (·, 0) ^ 2` without derivatives. -/
lemma max_zero_sq_sub_le (a b t : ℝ) (_ht : 0 ≤ t) :
    max (a + t * (b - a)) 0 ^ 2 - max a 0 ^ 2 ≤
      2 * t * max a 0 * (b - a) + t ^ 2 * (b - a) ^ 2 := by
  by_cases h1 : a + t * (b - a) ≤ 0
  · rw [max_eq_right h1]
    have hsq : 0 ≤ (max a 0 + t * (b - a)) ^ 2 := sq_nonneg _
    nlinarith
  · push Not at h1
    rw [max_eq_left (le_of_lt h1)]
    have ha : a ≤ max a 0 := le_max_left a 0
    have hle : a + t * (b - a) ≤ max a 0 + t * (b - a) := by linarith
    have hsq : (a + t * (b - a)) ^ 2 ≤ (max a 0 + t * (b - a)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt h1) hle 2
    nlinarith

/-- Euclidean projection step: from the Bourgain metric inequality (with factor `α ≥ 0`),
there exists a fractional simple-path routing with edge load at most `α * cap e` on every edge. -/
theorem exists_fractional_routing {D : Type*} [Fintype D] [DecidableEq D]
    {cap : Sym2 U → ℕ} {d1 d2 : D → U}
    (hcut : SatisfiesCutCondition cap d1 d2)
    (α : ℝ)
    (hmet : ∀ len : Sym2 U → ℝ, (∀ e, 0 ≤ len e) →
      ∑ i : D, pathDist (capGraph cap) len (d1 i) (d2 i) ≤
        α * ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e) :
    ∃ x : ∀ i : D, (capGraph cap).Path (d1 i) (d2 i) → ℝ,
      (∀ i p, 0 ≤ x i p) ∧
      (∀ i, ∑ p : (capGraph cap).Path (d1 i) (d2 i), x i p = 1) ∧
      (∀ e ∈ nonDiagSym2 U,
        ∑ i : D, ∑ p : (capGraph cap).Path (d1 i) (d2 i),
          (if e ∈ simplePathEdges p then x i p else 0) ≤ α * (cap e : ℝ)) := by
  classical
  let PType := ∀ i : D, (capGraph cap).Path (d1 i) (d2 i) → ℝ
  let Δ : Set PType :=
    { x | (∀ i p, 0 ≤ x i p) ∧ (∀ i, ∑ p : (capGraph cap).Path (d1 i) (d2 i), x i p = 1) }
  have hΔ_nonempty : Δ.Nonempty := by
    let p₀ : ∀ i : D, (capGraph cap).Path (d1 i) (d2 i) :=
      fun i ↦ (reachable_of_cutCondition hcut i).some.toPath
    refine ⟨fun i p ↦ if p = p₀ i then 1 else 0, ?_, ?_⟩
    · intro i p; dsimp only; split_ifs <;> norm_num
    · intro i; simp
  have hΔ_compact : IsCompact Δ := by
    -- Δ is a closed subset of the compact box [0, 1]^(Σ i, Path_i)
    let box : Set PType := Set.pi Set.univ fun i ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    have hbox : IsCompact box := isCompact_univ_pi fun i ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : Δ ⊆ box := by
      intro x hx i _ p _
      refine ⟨hx.1 i p, ?_⟩
      have := Finset.single_le_sum (fun q _ ↦ hx.1 i q) (Finset.mem_univ p)
      linarith [hx.2 i]
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed { x : PType | ∀ i p, 0 ≤ x i p } := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun p ↦
          isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply i))
      have h2 : IsClosed { x : PType | ∀ i, ∑ p, x i p = 1 } := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦
          isClosed_eq (continuous_finsetSum _ fun p _ ↦ (continuous_apply p).comp (continuous_apply i))
            continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed hsub
  let load : PType → Sym2 U → ℝ := fun x e ↦
    ∑ i : D, ∑ p : (capGraph cap).Path (d1 i) (d2 i),
      if e ∈ simplePathEdges p then x i p else 0
  let obj : PType → ℝ := fun x ↦
    ∑ e ∈ nonDiagSym2 U, max (load x e - α * (cap e : ℝ)) 0 ^ 2
  have hload_cont : ∀ e, Continuous (fun x : PType ↦ load x e) := fun e ↦ by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun p _ ↦ ?_
    by_cases he : e ∈ simplePathEdges p
    · simp only [he, ↓reduceIte]
      exact (continuous_apply p).comp (continuous_apply i)
    · simp only [he, ↓reduceIte]
      exact continuous_const
  have hobj_cont : Continuous obj := by
    refine continuous_finsetSum _ fun e _ ↦ ?_
    exact ((hload_cont e).sub continuous_const |>.max continuous_const).pow 2
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hΔ_compact.exists_isMinOn hΔ_nonempty hobj_cont.continuousOn
  let lam : Sym2 U → ℝ := fun e ↦
    if e ∈ nonDiagSym2 U then max (load xStar e - α * (cap e : ℝ)) 0 else 0
  have hlam_nonneg : ∀ e, 0 ≤ lam e := fun e ↦ by
    unfold lam; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  -- Choose shortest lam-path for each demand i
  have hshort : ∀ i : D, ∃ p : (capGraph cap).Path (d1 i) (d2 i),
      walkWeight lam p.1 = pathDist (capGraph cap) lam (d1 i) (d2 i) :=
    fun i ↦ exists_shortest_path lam (reachable_of_cutCondition hcut i)
  let pStar : ∀ i : D, (capGraph cap).Path (d1 i) (d2 i) := fun i ↦ (hshort i).choose
  let y : PType := fun i p ↦ if p = pStar i then 1 else 0
  have hy_mem : y ∈ Δ := by
    refine ⟨fun i p ↦ by simp only [y]; split_ifs <;> norm_num, fun i ↦ by simp [y]⟩
  -- First-order optimality: ∑ e lam e * (load y e - load xStar e) ≥ 0
  have hgrad : 0 ≤ ∑ e ∈ nonDiagSym2 U, lam e * (load y e - load xStar e) := by
    by_contra hneg
    push Not at hneg
    set g := ∑ e ∈ nonDiagSym2 U, lam e * (load y e - load xStar e)
    set Q := ∑ e ∈ nonDiagSym2 U, (load y e - load xStar e) ^ 2
    have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg fun e _ ↦ sq_nonneg _
    let t : ℝ := min (1 / 2) ((-g) / (Q + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let xt : PType := fun i p ↦ (1 - t) * xStar i p + t * y i p
    have hxt_mem : xt ∈ Δ := by
      refine ⟨fun i p ↦ ?_, fun i ↦ ?_⟩
      · have h1 : 0 ≤ 1 - t := by linarith
        have h2 := hxStar_mem.1 i p
        have h3 := hy_mem.1 i p
        nlinarith
      · simp only [xt, Finset.sum_add_distrib, ← Finset.mul_sum, hxStar_mem.2 i, hy_mem.2 i]
        ring
    have hload_xt : ∀ e, load xt e = load xStar e + t * (load y e - load xStar e) := by
      intro e
      have hlin : load xt e = (1 - t) * load xStar e + t * load y e := by
        simp only [load, xt]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
      linarith
    have hdiff_le : obj xt - obj xStar ≤ 2 * t * g + t ^ 2 * Q := by
      unfold obj
      rw [← Finset.sum_sub_distrib]
      calc ∑ e ∈ nonDiagSym2 U,
              (max (load xt e - α * (cap e : ℝ)) 0 ^ 2 - max (load xStar e - α * (cap e : ℝ)) 0 ^ 2)
          ≤ ∑ e ∈ nonDiagSym2 U,
              (2 * t * max (load xStar e - α * (cap e : ℝ)) 0 * (load y e - load xStar e) +
                t ^ 2 * (load y e - load xStar e) ^ 2) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            have := max_zero_sq_sub_le (load xStar e - α * (cap e : ℝ))
              (load y e - α * (cap e : ℝ)) t (le_of_lt ht_pos)
            have hsub1 : (load y e - α * (cap e : ℝ)) - (load xStar e - α * (cap e : ℝ)) =
                load y e - load xStar e := by ring
            rw [hsub1] at this
            rw [hload_xt e]
            have hsub2 : load xStar e + t * (load y e - load xStar e) - α * (cap e : ℝ) =
                (load xStar e - α * (cap e : ℝ)) + t * (load y e - load xStar e) := by ring
            rw [hsub2]
            exact this
        _ = 2 * t * g + t ^ 2 * Q := by
            rw [Finset.sum_add_distrib]
            congr 1
            · simp only [g, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e he ↦ ?_
              simp only [lam, he, ↓reduceIte]; ring
            · simp only [Q, Finset.mul_sum]
    have hmin : obj xStar ≤ obj xt := hxStar_min hxt_mem
    have ht_bound : t * (Q + 1) ≤ -g := by
      have := min_le_right (1 / 2 : ℝ) ((-g) / (Q + 1))
      exact (le_div_iff₀ (by linarith : 0 < Q + 1)).mp this
    have htQ : t ^ 2 * Q ≤ t * (-g) := by
      have : t * Q ≤ -g := by nlinarith
      nlinarith
    have hstrict : 2 * t * g + t ^ 2 * Q < 0 := by nlinarith
    linarith
  -- Evaluate ∑ e lam e * load y e = ∑ i pathDist (d1 i) (d2 i)
  have hlam_y : ∑ e ∈ nonDiagSym2 U, lam e * load y e =
      ∑ i : D, pathDist (capGraph cap) lam (d1 i) (d2 i) := by
    have hload_y : ∀ e, load y e = ∑ i : D, if e ∈ simplePathEdges (pStar i) then (1 : ℝ) else 0 := by
      intro e
      simp only [load, y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (pStar i)]
      · simp
      · intro p _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hload_y, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (hshort i).choose_spec, walkWeight_eq_sum_edges_of_isPath]
    have hsub : simplePathEdges (pStar i) ⊆ nonDiagSym2 U := by
      intro e he
      rw [nonDiagSym2, Finset.mem_filter]
      refine ⟨Finset.mem_univ e, ?_⟩
      exact SimpleGraph.not_isDiag_of_mem_edgeSet _
        (SimpleGraph.Walk.edges_subset_edgeSet (pStar i).1 (List.mem_toFinset.mp he))
    calc ∑ e ∈ nonDiagSym2 U, lam e * (if e ∈ simplePathEdges (pStar i) then (1 : ℝ) else 0)
        = ∑ e ∈ nonDiagSym2 U, if e ∈ simplePathEdges (pStar i) then lam e else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      _ = ∑ e ∈ (nonDiagSym2 U).filter (fun e ↦ e ∈ simplePathEdges (pStar i)), lam e := by
            rw [Finset.sum_filter]
      _ = ∑ e ∈ simplePathEdges (pStar i), lam e := by
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext e; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  -- Deduce obj xStar = 0
  have hobj_le0 : obj xStar ≤ 0 := by
    have hmet_lam := hmet lam hlam_nonneg
    have hobj_eq : obj xStar = ∑ e ∈ nonDiagSym2 U, lam e * (load xStar e - α * (cap e : ℝ)) := by
      unfold obj
      refine Finset.sum_congr rfl fun e he ↦ ?_
      simp only [lam, he, ↓reduceIte]
      by_cases hpos : 0 ≤ load xStar e - α * (cap e : ℝ)
      · rw [max_eq_left hpos]; ring
      · push Not at hpos; rw [max_eq_right (le_of_lt hpos)]; ring
    rw [hobj_eq]
    have h1 : ∑ e ∈ nonDiagSym2 U, lam e * load xStar e ≤
        ∑ e ∈ nonDiagSym2 U, lam e * load y e := by
      have : ∑ e ∈ nonDiagSym2 U, lam e * (load y e - load xStar e) =
          (∑ e ∈ nonDiagSym2 U, lam e * load y e) - (∑ e ∈ nonDiagSym2 U, lam e * load xStar e) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      linarith
    have h2 : ∑ e ∈ nonDiagSym2 U, lam e * (load xStar e - α * (cap e : ℝ)) =
        (∑ e ∈ nonDiagSym2 U, lam e * load xStar e) -
          α * ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * lam e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    linarith
  refine ⟨xStar, hxStar_mem.1, hxStar_mem.2, ?_⟩
  intro e he
  have hsq0 : max (load xStar e - α * (cap e : ℝ)) 0 ^ 2 ≤ 0 := by
    have := Finset.single_le_sum (fun e' _ ↦ sq_nonneg (max (load xStar e' - α * (cap e' : ℝ)) 0)) he
    linarith
  have hmax0 : max (load xStar e - α * (cap e : ℝ)) 0 = 0 := by nlinarith [sq_nonneg (max (load xStar e - α * (cap e : ℝ)) 0)]
  have : load xStar e - α * (cap e : ℝ) ≤ 0 := le_trans (le_max_left _ _) (le_of_eq hmax0)
  linarith

/-- Independent randomized rounding: converts a fractional simple-path routing with load
`≤ 64 * k * cap e` into an integral simple-path routing with load `≤ 192 * k * cap e`. -/
theorem exists_integral_routing {D : Type*} [Fintype D] [DecidableEq D]
    {cap : Sym2 U → ℕ} {d1 d2 : D → U}
    (hcut : SatisfiesCutCondition cap d1 d2) :
    let k := Nat.clog 2 (2 * Fintype.card U) + 1
    ∃ P : ∀ i : D, (capGraph cap).Path (d1 i) (d2 i),
      ∀ e : Sym2 U,
        (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card ≤
          192 * k * cap e := by
  classical
  intro k
  have hmet : ∀ len : Sym2 U → ℝ, (∀ e, 0 ≤ len e) →
      ∑ i : D, pathDist (capGraph cap) len (d1 i) (d2 i) ≤
        (64 * (k : ℝ)) * ∑ e ∈ nonDiagSym2 U, (cap e : ℝ) * len e :=
    fun len hlen ↦ bourgain_cut_metric_ineq hcut len hlen
  obtain ⟨x, hx0, hx1, hload⟩ := exists_fractional_routing hcut (64 * (k : ℝ)) hmet
  let Choice := ∀ i : D, (capGraph cap).Path (d1 i) (d2 i)
  let W : Choice → ℝ := fun P ↦ ∏ i : D, x i (P i)
  have hW_nonneg : ∀ P : Choice, 0 ≤ W P := fun P ↦ Finset.prod_nonneg fun i _ ↦ hx0 i (P i)
  have hW_sum : ∑ P : Choice, W P = 1 := by
    have hprod := Fintype.prod_sum (fun i (p : (capGraph cap).Path (d1 i) (d2 i)) ↦ x i p)
    rw [← hprod]
    exact Finset.prod_eq_one fun i _ ↦ hx1 i
  -- Active edges: nonDiagSym2 U with 0 < cap e
  let Eact : Finset (Sym2 U) := (nonDiagSym2 U).filter (fun e ↦ 0 < cap e)
  have hEact_card : (Eact.card : ℝ) ≤ (Fintype.card U : ℝ) ^ 2 := by
    have h1 : Eact.card ≤ Fintype.card (Sym2 U) := Finset.card_le_univ Eact
    have h2 : Fintype.card (Sym2 U) = Fintype.card U * (Fintype.card U + 1) / 2 := by
      rw [Sym2.card, Nat.choose_two_right]; simp [mul_comm]
    have h3 : Eact.card ≤ Fintype.card U * Fintype.card U := by
      have : Fintype.card U * (Fintype.card U + 1) / 2 ≤ Fintype.card U * Fintype.card U := by
        cases hcard : Fintype.card U with
        | zero => simp
        | succ m =>
          have hmul : (m + 1) * (m + 1 + 1) ≤ 2 * ((m + 1) * (m + 1)) := by nlinarith
          exact Nat.div_le_of_le_mul hmul
      omega
    have h4 : (Eact.card : ℝ) ≤ ((Fintype.card U * Fintype.card U : ℕ) : ℝ) := Nat.cast_le.mpr h3
    simpa [sq] using h4
  -- For each active edge e, bound the total weight of bad choices
  let bad (e : Sym2 U) : Finset Choice :=
    Finset.univ.filter (fun P : Choice ↦
      192 * k * cap e < (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card)
  have hbad_edge : ∀ e ∈ Eact,
      ∑ P ∈ bad e, W P ≤ Real.exp (-(64 * (k : ℝ))) := by
    intro e he
    have he_nd : e ∈ nonDiagSym2 U := (Finset.mem_filter.mp he).1
    have hcap_pos : 1 ≤ cap e := (Finset.mem_filter.mp he).2
    set a : ℝ := 64 * (k : ℝ) * (cap e : ℝ)
    set t : ℕ := 192 * k * cap e
    -- Moment generating function: ∑ P, W P * 2^(Y_e P) ≤ exp a
    have hmgf : ∑ P : Choice, W P * (2 : ℝ) ^
        (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card ≤ Real.exp a := by
      have hfactor : ∑ P : Choice, W P * (2 : ℝ) ^
          (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card =
          ∏ i : D, ∑ p : (capGraph cap).Path (d1 i) (d2 i),
            x i p * (if e ∈ simplePathEdges p then (2 : ℝ) else 1) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        have hpow : (2 : ℝ) ^ (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card =
            ∏ i : D, (if e ∈ simplePathEdges (P i) then (2 : ℝ) else 1) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        rw [hpow]
        dsimp only [W]
        rw [← Finset.prod_mul_distrib]
      rw [hfactor]
      have hper_i : ∀ i : D,
          ∑ p : (capGraph cap).Path (d1 i) (d2 i),
            x i p * (if e ∈ simplePathEdges p then (2 : ℝ) else 1) ≤
          Real.exp (∑ p : (capGraph cap).Path (d1 i) (d2 i),
            if e ∈ simplePathEdges p then x i p else 0) := by
        intro i
        have hsplit : ∑ p : (capGraph cap).Path (d1 i) (d2 i),
              x i p * (if e ∈ simplePathEdges p then (2 : ℝ) else 1) =
            1 + ∑ p : (capGraph cap).Path (d1 i) (d2 i),
              if e ∈ simplePathEdges p then x i p else 0 := by
          conv_rhs => rw [← hx1 i]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
        rw [hsplit]
        linarith [Real.add_one_le_exp (∑ p : (capGraph cap).Path (d1 i) (d2 i),
          if e ∈ simplePathEdges p then x i p else 0)]
      calc ∏ i : D, ∑ p : (capGraph cap).Path (d1 i) (d2 i),
              x i p * (if e ∈ simplePathEdges p then (2 : ℝ) else 1)
          ≤ ∏ i : D, Real.exp (∑ p : (capGraph cap).Path (d1 i) (d2 i),
              if e ∈ simplePathEdges p then x i p else 0) := by
            refine Finset.induction_on (Finset.univ : Finset D) (by simp) fun a s ha ih ↦ ?_
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            refine mul_le_mul (hper_i a) ih ?_ (le_of_lt (Real.exp_pos _))
            exact Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦ by
              have := hx0 i p; split_ifs <;> linarith
        _ = Real.exp (∑ i : D, ∑ p : (capGraph cap).Path (d1 i) (d2 i),
              if e ∈ simplePathEdges p then x i p else 0) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp a := Real.exp_le_exp.mpr (hload e he_nd)
    -- Markov on bad e: 2^t * ∑_{P ∈ bad e} W P ≤ exp a
    have hmarkov : (2 : ℝ) ^ t * ∑ P ∈ bad e, W P ≤ Real.exp a := by
      rw [Finset.mul_sum]
      calc ∑ P ∈ bad e, (2 : ℝ) ^ t * W P
          ≤ ∑ P ∈ bad e, W P * (2 : ℝ) ^
              (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            have hgt : t < (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card :=
              (Finset.mem_filter.mp hP).2
            have hpow : (2 : ℝ) ^ t ≤ (2 : ℝ) ^
                (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card :=
              pow_le_pow_right₀ (by norm_num) (le_of_lt hgt)
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hpow (hW_nonneg P)
        _ ≤ ∑ P : Choice, W P * (2 : ℝ) ^
              (Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i))).card := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun P _ _ ↦ ?_
            exact mul_nonneg (hW_nonneg P) (by positivity)
        _ ≤ Real.exp a := hmgf
    -- 2^t = exp (t * log 2) and t * log 2 ≥ 2 * a
    have h2t_ge : Real.exp (2 * a) ≤ (2 : ℝ) ^ t := by
      have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have ht_cast : (t : ℝ) = 3 * a := by
        simp only [t, a]; push_cast; ring
      have hexp : 2 * a ≤ (t : ℝ) * Real.log 2 := by
        have ha0 : 0 ≤ a := by positivity
        rw [ht_cast]
        nlinarith
      calc Real.exp (2 * a) ≤ Real.exp ((t : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp
        _ = (2 : ℝ) ^ t := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
    have ha_ge : 64 * (k : ℝ) ≤ a := by
      have hcap1 : (1 : ℝ) ≤ (cap e : ℝ) := Nat.one_le_cast.mpr hcap_pos
      have hk0 : (0 : ℝ) ≤ 64 * (k : ℝ) := by positivity
      calc 64 * (k : ℝ) = 64 * (k : ℝ) * 1 := by ring
        _ ≤ 64 * (k : ℝ) * (cap e : ℝ) := by gcongr
    have hdiv : ∑ P ∈ bad e, W P ≤ Real.exp (-a) := by
      have hpos2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have h1 : Real.exp (2 * a) * ∑ P ∈ bad e, W P ≤ Real.exp a := by
        have hsum_nn : 0 ≤ ∑ P ∈ bad e, W P := Finset.sum_nonneg fun P _ ↦ hW_nonneg P
        calc Real.exp (2 * a) * ∑ P ∈ bad e, W P
            ≤ (2 : ℝ) ^ t * ∑ P ∈ bad e, W P := mul_le_mul_of_nonneg_right h2t_ge hsum_nn
          _ ≤ Real.exp a := hmarkov
      have h2 : Real.exp a * (Real.exp a * ∑ P ∈ bad e, W P) ≤ Real.exp a * 1 := by
        rw [← mul_assoc, ← Real.exp_add]
        have : a + a = 2 * a := by ring
        rw [this, mul_one]
        exact h1
      have h3 : Real.exp a * ∑ P ∈ bad e, W P ≤ 1 := le_of_mul_le_mul_left h2 (Real.exp_pos a)
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos a), mul_comm]
      exact h3
    exact le_trans hdiv (Real.exp_le_exp.mpr (by linarith))
  -- Union bound: ∑_{e ∈ Eact} ∑_{P ∈ bad e} W P < 1
  have hunion_lt : ∑ e ∈ Eact, ∑ P ∈ bad e, W P < 1 := by
    have h1 : ∑ e ∈ Eact, ∑ P ∈ bad e, W P ≤ (Eact.card : ℝ) * Real.exp (-(64 * (k : ℝ))) := by
      calc ∑ e ∈ Eact, ∑ P ∈ bad e, W P
          ≤ ∑ _e ∈ Eact, Real.exp (-(64 * (k : ℝ))) := Finset.sum_le_sum hbad_edge
        _ = (Eact.card : ℝ) * Real.exp (-(64 * (k : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (Fintype.card U : ℝ) ^ 2 < Real.exp (64 * (k : ℝ)) := by
      have h2k : (2 * Fintype.card U : ℕ) ≤ 2 ^ k := by
        have ha : 2 * Fintype.card U ≤ 2 ^ (Nat.clog 2 (2 * Fintype.card U)) :=
          Nat.le_pow_clog (by norm_num) _
        have hb : 2 ^ (Nat.clog 2 (2 * Fintype.card U)) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        omega
      have h2k_r : (Fintype.card U : ℝ) < (2 : ℝ) ^ k := by
        have hcast : ((2 * Fintype.card U : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr h2k
        push_cast at hcast
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        by_cases hm : Fintype.card U = 0
        · simp [hm]
        · have : (1 : ℝ) ≤ (Fintype.card U : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hm)
          linarith
      have hsq : (Fintype.card U : ℝ) ^ 2 < ((2 : ℝ) ^ k) ^ 2 := by
        have hnn : (0 : ℝ) ≤ (Fintype.card U : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow_le : ((2 : ℝ) ^ k) ^ 2 ≤ Real.exp (64 * (k : ℝ)) := by
        calc ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ (Real.exp 1) ^ (2 * k) := pow_le_pow_left₀ (by norm_num) h2_le_e _
          _ = Real.exp ((2 * k : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ Real.exp (64 * (k : ℝ)) := Real.exp_le_exp.mpr (by push_cast; linarith)
      linarith
    have h3 : (Eact.card : ℝ) * Real.exp (-(64 * (k : ℝ))) < 1 := by
      rw [Real.exp_neg, inv_eq_one_div, mul_one_div, div_lt_one (Real.exp_pos _)]
      linarith
    linarith
  -- Therefore there exists P : Choice outside all bad e (e ∈ Eact)
  have hex_good : ∃ P : Choice, ∀ e ∈ Eact, P ∉ bad e := by
    by_contra hall
    push Not at hall
    have hcover : (Finset.univ : Finset Choice) ⊆ Eact.biUnion bad := by
      intro P _
      rcases hall P with ⟨e, he, hbad⟩
      exact Finset.mem_biUnion.mpr ⟨e, he, hbad⟩
    have hbi_le : ∀ (S : Finset (Sym2 U)),
        ∑ P ∈ S.biUnion bad, W P ≤ ∑ e ∈ S, ∑ P ∈ bad e, W P := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert e S he ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert he]
        have h1 : ∑ P ∈ bad e ∪ S.biUnion bad, W P + ∑ P ∈ bad e ∩ S.biUnion bad, W P =
            ∑ P ∈ bad e, W P + ∑ P ∈ S.biUnion bad, W P := Finset.sum_union_inter
        have h2 : 0 ≤ ∑ P ∈ bad e ∩ S.biUnion bad, W P := Finset.sum_nonneg fun P _ ↦ hW_nonneg P
        linarith
    have hsum_ge : 1 ≤ ∑ e ∈ Eact, ∑ P ∈ bad e, W P := by
      calc (1 : ℝ) = ∑ P : Choice, W P := hW_sum.symm
        _ ≤ ∑ P ∈ Eact.biUnion bad, W P :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun P _ _ ↦ hW_nonneg P)
        _ ≤ ∑ e ∈ Eact, ∑ P ∈ bad e, W P := hbi_le Eact
    linarith
  obtain ⟨P, hP⟩ := hex_good
  refine ⟨P, fun e ↦ ?_⟩
  by_cases he : e ∈ Eact
  · have hnot := hP e he
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  · -- e ∉ Eact means either e.IsDiag or cap e = 0, so no path in capGraph cap uses e
    have hemp : Finset.univ.filter (fun i : D ↦ e ∈ simplePathEdges (P i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hmem
      have hedge : e ∈ (capGraph cap).edgeSet :=
        SimpleGraph.Walk.edges_subset_edgeSet (P i).1 (List.mem_toFinset.mp hmem)
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (capGraph cap).Adj u v := hedge
        apply he
        simp only [Eact, nonDiagSym2, Finset.mem_filter, Finset.mem_univ, true_and,
          Sym2.mk_isDiag_iff]
        exact ⟨hadj.1, hadj.2⟩
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

end Routing

end TruthMines.Results.ShapleyPoSLogLog
