module

public import TruthMines.Core.Probability.StatMech.DecisionTree
public import TruthMines.Core.Probability.StatMech.Percolation.Subcritical

/-!
# Exploration of open clusters by a decision tree

Let `F` be a finite set of edges of a graph `G`, and `X` a set of vertices. The decision tree
`clusterTree G F X` finds the open clusters of the points of `X` in the configuration on `F`: as
long as there is an edge in `F` which has not been read and has an endpoint joined to `X` by open
edges found before, it reads such an edge.

* Every edge which the tree reads has an endpoint joined to `X` (`exists_mem_cluster_of_queries`).
* The tree determines the clusters of the points of `X` (`cluster_eq_of_queries`).

Let `X` be the sphere of radius `k ≤ n` around `o`. Then the tree determines whether `o` is joined
to the outside of the ball of radius `n` (`escapes_iff_of_queries`), since the open path meets
`X`. If the tree reads an edge, then an endpoint `z` of the edge is joined to `X`, hence to distance
at least `|k - dist o z|` from `z` (`exists_escapes_of_queries`).

Reference: H. Duminil-Copin, A. Raoufi and V. Tassion, *Ann. of Math.* 189 (2019) 75–99, Lemma 3.2.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

variable {V : Type*} [DecidableEq (Sym2 V)] {G : SimpleGraph V} {E F S O : Finset (Sym2 V)}
  {X : Set V} {n : ℕ}

open DecisionTree

variable (G) in
open Classical in
/-- The exploration of the clusters of `X` with at most `n` more steps, if the edges in `S` have
been read and those in `O` were found to be open. -/
noncomputable def exploreClusters (F : Finset (Sym2 V)) (X : Set V) :
    ℕ → Finset (Sym2 V) → Finset (Sym2 V) → DecisionTree (Sym2 V)
  | 0, _, _ => leaf
  | n + 1, S, O =>
    if h : ∃ e ∈ F \ S, ∃ z ∈ e, ∃ x ∈ X, z ∈ cluster G (O : Set (Sym2 V)) x then
      node h.choose (exploreClusters F X n (insert h.choose S) O)
        (exploreClusters F X n (insert h.choose S) (insert h.choose O))
    else leaf

variable (G) in
/-- The decision tree which explores the open clusters of the points of `X` in the configuration on
`F`. -/
noncomputable def clusterTree (F : Finset (Sym2 V)) (X : Set V) : DecisionTree (Sym2 V) :=
  exploreClusters G F X F.card ∅ ∅

private theorem isReduced_exploreClusters (hFE : F ⊆ E) (n : ℕ) (S O : Finset (Sym2 V)) :
    (exploreClusters G F X n S O).IsReduced E S := by
  induction n generalizing S O with
  | zero => trivial
  | succ n ih =>
    rw [exploreClusters]
    split_ifs with h
    · have he := Finset.mem_sdiff.1 h.choose_spec.1
      exact ⟨hFE he.1, he.2, ih _ _, ih _ _⟩
    · trivial

theorem isReduced_clusterTree (hFE : F ⊆ E) : (clusterTree G F X).IsReduced E ∅ :=
  isReduced_exploreClusters hFE _ _ _

private theorem queries_exploreClusters (hS : S ⊆ F) {s : Finset (Sym2 V)} (hs : s ∩ S = O)
    {e : Sym2 V} (he : e ∈ (exploreClusters G F X n S O).queries s) :
    e ∈ F ∧ ∃ z ∈ e, ∃ x ∈ X, z ∈ cluster G ((s ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) x := by
  induction n generalizing S O with
  | zero => simp [exploreClusters, queries] at he
  | succ n ih =>
    rw [exploreClusters] at he
    split_ifs at he with h
    · have hc := h.choose_spec
      set c := h.choose
      have hcF := (Finset.mem_sdiff.1 hc.1).1
      have hS' := Finset.insert_subset hcF hS
      rw [queries, Finset.mem_insert] at he
      rcases he with rfl | he
      · obtain ⟨-, z, hz, x, hx, hzx⟩ := hc
        refine ⟨hcF, z, hz, x, hx, cluster_mono (Finset.coe_subset.2 ?_) x hzx⟩
        rw [← hs]
        exact Finset.inter_subset_inter_left hS
      · split_ifs at he with hcs
        · exact ih hS' (by rw [Finset.inter_insert_of_mem hcs, hs]) he
        · exact ih hS' (by rw [Finset.inter_insert_of_notMem hcs, hs]) he
    · simp [queries] at he

/-- Every edge which the tree reads has an endpoint joined to `X`. -/
theorem exists_mem_cluster_of_queries {s : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ (clusterTree G F X).queries s) :
    e ∈ F ∧ ∃ z ∈ e, ∃ x ∈ X, z ∈ cluster G ((s ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) x :=
  queries_exploreClusters (Finset.empty_subset F) (Finset.inter_empty s) he

/-- If all edges of `F` at the clusters of `X` have been read, the clusters are known. -/
private theorem cluster_eq_of_forall (hS : S ⊆ F)
    (h : ¬∃ e ∈ F \ S, ∃ z ∈ e, ∃ x ∈ X, z ∈ cluster G (O : Set (Sym2 V)) x)
    {s : Finset (Sym2 V)} (hs : s ∩ S = O) {x : V} (hx : x ∈ X) :
    cluster G ((s ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) x = cluster G (O : Set (Sym2 V)) x := by
  refine cluster_congr fun a ha b _ ↦ ?_
  simp only [SetLike.mem_coe, ← hs, Finset.mem_inter]
  refine ⟨fun h ↦ ⟨h.1, hS h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_⟩⟩
  by_contra h₃
  exact h ⟨s(a, b), Finset.mem_sdiff.2 ⟨h₂, h₃⟩, a, by simp, x, hx, ha⟩

private theorem cluster_eq_of_queries_exploreClusters (hS : S ⊆ F) (hn : (F \ S).card ≤ n)
    {s t : Finset (Sym2 V)} (hs : s ∩ S = O) (ht : t ∩ S = O)
    (hst : ∀ e ∈ (exploreClusters G F X n S O).queries s, e ∈ s ↔ e ∈ t) {x : V} (hx : x ∈ X) :
    cluster G ((s ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) x =
      cluster G ((t ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) x := by
  induction n generalizing S O with
  | zero =>
    have h : F \ S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    have h' : ¬∃ e ∈ F \ S, ∃ z ∈ e, ∃ x ∈ X, z ∈ cluster G (O : Set (Sym2 V)) x := by simp [h]
    rw [cluster_eq_of_forall hS h' hs hx, cluster_eq_of_forall hS h' ht hx]
  | succ n ih =>
    by_cases h : ∃ e ∈ F \ S, ∃ z ∈ e, ∃ x ∈ X, z ∈ cluster G (O : Set (Sym2 V)) x
    · rw [exploreClusters, dite_eq_left h] at hst
      have hc := h.choose_spec.1
      set c := h.choose
      have hcF := Finset.mem_sdiff.1 hc
      have hS' := Finset.insert_subset hcF.1 hS
      have hn' : (F \ insert c S).card ≤ n := by
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hc]
        omega
      have hc' : c ∈ s ↔ c ∈ t := hst c (by rw [queries]; exact Finset.mem_insert_self _ _)
      by_cases hcs : c ∈ s
      · refine ih hS' hn' (O := insert c O) (by rw [Finset.inter_insert_of_mem hcs, hs])
          (by rw [Finset.inter_insert_of_mem (hc'.1 hcs), ht]) fun e he ↦ hst e ?_
        rw [queries, ite_eq_left hcs]
        exact Finset.mem_insert_of_mem he
      · refine ih hS' hn' (O := O) (by rw [Finset.inter_insert_of_notMem hcs, hs])
          (by rw [Finset.inter_insert_of_notMem (mt hc'.2 hcs), ht]) fun e he ↦ hst e ?_
        rw [queries, ite_eq_right hcs]
        exact Finset.mem_insert_of_mem he
    · rw [cluster_eq_of_forall hS h hs hx, cluster_eq_of_forall hS h ht hx]

/-- The tree determines the open clusters of the points of `X`. -/
theorem cluster_eq_of_queries {s t : Finset (Sym2 V)}
    (hst : ∀ e ∈ (clusterTree G F X).queries s, e ∈ s ↔ e ∈ t) {x : V} (hx : x ∈ X) :
    cluster G ((s ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) x =
      cluster G ((t ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) x :=
  cluster_eq_of_queries_exploreClusters (Finset.empty_subset F) (by simp)
    (Finset.inter_empty s) (Finset.inter_empty t) hst hx

/-! ## Spheres -/

section Sphere

variable [G.LocallyFinite] {o : V} {k : ℕ} {ω : Set (Sym2 V)}

omit [DecidableEq (Sym2 V)] in
/-- An open path from `o` to the outside of the ball of radius `n` meets the sphere of radius
`k ≤ n`. -/
theorem escapes_graphBall_iff (hconn : G.Connected) (hkn : k ≤ n) :
    Escapes G ω Set.univ (graphBall G o n) o ↔ ∃ x ∈ {x | G.dist o x = k},
      o ∈ cluster G ω x ∧ ∃ y ∉ graphBall G o n, y ∈ cluster G ω x := by
  constructor
  · rintro ⟨y, hy, hoy⟩
    have hy' : n ≤ G.dist o y := by
      rw [SetLike.mem_coe, mem_graphBall, not_lt, ← (hconn o y).coe_dist_eq_edist] at hy
      exact_mod_cast hy
    obtain ⟨z, hz, hoz, hzy⟩ := hoy.exists_level (φ := fun v ↦ (G.dist o v : ℤ)) (c := k)
      (fun a b hab ↦ by
        have h₁ := hconn.dist_triangle (u := o) (v := a) (w := b)
        rw [SimpleGraph.dist_eq_one_iff_adj.2 hab] at h₁
        exact_mod_cast h₁) (by simp) (by exact_mod_cast hkn.trans hy')
    exact ⟨z, by exact_mod_cast hz, mem_cluster_iff.2 hoz.symm, y, hy,
      mem_cluster_iff.2 (hzy.mono subset_rfl (Set.subset_univ _))⟩
  · rintro ⟨x, -, hox, y, hy, hxy⟩
    exact ⟨y, hy, mem_cluster_iff.1 (mem_cluster_trans (mem_cluster_comm.1 hox) hxy)⟩

/-- The exploration of the clusters of a sphere of radius `k ≤ n` determines whether `o` is joined
to the outside of the ball of radius `n`. -/
theorem escapes_iff_of_queries (hconn : G.Connected) (hkn : k ≤ n) {s t : Finset (Sym2 V)}
    (hst : ∀ e ∈ (clusterTree G F {x | G.dist o x = k}).queries s, e ∈ s ↔ e ∈ t) :
    Escapes G ((s ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) Set.univ (graphBall G o n) o ↔
      Escapes G ((t ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) Set.univ (graphBall G o n) o := by
  rw [escapes_graphBall_iff hconn hkn, escapes_graphBall_iff hconn hkn]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [cluster_eq_of_queries hst hx]

/-- If the exploration of the clusters of a sphere reads the edge `e`, then an endpoint `z` of `e`
is joined to distance `|k - dist o z|` from `z`. -/
theorem exists_escapes_of_queries (hconn : G.Connected) {s : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ (clusterTree G F {x | G.dist o x = k}).queries s) (hsω : ↑(s ∩ F) ⊆ ω) :
    ∃ z ∈ e, Escapes G ω Set.univ (graphBall G z ((k : ℤ) - G.dist o z).natAbs) z := by
  obtain ⟨-, z, hz, x, hx, hzx⟩ := exists_mem_cluster_of_queries he
  refine ⟨z, hz, x, fun h ↦ ?_, mem_cluster_iff.1 (mem_cluster_comm.1 (cluster_mono hsω x hzx))⟩
  rw [SetLike.mem_coe, mem_graphBall, ← (hconn z x).coe_dist_eq_edist] at h
  have h : G.dist z x < ((k : ℤ) - G.dist o z).natAbs := by exact_mod_cast h
  have hx : G.dist o x = k := hx
  have h₁ := hconn.dist_triangle (u := o) (v := z) (w := x)
  have h₂ := hconn.dist_triangle (u := o) (v := x) (w := z)
  rw [SimpleGraph.dist_comm (u := x)] at h₂
  omega

end Sphere

end TruthMines.Core.Probability.StatMech
