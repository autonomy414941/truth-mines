module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurface

/-!
# Boundary cycles from three-arc joins

The outer arcs of a three-face corner are joined as simple paths under an
explicit pairwise disjointness interface (`three_arc_boundary`).
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

private theorem boundaryPath_start_notMem_tail
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (h : p.IsPath) :
    u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons e q =>
    have hn := h.support_nodup
    change (_ :: q.support).Nodup at hn
    exact (List.nodup_cons.mp hn).1

/-- Three outer boundary arcs can be joined without revisiting a vertex when
their pairwise intersections are confined to their intended endpoints. -/
theorem three_arc_boundary {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (r : G.Walk c a)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hpq : ∀ x ∈ p.support, x ∈ q.support → x = b)
    (hqr : ∀ x ∈ q.support, x ∈ r.support → x = c)
    (hrp : ∀ x ∈ r.support, x ∈ p.support → x = a)
    (hlen : 3 ≤ p.length + q.length + r.length) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = p.length + q.length + r.length := by
  have hdPQ : p.support.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro x hxp hxq
    have hxb := hpq x hxp (List.mem_of_mem_tail hxq)
    exact boundaryPath_start_notMem_tail q hq (hxb ▸ hxq)
  have hpq' : (p.append q).IsPath :=
    (SimpleGraph.Walk.isPath_append p q).2 ⟨hp, hq.tail, hdPQ⟩
  have hdPR : p.support.tail.Disjoint r.support.tail := by
    rw [List.disjoint_left]
    intro x hxp hxr
    have hxa := hrp x (List.mem_of_mem_tail hxr) (List.mem_of_mem_tail hxp)
    exact boundaryPath_start_notMem_tail p hp (hxa ▸ hxp)
  have hdQR : q.support.tail.Disjoint r.support.tail := by
    rw [List.disjoint_left]
    intro x hxq hxr
    have hxc := hqr x (List.mem_of_mem_tail hxq) (List.mem_of_mem_tail hxr)
    exact boundaryPath_start_notMem_tail r hr (hxc ▸ hxr)
  have hd : (p.append q).support.tail.Disjoint r.support.tail := by
    rw [SimpleGraph.Walk.tail_support_append, List.disjoint_append_left]
    exact ⟨hdPR, hdQR⟩
  have hlong : 1 < (p.append q).length ∨ 1 < r.length := by
    rw [SimpleGraph.Walk.length_append]
    omega
  exact ⟨(p.append q).append r, hpq'.isCycle_append hr hd hlong, by simp⟩

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
