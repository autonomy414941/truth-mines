module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurface

/-!
# Boundary cycles and the small face receivers

The outer arcs of a three-face corner are joined as paths, with a checked
disjointness interface. In a 5/6/11 corner the three lengths are 3, 4 and 9,
so an 11-face cannot receive a large transfer from a lone adjacent pentagon
once that corner has been extracted from the rotation system.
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

/-- The perimeter of the union of the three faces at a 5/6/11 corner has
length 16, not 18: each of the three spokes has been counted twice. -/
theorem eleven_pentagon_hexagon_corner_forces_C16
    {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (r : G.Walk c a)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hpq : ∀ x ∈ p.support, x ∈ q.support → x = b)
    (hqr : ∀ x ∈ q.support, x ∈ r.support → x = c)
    (hrp : ∀ x ∈ r.support, x ∈ p.support → x = a)
    (hpLen : p.length = 3) (hqLen : q.length = 4) (hrLen : r.length = 9) :
    HasCycleLength G 16 := by
  obtain ⟨w, hw, hlen⟩ := three_arc_boundary p q r hp hq hr hpq hqr hrp (by omega)
  exact ⟨a, w, hw, by omega⟩

/-- Receiver arithmetic in doubled units once a four-unit transfer to a face of
length eleven has been excluded by the corner cycle. -/
theorem eleven_face_charge_strict (direct indirect : ℕ)
    (hslots : 2 * direct + indirect ≤ 11) :
    (24 : ℤ) - 4 * 11 + 2 * (direct : ℤ) + (indirect : ℤ) < 0 := by
  omega

theorem seven_face_charge_nonpositive (direct : ℕ) (h : direct ≤ 2) :
    (24 : ℤ) - 4 * 7 + 2 * (direct : ℤ) ≤ 0 := by
  omega

theorem nine_face_charge_strict (direct : ℕ) (h : direct ≤ 4) :
    (24 : ℤ) - 4 * 9 + 2 * (direct : ℤ) < 0 := by
  omega

theorem ten_face_charge_strict (direct indirect : ℕ) (hd : direct ≤ 1)
    (hslots : 2 * direct + indirect ≤ 10) :
    (24 : ℤ) - 4 * 10 + 4 * (direct : ℤ) + (indirect : ℤ) < 0 := by
  omega

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
