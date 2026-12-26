module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHexDarts

/-!
# Local injectivity of the hexagonal dart chart

The three edges from a model A vertex are the three cyclically ordered
darts from its chart image. They give the honeycomb adjacency and show that
no period of norm one is possible in a simple graph.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

def hexNeighborOffset (j : Fin 3) : ℤ × ℤ := if j = 0 then (1, 0) else if j = 1 then (0, 1) else 0

def headTurn (j : Fin 3) : ℕ := if j = 2 then 0 else j.val + 1

namespace HexMotionGenerators

variable {Γ : Type*} [Group Γ] (M : HexMotionGenerators Γ)

theorem neighbor_motion (j : Fin 3) :
    M.n ^ j.val * M.s = M.motion (hexNeighborOffset j) 5 * M.n ^ headTurn j := by
  fin_cases j
  · change M.n ^ (0 : ℕ) * M.s = M.motion (1, 0) 5 * M.n ^ (1 : ℕ)
    rw [pow_zero, one_mul, pow_one, M.reverse_motion, M.vertex_motion, M.motion_mul,
      M.motion_mod _ 9]
    rfl
  · change M.n ^ (1 : ℕ) * M.s = M.motion (0, 1) 5 * M.n ^ (2 : ℕ)
    rw [pow_one, M.vertex_square_motion, M.vertex_motion, M.reverse_motion, M.motion_mul, M.motion_mul]
    rfl
  · change M.n ^ (2 : ℕ) * M.s = M.motion 0 5 * M.n ^ (0 : ℕ)
    rw [pow_zero, mul_one, M.vertex_square_motion, M.reverse_motion, M.motion_mul]
    rfl

end HexMotionGenerators

namespace HexDartChart

variable {V : Type*} {G : SimpleGraph V} (C : HexDartChart G)

theorem tail_pow (k : ℕ) (d : G.Dart) : ((C.model.n ^ k) d).fst = d.fst := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, C.tail_step, ih]

theorem tail_inv_pow (k : ℕ) (d : G.Dart) : ((C.model.n ^ k)⁻¹ d).fst = d.fst := by
  have h := C.tail_pow k ((C.model.n ^ k)⁻¹ d)
  simpa using h.symm

def neighborDart (z : ℤ × ℤ) (j : Fin 3) : G.Dart :=
  (C.model.n ^ j.val)⁻¹ (C.dartAt ⟨false, z⟩)

theorem neighbor_tail (z : ℤ × ℤ) (j : Fin 3) :
    (C.neighborDart z j).fst = C.point ⟨false, z⟩ := C.tail_inv_pow _ _

theorem neighbor_head (z : ℤ × ℤ) (j : Fin 3) :
    (C.neighborDart z j).snd = C.point ⟨true, z + hexNeighborOffset j⟩ := by
  let M := C.model
  have hs : M.s⁻¹ = M.s := by
    calc
      M.s⁻¹ = M.s⁻¹ * M.s ^ (2 : ℕ) := by rw [M.hs, mul_one]
      _ = _ := by group
  have ha : C.frame ⟨false, z⟩ = M.shift z := M.motion_phase_zero z
  have hb : C.frame ⟨true, z + hexNeighborOffset j⟩ = M.shift z * M.motion (hexNeighborOffset j) 5 := by
    change M.shift (z + hexNeighborOffset j) * M.r ^ (5 : ℕ) = _
    rw [M.shift_add, mul_assoc]
    rfl
  have hfg : C.frame ⟨false, z⟩ * M.n ^ j.val * M.s =
      C.frame ⟨true, z + hexNeighborOffset j⟩ * M.n ^ headTurn j := by
    rw [ha, hb, mul_assoc, M.neighbor_motion, ← mul_assoc]
  have h := congrArg (fun f : Equiv.Perm G.Dart => (f⁻¹ C.anchor).fst) hfg
  simp only [mul_inv_rev, Equiv.Perm.mul_apply, hs] at h
  change (M.s (C.neighborDart z j)).fst =
    ((M.n ^ headTurn j)⁻¹ (C.dartAt ⟨true, z + hexNeighborOffset j⟩)).fst at h
  rw [C.reverse_eq, C.tail_inv_pow] at h
  exact h

private theorem neighborDart_ne (z : ℤ × ℤ) {i j : Fin 3} (hij : i.val < j.val) :
    C.neighborDart z i ≠ C.neighborDart z j := by
  let M := C.model
  let d := C.dartAt ⟨false, z⟩
  intro h
  have hrot : M.n ^ j.val * (M.n ^ i.val)⁻¹ = M.n ^ (j.val - i.val) := by
    have hsum : M.n ^ j.val = M.n ^ (j.val - i.val) * M.n ^ i.val := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsum]
    group
  have he : (M.n ^ (j.val - i.val)) d = d := by
    rw [← hrot, Equiv.Perm.mul_apply]
    change (M.n ^ j.val) (C.neighborDart z i) = d
    rw [h]
    simp [neighborDart, d, M]
  exact (C.action.vertex_free (j.val - i.val) (by omega) (by have := j.isLt; omega) d) he

theorem neighbor_head_injective (z : ℤ × ℤ) :
    Function.Injective (fun j => (C.neighborDart z j).snd) := by
  intro i j h
  have he : C.neighborDart z i = C.neighborDart z j := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext ((C.neighbor_tail z i).trans (C.neighbor_tail z j).symm) h
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact False.elim (C.neighborDart_ne z hij he)
  · exact Fin.ext hij
  · exact False.elim (C.neighborDart_ne z hij he.symm)

theorem chart_adj (p q : HexPoint) (h : HexAdjacent p q) : G.Adj (C.point p) (C.point q) := by
  have step : ∀ p q : HexPoint, p.color = false → q.color = true → HexOffset (q.xy - p.xy) →
      G.Adj (C.point p) (C.point q) := by
    intro p q hp hq hOff
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, q.xy - p.xy = hexNeighborOffset j := by
      rcases hOff with h0 | h1 | h2
      · exact ⟨2, h0⟩
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
    have hx : p.xy + hexNeighborOffset j = q.xy := by rw [← hj, add_comm, sub_add_cancel]
    have hpt : (⟨false, p.xy⟩ : HexPoint) = p := HexPoint.ext hp.symm rfl
    have hqt : (⟨true, p.xy + hexNeighborOffset j⟩ : HexPoint) = q := HexPoint.ext hq.symm hx
    simpa only [C.neighbor_tail, C.neighbor_head, hpt, hqt] using (C.neighborDart p.xy j).adj
  rcases h with ⟨hp, hq, hv⟩ | ⟨hq, hp, hv⟩
  · exact step p q hp hq hv
  · exact (step q p hq hp hv).symm

def toProjection : HexProjection G where
  point := C.point
  periods := C.periods
  point_eq_iff _ _ := C.point_eq_iff
  adj := C.chart_adj

private theorem natAbs_small (x : ℤ) (h : x.natAbs ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  cases x with
  | ofNat k =>
    change k ≤ 1 at h
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> decide
  | negSucc k =>
    change k + 1 ≤ 1 at h
    have hk : k = 0 := by omega
    subst k
    decide

private theorem short_difference (p : ℤ × ℤ) (hne : p ≠ 0) (h : hexNorm p ≤ 1) :
    ∃ i j : Fin 3, i ≠ j ∧ p = hexNeighborOffset j - hexNeighborOffset i := by
  obtain ⟨x, y⟩ := p
  have hx : x.natAbs ≤ 1 := le_trans (le_max_left _ _) h
  have hy : y.natAbs ≤ 1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h
  rcases natAbs_small x hx with hX | hX | hX <;>
    rcases natAbs_small y hy with hY | hY | hY <;> subst x <;> subst y
  · exact False.elim ((by decide : ¬ hexNorm (-1, -1) ≤ 1) h)
  · exact ⟨0, 2, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide⟩
  · exact False.elim (hne rfl)
  · exact ⟨2, 1, by decide, by decide⟩
  · exact ⟨1, 0, by decide, by decide⟩
  · exact ⟨2, 0, by decide, by decide⟩
  · exact False.elim ((by decide : ¬ hexNorm (1, 1) ≤ 1) h)

theorem no_unit_period (p : ℤ × ℤ) (hp : p ∈ C.periods) (hne : p ≠ 0) : 2 ≤ hexNorm p := by
  by_contra hn
  obtain ⟨i, j, hne', hd⟩ := short_difference p hne (by omega)
  have hpt : C.point ⟨true, hexNeighborOffset i⟩ = C.point ⟨true, hexNeighborOffset j⟩ :=
    C.point_eq_iff.2 ⟨rfl, hd ▸ hp⟩
  have he : (C.neighborDart 0 i).snd = (C.neighborDart 0 j).snd := by
    simpa only [C.neighbor_head, zero_add] using hpt
  exact hne' (C.neighbor_head_injective 0 he)

include C in
theorem has_short_dyadic_cycle : HasShortDyadicCycle G :=
  hex_projection_has_short_dyadic C.toProjection C.no_unit_period

end HexDartChart
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
