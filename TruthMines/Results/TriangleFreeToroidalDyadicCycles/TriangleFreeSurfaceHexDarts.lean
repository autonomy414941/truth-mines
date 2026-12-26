module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHexFix

/-!
# Hexagonal coordinate charts from darts

Represent lattice points by phases of the hexagonal dart action. If two
representatives have a common tail, their phase difference shows that they
have the same color and differ by a period.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

namespace HexMotionGenerators

variable {Γ : Type*} [Group Γ] (M : HexMotionGenerators Γ)

def vertexShift (j : Fin 3) : ℤ × ℤ := if j = 0 then 0 else if j = 1 then (0, 1) else (-1, 1)

theorem vertex_pow_motion (j : Fin 3) :
    M.n ^ (j.val : ℕ) = M.motion (vertexShift j) (4 * j.val) := by
  fin_cases j
  · simp [vertexShift]
  · change M.n ^ (1 : ℕ) = M.motion (0, 1) 4
    rw [pow_one]
    exact M.vertex_motion
  · exact M.vertex_square_motion.trans (M.motion_mod (-1, 1) 8).symm

end HexMotionGenerators

structure HexDartChart {V : Type*} (G : SimpleGraph V) where
  action : HexFreeDartAction G.Dart
  anchor : G.Dart
  reverse_eq (d : G.Dart) : action.s d = d.symm
  tail_step (d : G.Dart) : ((action.s * action.r) d).fst = d.fst
  tail_orbit (d e : G.Dart) : d.fst = e.fst →
    ∃ j : Fin 3, (((action.s * action.r) ^ j.val) : Equiv.Perm G.Dart) d = e

namespace HexDartChart

variable {V : Type*} {G : SimpleGraph V} (C : HexDartChart G)

abbrev model := C.action.toHexMotionGenerators

def phase (c : Bool) : ℕ := if c then 5 else 0

def frame (p : HexPoint) : Equiv.Perm G.Dart := C.model.motion p.xy (phase p.color)

def dartAt (p : HexPoint) : G.Dart := (C.frame p)⁻¹ C.anchor

def point (p : HexPoint) : V := (C.dartAt p).fst

def periods : Set (ℤ × ℤ) := {z | C.model.shift z C.anchor = C.anchor}

private theorem fixed_between {D : Type*} (f g : Equiv.Perm D) (d : D) :
    f⁻¹ d = g⁻¹ d ↔ (g * f⁻¹) d = d := by
  constructor
  · intro h
    simp [Equiv.Perm.mul_apply, h]
  · intro h
    apply g.injective
    simpa [Equiv.Perm.mul_apply] using h

private theorem phase_zero_iff (c d : Bool) (j : Fin 3) :
    (phase c + 4 * j.val + (6 - phase d)) % 6 = 0 ↔ c = d ∧ j = 0 := by
  cases c <;> cases d <;> fin_cases j <;> decide

theorem same_point_dart_eq {p q : HexPoint} (h : C.point p = C.point q) :
    p.color = q.color ∧ C.dartAt p = C.dartAt q := by
  let M := C.model
  obtain ⟨j, hj⟩ := C.tail_orbit (C.dartAt q) (C.dartAt p) h.symm
  have hfix : (C.frame p * M.n ^ j.val * (C.frame q)⁻¹) C.anchor = C.anchor := by
    change C.frame p ((M.n ^ j.val) (C.dartAt q)) = C.anchor
    rw [hj]
    simp [dartAt]
  let k := phase p.color + 4 * j.val + (6 - phase q.color)
  have hform : ∃ v, C.frame p * M.n ^ j.val * (C.frame q)⁻¹ = M.motion v k := by
    have hle : phase q.color ≤ 6 := by cases q.color <;> decide
    change ∃ v, M.motion p.xy (phase p.color) * M.n ^ j.val *
      (M.motion q.xy (phase q.color))⁻¹ = M.motion v k
    rw [M.vertex_pow_motion j, M.motion_inv q.xy (phase q.color) hle, M.motion_mul, M.motion_mul]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hform
  rw [hv, M.motion_mod] at hfix
  have hz : k % 6 = 0 := by
    by_contra hh
    exact (C.action.motion_free_of_phase v (k % 6) (by omega) (Nat.mod_lt _ (by decide)) C.anchor)
      hfix
  obtain ⟨hc, h0⟩ := (phase_zero_iff p.color q.color j).1 hz
  exact ⟨hc, by simpa [h0] using hj.symm⟩

private theorem frame_diff {p q : HexPoint} (hc : p.color = q.color) :
    C.frame q * (C.frame p)⁻¹ = C.model.shift (q.xy - p.xy) := by
  change C.model.motion q.xy (phase q.color) * (C.model.motion p.xy (phase p.color))⁻¹ = _
  rw [hc]
  calc
    _ = C.model.shift q.xy * (C.model.shift p.xy)⁻¹ := by
      dsimp [HexMotionGenerators.motion]
      group
    _ = _ := by rw [sub_eq_add_neg, C.model.shift_add, C.model.shift_neg]

theorem point_eq_iff {p q : HexPoint} : C.point p = C.point q ↔
    p.color = q.color ∧ q.xy - p.xy ∈ C.periods := by
  constructor
  · intro h
    obtain ⟨hc, hd⟩ := C.same_point_dart_eq h
    refine ⟨hc, ?_⟩
    have he := (fixed_between (C.frame p) (C.frame q) C.anchor).1 hd
    rwa [C.frame_diff hc] at he
  · rintro ⟨hc, hr⟩
    change C.model.shift (q.xy - p.xy) C.anchor = C.anchor at hr
    rw [← C.frame_diff hc] at hr
    exact congrArg (fun d : G.Dart => d.fst) ((fixed_between (C.frame p) (C.frame q) C.anchor).2 hr)

end HexDartChart
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
