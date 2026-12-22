module

public import TruthMines.MetricVoting.GroupScores.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding one term of the partition estimate

Use the residual start `p`, end `e`, node `c = p-q` and full end `d`.
Every argument of a piecewise function in (12) is a difference of these
nodes and zero, or one minus such a difference. The reflection used for
the suffix of the order also preserves all the required differences.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

structure Slot where
  q : ℝ
  z : ℝ
  p : ℝ
  l : ℝ

namespace Slot

variable (a : Slot)

def size := a.l + (1 - a.z)
def e := a.p + a.l
def c := a.p - a.q
def d := a.e + (1-a.z)
def y := a.q + a.l
def x := max a.q a.p
structure valid : Prop where
  q0 : 0 ≤ a.q
  p0 : 0 ≤ a.p
  l0 : 0 ≤ a.l
  yz : a.y ≤ a.z
  z1 : a.z ≤ 1
  e1 : a.e ≤ 1

def nodes : Finset ℝ := {0, a.p, a.c, a.e, a.d}

def round (D : ℝ → ℝ) : Slot :=
  ⟨D a.p - D a.c, 1 - (D a.d - D a.e), D a.p, D a.e - D a.p⟩

structure Draw (m : Mesh) (E : Mean) (v : Shift → Slot) : Prop where
  legal : ∀ t, (v t).valid
  size : m.Rounded E a.size (fun t => (v t).size)
  bottom : m.Rounded E a.q (fun t => (v t).q)
  top : m.Rounded E a.z (fun t => (v t).z)
  last : m.Rounded E a.y (fun t => (v t).y)
  left : m.Rounded E a.x (fun t => (v t).x)
  right : m.Rounded E (a.x+a.l) (fun t => (v t).x+(v t).l)

variable {a} {m : Mesh} {E : Mean}

theorem round_draw (h : a.valid) (D : Shift → ℝ → ℝ)
    (h0 : ∀ t, D t 0 = 0)
    (hD : ∀ i ∈ a.nodes, ∀ j ∈ a.nodes,
      m.Rounded E (i-j) (fun t => D t i - D t j)) :
    a.Draw m E (fun t => a.round (D t)) := by
  obtain ⟨hq,hp,hl,hy,hz,he⟩ := h
  have n0 : 0 ∈ a.nodes := by simp [nodes]
  have np : a.p ∈ a.nodes := by simp [nodes]
  have nc : a.c ∈ a.nodes := by simp [nodes]
  have ne : a.e ∈ a.nodes := by simp [nodes]
  have nd : a.d ∈ a.nodes := by simp [nodes]
  have rp : m.Rounded E a.p (fun t => D t a.p) := by
    simpa only [h0, sub_zero] using hD _ np _ n0
  have re : m.Rounded E a.e (fun t => D t a.e) := by
    simpa only [h0, sub_zero] using hD _ ne _ n0
  have rc : m.Rounded E a.c (fun t => D t a.c) := by
    simpa only [h0, sub_zero] using hD _ nc _ n0
  have rq : m.Rounded E a.q (fun t => D t a.p - D t a.c) := by
    simpa only [show a.p - a.c = a.q by unfold c; ring] using hD _ np _ nc
  have rt : m.Rounded E (1-a.z) (fun t => D t a.d - D t a.e) := by
    simpa only [d, add_sub_cancel_left] using hD _ nd _ ne
  have ry : m.Rounded E a.y (fun t => D t a.e - D t a.c) := by
    simpa only [show a.e - a.c = a.y by unfold e c y; ring] using hD _ ne _ nc
  have ry' (t) : (a.round (D t)).y = D t a.e - D t a.c := by
    unfold y round
    dsimp
    ring
  have rl : m.Rounded E a.l (fun t => D t a.e - D t a.p) := by
    simpa only [e, add_sub_cancel_left] using hD _ ne _ np
  have rsize : m.Rounded E a.size (fun t => D t a.d - D t a.p) := by
    simpa only [show a.d - a.p = a.size by unfold d e size; ring] using hD _ nd _ np
  have rz : m.Rounded E a.z (fun t => 1 - (D t a.d - D t a.e)) := by
    refine ⟨fun t => ?_, by rw [E.sub, E.const, rt.mean, sub_sub_cancel]⟩
    simpa only [sub_sub_cancel] using (rt.atShift t).compl
  have ends : m.Rounded E a.x (fun t => (a.round (D t)).x) ∧
      m.Rounded E (a.x+a.l) (fun t => (a.round (D t)).x+(a.round (D t)).l) := by
    rcases le_total a.q a.p with ha|ha
    · have hmax (t) : (a.round (D t)).x = D t a.p := by
        exact max_eq_right (sub_le_self _ ((rc.atShift t).lower m.zero (sub_nonneg.mpr ha)))
      simp only [hmax, show a.x = a.p from max_eq_right ha]
      exact ⟨rp, by simpa only [round, e, add_sub_cancel] using re⟩
    · have hmax (t) : (a.round (D t)).x = (a.round (D t)).q := by
        apply max_eq_left
        change D t a.p ≤ D t a.p - D t a.c
        linarith only [(rc.atShift t).upper m.zero (sub_nonpos.mpr ha)]
      simp only [hmax, show a.x = a.q from max_eq_left ha]
      exact ⟨rq, by change m.Rounded E a.y (fun t => (a.round (D t)).y)
                    simp only [ry']; exact ry⟩
  refine ⟨?_, ?_, rq, rz, ?_, ends.1, ends.2⟩
  · intro t
    refine ⟨(rq.atShift t).lower m.zero hq, (rp.atShift t).lower m.zero hp,
      (rl.atShift t).lower m.zero hl, ?_, (rz.atShift t).upper m.one hz, ?_⟩
    · have hs : a.d - a.c ≤ 1 := by unfold d c e; unfold y at hy; linarith
      rw [ry']
      change D t a.e - D t a.c ≤ 1 - (D t a.d - D t a.e)
      linarith only [((hD _ nd _ nc).atShift t).upper m.one hs]
    · change D t a.p + (D t a.e - D t a.p) ≤ 1
      linarith only [(re.atShift t).upper m.one he]
  · have hs (t) : (a.round (D t)).size = D t a.d - D t a.p := by
      simp only [size, round]
      ring
    simp only [hs]
    exact rsize
  · simp only [ry']
    exact ry

end Slot
end TruthMines.MetricVoting.GroupScores
