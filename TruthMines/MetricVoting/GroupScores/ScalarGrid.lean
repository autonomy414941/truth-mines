module

public import TruthMines.MetricVoting.GroupScores.Certificate
public import TruthMines.MetricVoting.GroupScores.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common grid for packed scores

For a point `(q,b,z)` we round just `q`, `b` and `b-z`. Thus all quantities
entering the polar forms, including `q+z-b`, are differences of two nodes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

structure Point where
  q : ℝ
  b : ℝ
  z : ℝ

namespace Point

def y (p : Point) := p.q + p.z - p.b
def s (p : Point) := 1 - p.b

def Legal (p : Point) : Prop := 0 ≤ p.q ∧ p.q ≤ p.b ∧ p.b ≤ p.z ∧ p.z ≤ 1

structure Pair (m : Mesh) (a b : Point) : Prop where
  fst : a.Legal
  snd : b.Legal
  bottom : m.Edge a.q b.q
  outside : m.Edge a.b b.b
  top : m.Edge a.z b.z
  endpt : m.Edge a.y b.y

structure Draw (m : Mesh) (E : Mean) (p : Point) (v : Shift → Point) : Prop where
  legal : ∀ t, (v t).Legal
  bottom : m.Rounded E p.q (fun t => (v t).q)
  outside : m.Rounded E p.b (fun t => (v t).b)
  top : m.Rounded E p.z (fun t => (v t).z)
  endpt : m.Rounded E p.y (fun t => (v t).y)

variable {m : Mesh} {p : Point} {E : Mean} {v : Shift → Point}

theorem Draw.size (h : Draw m E p v) : m.Rounded E p.s (fun t => (v t).s) :=
  ⟨fun t => (h.outside.atShift t).compl, by
    unfold s
    rw [E.sub, E.const, h.outside.mean]⟩

theorem Draw.pair (h : Draw m E p v) (hp : p.Legal) (t u : Shift) :
    Pair m (v t) (v u) := by
  obtain ⟨hq,hb,hz,h1⟩ := hp
  refine ⟨h.legal t, h.legal u, h.bottom.edge hq (hb.trans (hz.trans h1)) t u,
    h.outside.edge (hq.trans hb) (hz.trans h1) t u,
    h.top.edge (hq.trans (hb.trans hz)) h1 t u, h.endpt.edge ?_ ?_ t u⟩ <;>
    unfold y <;> linarith

theorem draw (m : Mesh) (hp : p.Legal) : ∃ E v, Draw m E p v := by
  obtain ⟨E,h⟩ := m.shifts {p.q, p.b, p.b-p.z, 0}
  have hq := h p.q (by simp)
  have hb := h p.b (by simp)
  have hz := h (p.b-p.z) (by simp)
  have h0 := h 0 (by simp)
  let v (t : Shift) : Point :=
    ⟨m.rnd p.q t, m.rnd p.b t, m.rnd p.b t - m.rnd (p.b-p.z) t⟩
  have rq : m.Rounded E p.q (fun t => (v t).q) := by
    simpa only [sub_zero, m.rnd_zero, v] using m.round_sub E hq h0
  have rb : m.Rounded E p.b (fun t => (v t).b) := by
    simpa only [sub_zero, m.rnd_zero, v] using m.round_sub E hb h0
  have rz : m.Rounded E p.z (fun t => (v t).z) := by
    simpa only [sub_sub_cancel, v] using m.round_sub E hb hz
  refine ⟨E,v,?_,rq,rb,rz,?_⟩
  · intro t
    obtain ⟨hq0,hqb,hbz,hz1⟩ := hp
    have H := (m.near_diff p.q p.b t).upper m.zero (sub_nonpos.mpr hqb)
    have G := (m.round_sub E hz h0).atShift t
    rw [sub_zero, m.rnd_zero, sub_zero] at G
    refine ⟨(rq.atShift t).lower m.zero hq0, sub_nonpos.mp H, ?_,
      (rz.atShift t).upper m.one hz1⟩
    dsimp only [v]
    linarith only [G.upper m.zero (sub_nonpos.mpr hbz)]
  · have hy : p.y = p.q - (p.b-p.z) := by unfold y; ring
    have hv (t) : (v t).y = m.rnd p.q t - m.rnd (p.b-p.z) t := by
      simp only [v, y]
      ring
    simp only [hy,hv]
    exact m.round_sub E hq hz

end Point

/-- All the local interpolation facts used for the scalar tests. The
auxiliary table `H` is the linear interpolant of the positive part. -/
structure Pieces (f : Tables) (m : Mesh) (X H : ℝ → ℝ) : Prop where
  quarter : m.knot (1/4)
  A : m.LinearOn f.A
  W : m.LinearOn f.W
  T : m.LinearOn f.T
  e : m.LinearOn f.e
  d : m.LinearOn f.d
  c : m.LinearOn f.c
  t : m.LinearOn f.t
  h : m.LinearOn f.h
  pos : m.LinearOn H
  major : ∀ a, 0 ≤ a → a ≤ 1 → m.knot a → H a = max (f.A a) 0
  Q : m.Primitive f.Q X
  J : m.Primitive f.J (fun a => -f.A a)

namespace Tables

open Mesh

def packedMix (f : Tables) (X : ℝ → ℝ) (a b : Point) : ℝ :=
  (f.A a.q + f.A b.q)/2 + f.L - (f.T a.z + f.T b.z)/2 -
    polar f.Q X a.z b.z + polar f.Q X a.y b.y - polar f.Q X a.q b.q

def areaMix (f : Tables) (a b : Point) : ℝ :=
  polar f.J (fun x => -f.A x) a.q b.q - polar f.J (fun x => -f.A x) a.y b.y +
    polar f.J (fun x => -f.A x) a.z b.z - f.J 1

variable {f : Tables} {m : Mesh} {X H : ℝ → ℝ} {E : Mean} {p : Point} {v : Shift → Point}

theorem packed_avg (hf : Pieces f m X H) (hv : Point.Draw m E p v) :
    E.avg (fun u => E.avg (fun t => f.packedMix X (v u) (v t))) = f.packed p.q p.b p.z := by
  simp only [packedMix, E.add, E.sub, E.div, E.const, hv.bottom.linear hf.A,
    hv.top.linear hf.T, hv.bottom.polar hf.Q, hv.top.polar hf.Q, hv.endpt.polar hf.Q]
  unfold packed Point.y
  ring

theorem area_avg (hf : Pieces f m X H) (hv : Point.Draw m E p v) :
    E.avg (fun u => E.avg (fun t => f.areaMix (v u) (v t))) =
      f.J p.q - f.J p.y + f.J p.z - f.J 1 := by
  simp only [areaMix, E.add, E.sub, E.const, hv.bottom.polar hf.J, hv.top.polar hf.J,
    hv.endpt.polar hf.J]

end Tables
end TruthMines.MetricVoting.GroupScores
