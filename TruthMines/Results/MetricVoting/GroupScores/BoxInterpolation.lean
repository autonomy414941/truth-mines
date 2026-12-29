module

public import TruthMines.Results.MetricVoting.GroupScores.Variations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation for one summand in a partition box

First freeze the weight and apply the one-dimensional majorants. The cost
of replacing the frozen weight by the actual weights at the grid points
is bounded using the range of its coefficient.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open scoped Classical

theorem Tables.primitive_net {m : Mesh} {f : Tables} {X : ℝ → ℝ}
    (hJ : m.Primitive f.J (fun a => -f.A a)) (hQ : m.Primitive f.Q X) (k : ℝ) :
    m.Primitive (f.net k) (fun x => f.A x - k*X x) := by
  intro x y h
  simp only [Tables.net,hJ _ _ h,hQ _ _ h]
  ring

structure Density (f : Tables) (X : ℝ → ℝ) : Prop where
  mono : Monotone X
  net : ∀ w, 0 ≤ w → w ≤ cap → Monotone (fun x => f.A x - w * X x)

namespace Majorants

variable (b : Majorants) (f : Tables)

def coeff (a : Slot) : ℝ :=
  f.A a.q - f.Q a.q + f.L - f.T a.z - f.Q a.z - b.R a.y

variable {b f} {X : ℝ → ℝ} {a : Slot} {E : Mean} {v : Shift → Slot}

private theorem Tests.range (hb : b.Tests f X) (ha : a.valid) (hv : a.Draw b.m E v)
    (lead : Prop) (hn : ¬lead → a.z = 1) (t u r : Shift) :
    b.coeff f (v u) - b.coeff f (v r) ≤ b.fee f lead (v t) := by
  have hqy : a.q ≤ a.y := le_add_of_nonneg_right ha.l0
  have hy0 := ha.q0.trans hqy
  have hy1 := ha.yz.trans ha.z1
  have hq := hv.bottom.edge ha.q0 (hqy.trans hy1)
  have hz := hv.top.edge (hy0.trans ha.yz) ha.z1
  have hy := hv.last.edge hy0 hy1
  have hA := (hq t u).difference (fun q => f.A q - f.Q q) (hq t r) (hq u r)
  unfold fee coeff
  split
  · have hT := (hz t r).difference (fun z => f.T z + f.Q z) (hz t u) (hz r u)
    have hR := hb.concave.difference (hq t t) (hz t t)
      (le_add_of_nonneg_right (hv.legal t).l0) (hv.legal t).yz (hy t r) (hy t u) (hy r u)
    linarith only [hA,hT,hR]
  next h =>
    have he (k) : (v k).z = 1 := by
      have hh := hv.top.atShift k
      rw [hn h] at hh
      exact hh.eq b.m.one
    rw [he u, he r]
    linarith only [hA,(hy t r).difference b.R (hy t u) (hy r u)]

private theorem Tests.frozen (hb : b.Tests f X) (hd : Density f X) (ha : a.valid)
    (hv : a.Draw b.m E v) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ b.K) :
    f.correction b.K w a.q a.z a.p a.l ≤ E.avg (fun t => b.modified f w (v t)) := by
  have hy0 : 0 ≤ a.y := add_nonneg ha.q0 ha.l0
  have hy1 := ha.yz.trans ha.z1
  have hx0 : 0 ≤ a.x+a.l := add_nonneg (ha.q0.trans (le_max_left _ _)) ha.l0
  have hx1 : a.x+a.l ≤ 1 := by
    rw [Slot.x, ← max_add_add_right]
    exact max_le hy1 ha.e1
  have hz := hv.top.convex (Tables.primitive_net hb.J hb.Q w) (hd.net w hw (hw'.trans hb.hi))
  have hx := hv.left.convex (Tables.primitive_net hb.J hb.Q b.K) (hd.net b.K hb.lo hb.hi)
  have hq := hv.bottom.convex hb.Q hd.mono
  have hy := hv.last.lift hy0 hy1 hb.Q.neg hb.R
  have hu := hv.right.lift hx0 hx1 (hb.J.add_mul b.K hb.Q) hb.U
  have hqr := mul_le_mul_of_nonneg_left (add_le_add hq hy) (sub_nonneg.mpr hw')
  simp only [modified, E.add, E.sub, E.mulLeft, E.const, hv.bottom.linear hb.A,
    hv.top.linear hb.T]
  rw [Tables.correction, inc]
  rw [Tables.net] at hz
  rw [show max a.q a.p = a.x from rfl, Tables.net, show a.q+a.l = a.y from rfl]
  linarith only [hz,hx,hu,hqr]

theorem Tests.estimate (hb : b.Tests f X) (hd : Density f X) (ha : a.valid)
    (hv : a.Draw b.m E v) (lead : Prop) (hn : ¬lead → a.z = 1)
    (w L : ℝ) (hw : 0 ≤ w) (hw' : w ≤ b.K) (W : Shift → ℝ)
    (hmean : E.avg W = w) (hL : ∀ t u, W t - W u ≤ L) :
    f.correction b.K w a.q a.z a.p a.l ≤
      E.avg (fun t => b.corrected f lead (W t) L (v t)) := by
  have hc := E.gruss W (fun t => b.coeff f (v t)) (fun t => b.fee f lead (v t)) L hL
    (hb.range ha hv lead hn)
  have he (t : Shift) : b.modified f w (v t) =
      b.modified f (W t) (v t) + w * b.coeff f (v t) - W t * b.coeff f (v t) := by
    unfold modified coeff Tables.net
    ring
  rw [hmean] at hc
  refine (hb.frozen hd ha hv hw hw').trans ?_
  rw [E.congr he, E.sub, E.add, E.mulLeft]
  unfold corrected
  rw [E.add, E.div, E.mulLeft]
  linarith only [hc]

end Majorants
end TruthMines.MetricVoting.GroupScores
