module

public import TruthMines.MetricVoting.GroupScores.Shape
public import TruthMines.MetricVoting.GroupScores.QuadraticTests
public import TruthMines.MetricVoting.GroupScores.CubicTests
public import TruthMines.MetricVoting.GroupScores.PartitionGrid
import Mathlib.Tactic.Linarith

/-!
# From a grid certificate to the analytic hypotheses

The scalar table uses mesh `m`, and `M` is the finest mesh in the tree of
partition boxes. `X` is the density of `Q` and `H` interpolates the positive
part of `A`. Given the interpolation conventions, all the remaining tests
refer to grid entries. No assumption involves rankings or a lottery.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores.Tables

structure GridChecks (f : Tables) (m M : Mesh) (X H : ℝ → ℝ) : Prop where
  pieces : Pieces f m X H
  density : m.LinearOn X
  fine : M.LinearOn f.h
  ends : Ends f m X
  shape : Shape f m X
  pairs : f.QuadraticTests m X H
  triples : f.CubicTests m X
  boxes : f.BoxTests M X

variable {f : Tables} {m M : Mesh} {X H : ℝ → ℝ}

theorem GridChecks.checks (g : f.GridChecks m M X H) : f.Checks := by
  have p := g.pieces
  have h := g.shape
  have e := g.ends
  have hd := h.monotone p e g.density
  have hm := p.h.monotone e.h h.h
  have hs (x : ℝ) (hx : x ≤ 1) : f.A x - cap*X x ≤ 0 := (hd.net cap cap_pos.le le_rfl hx).trans h.sign
  refine ⟨p.A.continuous,p.T.continuous,p.Q.continuous g.density,
    p.A.monotone e.A h.A,p.T.monotone e.T h.T,h.T0,h.T1,h.Q0,
    p.Q.increasing g.density hd.mono,?_,?_,?_⟩
  · intro x t _ ht hx
    have hu := hs x (by linarith)
    unfold cap at hu
    have he := (p.Q.rectangles g.density hd.mono (le_add_of_nonneg_right (a := x) ht)).1
    unfold inc
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos ht hu]
  · refine ⟨h.D0,h.D1,h.W0,p.W.monotone e.W h.W,
      fun x hx hx' => (h.adjust p x hx hx').1,fun x hx hx' => (h.adjust p x hx hx').2,
      fun x y _ hxy _ => h.slope p e x y hxy,h.multipliers p,?_,g.pairs.estimateTwo p⟩
    intro q b hq hb hb'
    exact g.pairs.estimateOne p h.D0 q b hq hb hb'
      (h.multipliers p b (hq.trans hb) hb').2.2.2.1
  · refine ⟨h.J0,fun K hK hK' => (primitive_net p.J p.Q K).increasing
      (p.A.sub_mul K g.density) (hd.net K hK hK'),?_,h.h0,hm,h.h_le,g.triples.estimate p,h.prefix p hd,
      BoxTests.boxes g.boxes hd g.fine hm h.h0⟩
    intro x t _ ht hx
    have he := ((primitive_net p.J p.Q cap).rectangles (p.A.sub_mul cap g.density)
      (hd.net cap cap_pos.le le_rfl) (le_add_of_nonneg_right (a := x) ht)).2
    rw [add_sub_cancel_left] at he
    exact he.trans (mul_nonpos_of_nonneg_of_nonpos ht (hs _ hx))

end TruthMines.MetricVoting.GroupScores.Tables
