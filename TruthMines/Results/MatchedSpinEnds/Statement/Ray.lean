module

public import TruthMines.Results.MatchedSpinEnds.Statement.Frames
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Asymptotic arguments of the spin curvature at inverse radius s. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

/-- Values in an orthonormal frame along a ray. The scalar u is the
lapse minus its asymptotic value. The other slots have their leading
powers of s removed. No differential equation is imposed on their
remainders. -/
structure Ray (m n : ℕ) where
  u : ℝ → ℝ
  v : ℝ → Low
  e : ℝ → Even m
  o : ℝ → Odd m n
  w : ℝ → Top n

namespace Ray

variable {m n : ℕ}

def point (r : Ray m n) (s : ℝ) : Point m n :=
  (r.u s, s^3 • r.v s, s^4 • r.e s, s^5 • r.o s, s^6 • r.w s)

/-- The odd group starts at order five and has no order-six term.
This is a jet condition, so the definition allows changing frames
by an error of smaller order than s. -/
structure Regular (r : Ray m n) : Prop where
  scalar : r.u 0 = 0
  lapse : HasDerivAt r.u 0 0
  vectors : ContinuousAt r.v 0
  even : ContinuousAt r.e 0
  odd : HasDerivAt r.o 0 0
  top : ContinuousAt r.w 0

/-- In a spin frame with one chiral part aligned with basis vector 0,
write the tested line as (1, y₁, y₂, 0). The leading metric contribution
to the last row of F(U,V) is half of R(U,V,U,V) in column 0. The
opposite chirality has zero entries in this row for the unmodified
spin connection. An arbitrary scalar connection also drops out. -/
def lastRow (A : Law m n) (r : Ray m n) (y₁ y₂ : ℝ → ℂ) (R : ℝ → ℂ) (s : ℝ) : ℂ :=
  ((s:ℂ)^6 * (R s / 2) + correction A 0 (r.point s)) +
    (y₁ s * correction A 1 (r.point s) + y₂ s * correction A 2 (r.point s))

end Ray

end TruthMines.Results.MatchedSpinEnds
