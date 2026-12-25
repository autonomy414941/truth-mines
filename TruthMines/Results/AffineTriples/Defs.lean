/-
Adapted from Green24/SharpDefs.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.Statement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.GCongr

/-!
# Scalar estimates for the integer recurrence

The three-length kernel measures a centered slice. We retain explicit
slack in both comparisons to pay for the rounding of discrete counts.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples

noncomputable section

/-- Symmetric centered area, in terms of lengths. -/
def phi (x y z : ℝ) : ℝ :=
  (2 * (x*y + x*z + y*z) - x^2 - y^2 - z^2 +
    (max (x-y-z) 0)^2 + (max (y-x-z) 0)^2 + (max (z-x-y) 0)^2) / 4

/-- A nonnegative linear majorant in the three pair products. -/
def Fits (P Q R : ℝ) : Prop :=
  0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ R ∧
    ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → phi a b c ≤ P*(a*b) + Q*(a*c) + R*(b*c)

/-- The geometric properties needed from the common scalar kernel. -/
structure PhiFacts : Prop where
  swap12 (a b c : ℝ) : phi a b c = phi b a c
  swap23 (a b c : ℝ) : phi a b c = phi a c b
  nonneg {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ phi a b c
  cap12 {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → phi a b c ≤ a*b
  cap13 {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → phi a b c ≤ a*c
  cap23 {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → phi a b c ≤ b*c
  mono3 {a b c d : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → c ≤ d → phi a b c ≤ phi a b d
  price {a b c l : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ l →
    phi a b c ≤ l*b + max (a-l) 0 * max (c-l) 0
  support {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∃ P Q R : ℝ, Fits P Q R ∧ phi a b c = P*(a*b) + Q*(a*c) + R*(b*c)

abbrev Tri := Fin 3 → ℝ

def tot (a : Tri) : ℝ := a 0 + a 1 + a 2

def pair (a b : Tri) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def cyc (a b : Tri) : ℝ := a 0 * b 1 + a 1 * b 2 + a 2 * b 0

/-- Half the extra deficit supplied by the parity split. -/
def gap (a b : Tri) (x y : ℝ) : ℝ := x*y - 3 * pair a b / 2 - 3*x^2/4

/-- Clipped area bound from three blocks, before conditioning on a finer bit. -/
def wrap (u b : Tri) (z : ℝ) : ℝ :=
  3 * (phi (u 0) z (b 1) + phi (u 1) z (b 2) + phi (u 2) z (b 0))

/-- Six terms after conditioning the three blocks on one more bit. -/
def mix (a c d : Tri) (v w : ℝ) : ℝ :=
  3 * ((phi (a 0) v (d 1) + phi (a 0) w (c 1)) +
       (phi (a 1) v (d 2) + phi (a 1) w (c 2)) +
       (phi (a 2) v (d 0) + phi (a 2) w (c 0)))

/-- The two-parity bound when the common price does not exceed either mass. -/
def Low : Prop :=
  ∀ {a b : Tri} {x y M h : ℝ}, 0 ≤ a → 0 ≤ b → tot a = x → tot b = y →
    x + y = M → 0 < x → x ≤ y → 0 ≤ h → h ≤ x →
    3*(M-h)*(y*(x-h)*cyc (a+b) a + x*(y-h)*cyc (a+b) b) ≤
      M*x*y*((M-3*h/2)^2 - h^2/1000 + max 0 (gap a b x y))

/-- Boundary estimate for the remaining scalar problem. -/
def Gate : Prop :=
  ∀ {a b : Tri} {t y z : ℝ}, 0 ≤ a → 0 ≤ b → tot a = t → tot b = y →
    0 < t → t ≤ y → 0 ≤ z → z ≤ y → (y/2 ≤ t ∨ gap a b t y ≤ t*(t+y)/10000) →
    wrap (a+b) b z ≤ 2*(t+y)*z - z^2 - (t+y)*z/500000 + max 0 (gap a b t y)

/-- For high prices either the mixed contribution alone satisfies its bound,
or the mixed and internal contributions together obey the required bound. -/
def High : Prop :=
  ∀ {a b c d : Tri} {t y v w : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → b = c+d →
    tot a = t → tot b = y → 0 ≤ t → t ≤ y → 0 < y → 0 ≤ w → w ≤ v → v+w ≤ y →
    mix a c d v w ≤ 2*t*(v+w) - t*(v+w)/1000000 + gap a b t y ∨
    mix a c d v w + mix b d c v w ≤
      2*(t+y)*(v+w) - (v+w)^2 - (v+w)^2/1000000 + max 0 (gap a b t y)

end

end TruthMines.Results.AffineTriples
