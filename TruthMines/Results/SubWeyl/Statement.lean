module

public import TruthMines.Results.SubWeyl.Statement.Exponents
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Individual sub-Weyl bounds in a real quadratic field

This is the fundamental-domain Dirichlet series on the order ℤ[√D].
The strip takes representatives modulo the specified positive real
unit, and the factor two accounts for signs. The theorem does not
require class number one. In the special case D = 2, a = b = 1 it is
the full Hecke L-function, since the order is norm Euclidean and this
is a fundamental unit. For j nonzero the two archimedean exponents
differ, even after the vertical shift.

Compare P. Söhne, J. Number Theory 66 (1997), p. 227, as stated in
H. Wu, arXiv:1604.08551v6, p. 3, immediately before Theorem 1.1.
For the classical numerical pairs see D. Milićević, arXiv:1407.4100v1,
§6, after (60). The Phillips word gives 229/1392, a saving of 1/464
over the Weyl exponent, uniformly in the power and the height.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real

/-- The angular frequency at the first embedding. -/
def angleFreq (u : ℝ) (j : ℤ) : ℝ := π*j / log u

def beta (u : ℝ) (j : ℤ) : ℂ := ↑(angleFreq u j) * Complex.I

/-- The complex power of the absolute value off zero. -/
def absPower (ρ : ℂ) (x : ℝ) := Complex.exp (ρ * ↑(log |x|))

/-- A summand on the unit strip. At a nonsquare radicand neither
embedding is zero there. -/
def stripTerm (d u : ℝ) (j : ℤ) (s : ℂ) (z : ℤ × ℤ) : ℂ :=
  let x := (z.1 : ℝ) + d*z.2
  let y := (z.1 : ℝ) - d*z.2
  if u⁻¹ ≤ |x| ∧ |x| < 1 then
    absPower (beta u j-s) x * absPower (-beta u j-s) y
  else 0

/-- The normalized analytic conductor up to constants depending on the field. -/
def height (u : ℝ) (j : ℤ) (t : ℝ) :=
  (2 + |angleFreq u j-t|) * (2 + |-angleFreq u j-t|)

/-- Entire continuation and the classical exponent-pair range,
with no exceptional powers, heights or balance restrictions. -/
def Claim.quadraticSubWeyl : Prop :=
  ∀ D : ℕ, ¬ IsSquare D → ∀ a b : ℤ, |a^2 - (D:ℤ)*b^2| = 1 →
  let d : ℝ := √D
  let u : ℝ := a+b*d
  1 < u →
  ∃ L : ℤ → ℂ → ℂ,
    (∀ j, j ≠ 0 → Differentiable ℂ (L j) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (stripTerm d u j s) (2*L j s)) ∧
    ∀ (w : Word) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ j : ℤ, j ≠ 0 → ∀ t : ℝ,
        ‖L j (1/2 + t*Complex.I)‖ ≤ C * (height u j t)^(w.pair.central+ε)

end TruthMines.Results.SubWeyl
