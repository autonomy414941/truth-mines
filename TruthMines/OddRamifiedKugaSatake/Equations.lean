module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Field.Basic

/-!
# A double-plane correspondence for the quadratic real multiplication twist

The coordinate `s` will satisfy `s ^ 2 = 2`. The pair of variables `(a, u)`
is homogeneous on the base of the two pencils, and `k` has weight two.
Clearing the powers of two makes the identities integral. For the sextic,
the factor of four is absorbed by scaling its square-root coordinate.
The octic carries the additional factor `2 - s` in its square class.

The sextic is the marked-pair locus of the Richelot polynomial of
[rStation 156, Theorem A](https://rstation.ai/problems/hodge_conjecture/papers/156).
The construction of the correspondence is inspired by the degree-two
isogeny in [Bending, Theorem 5.1](https://arxiv.org/abs/math/9911273).
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

variable {R : Type*} [CommRing R]

/-- The plane sextic. Its double cover has equation `y² = sextic a u k x`. -/
def sextic (a u k x : R) : R :=
  (x ^ 2 - a * x + k) *
    (4 * (x ^ 2 - k) ^ 2 - 2 * u * (2 * x + a) * (x ^ 2 - k) +
      (4 * k + a * u) * (2 * x + a) ^ 2)

/-- The octic branch polynomial. Its double cover has equation
`v² = (2 - s) * octic a u k z`. -/
def octic (a u k z : R) : R :=
  a * (z ^ 2 - a * z - k) *
    (2 * (2 * a + u) * ((z ^ 2 + k) ^ 2 - k * (2 * z + a) ^ 2) +
      a * u * (2 * z + a) * (2 * (z ^ 2 + k) - a * (2 * z + a)))

/-- The bidegree-(2,2) equation before lifting to the double covers. -/
def roof (s a k x z : R) : R :=
  2 * x ^ 2 * z ^ 2 - 2 * (s - 1) * a * x * z * (x + z) -
    s * a ^ 2 * (x ^ 2 + z ^ 2) - 2 * k * (x ^ 2 - z ^ 2) +
    2 * a ^ 2 * x * z - 2 * (s + 1) * a * k * (x - z) - 2 * k ^ 2

/-- Leading coefficient in the second variable. -/
def leading (s a k x : R) : R :=
  2 * x ^ 2 - 2 * (s - 1) * a * x - s * a ^ 2 + 2 * k

/-- Linear coefficient in the second variable. -/
def middle (s a k x : R) : R :=
  -2 * (s - 1) * a * x ^ 2 + 2 * a ^ 2 * x + 2 * (s + 1) * a * k

/-- Constant coefficient in the second variable. -/
def trailing (s a k x : R) : R :=
  -(s * a ^ 2 + 2 * k) * x ^ 2 - 2 * (s + 1) * a * k * x - 2 * k ^ 2

/-- Partial derivative in the second variable. -/
def slope (s a k x z : R) : R :=
  2 * leading s a k x * z + middle s a k x

/-- Interpolation numerator. The two values at the roots differ by
the derivative of the quadratic at the first root. -/
def numerator (s a k x z : R) : R :=
  leading s a k x * (z + (s + 1) * x) + middle s a k x

theorem roof_expand (s a k x z : R) :
    roof s a k x z =
      leading s a k x * z ^ 2 + middle s a k x * z + trailing s a k x := by
  unfold roof leading middle trailing
  ring

theorem roof_swap (s a k x z : R) :
    roof s a (-k) z x = roof s a k x z := by
  unfold roof
  ring


theorem gradient_product (s a k x z : R) (hs : s ^ 2 = 2) :
    slope s a (-k) z x * slope s a k x z -
      (2 - s) * numerator s a k x z * numerator s a (-k) z x =
    2 * roof s a k x z * ((s + 1) * a ^ 2 - s * (x ^ 2 + z ^ 2)) := by
  unfold slope numerator roof leading middle
  grind only

end TruthMines.OddRamifiedKugaSatake
