module

public import TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Statements for Rational Points on Power Twists

Defines the signed `m`-free twist counting set, denominator-slot weights,
growth exponents, and the four headline claims:

* `Claim.order_of_growth`
* `Claim.divisible_degree`
* `Claim.nondivisible_degree`
* `Claim.cubic_quartic`
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes (box)

/-- Signed m-free twists with a nontrivial affine rational point. -/
def twists (F : ℤ[X]) (m : ℕ) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => Free m d.natAbs ∧ ∃ x y : ℚ, y ≠ 0 ∧
    (d:ℚ)*y^m = (F.map (algebraMap ℤ ℚ)).eval x)

variable {m : ℕ}

def place (i : Fin m) := i.val + 1

def padding (r : ℕ) (i : Fin m) := (m - r * place i % m) % m

variable {ι : Type} [Fintype ι]

def maxima (c w : ι → ℕ) (α : ℝ) :=
  univ.filter (fun i => (w i:ℝ) = α * c i)

def expense (r : ℕ) (i : Fin m) := r * place i + padding r i

def weight (i : Fin m) := place i + 1

/-- The power of D in the twist count. -/
def exponent (m r : ℕ) : ℝ :=
  if h : 0 < m then
    univ.sup' (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0,h⟩,mem_univ _⟩)
      (fun i => (weight i:ℝ) / expense r i)
  else 0

/-- The power of log D in the twist count. -/
def logarithms (m r : ℕ) :=
  #(maxima (expense r : Fin m → ℕ) weight (exponent m r)) - 1

end PowerTwists

namespace TruthMines.Results.PowerTwists

open _root_.PowerTwists

/-- Count distinct signed m-free integers d with |d| ≤ D for which
d y^m = F(x) has a rational solution with y ≠ 0. No height restriction
is placed on x or y. The genus condition is r + m + gcd(m,r) < mr. -/
def Claim.order_of_growth : Prop :=
  ∀ {F : ℤ[X]} {m : ℕ}, (F.map (algebraMap ℤ ℚ)).Separable →
    3 ≤ m → F.natDegree + m + m.gcd F.natDegree < m*F.natDegree →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ D : ℝ in atTop,
      c * D^exponent m F.natDegree * (log D)^logarithms m F.natDegree ≤
        (#(twists F m D):ℝ) ∧
      (#(twists F m D):ℝ) ≤ C * D^exponent m F.natDegree * (log D)^logarithms m F.natDegree

/-- Under the usual divisibility assumption in §11, the count is of
order D^(2/r). This leaves the asymptotic constant undetermined. -/
def Claim.divisible_degree : Prop :=
  ∀ {F : ℤ[X]} {m : ℕ}, (F.map (algebraMap ℤ ℚ)).Separable → 3 ≤ m →
    F.natDegree + m + m.gcd F.natDegree < m*F.natDegree → m ∣ F.natDegree →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ D : ℝ in atTop,
      c * D^(2/(F.natDegree:ℝ)) ≤ (#(twists F m D):ℝ) ∧
      (#(twists F m D):ℝ) ≤ C * D^(2/(F.natDegree:ℝ))

/-- If m does not divide the degree, the ratio to D^(2/r) tends to zero
even when several denominator scales contribute logarithmic factors. -/
def Claim.nondivisible_degree : Prop :=
  ∀ {F : ℤ[X]} {m : ℕ}, (F.map (algebraMap ℤ ℚ)).Separable → 3 ≤ m →
    F.natDegree + m + m.gcd F.natDegree < m*F.natDegree → ¬m ∣ F.natDegree →
    Tendsto (fun D : ℝ => (#(twists F m D):ℝ) / D^(2/(F.natDegree:ℝ))) atTop (𝓝 0)

/-- For every separable quartic, the number of signed cube-free twists
with a nontrivial affine rational point is of order D^(1/3) (log D)^2. -/
def Claim.cubic_quartic : Prop :=
  ∀ {F : ℤ[X]}, (F.map (algebraMap ℤ ℚ)).Separable → F.natDegree = 4 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ D : ℝ in atTop,
      c * D^(1/3:ℝ) * (log D)^2 ≤ (#(twists F 3 D):ℝ) ∧
      (#(twists F 3 D):ℝ) ≤ C * D^(1/3:ℝ) * (log D)^2

end TruthMines.Results.PowerTwists
