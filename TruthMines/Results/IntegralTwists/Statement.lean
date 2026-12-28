module

public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Order.Basic

/-!
# Statements for Distinct Integral Twists of a Separable Polynomial

Defines the twist counting function, exact extraction series, leading constant,
error exponent, and the two headline claims:

* `Claim.power_twists`
* `Claim.quadratic_twists`
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

/-- The inclusion-exclusion series for the exact extraction density. -/
def mass (F : ℤ[X]) (k y : ℕ) : ℝ :=
  ∑' s : Finset Nat.Primes, (-1 : ℝ)^#s * frequency F k (y * modulus s)

/-- Root height, using the degree of F. -/
def ht (F : ℤ[X]) (d : ℤ) := |(d : ℝ)|^((F.natDegree : ℝ)⁻¹)

def radius (F : ℤ[X]) := (ht F F.leadingCoeff)⁻¹

def exponent (F : ℤ[X]) (k : ℕ) := (k : ℝ)/F.natDegree

def box (M : ℝ) : Finset ℤ := Icc (-⌊M⌋) ⌊M⌋

def Sign (k : ℕ) (u : ℤ) := u = 1 ∨ (Odd k ∧ u = -1)

def Mirror (F : ℤ[X]) (k : ℕ) (c : ℤ) :=
  ∃ u : ℤ, Sign k u ∧ ∀ x : ℤ, F.eval (c-x) = u * F.eval x

def used (F : ℤ[X]) (k : ℕ) (b : Bool) := b = false ∨ ¬∃ c, Mirror F k c

def back (F : ℤ[X]) (k : ℕ) : ℝ := if used F k true then 1 else 0

def momentTerm (F : ℤ[X]) (k : ℕ) (r : ℝ) (y : ℕ) := (y : ℝ)^r * mass F k y

def amplitude (F : ℤ[X]) (k : ℕ) := (1 + back F k) * radius F

/-- Leading constant before restoring the signs in odd degree of the covering. -/
def coefficient (F : ℤ[X]) (k : ℕ) :=
  amplitude F k * ∑' y, momentTerm F k (exponent F k) y

/-- Exponent in the total collision bound. -/
def cost (r : ℝ) := 1 + max 1 r

def balance (k r : ℝ) := cost r + (k-1) - r

/-- Signed k-free twists with a nontrivial integral solution. -/
def twists (F : ℤ[X]) (k : ℕ) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => Free k d.natAbs ∧ ∃ x y : ℤ, y ≠ 0 ∧ d*y^k = F.eval x)

def signs (k : ℕ) : ℝ := if Odd k then 2 else 1

/-- Exponent before an arbitrarily small loss, measured in the twist bound D. -/
def rate (F : ℤ[X]) (k : ℕ) :=
  cost (exponent F k) / ((F.natDegree : ℝ) * balance k (exponent F k))

/-- The factor for the signed twist count, including both rays and the parity of k. -/
def leading (F : ℤ[X]) (k : ℕ) := signs k * coefficient F k

end IntegralTwists

namespace TruthMines.Results.IntegralTwists

open _root_.IntegralTwists

/-- Power-free twists of arbitrary separable polynomials in the range
n(k-1) > k. The implicit constant in the error may depend on F, k and ε. -/
def Claim.power_twists : Prop :=
  ∀ {F : ℤ[X]} {k : ℕ}, (F.map (algebraMap ℤ ℚ)).Separable →
    2 ≤ F.natDegree → 2 ≤ k → k < F.natDegree * (k-1) →
    0 < leading F k ∧ rate F k < (F.natDegree : ℝ)⁻¹ ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D →
      |(#(twists F k D) : ℝ) - leading F k * D^((F.natDegree : ℝ)⁻¹)| ≤
        C * D^(rate F k + ε)) ∧
    Tendsto (fun D : ℝ => (#(twists F k D) : ℝ) / D^((F.natDegree : ℝ)⁻¹))
      atTop (𝓝 (leading F k))

/-- Granville's integral-point conjecture, with a power saving.
The twist parameter d is signed. Neither solution coordinate is bounded. -/
def Claim.quadratic_twists : Prop :=
  ∀ {F : ℤ[X]}, (F.map (algebraMap ℤ ℚ)).Separable →
    3 ≤ F.natDegree →
    let N := fun D : ℝ => (#((Icc (-⌊D⌋) ⌊D⌋).filter (fun d : ℤ =>
      Squarefree d ∧ ∃ x y : ℤ, y ≠ 0 ∧ d*y^2 = F.eval x)) : ℝ)
    let n : ℝ := F.natDegree
    0 < leading F 2 ∧ 2/(3*n-2) < n⁻¹ ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D →
      |N D - leading F 2 * D^(n⁻¹)| ≤ C * D^(2/(3*n-2) + ε)) ∧
    Tendsto (fun D : ℝ => N D / D^(n⁻¹)) atTop (𝓝 (leading F 2))

end TruthMines.Results.IntegralTwists
