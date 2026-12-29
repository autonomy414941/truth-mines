module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic

/-!
# Statements for Total Degrees of Plane Keller Pairs

The same terminal divisibility gives a local restriction near the diagonal
and a global upper bound for each fixed maximum degree:

* `Claim.terminal_divisor`
* `Claim.small_gap_dvd`
* `Claim.keller_degree_count`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.Results.JacobianDegreeSparsity

open MvPolynomial

universe u

/-- A terminal edge provides a divisor with numerator bounded by the input gcd. -/
def Claim.terminal_divisor : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {g m n : ℕ} (_hg : 0 < g) (_hm : 2 ≤ m) (_hn : 2 ≤ n)
    (_hc : m.Coprime n) (_hp : P.totalDegree = g * m) (_hq : Q.totalDegree = g * n)
    (_h : IsPlanarKellerPair P Q),
    ∃ j b : ℕ, 0 < b ∧ b < j ∧ j + 2 ≤ g ∧
      (((m + n) * b - 1) ∣ m * j ∨ ((m + n) * b - 1) ∣ n * j)

/-- In the indicated interval the degree difference must divide both degrees. -/
def Claim.small_gap_dvd : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {a t : ℕ} (_ha : 0 < a) (_ht : 0 < t)
    (_hp : P.totalDegree = a) (_hq : Q.totalDegree = a + t)
    (_h : IsPlanarKellerPair P Q) (_hgap : t ^ 2 < a + (a + t)),
    t ∣ a

/-- For every maximum degree N a single set of size O_ε(N^(1/2+ε))
covers the possible smaller degrees in every characteristic-zero field. -/
def Claim.keller_degree_count : Prop :=
  ∀ {ε : ℝ} (_hε : 0 < ε),
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∃ S : Finset ℕ,
      (S.card : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) ∧
      ∀ {L : Type u} [Field L] [CharZero L] {F G : MvPolynomial (Fin 2) L},
        IsPlanarKellerPair F G → F.totalDegree ≤ N → G.totalDegree = N →
          F.totalDegree ∈ S

end TruthMines.Results.JacobianDegreeSparsity
