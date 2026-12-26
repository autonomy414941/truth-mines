module

public import TruthMines.Results.TorusPolynomialBounds.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Statements for Unrestricted Torus Approximation of Hamming Weight Profiles

Defines `Approximable`, `halfMajority`, and `BHLRConjecture5` (Bhrushundi–Hosseini–Lovett–Rao,
ITCS 2019, Conjecture 5 / arXiv:1804.08176v3, Conjecture 1.5), together with `Claim.cubeRoot_profiles`
and `Claim.not_bhlrConjecture5`.
-/

@[expose] public section

namespace TruthMines.Results.TorusShaping

open TruthMines.Results.TorusPolynomialBounds Filter

/-- Uniform approximation modulo one of a real function on the cube.
The degree is the total degree of the real polynomial before reduction modulo one. -/
def Approximable {n : ℕ} (f : Cube n → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d ∧
    ∀ x : Cube n, ∃ k : ℤ, |MvPolynomial.eval (boolToReal x) P - f x - (k : ℝ)| ≤ ε

/-- The majority target on the torus. A tie counts as a majority. -/
noncomputable def halfMajority (n : ℕ) (x : Cube n) : ℝ :=
  if n ≤ 2 * hammingWeight x then 1 / 2 else 0

/-- Conjecture 5 of the ITCS paper (Conjecture 1.5 of arXiv:1804.08176v3).
The base of the logarithm can be absorbed in the positive constant. -/
def BHLRConjecture5 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
    Approximable (halfMajority n) d (1 / (20 * (n : ℝ))) →
      c * Real.sqrt ((n : ℝ) / Real.log n) ≤ (d : ℝ)

/-! ## Claims -/

/-- All real tables on Hamming weight have uniform error at most 1/(20n)
modulo one using degree O(n^(1/3)), with one absolute constant. -/
def Claim.cubeRoot_profiles : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, ∃ d : ℕ,
    d ^ 3 ≤ C * n ∧
    Approximable (fun x : Cube n => f (hammingWeight x)) d (1 / (20 * (n : ℝ)))

/-- Refutation of the proposed Ω(√(n/log n)) lower bound at error 1/(20n). -/
def Claim.not_bhlrConjecture5 : Prop :=
  ¬ BHLRConjecture5

end TruthMines.Results.TorusShaping
