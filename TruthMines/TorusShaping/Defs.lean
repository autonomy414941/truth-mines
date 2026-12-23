module

public import TruthMines.TorusPolynomialBounds.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Unrestricted torus approximation of Hamming weight profiles

See Bhrushundi, Hosseini, Lovett and Rao, *Torus Polynomials: An Algebraic Approach
to ACC Lower Bounds* (ITCS 2019), Conjecture 5 and the definition of majority on
page 13:13. The input symmetry imposes no symmetry condition on the approximant.
-/

@[expose] public section

namespace TruthMines.TorusShaping

open TruthMines.TorusPolynomialBounds Filter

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

end TruthMines.TorusShaping
