module

public import TruthMines.Results.TwistDivisors.Weights
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Removing the diagonal pole before the boundary integral -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

/-- The prime term includes every unramified prime. No change of
modulus is made until the two primitive characters are multiplied. -/
def primeTerm (i j : Twist) (u : ℂ) (p : Nat.Primes) :=
  i.χ p * conj (j.χ p) * (Real.log p : ℂ) * (p : ℂ) ^ (-u)

def height (i j : Twist) (u : ℂ) : ℝ :=
  Real.log ((i.q : ℝ) * j.q * (2 + |u.im|)) + 1

structure Kernel [DecidableEq Twist] (C : ℝ) where
  H : Twist → Twist → ℂ → ℂ
  holo : ∀ i j, DifferentiableOn ℂ (H i j) {s | 1 / 2 < s.re}
  sum_eq : ∀ i j u, 1 < u.re →
    H i j u = (∑' p, primeTerm i j u p) - if i = j then 1 / (u - 1) else 0
  conjugate : ∀ i j u, 1 / 2 < u.re → H (dual i) (dual j) (conj u) = conj (H i j u)
  bound : ∀ i j u, 7 / 12 ≤ u.re → ‖H i j u‖ ≤ C * height i j u

end TruthMines.Results.TwistDivisors
