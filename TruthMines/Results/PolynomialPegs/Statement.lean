module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TruthMines.Results.PolynomialPegs.Statement.Defs

/-!
# Statement of Polynomial Inscriptions on Winding Arcs

Declares `Claim.polynomial_inscriptions`, matching
`TruthMines.PolynomialPegs.polynomial_inscriptions` verbatim.
-/

@[expose] public section

namespace TruthMines.Results.PolynomialPegs

open Set Filter Topology Polynomial
open TruthMines.PolynomialPegs

/-- In every tail of a winding arc with no exponential upper bound
on its radius, inscribe any 2d+2 distinct concyclic points by a complex
polynomial of degree exactly d, injectively on those points.

The parameter μ depends only on the nodes. Between points of comparable
radii the change in angle may differ from elapsed time by any fixed bound.
After a fixed delay the squared radius can never exceed its earlier value
by a factor greater than 1/μ. Both coordinates may reverse repeatedly. -/
def Claim.polynomial_inscriptions : Prop :=
  ∀ {d : ℕ} {ι : Type} [Fintype ι] (_hd : 0 < d) (_hn : Fintype.card ι = 2*d+2)
    (z : ι → ℂ) (_hin : Function.Injective z)
    (c : ℂ) (R : ℝ) (_hR : 0 < R) (_hc : ∀ i, ‖z i - c‖ = R),
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ (r θ : ℝ → ℝ) (M T : ℝ),
      Continuous r → Continuous θ →
      (∀ t ≥ 0, 0 < r t) → Tendsto r atTop (𝓝 0) →
      (¬∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ t in atTop, r t ≤ C * Real.exp (-a*t)) →
      (∀ s ≥ 0, ∀ t ≥ 0, r t ≤ 2*r s → r s ≤ 2*r t →
        |(θ t-t) - (θ s-s)| ≤ M) →
      (∀ s ≥ 0, ∀ t ≥ s+M, μ * r t ^ 2 ≤ r s ^ 2) →
      0 ≤ T → InjOn (trace r θ) (Ici T) →
      ∃ P : ℂ[X], P.natDegree = d ∧ Function.Injective (fun i => P.eval (z i)) ∧
        ∀ i, ∃ t ≥ T, P.eval (z i) = (r t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)

end TruthMines.Results.PolynomialPegs
