module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Fischer Space Vocabulary for Bipartite Permanent and q-Permanent Bounds

Defines the standard sesquilinear inner product `gram`, multi-index factorial `multiFact`,
Fischer (Bargmann–Fock) inner product `fischerInner`, squared Fischer norm `fischerNormSq`,
and linear forms `linForm`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.CholletBipartiteCorrelations

section FischerSpace

variable {κ : Type*} [Fintype κ]

/-- Standard sesquilinear inner product on `κ → ℂ`, conjugate-linear in the first argument. -/
def gram (v w : κ → ℂ) : ℂ :=
  ∑ k : κ, star (v k) * w k

/-- Multi-index factorial `ν! = ∏ k, (ν k)!`. -/
def multiFact (ν : κ →₀ ℕ) : ℕ :=
  ∏ k : κ, (ν k).factorial

/-- The Fischer (Bargmann–Fock) inner product on `MvPolynomial κ ℂ`, conjugate-linear in the
first argument. -/
noncomputable def fischerInner (f g : MvPolynomial κ ℂ) : ℂ :=
  ∑ ν ∈ f.support, star (f.coeff ν) * g.coeff ν * (multiFact ν : ℂ)

/-- Squared Fischer norm of a polynomial. -/
noncomputable def fischerNormSq (f : MvPolynomial κ ℂ) : ℝ :=
  ∑ ν ∈ f.support, ‖f.coeff ν‖ ^ 2 * (multiFact ν : ℝ)

/-- Linear form `∑ k, v k · X_k` associated with a vector `v : κ → ℂ`. -/
noncomputable def linForm (v : κ → ℂ) : MvPolynomial κ ℂ :=
  ∑ k : κ, MvPolynomial.C (v k) * MvPolynomial.X k

end FischerSpace

end TruthMines.Results.CholletBipartiteCorrelations
