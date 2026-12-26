module

public import TruthMines.Results.LuQiKengBergmanZeros.Statement.Bergman

/-!
# Bergman Kernel Zeros on Bounded Convex and Strongly Convex Real-Analytic Domains in `ℂ²` — Statements

Formal statements of Boas (2000) Problem 5, Theorem 1.2(a), and Theorem 1.3 (`thm:smooth`).
-/

@[expose] public section

namespace TruthMines.LuQiKengBergmanZeros

/-- **Boas (2000) Problem 5 (Bergman Kernel Zero on a Bounded Convex Domain in `ℂ²`)**:
Does there exist a bounded open connected convex domain `Ω ⊂ ℂ²` whose Bergman kernel vanishes
at an interior pair `(ζ, η) ∈ Ω × Ω`? -/
def BoasProblem5ConvexBergmanZero : Prop := BoasProblem5Statement

/-- **Explicit Convex Family `D_e` with Bergman Kernel Zeros (Theorem 1.2(a))**:
For every `0 < e ≤ 2⁻²⁵⁶`, the explicit bounded open connected convex domain `boasDomain e ⊂ ℂ²`
contains `(-1, 1) × {0}`, has real strictly negative Bergman kernel at
`((1 - e^2, 0), (-(1 - e^2), 0))`, and vanishes at `((x, 0), (-x, 0))` for some
`0 < x < 1 - e^2`. -/
def LuQiKengConvexFamilyZeros : Prop := BoasDomainZeroFamilyStatement

/-- **Strongly Convex Real-Analytic Bergman Kernel Zero in `ℂ²` (Corollary of Theorem 1.3)**:
Does there exist a bounded open connected strongly convex domain `Ω = {ρ < 1} ⊂ ℂ²` with a
globally real-analytic regular defining function `ρ` (`∇² ρ ≥ c I₄`, `c > 0`, `∂ Ω = {ρ = 1}`,
`D ρ ≠ 0` on `∂ Ω`) whose Bergman kernel vanishes at an interior pair `(ζ, η) ∈ Ω × Ω`? -/
def StronglyConvexRealAnalyticBergmanZero : Prop :=
  StronglyConvexRealAnalyticBoasProblem5Statement

/-- **Explicit Real-Analytic Strongly Convex Family `D_{e,t}` with Bergman Kernel Zeros
(Theorem 1.3)**: For every `0 < e ≤ 2⁻²⁵⁶`, the smoothed family `D_{e,t} = {ρ_t < 1}` satisfies
real analyticity, uniform real Hessian lower bound `∇² ρ_t ≥ 2 t I₄`, regular real-analytic
boundary `∂ D_{e,t} = {ρ_t = 1}`, monotone exhaustion `D_{e,t} ↑ D_e`, and has an interior
Bergman kernel zero `((x, 0), (-x, 0))` for every sufficiently small `t > 0`. -/
def LuQiKengStronglyConvexFamilyZeros : Prop :=
  StronglyConvexRealAnalyticZeroFamilyStatement

end TruthMines.LuQiKengBergmanZeros

namespace TruthMines.Results.LuQiKengBergmanZeros.Claim

open TruthMines.LuQiKengBergmanZeros

def boasProblem5ConvexBergmanZero : Prop := BoasProblem5ConvexBergmanZero

def luQiKengConvexFamilyZeros : Prop := LuQiKengConvexFamilyZeros

def stronglyConvexRealAnalyticBergmanZero : Prop := StronglyConvexRealAnalyticBergmanZero

def luQiKengStronglyConvexFamilyZeros : Prop := LuQiKengStronglyConvexFamilyZeros

end TruthMines.Results.LuQiKengBergmanZeros.Claim
