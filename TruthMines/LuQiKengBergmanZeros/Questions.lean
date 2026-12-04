import TruthMines.Frontier
import TruthMines.LuQiKengBergmanZeros.Main

/-!
# Named Questions and Frontier for Bergman Kernel Zeros on Bounded Convex Domains in `ℂ²`

Lu Qi-Keng (1966) asked whether the Bergman kernel of a bounded simply connected domain in `ℂⁿ`
can vanish, and Harold P. Boas (*J. Korean Math. Soc.* 37, 2000, no. 2, pp. 253–267, Problem 5,
p. 265) asked specifically whether there exists a bounded convex domain in `ℂ²` whose Bergman
kernel has an interior zero.

This module registers our end-to-end formal resolution of Boas (2000) Problem 5, Theorem 1.2(a),
and Theorem 1.3 (`thm:smooth`, for all `0 < e ≤ 2⁻²⁵⁶`; the separate `e = 10⁻⁶` case depends on
Theorem 1.2(b) and is not formalized here) of `papers/lu-qi-keng-bergman-kernel-zeros/main.tex`:

* `BoasProblem5ConvexBergmanZero`: existence of a bounded open connected convex domain `Ω ⊂ ℂ²`
  and interior points `ζ, η ∈ Ω` with `bergmanKernel Ω ζ η = 0`.
* `LuQiKengConvexFamilyZeros`: for every `0 < e ≤ 2⁻²⁵⁶`, the explicit convex Hartogs domain
  `D_e = {(z, w) ∈ ℂ² : |z| + |w| < 1 ∧ (1 - e)|Im z| + |w| < 1 - (3/4)e}` has real strictly
  negative Bergman kernel at `((1 - e^2, 0), (-(1 - e^2), 0))` and an interior zero
  `((x, 0), (-x, 0))` with `0 < x < 1 - e^2`.
* `StronglyConvexRealAnalyticBergmanZero`: existence of a bounded open connected strongly convex
  domain `Ω = {ρ < 1} ⊂ ℂ²` with a globally real-analytic regular defining function `ρ`
  (`∇² ρ ≥ c I₄`, `c > 0`, `∂ Ω = {ρ = 1}`, `D ρ ≠ 0` on `∂ Ω`) whose Bergman kernel has an
  interior zero.
* `LuQiKengStronglyConvexFamilyZeros`: for every `0 < e ≤ 2⁻²⁵⁶`, the real-analytic strongly
  convex smoothing `D_{e,t} = {ρ_t < 1}` satisfies Theorem 1.3(i)–(iii) and has an interior
  Bergman kernel zero `((x, 0), (-x, 0))` for every sufficiently small `t > 0`.
-/

namespace TruthMines.LuQiKengBergmanZeros

/-! ## Settled questions -/

/-- **Boas (2000) Problem 5 (Bergman Kernel Zero on a Bounded Convex Domain in `ℂ²`)**:
Does there exist a bounded open connected convex domain `Ω ⊂ ℂ²` whose Bergman kernel vanishes
at an interior pair `(ζ, η) ∈ Ω × Ω`? Settled affirmatively by `boas_problem_5`. -/
@[open_question, search_keys "Boas 2000 Problem 5" "Lu Qi-Keng" "Bergman kernel zero" "bounded convex domain" "C^2"]
def BoasProblem5ConvexBergmanZero : Prop := BoasProblem5Statement

/-- Proof of `BoasProblem5ConvexBergmanZero` from `boas_problem_5`. -/
theorem boasProblem5ConvexBergmanZero_proved : BoasProblem5ConvexBergmanZero :=
  boas_problem_5

/-- **Explicit Convex Family `D_e` with Bergman Kernel Zeros (Theorem 1.2(a))**:
For every `0 < e ≤ 2⁻²⁵⁶`, the explicit bounded open connected convex domain `boasDomain e ⊂ ℂ²`
contains `(-1, 1) × {0}`, has real strictly negative Bergman kernel at
`((1 - e^2, 0), (-(1 - e^2), 0))`, and vanishes at `((x, 0), (-x, 0))` for some
`0 < x < 1 - e^2`. -/
@[open_question, search_keys "Lu Qi-Keng" "Bergman kernel" "convex Hartogs domain" "Boas domain" "Theorem 1.2"]
def LuQiKengConvexFamilyZeros : Prop := BoasDomainZeroFamilyStatement

/-- Proof of `LuQiKengConvexFamilyZeros` from `boasDomain_bergmanKernel_zero_family`. -/
theorem luQiKengConvexFamilyZeros_proved : LuQiKengConvexFamilyZeros :=
  boasDomain_bergmanKernel_zero_family

/-- **Strongly Convex Real-Analytic Bergman Kernel Zero in `ℂ²` (Corollary of Theorem 1.3)**:
Does there exist a bounded open connected strongly convex domain `Ω = {ρ < 1} ⊂ ℂ²` with a
globally real-analytic regular defining function `ρ` (`∇² ρ ≥ c I₄`, `c > 0`, `∂ Ω = {ρ = 1}`,
`D ρ ≠ 0` on `∂ Ω`) whose Bergman kernel vanishes at an interior pair `(ζ, η) ∈ Ω × Ω`?
Settled affirmatively by `strongly_convex_real_analytic_boas_problem_5`. -/
@[open_question, search_keys "Lu Qi-Keng" "Boas 2000" "strongly convex" "real-analytic boundary" "Bergman kernel zero" "C^2"]
def StronglyConvexRealAnalyticBergmanZero : Prop :=
  StronglyConvexRealAnalyticBoasProblem5Statement

/-- Proof of `StronglyConvexRealAnalyticBergmanZero` from
`strongly_convex_real_analytic_boas_problem_5`. -/
theorem stronglyConvexRealAnalyticBergmanZero_proved : StronglyConvexRealAnalyticBergmanZero :=
  strongly_convex_real_analytic_boas_problem_5

/-- **Explicit Real-Analytic Strongly Convex Family `D_{e,t}` with Bergman Kernel Zeros
(Theorem 1.3)**: For every `0 < e ≤ 2⁻²⁵⁶`, the smoothed family `D_{e,t} = {ρ_t < 1}` satisfies
real analyticity, uniform real Hessian lower bound `∇² ρ_t ≥ 2 t I₄`, regular real-analytic
boundary `∂ D_{e,t} = {ρ_t = 1}`, monotone exhaustion `D_{e,t} ↑ D_e`, and has an interior
Bergman kernel zero `((x, 0), (-x, 0))` for every sufficiently small `t > 0`. -/
@[open_question, search_keys "Lu Qi-Keng" "Ramadanov" "strongly convex smoothing" "real-analytic boundary" "Theorem 1.3"]
def LuQiKengStronglyConvexFamilyZeros : Prop :=
  StronglyConvexRealAnalyticZeroFamilyStatement

/-- Proof of `LuQiKengStronglyConvexFamilyZeros` from
`boasSmoothDomain_bergmanKernel_zero_family`. -/
theorem luQiKengStronglyConvexFamilyZeros_proved : LuQiKengStronglyConvexFamilyZeros :=
  boasSmoothDomain_bergmanKernel_zero_family

end TruthMines.LuQiKengBergmanZeros
