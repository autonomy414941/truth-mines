module

public import TruthMines.CohenLenstraImaginaryQuadratic.EulerProduct
public import TruthMines.CohenLenstraImaginaryQuadratic.PSylowSurjections
public import TruthMines.CohenLenstraImaginaryQuadratic.Question

/-!
# Main target: Cohen–Lenstra heuristics for imaginary quadratic class groups

Target theorem module for the unit-rank-zero Cohen–Lenstra conjecture (`open-problems.md` L094,
64 pts) over imaginary quadratic fields `ℚ(√d)` (`d < 0` squarefree) at odd primes `p`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

/-- **Cohen–Lenstra Conjecture for Imaginary Quadratic Class Groups**: for every odd prime `p`
and every finite abelian `p`-group `G`, the empirical proportion of imaginary quadratic fields
`ℚ(√d)` (`|disc(ℚ(√d))| ≤ X`) whose `p`-Sylow ideal class-group subgroup is isomorphic to `G`
tends to `cohenLenstraWeight p G` as `X → ∞`. -/
theorem cohen_lenstra_imaginary_quadratic : Conjecture := by
  sorry

end TruthMines.CohenLenstraImaginaryQuadratic
