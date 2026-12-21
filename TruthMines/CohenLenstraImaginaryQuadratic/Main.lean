module

public import TruthMines.CohenLenstraImaginaryQuadratic.EulerProduct
public import TruthMines.CohenLenstraImaginaryQuadratic.MomentInversion
public import TruthMines.CohenLenstraImaginaryQuadratic.PSylowSurjections
public import TruthMines.CohenLenstraImaginaryQuadratic.QBonferroni
public import TruthMines.CohenLenstraImaginaryQuadratic.QuadraticDiscriminant
public import TruthMines.CohenLenstraImaginaryQuadratic.Question

/-!
# Main target: Cohen–Lenstra heuristics for imaginary quadratic class groups

Target theorem module for the unit-rank-zero Cohen–Lenstra conjecture (`open-problems.md` L094,
64 pts) over imaginary quadratic fields `ℚ(√d)` (`d < 0` squarefree) at odd primes `p`.

By `conjecture_of_surjection_moments` (`MomentInversion.lean`, `0` `sorry`), the full distributional
conjecture `Conjecture` reduces unconditionally across all exponents and ranks to the arithmetic
surjection-moment asymptotic `SurjectionMomentsConjecture`: for every odd prime `p` and every finite
abelian `p`-group `H`, the empirical average `imagQuadSurjMoment H X` of
`|Surj(Cl(𝓞_{ℚ(√d)}), H)|` across negative squarefree radicands `d` with `|disc(ℚ(√d))| ≤ X`
(`d ∈ imagQuadRadicands X`, completeness verified unconditionally in `mem_imagQuadRadicands_iff`)
converges to `1` as `X → ∞`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

/-- Arithmetic surjection-moment asymptotic over imaginary quadratic class groups: for every odd
prime `p` and every finite abelian `p`-group `H`, the empirical average number of surjective
homomorphisms `Cl(𝓞_{ℚ(√d)}) →* H` over `d ∈ imagQuadRadicands X` converges to `1` as `X → ∞`. -/
private theorem imagQuad_surjection_moments : SurjectionMomentsConjecture := by
  sorry

/-- **Cohen–Lenstra Conjecture for Imaginary Quadratic Class Groups**: for every odd prime `p`
and every finite abelian `p`-group `G`, the empirical proportion of imaginary quadratic fields
`ℚ(√d)` (`|disc(ℚ(√d))| ≤ X`) whose `p`-Sylow ideal class-group subgroup is isomorphic to `G`
tends to `cohenLenstraWeight p G` as `X → ∞`. -/
theorem cohen_lenstra_imaginary_quadratic : Conjecture :=
  conjecture_of_surjection_moments imagQuad_surjection_moments

end TruthMines.CohenLenstraImaginaryQuadratic
