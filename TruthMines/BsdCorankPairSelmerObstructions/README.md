# BSD Corank-2 Selmer Obstructions and Divisible $\Sha[2^\infty]$

Formalization in pure-kernel Lean 4 (Mathlib `WeierstrassCurve ℚ`, `WeierstrassCurve.Affine.Point`,
`WeierstrassCurve.LSeries`, and adelic completions `ℝ` and `ℚ_[ℓ]`) of second-descent (`4`-Selmer)
and `2`-class-group obstructions governing **Birch and Swinnerton-Dyer (BSD) rank-`2` vs.
rank-`0` + $\Sha[2]$** phenomena on congruent number elliptic curves $E_n : y^2 = x^3 - n^2 x$.

## Key Breakthroughs Formalized

1. **Exact `4`-Selmer Separation on a `2`-Selmer Corank-`2` Twin Pair ($E_{2035}$ vs. $E_{25715}$)**:
   - Both $n_1 = 2035 = 5 \cdot 37 \cdot 11$ and $n_2 = 25715 = 5 \cdot 37 \cdot 139$ ($P = 185 = 5 \cdot 37$,
     $q_i \equiv 3 \pmod 8$) satisfy everywhere locally soluble diagonal `2`-coverings $(185, 185)$
     over $\mathbb{R} \times \prod_\ell \mathbb{Q}_\ell$ (`adelicTwoCoveringSoluble_diagonal_family`),
     sharing identical `2`-Selmer corank `2`, root number $+1$, and local Tamagawa data.
   - Using Cassels's tangent-plane `4`-covering lifts (`FirstTangentLiftAt`, `GaussianTangentLiftAt`),
     $E_{2035}$ admits a global/adelic `4`-covering lift (`adelicFourCoveringLift_survives_rankPair_twin`)
     and unconditionally has Mordell–Weil rank $\ge 2$ (`freeRankPair_twin_twoZeroThreeFive`),
     whereas **no** bad-supported adelic `4`-covering lift exists for $E_{25715}$ over
     $\mathbb{R} \times \mathbb{Q}_2 \times \mathbb{Q}_5 \times \mathbb{Q}_{37}$
     (`no_adelicFourCoveringLift_corankPair_obstructed`).
   - This settles `@[open_question] twoSelmerCorankPairForcesFourCoveringLift` in the negative
     (`twoSelmerCorankPairForcesFourCoveringLift_false`).

2. **Universal Mod-32 Primary Gaussian Homomorphism & Refutation of Das–De–Mondal Theorem 1.2 / Eq. (4.11)**:
   - Proves that for primary Gaussian integers $U + i V$ ($U$ odd, $V$ even, $U + V \equiv 1 \pmod 4$),
     the quartic sign $(-1)^{(U + V - 1)/4}$ (`primaryQuarticSign U V`) is an exact group
     homomorphism under Gaussian multiplication (`primaryQuarticSign_gaussianMul`).
   - Constructs an explicit `4`-prime counterexample $P_0 = 5 \cdot 29 \cdot 37 \cdot 53 = 284345$
     ($461^2 + (-268)^2$, `primaryQuarticSign 461 (-268) = false`) with Waterhouse splitting
     $(P_v, P_v') = (185, 1537)$ (`2 * 107² = 1537 * 3² + 185 * 7²`, $(107 / 284345) = -1$):
     - For $q_1 = 13331 \equiv 3 \pmod 8$ and $n_1 = 3790603195$, the uncorrected product
       $(q_1 / P_0)_4 (-1)^{(U_{P_0} + V_{P_0} - 1)/4} = -1$, yet $E_{3790603195}$ unconditionally has
       two $\mathbb{Z}$-independent infinite-order rational points (`freeRankPair_counterexampleN₁`),
       refuting `@[open_question] dasDeMondalUncorrectedEightRankFormula`
       (`dasDeMondalUncorrectedEightRankFormula_false`).
     - Conversely, for $q_2 = 1459 \equiv 3 \pmod 8$ and $n_2 = 414859355$, the uncorrected product
       is $+1$, yet the diagonal `2`-covering $(P_0, P_0)$ is everywhere locally soluble
       (`adelicTwoCoveringSoluble_counterexampleN₂`).

## Module Structure

- `WeierstrassTwoDescentAndHeight.lean`: Congruent number curve `congruentCurve n : WeierstrassCurve ℚ`,
  exact `2`-torsion classification, Kummer homomorphism `kummerHom` (`ker_kummerHom_eq_double_range`),
  `freeRankPair_of_kummerIndep`, and Heath-Brown–Monsky biquadratic torsors `BiquadraticTorsorEq`.
- `AdelicMonskyAndSecondDescentTower.lean`: True adelic `2`-covering solubility
  `AdelicTwoCoveringSoluble` over `ℝ` and `ℚ_[ℓ]` (via Hensel's lemma and Jacobi sums), Cassels
  tangent-plane `4`-covering lifts (`AdelicFourCoveringLift`), `E_{2035}` survival, and `E_{25715}`
  complete adelic annihilation (`no_adelicFourCoveringLift_corankPair_obstructed`).
- `GaussianBiquadraticDiagonalTorsor.lean`: Mod-32 primary Gaussian homomorphism
  (`primaryQuarticSign_gaussianMul`) and the `4`-prime Waterhouse counterexample `E_{3790603195}`
  vs. `E_{414859355}`.
- `UnconditionalCorankPairShaAndClassRank.lean`: Unconditional rank-`2` proof on `E_{2035}`,
  complete twin corank-`2` second-descent separation (`twinCorankPair_secondDescent_separation`),
  and structural `Sha[2]` obstruction (`nontrivialAdelicShaTwoTorsor_of_obstruction`).
- `Questions.lean`: Settled `@[open_question]` refutations and open BSD / `Sha[2^∞]_div` frontier
  questions on `WeierstrassCurve.LSeries`.

## Primary References

- Shamik Das, Debajyoti De, and Sudipa Mondal, *2-Selmer groups, 2-class groups, and congruent numbers*,
  `arXiv:2604.23482v1` (2026), [PDF](https://arxiv.org/pdf/2604.23482).
- J. W. S. Cassels, *Second descents for elliptic curves*, J. Reine Angew. Math. **494** (1998), 101–127.
- W. C. Waterhouse, *Pieces of eight in class groups of quadratic fields*, J. Number Theory **5** (1973), 95–97.
