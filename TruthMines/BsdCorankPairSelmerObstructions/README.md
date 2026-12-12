# BSD Diagonal `2`-Covering Lifts, Tangent-Plane Obstructions, and `2`-Class-Group Counterexamples

Formalization in pure-kernel Lean 4 (Mathlib `WeierstrassCurve ℚ`, `WeierstrassCurve.Affine.Point`,
`WeierstrassCurve.LSeries`, Gauss reduced binary quadratic forms, and adelic completions `ℝ` and
`ℚ_[ℓ]`) of diagonal `2`-covering solubility, explicit Cassels tangent-plane lift obstructions,
and a complete machine-checked counterexample to Theorem 1.2 of Das–De–Mondal (`arXiv:2604.23482v1`)
on congruent number elliptic curves $E_n : y^2 = x^3 - n^2 x$.

## Key Results Formalized

1. **Adelic Diagonal `2`-Covering Solubility and Explicit Tangent-Plane Lift Separation ($E_{2035}$ vs. $E_{25715}$)**:
   - Both $n_1 = 2035 = 5 \cdot 37 \cdot 11$ and $n_2 = 25715 = 5 \cdot 37 \cdot 139$ ($P = 185 = 5 \cdot 37$,
     $q_i \equiv 3 \pmod 8$) admit everywhere locally soluble diagonal `2`-coverings $(185, 185)$
     over $\mathbb{R} \times \prod_\ell \mathbb{Q}_\ell$ (`adelicTwoCoveringSoluble_diagonal_family`,
     `adelicTwoCoveringSoluble_twoFiveSevenOneFive`).
   - On $E_{2035}$, explicit biquadratic witnesses on $(185, 185)$ and $(37, 5)$ establish
     unconditional Mordell–Weil rank $\ge 2$ (`freeRankPair_twin_twoZeroThreeFive`), and the
     explicit Cassels tangent-plane lift predicates (`FirstTangentLiftAt` at $(1, 1, 18)$ and
     `GaussianTangentLiftAt` at $(-11, 8)$) admit a global/adelic lift
     (`adelicFourCoveringLift_survives_rankPair_twin`).
   - On $E_{25715}$, **no** pair $(d_1, d_3)$ supported on $\{\pm 1, 2, 5, 37, 139\}$ admits a
     simultaneous local solution to `FirstTangentLiftAt` at $(1, 1, 18)$ and
     `GaussianTangentLiftAt` at $(-11, 8)$ over
     $\mathbb{R} \times \mathbb{Q}_2 \times \mathbb{Q}_5 \times \mathbb{Q}_{37}$
     (`no_adelicFourCoveringLift_corankPair_obstructed`, `twinCorankPair_secondDescent_separation`),
     settling `@[open_question] twoSelmerCorankPairForcesFourCoveringLift` in the negative
     (`twoSelmerCorankPairForcesFourCoveringLift_false`).

2. **Machine-Checked Counterexample Refuting Das–De–Mondal Theorem 1.2 (`arXiv:2604.23482v1`, p. 3) & Mod-32 Primary Gaussian Homomorphism**:
   - Proves that for primary Gaussian integers $U + i V$ ($U$ odd, $V$ even, $U + V \equiv 1 \pmod 4$),
     the quartic parity bit `primaryQuarticSign U V` is an exact homomorphism under Gaussian
     multiplication (`primaryQuarticSign_gaussianMul`), and demonstrates on the even-weight
     `4`-prime Waterhouse splitting $P_0 = 5 \cdot 29 \cdot 37 \cdot 53 = 284345 = 185 \cdot 1537$
     ($|v| = 2$, so $(-1 / P_v)_4 = +1$ in Eq. (4.11) while the proof of Theorem 1.2 on p. 13
     treats $(-1 / P_v)_4$ as $-1$) that $E_{3790603195}$ ($q_1 = 13331$) has unconditional
     Mordell–Weil rank $\ge 2$ (`freeRankPair_counterexampleN₁`) and $h(-284345) = 800 \equiv 32 \pmod{64}$
     (`imagQuadFormClassNumber_waterhouseCounterexampleP`), while $E_{414859355}$ ($q_2 = 1459$)
     has an everywhere locally soluble diagonal `2`-covering $(P_0, P_0)$
     (`adelicTwoCoveringSoluble_counterexampleN₂`).
   - Completely machine-checks the `4`-prime counterexample refuting Theorem 1.2 at $t = 4$,
     $(p_1, p_2, p_3, p_4) = (5, 13, 101, 109)$ ($P^* = 715585$), $q^* = 131 \equiv 3 \pmod 8$,
     and $n^* = P^* q^* = 93741635$ (`dasDeMondal_theorem_one_two_counterexample_verified`,
     `dasDeMondalTheoremOneTwoClassCongruence_false`):
     - Pairwise distinct primes $p_i \equiv 5 \pmod 8$ and $q^* \equiv 3 \pmod 8$ with $t = 4$ even;
     - Hypothesis (a): exact $\mathbb{F}_2$-rank $\operatorname{rank}_{\mathbb{F}_2}(A_{P^*}) = 3 = t - 1$
       (`dasDeMondalMatrix_minCounterexample_rank`);
     - Hypothesis (b): $(p_i / 131) = +1$ for every $i \in \{0, 1, 2, 3\}$
       (`minCounterexample_legendre_residues_at_oneThreeOne`);
     - Hypothesis (c) (`2`-covering `Sha[2]` finiteness): unconditional finiteness of the
       squarefree biquadratic `2`-covering `Sha[2]` torsor set `AdelicShaTwoTorsorClasses n` for
       every $n \ne 0$ (`adelicShaTwoTorsorClasses_finite`);
     - Congruent number witness: explicit rational right triangle of area $93741635$ and an
       infinite-order rational point on $E_{93741635}$ from $(13, 684, 13499, 7723)$ on $(P^*, P^*)$
       (`minCounterexample_congruent_and_infinite_order_point`);
     - Certified Gauss reduced positive-definite binary quadratic form class numbers:
       $h(-93741635) = 2336 \equiv 32 \pmod{64}$ (`imagQuadFormClassNumber_minCounterexampleN`)
       and $h(-715585) = 480 \equiv 32 \pmod{64}$ (`imagQuadFormClassNumber_minCounterexampleP`),
       violating Theorem 1.2's congruence $h(-n) \equiv h(-P) + 2^{t+1} \pmod{2^{t+2}}$.

## Module Structure

- `WeierstrassTwoDescentAndHeight.lean`: Congruent number curve `congruentCurve n : WeierstrassCurve ℚ`,
  exact `2`-torsion classification, Kummer homomorphism `kummerHom` (`ker_kummerHom_eq_double_range`),
  `freeRankPair_of_kummerIndep`, and Heath-Brown–Monsky biquadratic torsors `BiquadraticTorsorEq`.
- `AdelicMonskyAndSecondDescentTower.lean`: True adelic `2`-covering solubility
  `AdelicTwoCoveringSoluble` over `ℝ` and `ℚ_[ℓ]`, explicit Cassels tangent-plane lift predicates
  (`FirstTangentLiftAt`, `GaussianTangentLiftAt`), `E_{2035}` survival, and `E_{25715}`
  bad-supported adelic obstruction (`no_adelicFourCoveringLift_corankPair_obstructed`).
- `GaussianBiquadraticDiagonalTorsor.lean`: Mod-32 primary Gaussian homomorphism
  (`primaryQuarticSign_gaussianMul`) and the even-weight `4`-prime Waterhouse family
  `E_{3790603195}` (`rank ≥ 2`) vs. `E_{414859355}` (`AdelicTwoCoveringSoluble`).
- `ReducedFormClassNumbers.lean`: Gauss reduced positive-definite binary quadratic forms
  (`IsReducedPosDefForm`, `imagQuadFormClassNumber`), fail-closed prime-power root and class-number
  certification (`certifiedClassNumberOneModFour_sound`, `certifiedClassNumberThreeModEight_sound`),
  and kernel-certified evaluations $h(-715585) = 480$, $h(-93741635) = 2336$, and
  $h(-284345) = 800$.
- `UnconditionalCorankPairShaAndClassRank.lean`: Unconditional rank $\ge 2$ proof on `E_{2035}`,
  twin tangent-plane lift separation (`twinCorankPair_secondDescent_separation`), unconditional
  finiteness of `AdelicShaTwoTorsorClasses`, and the complete machine-checked refutation of
  Das–De–Mondal Theorem 1.2 (`dasDeMondal_theorem_one_two_counterexample_verified`).
- `Questions.lean`: Settled `@[open_question]` refutations and open BSD / `Sha[2^∞]_div` frontier
  questions on `WeierstrassCurve.LSeries`.

## Primary References

- Shamik Das, Debajyoti De, and Sudipa Mondal, *2-Selmer groups, 2-class groups, and congruent numbers*,
  `arXiv:2604.23482v1` (2026), [PDF](https://arxiv.org/pdf/2604.23482).
- J. W. S. Cassels, *Second descents for elliptic curves*, J. Reine Angew. Math. **494** (1998), 101–127.
- W. C. Waterhouse, *Pieces of eight in class groups of quadratic fields*, J. Number Theory **5** (1973), 95–97.
