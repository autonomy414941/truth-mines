# BSD Diagonal `2`-Covering Lifts, Tangent-Plane Obstructions, and `2`-Class-Group Counterexamples

Formalization in pure-kernel Lean 4 (Mathlib `WeierstrassCurve ℚ`, `WeierstrassCurve.Affine.Point`,
`WeierstrassCurve.LSeries`, Gauss reduced binary quadratic forms, and adelic completions `ℝ` and
`ℚ_[ℓ]`) of a machine-checked arithmetic counterexample to Theorem 1.2 of Das–De–Mondal
(`arXiv:2604.23482v1`), together with diagonal `2`-covering solubility and restricted Cassels
tangent-plane lift obstructions on congruent number elliptic curves $E_n : y^2 = x^3 - n^2 x$.

## Key Results Formalized

1. **Machine-Checked Arithmetic Counterexample Refuting Das–De–Mondal Theorem 1.2 (`arXiv:2604.23482v1`, p. 3)**:
   - Completely machine-checks the `4`-prime counterexample at $t = 4$,
     $(p_1, p_2, p_3, p_4) = (5, 13, 101, 109)$ ($P^* = 715585$), $q^* = 131 \equiv 3 \pmod 8$,
     and $n^* = P^* q^* = 93741635$ (`dasDeMondal_theorem1_2_counterexample_verified`,
     `dasDeMondalTheorem1_2ClassCongruence_false`):
     - Pairwise distinct primes $p_i \equiv 5 \pmod 8$ and $q^* \equiv 3 \pmod 8$ with $t = 4$ even,
       together with `Squarefree 715585` and `Squarefree 93741635` (ensuring `imagQuadFormClassNumber`
       equals the ideal class number $h(\mathbb{Q}(\sqrt{-m}))$ of the quadratic field);
     - Hypothesis (a): exact $\mathbb{F}_2$-rank $\operatorname{rank}_{\mathbb{F}_2}(A_{P^*}) = 3 = t - 1$
       (`dasDeMondalMatrix_minCounterexample_rank`);
     - Hypothesis (b): $(p_i / 131) = +1$ for every $i \in \{0, 1, 2, 3\}$
       (`minCounterexample_legendre_residues_at_131`);
     - Scope note on Hypothesis (c): Theorem 1.2(c) assumes finiteness of the Galois-cohomological
       group $\amalg(E_n/\mathbb{Q})[2]$, which is not formalized as Galois cohomology in Mathlib.
       Externally, $\amalg(E_n/\mathbb{Q})[2]$ is unconditionally finite for every nonzero squarefree
       $n$ (and in particular $n^* = 93741635$) because it is a quotient of the finite $2$-Selmer
       group $\mathrm{Sel}_2(E_n/\mathbb{Q})$ via the $2$-descent exact sequence
       $0 \to E_n(\mathbb{Q})/2 E_n(\mathbb{Q}) \to \mathrm{Sel}_2(E_n/\mathbb{Q}) \to \amalg(E_n/\mathbb{Q})[2] \to 0$
       (J. H. Silverman, *The Arithmetic of Elliptic Curves*, GTM 106, Ch. X, Theorem 4.2;
       D. R. Heath-Brown, *Invent. Math.* **111** (1993), Lemma 1, cited in Das–De–Mondal §2
       Eq. (2.1)–(2.2)). Separately, `AdelicShaTwoTorsorClasses n` (`adelicShaTwoTorsorClasses_finite`)
       formalizes the finite positive-divisor Heath-Brown–Monsky biquadratic `2`-covering torsor set;
     - Congruent number and genuine infinite-order rational point: explicit rational right triangle
       of area $93741635$ and an affine rational point `pt` on $E_{93741635}$ constructed from
       $(13, 684, 13499, 7723)$ on $(P^*, P^*)$ satisfying both `¬ IsTwoTorsionPoint pt` and genuine
       infinite order `∀ m : ℤ, m ≠ 0 → m • pt ≠ 0`
       (`minCounterexample_congruent_and_infinite_order_point`, `infiniteOrder_of_kummerNonTorsion`);
     - Certified Gauss reduced positive-definite binary quadratic form class numbers:
       $h(-93741635) = 2336 \equiv 32 \pmod{64}$ (`imagQuadFormClassNumber_minCounterexampleN`)
       and $h(-715585) = 480 \equiv 32 \pmod{64}$ (`imagQuadFormClassNumber_minCounterexampleP`),
       refuting Theorem 1.2's predicted congruence $h(-n) \equiv h(-P) + 2^{t+1} \pmod{2^{t+2}}$.
   - Auxiliary primary Gaussian homomorphism and Waterhouse splitting computations
     (`GaussianBiquadraticDiagonalTorsor.lean`): proves multiplicativity of `primaryQuarticSign U V`
     for primary Gaussian integers (`primaryQuarticSign_gaussianMul`), and proves on the auxiliary
     `4`-prime product $P_0 = 5 \cdot 29 \cdot 37 \cdot 53 = 284345 = 185 \cdot 1537$ that
     $E_{3790603195}$ ($q_1 = 13331$) has Mordell–Weil rank $\ge 2$ (`freeRankPair_counterexampleN₁`),
     $h(-284345) = 800 \equiv 32 \pmod{64}$ (`imagQuadFormClassNumber_waterhouseCounterexampleP`),
     and $E_{414859355}$ ($q_2 = 1459$) has an everywhere locally soluble diagonal `2`-covering
     $(P_0, P_0)$ (`adelicTwoCoveringSoluble_counterexampleN₂`). *(Informal mathematical commentary:
     in Eq. (4.11) of `arXiv:2604.23482v1` both sides equal $-1$ on $P_0$, because $(-1 / P_v)_4 = +1$
     when $|v| = 2$ is even; the sign discrepancy in the proof of Theorem 1.2 on p. 13 arises after
     Eq. (4.11) when passing to even-weight splittings.)*

2. **Adelic Diagonal `2`-Covering Solubility and Restricted Tangent-Plane Lift Separation ($E_{2035}$ vs. $E_{25715}$)**:
   - Both $n_1 = 2035 = 5 \cdot 37 \cdot 11$ and $n_2 = 25715 = 5 \cdot 37 \cdot 139$ ($P = 185 = 5 \cdot 37$,
     $q_i \equiv 3 \pmod 8$) admit everywhere locally soluble diagonal `2`-coverings $(185, 185)$
     over $\mathbb{R} \times \prod_\ell \mathbb{Q}_\ell$ (`adelicTwoCoveringSoluble_diagonal_family`,
     `adelicTwoCoveringSoluble_25715`).
   - On $E_{2035}$, explicit biquadratic witnesses on $(185, 185)$ and $(37, 5)$ establish
     unconditional Mordell–Weil rank $\ge 2$ (`freeRankPair_twin_2035`), and the
     restricted Cassels tangent-plane lift predicates (`FirstTangentLiftAt` at $(1, 1, 14)$ with
     $185 + 11 = 14^2$, and `GaussianTangentLiftAt` at $(-11, 8)$) admit a global/adelic lift
     (`adelicFourCoveringLift_survives_rankPair_twin`).
   - On $E_{25715}$, **no** pair $(d_1, d_3)$ supported on $\{\pm 1, 2, 5, 37, 139\}$ admits a
     simultaneous local solution to the restricted predicates `FirstTangentLiftAt` at $(1, 1, 18)$
     ($185 + 139 = 18^2$) and `GaussianTangentLiftAt` at $(-11, 8)$ over
     $\mathbb{R} \times \mathbb{Q}_2 \times \mathbb{Q}_5 \times \mathbb{Q}_{37}$
     (`no_adelicFourCoveringLift_corankPair_obstructed`, `twinCorankPair_secondDescent_separation`,
     `twoSelmerCorankPairForcesFourCoveringLift_false`).

## Module Structure

- `WeierstrassTwoDescentAndHeight.lean`: Congruent number curve `congruentCurve n : WeierstrassCurve ℚ`,
  exact `2`-torsion classification, Kummer homomorphism `kummerHom` (`ker_kummerHom_eq_double_range`),
  `freeRankPair_of_kummerIndep`, and Heath-Brown–Monsky biquadratic torsors `BiquadraticTorsorEq`.
- `AdelicMonskyAndSecondDescentTower.lean`: Adelic positive-divisor `2`-covering solubility
  `AdelicTwoCoveringSoluble` over `ℝ` and `ℚ_[ℓ]`, restricted Cassels tangent-plane lift predicates
  (`FirstTangentLiftAt`, `GaussianTangentLiftAt`), `E_{2035}` survival, and `E_{25715}`
  bad-supported adelic obstruction (`no_adelicFourCoveringLift_corankPair_obstructed`).
- `GaussianBiquadraticDiagonalTorsor.lean`: Mod-32 primary Gaussian homomorphism
  (`primaryQuarticSign_gaussianMul`) and auxiliary calculations on $P_0 = 284345$,
  `E_{3790603195}` (`rank ≥ 2`), and `E_{414859355}` (`AdelicTwoCoveringSoluble`).
- `ReducedFormClassNumbers.lean`: Gauss reduced positive-definite binary quadratic forms
  (`IsReducedPosDefForm`, `imagQuadFormClassNumber` matching $h(\mathbb{Q}(\sqrt{-m}))$ for
  squarefree $m$), fail-closed prime-power root and class-number certification
  (`certifiedClassNumber1Mod4_sound`, `certifiedClassNumber3Mod8_sound`), and
  kernel-certified evaluations $h(-715585) = 480$, $h(-93741635) = 2336$, and $h(-284345) = 800$.
- `UnconditionalCorankPairShaAndClassRank.lean`: Unconditional rank $\ge 2$ proof on `E_{2035}`,
  restricted tangent-plane lift separation (`twinCorankPair_secondDescent_separation`), genuine
  infinite-order Kummer criterion (`infiniteOrder_of_kummerNonTorsion`), divisor-pair torsor
  finiteness (`adelicShaTwoTorsorClasses_finite`), and the machine-checked arithmetic counterexample
  refuting Das–De–Mondal Theorem 1.2 (`dasDeMondal_theorem1_2_counterexample_verified`).
- `Questions.lean`: Settled `@[open_question]` refutations and open BSD / `Sha[2^∞]_div` frontier
  questions on `WeierstrassCurve.LSeries`.

## Primary References

- Shamik Das, Debajyoti De, and Sudipa Mondal, *2-Selmer groups, 2-class groups, and congruent numbers*,
  `arXiv:2604.23482v1` (2026), [PDF](https://arxiv.org/pdf/2604.23482).
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), Ch. X, Theorem 4.2.
- D. R. Heath-Brown, *The size of Selmer groups for the congruent number problem*, Invent. Math. **111** (1993), 171–195, Lemma 1.
- J. W. S. Cassels, *Second descents for elliptic curves*, J. Reine Angew. Math. **494** (1998), 101–127.
- W. C. Waterhouse, *Pieces of eight in class groups of quadratic fields*, J. Number Theory **5** (1973), 95–97.
