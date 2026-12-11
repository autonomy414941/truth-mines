# Frontier Note: `class-groups-malle-field-counting`

## Context and Motivation

This note documents the pure-kernel Lean 4 formalization and unconditional reductions/classifications for Statement 34 (`ClassGroupsAndFields.lean`) of Levent Alpöge's 7 December 2026 41-statement release ([Hugging Face mirror](https://huggingface.co/datasets/nielsr/alpoge-lean-statements); [Rubinstein et al. overview, §X Statement 34 & §XI](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf)).

`ClassGroupsAndFields.lean` is the principal analytic/algebraic number-field counting and ideal class-group torsion file in the archive, bundling five famous asymptotic conjectures with explicit iterated-exponential constants at arbitrary exponent $\varepsilon = 1 / (g + 1)$ ($g \ge 0$):
1. Hermite–Minkowski bounded-ramification field counting (`UnramifiedOutsideWith`),
2. Duke's discriminant multiplicity conjecture (`DiscriminantMultiplicityWith`),
3. Linnik's degree-$d$ bounded-discriminant field count (`NearlyLinearWith`),
4. Malle's weak upper-bound conjecture (`MalleUpperWith`), and
5. Brumer–Silverman's $\ell$-torsion class group conjecture (`ClassGroupTorsionWith`).

## Verified Results in `TruthMines/ClassGroupsMalleFieldCounting/`

1. **Deductive Hierarchy, Radical Strengthening, and 10-to-3 Core Equivalence (`HierarchyAndTowerReductions.lean`)**:
   - Proves `unramifiedOutside_implies_radical_multiplicity` (strengthening `(a) → (b)` to $\operatorname{rad}(D)^{1/(g+1)}$ with zero constant loss), `torsion_discriminantMultiplicity_implies_nearlyLinear` (`(b) → (c)` via `NumberField.discr_ne_zero` and $1 \le D \le \lfloor X \rfloor$ summation with zero constant loss), and `torsion_malleUpper_implies_nearlyLinear` (`(d) → (c)` at $a = 1$ with zero constant loss), together with their 1-parameter counterparts.
   - Proves `poly_eight_le_pow_twenty_seven` ($7((g+1)g+4)^4 + 6(g+1) \le (g+2)^{27}$) and `countsFiveExponentials_implies_countsSixExponentials`, machine-checking the redundancy noted in §XI of Rubinstein et al. and collapsing the 10-conjunct `ClassGroupsAndFieldsStatement` via an exact `↔` equivalence (`classGroupsAndFieldsStatement_iff_threeCoreBounds`) to the 3 core bounds `(a) ∧ (d) ∧ (e)` of `CountsFiveExponentials`.

2. **Galois Cycle-Index Bounds, Empty Loci, and Unconditional Proofs for $d = 1$ and $d = 2$ (`MalleIndexAndQuadraticClassification.lean`)**:
   - Establishes the cycle-index identity $\operatorname{ind}(\pi) + \#\mathrm{cycles}_{\ge 2}(\pi) = |\operatorname{supp}(\pi)|$, transposition characterization $\operatorname{ind}(\pi) = 1 \iff \mathrm{cycleType}(\pi) = \{2\}$, universal upper bound $\operatorname{ind}_K(\sigma) \le [K:\mathbb{Q}] - 1$, and existence of $\sigma \in \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ with $1 \le \operatorname{ind}_K(\sigma) \le d - 1$ whenever $d \ge 2$, proving that the Malle set is literally empty (`= ∅`) for all $2 \le d \le a$ (`malle_set_empty_of_two_le_finrank_le_a`), alongside Minkowski's exponential empty locus for $X < \frac{4}{9}(3\pi/4)^d$.
   - Settles **all five** bounds `(a)–(e)` unconditionally at $d = 1$ with sharp constant $C = 1$ (`degree_one_all_five_bounds_sharp`).
   - Proves from `NumberField.integralBasis` that every quadratic subfield $K \subset \overline{\mathbb{Q}}$ satisfies $K = \mathbb{Q}(\sqrt{\Delta_K})$ (`quadratic_subfield_eq_adjoin_sqrt_discr`), proving signed discriminant uniqueness, sharp unsigned multiplicity $\le 2$ (`quadratic_discriminant_multiplicity_le_two`), exact unramified-outside count $\le 2^{\omega(m)+1} \le 2^{2^{g+1}+1} m^{1/(g+1)}$ (`quadratic_unramified_outside_le_two_pow`, `two_pow_primeFactors_le_rpow`), and **settling all four field-counting bounds `(a)–(d)` of `CountsFiveExponentials` unconditionally at $d = 2$ for every $g \in \mathbb{N}$** (`quadratic_all_four_counts_fiveExponentials`).

3. **Abelian Class-Group Torsion Filtration, Ellenberg–Venkatesh Reflection Barrier, and Klüners' Logarithmic Slack (`ClassGroupTorsionAndMalleBarriers.lean`)**:
   - Proves Lagrange divisibility $\#\operatorname{Cl}(\mathcal{O}_K)[\ell] \mid h_K$, coprime triviality, exact Bézout CRT multiplicativity, and prime-power submultiplicativity $\#\operatorname{Cl}(\mathcal{O}_K)[p^k] \le (\#\operatorname{Cl}(\mathcal{O}_K)[p])^k$ (`classGroup_torsion_structure`), reducing `(e)` to prime torsion exponents $\ell = p$.
   - Proves the Ellenberg–Venkatesh coset-packing reflection bound $|S| \cdot \#\operatorname{Cl}(\mathcal{O}_K)[\ell] \le r \cdot h_K$ (`classGroup_coset_reflection_bound`) and the quantitative $1/(2\ell)$ single-prime collision barrier (`single_prime_reflection_exponent_barrier` and `single_prime_reflection_asymptotic_obstruction`: $h / M \ge c_0 \Delta^{1/2 - 1/(2\ell)}$ at the Brauer–Siegel scale $h \ge c_0 \Delta^{1/2}$ under $M \le Y$ and $Y^{2\ell} \le \Delta$, strictly exceeding $C \Delta^{1/(g+1)}$ for all sufficiently large $\Delta$ whenever $1/(g+1) < 1/2 - 1/(2\ell)$).
   - Computes cycle indices $2$ and $3$ on the generators $(0\;1\;2)$ and $(0\;3)(1\;4)(2\;5)$ (`kluners_wreath_generators_cycle_indices`), certifies the lower bound $2 \le \operatorname{ind}(\pi)$ across every nonidentity element $\pi$ of the generated wreath subgroup `klunersWreathSubgroup` $= \langle (0\;1\;2), (0\;3)(1\;4)(2\;5) \rangle \le S_6$ (`kluners_wreath_subgroup_min_cycle_index`, attained at $(0\;1\;2)$), and proves `strong_vs_weak_malle_log_dichotomy` showing why intermediate-cyclotomic $\log X$ factors break pure $C X^{1/a}$ bounds while being universally absorbed by Alpöge's weak-Malle $+1/(g+1)$ slack.

## Open Next Steps

- **Quadratic $2$-Torsion (Gauss Genus Theory) vs. $3$-Torsion (`QuadraticClassGroupTorsionConjecture`)**: At $(d, \ell) = (2, 2)$, Gauss's genus theory bounds $\#\operatorname{Cl}(\mathcal{O}_K)[2] \le 2^{\omega(|\Delta_K|)}$, which by `two_pow_primeFactors_le_rpow` is $\le 2^{2^{g+1}+1} |\Delta_K|^{1/(g+1)}$; formalizing the 2-descent / unramified quadratic Hilbert class field bridge over Mathlib's `ClassGroup (𝓞 K)` would settle $(d, \ell) = (2, 2)$ unconditionally, isolating $(d, \ell) = (2, 3)$ (connected via Scholz reflection and Davenport–Heilbronn to cubic field counting $d = 3$) as the first genuinely open case of `(e)`.
- **Full `ClassGroupsAndFieldsConjecture`**: Registered as an open `@[open_question]` target in `Questions.lean`.
