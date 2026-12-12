---
status: active
related: [abc-conjecture, malle-conjecture, cohen-lenstra-heuristics]
summary: Pure-kernel Lean 4 formalization of Alpöge's ClassGroupsAndFields definitions, settling all d <= 2 field-counting clauses and the d <= 1 and g = 0 all-degree ClassGroupTorsionWith slices, proving an exact prescribed-constant composite-to-prime torsion equivalence for fiveExponentialsConstant and towerConst, and proving unconditional split-prime zero-collision and Ellenberg-Venkatesh amplification in imaginary quadratic fields.
---

# Class-Group Torsion, Prescribed-Constant Prime Reduction, and Imaginary-Quadratic Split-Prime Amplification

## Primary sources and scope

- **Verified primary documents:**
  - Levent Alpöge's December 7, 2026 release of 41 Lean 4 statement-only files (`http://alpo.ge/statements_only.tar.gz`), where `ClassGroupsAndFields.lean` poses `CountsFiveExponentials` and `countsSixExponentials` across `UnramifiedOutsideWith`, `DiscriminantMultiplicityWith`, `NearlyLinearWith`, `MalleUpperWith`, and `ClassGroupTorsionWith`.
  - Michael Rubinstein's Waterloo guide (`https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf`, §XI) on `ClassGroupsAndFields.lean`.
  - Prior literature on $\ell$-torsion in ideal class groups: Soundararajan (*J. London Math. Soc.* 61, 2000), Ellenberg and Venkatesh (*Ann. of Math.* 165:797–826, 2007, Lemma 2.3 and Proposition 2.2),Lemmermeyer (`https://arxiv.org/pdf/1309.1071`), and Bhargava, Shankar, Taniguchi, Thorne, Tsimerman, and Zhao (`https://arxiv.org/pdf/1701.02458`).
- **Scope:** Because Alpöge's proof modules remain unreleased, the general higher-degree ($d \ge 3$) field-counting clauses and prime-exponent ($p \ge 2$, $d \ge 2$, $g \ge 1$) sub-convexity torsion clauses remain open.

## Machine-verified results (`TruthMines/ClassGroupsMinkowskiTorsionAndQuadraticCounts/`)

- **Low-degree ($d \le 2$) resolution of all four field-counting clauses (`QuadraticSubfieldsAndMalleCounts.lean`).** Proves discriminant-square and signed odd-prime-core uniqueness for quadratic subfields of $\overline{\mathbb{Q}}$ (`quadratic_subfield_eq_adjoin_sqrt_discr`, `quadratic_subfield_unique_of_oddPrimeCore`), transposition cycle index `index K σ = 1` and emptiness of the $a \ge 2$ Malle set at $d = 2$ (`quadratic_malle_set_empty_of_two_le`), and settles all four field-counting clauses for $d \le 2$ and all $g \in \mathbb{N}$ (`alpoge_low_degree_field_counts_proved`).
- **All-degree Minkowski–Dedekind class-number bound, unconditional $g = 0$ & $d \le 1$ torsion slices, and exact prescribed-constant composite-to-prime equivalence (`MinkowskiIdealCountAndTorsionBounds.lean`).** Proves `#\{I \triangleleft \mathcal{O}_K : N(I) = n\} \le \prod_{p \mid n} (v_p(n) + 1)^d` (`card_ideals_absNorm_eq_le_prod_factorization`), symbolic sub-polynomial bounded-norm ideal counts (`card_nonzero_ideals_absNorm_le_subpoly`), and $h_K \le C_{\mathrm{Mink}}(d, k)\,|\Delta_K|^{1/2 + 1/(2k)}$ (`classNumber_le_minkowski_dedekind_subpoly`), settling the $d \le 1$ and all-degree $g = 0$ slices of `ClassGroupTorsionWith`. Furthermore, whereas Bhargava et al. reduce composite $\ell$ to prime $p$ with an existential $O_{d, \ell, \varepsilon}$ constant, dyadic shifting $g \mapsto 2g + 1$ proves (`fiveExponentialsConstant_sq_double_shift_le`, `fiveExponentialsConstant_le_towerConst`, `alpoge_prescribed_constant_prime_torsion_equivalence`) that `PrimeExponentHighDegreeClassGroupTorsion` ($d \ge 2$, $p$ prime, $g \ge 1$) is equivalent ($\leftrightarrow$) to **both** full `ClassGroupTorsionWith` clauses while preserving Alpöge's exact `fiveExponentialsConstant` and `towerConst`.
- **Imaginary-quadratic trace-matrix norm bound, unconditional split-prime zero-collision, and Ellenberg–Venkatesh amplification (`ImaginaryQuadraticPrimeCollisionAndTorsion.lean`).** For every imaginary quadratic field ($\operatorname{finrank}_{\mathbb{Q}} K = 2$, $\Delta_K < 0$), proves $|\Delta_K| + (\operatorname{Tr}_{\mathcal{O}_K/\mathbb{Z}} \gamma)^2 \le 4 N_{\mathcal{O}_K/\mathbb{Z}}(\gamma)$ for all $\gamma \in \mathcal{O}_K \setminus \mathbb{Z}$ (`abs_discr_add_trace_sq_le_four_mul_norm`), strict injectivity of $\mathfrak{p} \mapsto [\mathfrak{p}]^\ell$ on `splitPrimeIdealsLe K B` (even across conjugate primes over the same split rational prime) whenever $4 B^{2\ell} < |\Delta_K|$ (`splitPrimeIdealsLe_pow_class_inj_of_lt_discr`), and $\#\operatorname{Cl}(\mathcal{O}_K)[\ell] \cdot \#\mathtt{splitPrimeIdealsLe}(K, B) \le h_K$ (`ellenberg_venkatesh_torsion_mul_splitPrimes_le_classNumber`).

## Open hypotheses

- **Full `ClassGroupsAndFieldsStatement` (`AlpogeClassGroupsAndFieldsQuestion`).** Establish `PrimeExponentHighDegreeClassGroupTorsion` for prime exponents $p$ in degrees $d \ge 2$ at $g \ge 1$ (e.g., via effective small split-prime production or Arakelov/geometry-of-numbers point counting on generalized Fermat / norm forms) together with the $d \ge 3$ prescribed-ramification field counts.
