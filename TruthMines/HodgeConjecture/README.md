# The Hodge Conjecture: Orthogonal Motivic Parity, Partition-Capacity Thresholds, and Spin-Triality Signature Obstructions

Pure-kernel Lean 4 formalization (`0 sorry`, `0` custom axioms, `0 native_decide`, zero digits in all Lean paths and declaration names) advancing the representation-theoretic, Tannakian, combinatorial, and real-Lie-theoretic foundations of the rational Hodge Conjecture on hyper-Kähler varieties of $\mathrm{K3}^{[n]}$-type and their powers and mixed products.

## Mathematical Context and Breakthrough Contributions

By Floccari–Fu (`arXiv:2610.31740v2`, Theorem 4.2, November 23, 2026), every projective variety $X$ of $\mathrm{K3}^{[n]}$-type is homologically motivated by $h^2(X)$ via Markman's algebraic correspondence $\kappa_0 \operatorname{td}_{X \times X}$, while Markman's monodromy operator algebra supplies an action $\gamma : \mathrm{O}(T(X)) \to \operatorname{Aut}_{\mathrm{Mot}}(h(X))$ by algebraic correspondences on $X$ and all self-powers $X^m$. For very general endomorphism algebra $E(X) = \mathbb{Q}$ of transcendental rank $r = \dim_{\mathbb{Q}} T(X) \ge 3$, the transcendental motivic Galois group $\mathcal{G}_{\mathrm{mot}}^1(X)$ satisfies the index-two sandwich $\mathrm{SO}(T(X)) \subseteq \mathcal{G}_{\mathrm{mot}}^1(X) \subseteq \mathrm{O}(T(X))$.

Recent December 2026 work (`hodge_conjecture_226` v2, Dec 6, 2026; `hodge_conjecture_227` v2, Dec 7, 2026) left three explicit structural gaps open:
1. **Partnerless regime $r \in \{20, 21, 22\}$ and intermediate degrees (`hodge_conjecture_227` Remark 5.1)**: K3-partner transfer requires $\rho(X) \ge 4$ ($r \le 19$), leaving partnerless varieties ($\rho(X) \in \{1, 2, 3\}$) without a converse equivalence and leaving Hodge classes between onset degree $r(r+1)$ and middle degree $2n$ undescribed.
2. **Free-polynomial vs. partition-weight self-power thresholds (`hodge_conjecture_226` Theorem C, `hodge_conjecture_227` Theorem 1)**: Prior bounds treated each factor $X$ as contributing arbitrary levels $\{1, \dots, n-1\}$ independently, ignoring the de Cataldo–Migliorini partition-weight bound $\sum_u i_u \le n$.
3. **Low-rank mixed-product Mumford–Tate splitting (`hodge_conjecture_226` Remark 4.3)**: Whether pairwise non-similarity of transcendental lattices $T(X_i)$ forces $\operatorname{Hdg}(\bigoplus_i T(X_i)) = \prod_i \mathrm{SO}(T(X_i))$ in low ranks ($r = 8$ spin triality and $r = 4$ split $\mathfrak{so}(2,2)$).

### What This Package Proves Unconditionally in Lean 4

Every theorem in `TruthMines/HodgeConjecture/` is proved unconditionally from Mathlib foundations (`[propext, Classical.choice, Quot.sound]`):

1. **Orthogonal Parity Decomposition, Reflection Averaging, and Partnerless Five-Way All-Power Equivalence (`OrthogonalParityAndTannakianDichotomy.lean`)**:
   - Constructs orthogonal Householder reflections of determinant $-1$ on any nondegenerate symmetric bilinear space $(V, B)$ over a characteristic-zero field (`exists_orthogonal_reflection_det_neg_one`), establishes $\det(O(V, B)) \subseteq \{\pm 1\}$ (`orthDet_eq_one_or_neg_one`), and proves the index-two dichotomy $\mathcal{G}_{\mathrm{mot}} \in \{\mathrm{SO}(V, B), \mathrm{O}(V, B)\}$ (`motivicGalois_eq_specialOrthogonal_or_orthogonal`).
   - Proves the canonical parity decomposition $\operatorname{Fix}(\mathrm{SO}(V, B)) = \operatorname{Fix}(\mathrm{O}(V, B)) \oplus V^{\det}$ (`soFixed_isCompl_oFixed_oDetEigen`) via explicit reflection averaging (`reflectionAvgProj`) and proves block-symmetrizer shared-slot annihilation (`distinct_active_levels_ge_of_blockSymmetrizer_ne_zero`).
   - Proves `partnerless_five_way_hodge_equivalence`: across any family of $\mathrm{O}(V, B)$-modules (indexing all powers $X^m$ and all even degrees $2p$), triviality of the determinant character, $\mathcal{G}_{\mathrm{mot}} = \mathrm{SO}(V, B)$, full Hodge algebraicity across all $(m, p)$, Hodge algebraicity at a single onset index, and algebraicity of **any single** nonzero $\det$-eigenclass at that onset are mutually equivalent.

2. **Sharp Partition-Capacity Self-Power Thresholds, Staircase Uniqueness, and Hard Lefschetz Intermediate-Degree Window (`PartitionCapacityAndPowerThresholds.lean`)**:
   - Proves that any finite set $A$ of positive active symmetric-power levels of total weight $\le n$ satisfies $\binom{|A|+1}{2} \le n$ (`active_level_card_triangular_bound`), with unique staircase attainment $A = \{1, 2, \dots, r\}$ at $n = \binom{r+1}{2}$ (`staircase_level_set_unique_at_triangular_threshold`, e.g., $n = 253$ for $r = 22$).
   - Proves discrete-convexity global optimality of `balancedPartitionCost` (`balancedPartitionCost_le_of_sum_ge`) and exact feasibility iff $n \ge \binom{\lceil r/m \rceil + 1}{2}$ with automatic middle-degree inequality $c^{\mathrm{part}}_{n,m}(r) \le nm$ (`exists_feasible_allocation_iff_and_cost_le_middle`).
   - Proves `freePolynomial_implies_partitionCapacity`, `unbounded_strict_improvement_family` (an infinite family $r = qm + 1$ where the gain $q - \lfloor q/m \rfloor \to \infty$), `concrete_veryGeneral_and_realMultiplication_improvements` (newly unlocking $n \in [31, 35]$ at $m=3$, $n \in [18, 20]$ at $m=4$, $n \in [12, 14]$ at $m=5$, $n \in [7, 9]$ at $m=7$, $n \in [4, 5]$ at $m=10$ for $r=22$, plus $n=5, m=2$ for RM degree $d=5$), and `hardLefschetz_detEigen_middle_window_iff` (proving $\det$-type classes exist in degree $2p$ iff $c^{\mathrm{part}}_{n,m}(r) \le p \le 2nm - c^{\mathrm{part}}_{n,m}(r)$).

3. **Intrinsic Killing-Form Signature Obstruction to Rank-Eight $D_4$ Spin Triality vs. Rank-Four Counterexample (`SpinTrialityAndMixedProductGoursat.lean`)**:
   - Proves from first principles that Mathlib's intrinsic `LieAlgebra.killingForm` on $\mathfrak{so}(\operatorname{diag}(\varepsilon_1, \dots, \varepsilon_n))$ equals $(n - 2)\operatorname{tr}(XY)$ (`killingForm_soDiag_eq`).
   - Proves `derivedCentralizer_vectorKthree_killing_nonpos`, `spinTriality_derivedCentralizer_has_positive_killing` (`killingForm = +96 > 0`), and `no_lieEquiv_maps_spinTriality_to_vectorKthree_cocharacter`: over any linearly ordered field ($\mathbb{Q}$ or $\mathbb{R}$), **no** Lie equivalence of $\mathfrak{so}(2, 6)$ maps the $D_4$ spin-triality K3 cocharacter $J_{\mathrm{spin}}$ to any nonzero multiple of the vector K3 cocharacter $J_{\mathrm{vec}}$, ruling out rank-$8$ spin-triality gluing in Hodge–Riemann signature $(2, 6)$.
   - Proves `rankFour_nonSimilar_proper_joint_gluing` (explicit $\mathfrak{sl}_2^3$ counterexample in rank $4$ with scalar endomorphisms, zero intertwiners $\operatorname{Hom} = 0$, and proper joint subalgebra) alongside `goursat_lieSubalgebra_direct_sum_or_isomorphism_graph` and `orthogonalLieDim_inj_and_gt_six`.

## Scope Separating Pure-Kernel Algebra from Cited Geometric Inputs

The Lean theorems formalize the exact algebraic, representation-theoretic, combinatorial, and real-Lie-theoretic deductions from Mathlib primitives without axiomatizing algebraic varieties or singular cohomology. Their translation to projective $\mathrm{K3}^{[n]}$-type varieties invokes the published/preprint geometric inputs of Floccari–Fu (`arXiv:2610.31740v2`), Markman (`arXiv:2509.23403v2`), and de Cataldo–Migliorini (`Invent. Math. 149 (2002), 595–634`).

## Module Inventory

- `OrthogonalParityAndTannakianDichotomy.lean`: Householder reflections, index-two motivic Galois dichotomy, parity decomposition, block-symmetrizer annihilation, and partnerless five-way equivalence.
- `PartitionCapacityAndPowerThresholds.lean`: Partition-capacity bounds, staircase uniqueness, balanced allocation convexity, unbounded improvement over free-polynomial bounds, and Hard Lefschetz middle-degree window.
- `OrthogonalKillingFormula.lean`: Universal Lie-equivalence invariance of `killingForm` and exact intrinsic Killing form `(card I - 2) * tr(XY)` on `soDiag ε`.
- `LowRankGluingAndGoursat.lean`: Rank-four `sl_2^3` non-similar proper joint-subalgebra counterexample, cocharacter-intertwining Goursat dichotomy, and orthogonal Lie dimension injectivity.
- `SpinTrialityAndMixedProductGoursat.lean`: Signature-`(2, 6)` Killing-form obstruction to rank-eight $D_4$ spin triality (`killingForm ≤ 0` vs. `+96 > 0`) and Walsh–Hadamard half-spin weight identity.
- `Questions.lean`: `#frontier` registry of the three settled theorem suites.
