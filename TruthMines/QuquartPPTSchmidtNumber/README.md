# Schmidt Number of Two-Ququart PPT States and `2`-Positive Maps (`QuquartPPTSchmidtNumber`)

Targets **Open Quantum Problems E35**
([`openquantumproblems.com/p/E35`](https://openquantumproblems.com/p/E35), *"Smallest local
dimensions for a PPT state of Schmidt number three"*): determining whether a bipartite quantum
state on $\mathbb{C}^4 \otimes \mathbb{C}^4$ with positive partial transpose (PPT) can exceed
Schmidt number $2$ (`¬ InSchmidtCone 2 ρ`, i.e., $\mathrm{SN}(\rho) \ge 3$, which equals $3$ under
Lee's upper bound $M_{\mathrm{PPT}}(4, 4) \le 3$) — and by machine-checked two-way Choi–Moreau
biconjugate duality (`ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree`)
whether every $2$-positive linear map $\Phi : M_4(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable
($\Phi = \Phi_1 + \Phi_2 \circ T$ with $\Phi_1, \Phi_2$ completely positive) — together with the
companion thresholds $M_{\mathrm{PPT}}(3, 4) \in \{2, 3\}$ (Yang–Leung–Tang 2016, Question 3.9) and
$M_{\mathrm{PPT}}(4, 5) \in \{3, 4\}$.

## Prior-Art Baseline (`tools/check_prior_art.py` + Literature Audit)

- **$2 \otimes 2$, $2 \otimes 3$, and $3 \otimes 3$**:
  - Peres (1996), Horodecki–Horodecki–Horodecki (1996), Woronowicz (1976):
    $M_{\mathrm{PPT}}(2, 2) = M_{\mathrm{PPT}}(2, 3) = 1$, while $M_{\mathrm{PPT}}(2, n) = 2$ for
    $n \ge 4$ (P. Horodecki 1997).
  - Y. Yang, D. H. Leung, and W.-S. Tang, *Linear Algebra Appl.* **503**, 233–247 (2016)
    ([`arXiv:1603.03534`](https://arxiv.org/abs/1603.03534)): every $2$-positive linear map
    $M_3(\mathbb{C}) \to M_3(\mathbb{C})$ is decomposable, so $M_{\mathrm{PPT}}(3, 3) = 2$; poses
    Question 3.9 on whether an indecomposable $2$-positive map $M_3(\mathbb{C}) \to M_4(\mathbb{C})$
    exists ($M_{\mathrm{PPT}}(3, 4) \in \{2, 3\}$; partial birank-$(6, 6)$ coverage in
    [`doi:10.5281/zenodo.24092013`](https://doi.org/10.5281/zenodo.24092013)).
- **Smallest known PPT state of Schmidt number $3$ ($4 \otimes 5$)**:
  - R. Krebs and M. Gachechiladze, *Phys. Rev. A* **113**, 062428 (2026)
    ([`arXiv:2509.07086`](https://arxiv.org/abs/2509.07086), Theorem 5): constructs a
    $(1, 2)$-locally extended generalized grid PPT state on $\mathbb{C}^4 \otimes \mathbb{C}^5$ of
    Schmidt number $3$, establishing $M_{\mathrm{PPT}}(4, 5) \ge 3$ (improving earlier $5 \otimes 5$
    and $4 \otimes 12$ constructions in *Phys. Rev. Lett.* **132**, 220203, 2024,
    [`arXiv:2402.12966`](https://arxiv.org/abs/2402.12966)) while leaving
    $M_{\mathrm{PPT}}(4, 5) \in \{3, 4\}$, $M_{\mathrm{PPT}}(4, 4) \in \{2, 3\}$, and
    $M_{\mathrm{PPT}}(3, n) \in \{2, 3\}$ ($n \ge 4$) open.
- **Two-ququart upper bound and real-vs-complex barrier**:
  - S. Lee, *Every two-ququart PPT state has Schmidt number at most three*
    ([`arXiv:2612.11228v2`](https://arxiv.org/abs/2612.11228), Dec 2026): proves
    $M_{\mathrm{PPT}}(4, 4) \le 3$ (and decomposability of $3$-positive maps on $M_4(\mathbb{C})$)
    via Kiem–Kye–Na (*Commun. Math. Phys.* **338**, 621, 2015) and rank-$2$ local projections,
    leaving $M_{\mathrm{PPT}}(4, 4) \in \{2, 3\}$ open (no Lean formalization published).
  - T. H. Dinh, M. T. Ho, C. T. Le, and T. D. Vuong, *Determinantal Kernel Schemes of Matrix Nets
    and Applications to Positive Maps* ([`arXiv:2609.09675`](https://arxiv.org/abs/2609.09675),
    Sep 2026): classifies positive-dimensional rank-$1$ determinantal kernel schemes of
    $3$-dimensional matrix nets and notes in Section 4 that `E35` ($2$-positive maps on
    $M_4(\mathbb{C})$) lies beyond rank-$1$ net geometry because it requires rank-$\le 2$ control on
    the Choi matrix.
  - C. Xiang ([`doi:10.5281/zenodo.25101117`](https://doi.org/10.5281/zenodo.25101117), Dec 2026):
    proves real-vs-complex separation
    $\mathrm{SN}_{\mathbb{C}}(\rho) = 2 < 3 = \mathrm{SN}_{\mathbb{R}}(\rho)$ on a $4 \otimes 4$ PPT
    state and collapse of Level-1 and $T_{BB'}$-only Level-2 ancilla-DPS relaxations over
    $\mathbb{C}$.
  - Multi-source scan via `tools/check_prior_art.py` confirms `E35` remains open across all tracked
    registries and live repositories.

## Machine-Checked Lean 4 Modules (`0 sorry`, `0 native_decide`, standard axioms)

All definitions use exact Mathlib complex matrix and positive-semidefinite types
(`Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ`, `Matrix.PosSemidef`) with zero toy proxies or unproved
literature hypotheses baked into definitions:

1. **`Basic.lean` — Bipartite States, Partial Transposition, and Schmidt-Number Cones**:
   - Spectral outer-product characterization `posSemidef_iff_exists_sum_pureProj`, kernel
     quadratic-form equivalence `posSemidef_dotProduct_mulVec_eq_zero_iff`, and rank-one
     Cauchy–Schwarz Schur subtraction `posSemidef_sub_schur_rankOne`.
   - `partialTransposeB`, `partialTransposeA`, `IsPPT`, `IsDensityState`, `HasSchmidtRankAtMost k`,
     `InSchmidtCone k`, `IsSeparable`, `isSeparable_isPPT`, `inSchmidtCone_min_of_posSemidef`, and
     isometric zero-padded embedding equivalences `isPPT_embedBipartite_iff` and
     `inSchmidtCone_embedBipartite_iff`.
2. **`Duality.lean` — Two-Way Choi–Jamiołkowski Duality, `k`-Positivity, and Range Criterion**:
   - `choiMatrix`, `mapOfChoi`, `choiMatrix_mapOfChoi`, `mapOfChoi_choiMatrix`, `amplifiedMap k Φ`,
     `IsKPositive k Φ`, `IsCompletelyPositive Φ`, and `IsDecomposableMap Φ`.
   - Complete proof of **Choi's theorem** (`isCompletelyPositive_iff_choiMatrix_posSemidef`),
     `isDecomposableMap_iff_exists_posSemidef`, complex polarization
     (`posSemidef_of_dotProduct_mulVec_nonneg`), **two-way Terhal–Horodecki pure- and mixed-state
     duality** (`isKPositive_iff_choiMatrix_dotProduct_nonneg`,
     `isKPositive_iff_trace_choiMatrix_mul_nonneg`), `isHermitian_choiMatrix_of_isKPositive`,
     `schmidtNumber_gt_and_not_decomposable_of_witness`, and `not_inSchmidtCone_of_range_orthog`.
3. **`ConeSeparation.lean` — Closedness of Schmidt & Decomposable Cones and Two-Way Biconjugate Duality**:
   - Frobenius Moreau nearest-point separation for closed convex cones of Hermitian matrices
     (`exists_hermitian_separating_of_not_mem_closed_cone`).
   - Trace-norm compactness proof that the decomposable Choi cone $\{P + Q^{T_A} : P, Q \succeq 0\}$
     is topologically closed (`isClosed_decomposableChoiFlat`).
   - Orthonormal left-factor compactness of `{ψ : HasSchmidtRankAtMost k ψ}`
     (`isClosed_hasSchmidtRankAtMost`), Conic Carathéodory theorem (`inSchmidtCone_exists_fixed_card`),
     and topological closedness of `InSchmidtCone k` (`isClosed_inSchmidtConeFlat`).
   - Full **two-way (`↔`) biconjugate theorems**:
     `inSchmidtCone_iff_forall_isKPositive_trace_nonneg`,
     `isDecomposableMap_iff_forall_isPPT_trace_nonneg`, and
     `forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone`.
4. **`LocalProjection.lean` — Unitary Gram Extension, Mixed-State Peel-Off, and `2 ⊗ n` Schur Reduction**:
   - Complex pseudo-reflection proof of unitary freedom of pure-state decompositions
     (`exists_unitary_of_sum_pureProj_eq`).
   - Full mixed-state local-projection Schmidt-number bound on both subsystems
     (`inSchmidtCone_of_localProjectionA`, `inSchmidtCone_of_localProjectionB`).
   - Lee's product-kernel conjugation and common off-diagonal annihilation lemmas
     (`partialTransposeB_mulVec_conj_product_zero`, `offDiagBlock_common_kernel_of_product_kernel`)
     and two-block `2 ⊗ n` PPT Schur subtraction (`twoByN_ppt_schur_reduction`).
5. **`Benchmarks.lean` — Certified Non-Vacuous Lower-Bound Witnesses (`4 ⊗ 4` and `4 ⊗ 5`)**:
   - `twoQuquartSN2State_benchmark`: normalized $4 \otimes 4$ PPT density state of exact Schmidt
     number $2$, certifying $M_{\mathrm{PPT}}(4, 4) \ge 2$.
   - `grid4x5SN3State_benchmark`: normalized $4 \otimes 5$ generalized grid PPT density state of
     exact Schmidt number $3$ via explicit $10$-term SOS partial transpose and five-$3 \times 3$-minor
     Nullstellensatz identity, certifying $M_{\mathrm{PPT}}(4, 5) \ge 3$.
6. **`DirectAndMapReductions.lean` — `k × k` CP Compressions, Arbitrary Product-Kernel `2 ⊗ n` Peeling, and UPB Pure-State Unsubtractability vs. Collective Cancellation**:
   - **Peres' pure-state PPT separability theorem** (`isPPT_pureProj_iff_hasSchmidtRankAtMost_one`,
     `isPPT_pureProj_iff_isSeparable`), showing no rank-$2$ pure state is PPT.
   - **Choi / Yang–Leung–Tang `k × k` compression theorem**
     (`choiMatrix_compressMap`, `isKPositive_iff_forall_compressMap_isCompletelyPositive`,
     `isDecomposableMap_compressMap`): $\Phi$ is $k$-positive iff every compression
     $Y \mapsto \Phi(V Y V^\dagger)$ is completely positive.
   - **Arbitrary nonzero product-kernel `2 ⊗ n` PPT Schur peeling**
     (`twoByN_ppt_product_kernel_peel`) and **`2 ⊗ 2` product-kernel separability**
     (`isSeparable_twoByTwo_of_product_kernel`).
   - **Universal pure-state unsubtractability of UPB states**
     (`isPureUnsubtractablePPT_of_unextendible_product_kernel`): *every* bipartite PPT state whose
     kernel contains an unextendible product family admits zero PPT pure-state subtractions
     $\rho - t |\psi\rangle\langle\psi|$ ($t > 0$, $\psi \ne 0$) of *any* Schmidt rank
     $1, 2, \dots, \min(m, n)$ — yet **`genTiles2QuquartState_theorem`** machine-checks an exact
     $18$-term $\mathbb{Z}_4$-orbit integer Schmidt-rank-$2$ decomposition of the birank-$(7, 7)$
     two-ququart real UPB state (`InSchmidtCone 2 genTiles2QuquartState`), proving that rank-$2$
     splittings on extremal $4 \otimes 4$ PPT edge states arise through **collective cancellation**
     of indefinite partial transposes rather than iterative one-vector PPT peeling.
7. **`ChoiPeelOff.lean` — Generalized Moore–Penrose Block-PSD Schur Complement, Range Support, and Choi–Yang–Leung–Tang `k`-Positive Peel-Off Theorem**:
   - **Spectral Moore–Penrose pseudoinverse and singular block-PSD Schur complement**
     (`psdPseudoInv`, `self_mul_psdPseudoInv_mul_self`, `posSemidef_fromBlocks_iff_schur`):
     $\begin{pmatrix} A & B \\ B^\dagger & C \end{pmatrix} \succeq 0 \iff A \succeq 0 \land A A^+ B = B \land C - B^\dagger A^+ B \succeq 0$.
   - **Exact kernel-orthogonal range support of `InSchmidtCone k`**
     (`inSchmidtCone_iff_exists_ker_orthog`), restricting all rank-$\le k$ decompositions to
     $\mathrm{Range}(\rho) \cap \Sigma_k$.
   - **Choi–Yang–Leung–Tang `(r + 1)`-positive peel-off decomposition**
     (`choiPeelMap`, `trivialLift`, `choi_peelOff_kPositive`,
     `twoPositive_decomposable_of_onePositive_decomposable`,
     `exists_twoPositive_not_decomposable_iff_exists_choiLift`; Yang–Leung–Tang `arXiv:1603.03534`,
     Theorems 2.7 and 3.2): decomposes every $(r + 1)$-positive linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$
     at any coordinate $p$ into a completely positive map $\Psi = \mathrm{choiPeelMap}\;\Phi\;p$
     matching $\Phi(E_{p,p})$ plus the trivial lifting of an $r$-positive map
     $\kappa : M_{m-1}(\mathbb{C}) \to M_n(\mathbb{C})$.
8. **`RankBoundedPeelOff.lean` — Sharp Rank-`≤ k` Peel-Off Persistence and Pure-Image Rank Obstructions**:
   - **Loewner monotonicity of `HasOperatorRankAtMost`**
     (`card_pos_eigenvalues_le_of_le_posSemidef_hasOperatorRankAtMost`,
     `card_pos_eigenvalues_le_of_hasOperatorRankAtMost`,
     `hasOperatorRankAtMost_of_le_posSemidef`): $0 \preceq B \preceq A$ and
     `HasOperatorRankAtMost k A` imply at most $k$ nonzero eigenvalues for $B$ and
     `HasOperatorRankAtMost k B`.
   - **Sharp rank-`≤ k` peel-off persistence theorem**
     (`choi_peelOff_preserves_kPositive_of_hasOperatorRankAtMost`,
     `choi_peelOff_kPositive_exact_of_hasOperatorRankAtMost`): whenever $2 \le k$ and
     `HasOperatorRankAtMost k (Φ (E_{p,p}))` ($p \notin \mathrm{range}(\iota)$), the Choi-peeled
     restriction $\kappa = \mathrm{congruenceMap}\;(\mathrm{embedMatrix}\;\iota)\;(\Phi - \mathrm{choiPeelMap}\;\Phi\;p)$
     retains **full $k$-positivity** (`IsKPositive k κ`), sharp against rank $k + 1$ (where the
     reduction map $R_2 : M_3(\mathbb{C}) \to M_3(\mathbb{C})$ at $k = 2$ has output rank $3$ and
     peels to a $1$-positive map that is not $2$-positive).
   - **Unitary-equivariant pure-state peeling and unconditional complete-positivity theorems**
     (`unitary_peelOff_fin_succ`, `isCompletelyPositive_of_isKPositive_succ_rankAtMost`,
     `isCompletelyPositive_of_isTwoPositive_fin3_rankAtMost_two`,
     `isCompletelyPositive_of_isTwoPositive_fin4_two_orthog_rankAtMost_two`):
     every $2$-positive map $M_3(\mathbb{C}) \to M_n(\mathbb{C})$ mapping at least one nonzero pure
     state $|v\rangle\langle v|$ to rank $\le 2$ is **completely positive** (hence decomposable),
     and every $2$-positive map $M_4(\mathbb{C}) \to M_n(\mathbb{C})$ mapping two orthogonal nonzero
     pure states to rank $\le 2$ is **completely positive** (hence decomposable).
9. **`SchurAndCompressionObstructions.lean` — Canonical Rank-`{3, 4}` Normalizations, Closed-Form Simultaneous `2 × 2` Schur-Complement Equivalences, and Non-Block-Diagonal Hook-Compression Union Theorem**:
   - **Two-way `GL_m(ℂ) × GL_n(ℂ)` invariance & canonical `I_4` vs. constant-rank-`3` dichotomy**
     (`codomainCongruenceMap`, `exists_invertible_conj_eq_canonicalProj`,
     `exists_normalized_twoPositive_indecomposable_fin_succ_fin4`,
     `exists_twoPositive_indecomposable_all_pure_rank_gt_two_iff_canonical_schurLift`):
     every $2$-positive indecomposable map $M_{d+1}(\mathbb{C}) \to M_4(\mathbb{C})$ whose pure-state
     outputs all have rank $> 2$ normalizes via $GL_{d+1}(\mathbb{C}) \times GL_4(\mathbb{C})$ either
     to an **$I_4$-anchored lift** ($\Phi'(E_{d,d}) = I_4$) or to a **uniform constant-rank-$3$
     projective-bundle lift** ($\Phi'(E_{d,d}) = \operatorname{diag}(1,1,1,0)$ with *every* nonzero
     pure state $|v\rangle\langle v|$ mapped to exact operator rank $3$).
   - **Closed-form simultaneous `2 × 2` Schur-complement `2`-positivity equivalences**
     (`psdPseudoInv_eq_self_of_isHermitian_idempotent`, `choiRankLift`,
     `choiPeelMap_last_eq_choiRankLift_of_isTwoPositive`,
     `isTwoPositive_choiRankLift_iff_forall_schur`,
     `isTwoPositive_choiProjectionLift_iff_normSq`,
     `isTwoPositive_choiIdentityLift_iff_orthonormal`,
     `choiRankThreeLift_kernel_pair_schur_nonneg`):
     eliminates the auxiliary Schur scalars $(z_1, z_2) \in \mathbb{C}^2$ analytically to prove that
     $\mathrm{trivialLift}(\kappa) + \mathrm{choiRankLift}(I_{r+2}, D)$ is $2$-positive iff for every
     orthonormal pair $e_1, e_2 \in \mathbb{C}^{r+2}$ and all $u_1, u_2 \in \mathbb{C}^d$
     ($\psi = u_1 \otimes e_1 + u_2 \otimes e_2$, $y = \sum_i D_i^\dagger \psi_i$),
     $\operatorname{Re}\langle \psi, C_\kappa \psi \rangle + \| y - \langle e_1, y \rangle e_1 - \langle e_2, y \rangle e_2 \|^2 \ge 0$.
   - **In-range kernel-orthogonal witnesses & unconditional resolution of non-block-diagonal hook-compression unions**
     (`not_inSchmidtCone_of_ker_orthog_witness`, `not_inSchmidtCone_of_hermitian_null_on_ker_orthog`,
     `inSchmidtCone_of_isPPT_hook_compression_union`,
     `inSchmidtCone_of_isPPT_general_hook_compression_union`):
     proves that *every* bipartite `IsPPT` operator $\rho$ supported on any orthogonal or oblique
     $GL_m(\mathbb{C}) \times GL_n(\mathbb{C})$ non-block-diagonal hook-compression union
     $S_{\mathrm{row}(P)} + S_{\mathrm{col}(Q)}$ (`localCongruence ((1 - P) * A) ((1 - Q) * B) ρ = 0`
     with $\operatorname{rank}(P) \le k_1$, $\operatorname{rank}(Q) \le k_2$) has its off-diagonal
     cross-coherence annihilated by partial-transpose positivity, splits via a chordal Moore–Penrose
     Schur complement into $\rho = \rho_1 + \rho_2$ supported on $P \otimes I_n$ and $I_m \otimes Q$,
     and satisfies `InSchmidtCone (max k₁ k₂) ρ` unconditionally.
10. **`CoCPAndRankThreeElimination.lean` — Exact Co-CP Peel-Off Decomposability, Complete Elimination of the Constant-Rank-`3` Bundle (`A = rankThreeProj4`) for `E35`, and Multi-Component `(1, 1)`-Compression / Grid Theorems**:
   - **Co-CP peel-off decomposability equivalence** (`coCPPeeledMap`,
     `choi_peelOff_completelyPositive_last`,
     `isDecomposableMap_trivialLift_add_choiRankLift_iff`,
     `isDecomposableMap_trivialLift_add_choiIdentityLift_iff`): characterizes exact decomposability
     of `trivialLift Fin.castSuccEmb κ + choiRankLift A D` via an additive PSD splitting
     $A_1 + A_2 = A$ and range-compatible block splitting $D_{1,i} + F_i^\dagger = D_i$ reducing to a
     $d \times d$ decomposable map with transposed co-CP subtraction $-F_j A_2^+ F_i^\dagger$.
   - **Complete elimination of the uniform constant-rank-$3$ projective-bundle branch for `4 ⊗ 4`**
     (`swapChoiMap`, `isKPositive_swapChoiMap_iff`, `isDecomposableMap_swapChoiMap_iff`,
     `isCompletelyPositive_fin3_of_apply_pureProj_mulVec_star_eq_zero`,
     `rankThreeLift_kappa_factors_and_annihilates`,
     `not_exists_constant_rankThree_schurLift_fin4_of_qutritQuquartDecomposable`,
     `isDecomposableMap_of_isTwoPositive_fin4_all_pure_rankAtMost_three`,
     `not_exists_constant_rankThree_schurLift_fin3_of_woronowicz`): proves via degree-$6$/degree-$4$
     determinant identities, bipartite Choi-swap rank peeling, and $\Lambda^2(\mathbb{C}^3)$
     cross-product complete positivity that modulo $3 \otimes 4$, *every* $2$-positive map
     $\Phi : M_4(\mathbb{C}) \to M_4(\mathbb{C})$ whose pure-state outputs all have operator rank
     $\le 3$ is decomposable.
   - **Multi-component $(1, 1)$-compression unions and non-hook grid theorems**
     (`isSeparable_of_isPPT_one_one_compression`, `orthProjSpan_spec`,
     `inSchmidtCone_two_of_isPPT_two_one_one_compression_sum`,
     `inSchmidtCone_of_isPPT_bipartite_grid_cover`, `isSeparable_of_isPPT_grid_matching`,
     `inSchmidtCone_of_isPPT_grid_cover_with_isolated_cells`).
11. **`IdentityLiftAndQutritReduction.lean` — Unconditional `3 ⊗ 4` Constant-Rank-`3` Elimination Without Woronowicz, Stiefel `2d × 2d` Matrix-PSD Equivalence, and Gauge-Rotated Co-CP Peel-Off**:
   - **Direct `2 ⊗ 3` complete positivity of `E₂₃`-annihilated `1`-positive maps without Woronowicz**
     (`isCompletelyPositive_swapChoiMap_iff`,
     `isCompletelyPositive_fin2_fin3_of_apply_pureProj_mulVec_star_eq_zero`): proves via
     $\{1, -1, i, -i\}$ polynomial polarization and explicit rank-$1$ product-vector realization of
     $(\xi(0,1)-\xi(1,0), \xi(0,2), \xi(1,2))$ that every $1$-positive map
     $\kappa' : M_2(\mathbb{C}) \to M_3(\mathbb{C})$ satisfying
     $\kappa'(\mathrm{pureProj}(u)) \overline{E_{23} u} = 0$ is **completely positive**.
   - **Unconditional elimination of the `A = rankThreeProj4` branch on `3 ⊗ 4` (modulo `3 ⊗ 3` only)**
     (`isCompletelyPositive_of_constant_rankThree_schurLift_fin3_of_coupling_ne_zero`,
     `factors_through_fin3_of_constant_rankThree_schurLift_fin3_of_coupling_eq_zero`,
     `not_exists_constant_rankThree_schurLift_fin3_of_qutritTwoPositiveDecomposable`): proves
     without Woronowicz that every $2$-positive constant-rank-$3$ Schur lift on
     $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ with nonzero last-row coupling $R \ne 0$ is
     **completely positive** (splitting on $\operatorname{rank}(R) = 2$ via
     $\det[R_0, R_1, \overline{R_0 \times R_1}] = \|R_0 \times R_1\|^2 > 0$ and on
     $\operatorname{rank}(R) = 1$ via bipartite Choi-swap rank-$1$ peeling at $|e_3\rangle\langle e_3|$
     and Moore–Penrose identity $c_R \langle v_0, A_0^+ v_0 \rangle = 1$), while $R = 0$ factors
     through $M_3(\mathbb{C}) \to M_3(\mathbb{C})$.
   - **Stiefel `2d × 2d` matrix-PSD equivalence and pseudoinverse-free orthogonal gauge co-CP peeling on `A = I_n`**
     (`grassmannSchurMatrix`, `isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef`,
     `gaugeCommutatorPeeledMap`, `isDecomposableMap_choiIdentityLift_of_gaugeCommutatorPeeledMap`,
     `scalarCommutatorPeeledMap`, `isDecomposableMap_choiIdentityLift_of_scalarCommutatorPeeledMap`):
     equates $2$-positivity of `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` to positive
     semidefiniteness of the $2d \times 2d$ operator
     $[V^\dagger(\kappa(E_{i,j}) + D_i(I - V V^\dagger)D_j^\dagger)V]_{i,j}$ over all Stiefel
     $2$-frames $V^\dagger V = I_2$, and constructs a pseudoinverse-free orthogonal gauge family
     $(c D_i - s K_i, s D_i + c K_i)$ ($c^2 + s^2 = 1$) of co-CP peelings specializing at $K = 0$,
     $s^2 = \alpha \in [0, 1]$ to $C_\kappa(i, j) + \alpha(D_i D_j^\dagger - D_j^\dagger D_i)$.
12. **`TwoQubitAndAnisotropicPeel.lean` — `Gr(2, 4)` Hodge Self-Duality, Pseudoinverse-Free Anisotropic Factor-Split Equivalence, Unconditional Two-Qubit (`2 ⊗ 2`) PPT Separability, and Product-Kernel `2 ⊗ 3` / `3 ⊗ 3` / `3 ⊗ 4` Theorems**:
   - **`Gr(2, 4)` Hodge self-duality and exact pseudoinverse-free anisotropic factor-split `↔` equivalence**
     (`grassmannSchurMatrix_eq_of_complement`, `grassmannDualPair_posSemidef`,
     `anisotropicFactorPeeledMap`, `anisotropicFactorPeeledMap_eq_gaugeCommutatorPeeledMap`,
     `isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit`):
     proves that on $\mathbb{C}^4$ every unitary $2 + 2$ block splitting $V V^\dagger + W W^\dagger = I_4$
     forces *both* Hodge-dual $2d \times 2d$ Schur matrices
     $[V^\dagger(\kappa(E_{i,j}) + (D_i W)(D_j W)^\dagger)V]_{i,j}$ and
     $[W^\dagger(\kappa(E_{i,j}) + (D_i V)(D_j V)^\dagger)W]_{i,j}$ to be simultaneously positive
     semidefinite, and eliminates all Moore–Penrose pseudoinverses from `coCPPeeledMap` via an exact
     `↔` characterization $C C^\dagger + T T^\dagger = I_n$, $N_i C^\dagger + T M_i^\dagger = D_i$
     capturing the partial-transpose right-vs.-left multiplication reversal.
   - **Complete unconditional proof of Peres–Horodecki–Størmer two-qubit (`2 ⊗ 2`) PPT separability**
     (`isSeparable_of_isPPT_twoByTwo`, `isDecomposableMap_of_isPositive_fin2_fin2`):
     proves from first principles (via bipartite PPT product rank-drop, elementary $2 \times 2$
     numerical-range rotation, and $SL_2(\mathbb{C})$ singlet congruence diagonalization, without
     importing Størmer or Woronowicz) that every $2 \otimes 2$ `IsPPT` operator is separable and
     every $1$-positive map $M_2(\mathbb{C}) \to M_2(\mathbb{C})$ is decomposable ($M_{\mathrm{PPT}}(2, 2) = 1$).
   - **Unconditional product-kernel `2 ⊗ 3`, `3 ⊗ 3`, `2 ⊗ 4`, and `3 ⊗ 4` orthogonal-UPB theorems**
     (`isSeparable_twoByThree_of_product_kernel`,
     `isSeparable_twoByFour_of_two_orthog_product_kernels`,
     `inSchmidtCone_two_of_isPPT_fin3_fin3_of_product_kernel`,
     `inSchmidtCone_two_of_isPPT_fin3_fin4_of_two_orthog_product_kernels`,
     `inSchmidtCone_two_of_isPPT_fin3_fin4_of_four_orthog_product_kernels`):
     proves unconditionally that every $2 \otimes 3$ PPT state with a nonzero product vector in
     $\ker \rho$ or $\ker \rho^{T_B}$ is separable, every $3 \otimes 3$ PPT state with a nonzero
     product vector in $\ker \rho$ or $\ker \rho^{T_B}$ (including *all* $3 \otimes 3$ UPB states)
     lies in `InSchmidtCone 2`, and every $3 \otimes 4$ PPT state whose kernel contains $4$
     pairwise-orthogonal nonzero product vectors (including *all* $3 \otimes 4$ orthogonal-UPB
     states, since $3 + 4 - 1 = 6 \ge 4$) lies in `InSchmidtCone 2`.
13. **`WoronowiczAndQutritDecomposability.lean` — Unconditional Woronowicz (`2 ⊗ 3` & `3 ⊗ 2`) PPT Separability and Yang–Leung–Tang (`3 ⊗ 3`) `2`-Positive Decomposability**:
   - **Discrete grid-plaquette winding-number root theorem over `ℂ` & Segre cubic / quadratic-antilinear root theorems**
     (`exists_root_cubic_complex`, `exists_root_deg_two_one_complex`,
     `isSeparable_twoByThree_of_three_orthog_ker`, `exists_product_orthog_ker_twoByThree_two_le1`):
     proves that every `2 ⊗ 3` PPT operator with $\dim \ker \rho \ge 3$ or $\dim \ker \rho^{T_B} \ge 3$
     is separable and finds simultaneous product-orthogonal directions whenever
     $(\dim \ker \rho, \dim \ker \rho^{T_B}) \ne (2, 2)$.
   - **`4 × 4` bordered normal dilation for birank `(4, 4)` (`2 ⊗ 3`) & unconditional Woronowicz / Yang–Leung–Tang theorems**
     (`exists_bordered_normal_eigenvector_fin3`, `isSeparable_of_isPPT_twoByThree`,
     `isSeparable_of_isPPT_threeByTwo`, `isDecomposableMap_of_isPositive_fin2_fin3`,
     `isDecomposableMap_of_isPositive_fin3_fin2`, `isDecomposableMap_of_isTwoPositive_fin3_fin3`,
     `inSchmidtCone_two_of_isPPT_fin3_fin3`):
     proves unconditionally from first principles (zero external axioms) that every $2 \otimes 3$
     and $3 \otimes 2$ `IsPPT` operator is separable ($M_{\mathrm{PPT}}(2, 3) = M_{\mathrm{PPT}}(3, 2) = 1$),
     every $1$-positive map $M_2(\mathbb{C}) \to M_3(\mathbb{C})$ or $M_3(\mathbb{C}) \to M_2(\mathbb{C})$
     is decomposable, every $2$-positive map $M_3(\mathbb{C}) \to M_3(\mathbb{C})$ is decomposable,
     and every $3 \otimes 3$ `IsPPT` operator lies in `InSchmidtCone 2` ($M_{\mathrm{PPT}}(3, 3) \le 2$),
     removing all `2 ⊗ 3` and `3 ⊗ 3` hypotheses from the $3 \otimes 4$ reductions.
14. **`HodgeDualAndFourDimensionalSplit.lean` — Unconditional `Gr(2, 4)` Hodge-Dual Frame Decomposability, Constructive Projection & `[V | W]` Anisotropic Factor Splits, Single-Product-Kernel `2 ⊗ 4` / `3 ⊗ 4` Theorems, and Choi-Swapped `I_3` `St(2, 3)` Equivalence**:
   - **Unconditional `2`-frame Hodge-dual and `3 × 3` Alice–Bob bi-compression decomposability**
     (`hodgeDual_twoFrame_compressions_decomposable_and_schurCP_fin2`,
     `hodgeDual_twoFrame_compressions_decomposable_and_schurCP_fin3`,
     `codomainCongruenceMap_fin3_isDecomposable_of_isTwoPositive_fin3`,
     `bicongruenceMap_fin3_isDecomposable_of_isTwoPositive_fin4`):
     proves that for every unitary $2 + 2$ block splitting $[V \mid W] \in U(4)$ and every $1$-positive
     $\kappa : M_d(\mathbb{C}) \to M_4(\mathbb{C})$ ($d \in \{2, 3\}$), both diagonal $2$-frame
     codomain compressions $V^\dagger \kappa(\cdot) V$ and $W^\dagger \kappa(\cdot) W : M_d(\mathbb{C}) \to M_2(\mathbb{C})$
     are unconditionally decomposable while both Hodge-dual cross-coupled Schur maps are completely
     positive, and every $3 \times 3$ Alice–Bob bi-compression of any $2$-positive map
     $M_4(\mathbb{C}) \to M_4(\mathbb{C})$ is unconditionally decomposable.
   - **Constructive pseudoinverse-free projection-complement and two-angle `[V | W]` Hodge-dual block splits**
     (`projectionAnisotropicSplit_identity`, `projectionAnisotropicSplit_coupling`,
     `isDecomposableMap_choiIdentityLift_of_projectionAnisotropicSplit`,
     `hodgeDualBlockSplit_identity`, `hodgeDualBlockSplit_coupling`,
     `isDecomposableMap_choiIdentityLift_of_hodgeDualBlockSplit`,
     `hodgeDualSingularSplit_coupling_and_cp_of_crossBlock_zero`):
     solves $C C^\dagger + T T^\dagger = I_n$, $N_i C^\dagger + T M_i^\dagger = D_i$ constructively
     with zero pseudoinverses across rank-$1$ hyperplane projections $P = |u\rangle\langle u|$,
     rank-$2$ Grassmannian projections $P = W W^\dagger$, two-angle $[V \mid W]$ splits, and the
     singular boundary split $C = V V^\dagger$, $T = W W^\dagger$ when $V^\dagger D_i W = 0$.
   - **Unconditional single-product-kernel separability (`2 ⊗ 4`) and `InSchmidtCone 2` (`3 ⊗ 4`, covering all orthogonal & non-orthogonal UPBs)**
     (`isSeparable_twoByFour_of_product_kernel`,
     `inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel`,
     `fin4_alice_slice_of_separable_inSchmidtCone_two`).
   - **Unconditional Choi-swapped `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` (`I_3` rank-`1` `St(2, 3)` perturbation) equivalence and coupling-kernel inertia bounds**
     (`isDecomposableMap_of_isTwoPositive_fin4_fin3_of_exists_rankAtMost_two`,
     `isDecomposableMap_of_isTwoPositive_fin3_fin4_of_exists_swap_rankAtMost_two`,
     `exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift`,
     `grassmannSchur_complement_normSq_ge_neg_choi_re`,
     `choiMatrix_nonneg_on_coupling_adj_ker_fin2`,
     `swappedQutrit_compressedChoi_nonneg_on_rankOne_hyperplane`).
15. **`KrylovLowRankAndSchurGraph.lean` — Codomain `2`-Frame Complete Positivity, Boundary First-Variation Normal Factorization, Krylov Low-Rank Theorems (`2 ⊗ 4` Rank `≤ 4` & `3 ⊗ 4` Birank `(5, 5)`), and `3 ⊗ 3 ↪ 4 ⊗ 3` Schur-Graph Dilation**:
   - **Codomain-only `2`-frame complete-positivity equivalence & `Gr(2, 4)` full-map Hodge-dual CP**
     (`hasSchmidtRankAtMost_two_right_fin2`, `isCompletelyPositive_of_isTwoPositive_codomain_fin2`,
     `isTwoPositive_iff_forall_twoFrame_codomainCongruence_isCompletelyPositive`,
     `hodgeDual_fullMap_twoFrame_compressions_isCompletelyPositive`):
     proves that every $2$-positive map into $M_2(\mathbb{C})$ is completely positive and equates
     $2$-positivity of $\Phi : M_m(\mathbb{C}) \to M_{r+2}(\mathbb{C})$ to complete positivity of
     every isometric $2$-frame codomain compression $V^\dagger \Phi(\cdot) V : M_m(\mathbb{C}) \to M_2(\mathbb{C})$,
     upgrading both full $[V \mid W] \in U(4)$ diagonal block maps and every tilted $2$-frame
     compression $(V R_1 + W R_2)^\dagger \Phi(\cdot) (V R_1 + W R_2)$ on `E35` to completely
     positive maps.
   - **Boundary first-variation normal factorization for extremal `2`-positive maps**
     (`choiMatrix_mulVec_eq_vecTensor_normal_of_sr2_zero`,
     `alice_orthog_normal_of_sr2_zero`):
     proves that at every Schmidt-rank-$\le 2$ boundary zero $\langle \psi, C_\Psi \psi \rangle = 0$
     of a $2$-positive map $\Psi : M_m(\mathbb{C}) \to M_3(\mathbb{C})$ with $[V \mid w] \in U(3)$,
     $C_\Psi \psi$ factors as a product vector $a \otimes w$ along $w$ with $a \perp \mathrm{AliceSpan}(\psi)$.
   - **Krylov invariant-subspace bilinear zero theorems & unconditional `2 ⊗ 4` rank-`≤ 4` / `3 ⊗ 4` birank-`(5, 5)` settlement**
     (`exists_bilinear_zero_fin2`, `exists_bilinear_zero_fin3_succ`,
     `exists_product_kernel_of_hasOperatorRankAtMost_fin_add_two_right`,
     `exists_product_kernel_of_hasOperatorRankAtMost_fin3_succ`,
     `isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four`,
     `inSchmidtCone_two_of_isPPT_fin3_fin4_of_rank_or_ptRank_le_five`):
     proves via matrix-trace column augmentation, Krylov observability determinants,
     Cayley–Hamilton, and Axler polynomial factorization over $\mathbb{C}$ that every complex
     bilinear pencil $\mathbb{C}^2 \times \mathbb{C}^n \to \mathbb{C}^n$ and
     $\mathbb{C}^3 \times \mathbb{C}^n \to \mathbb{C}^{n+1}$ ($n \ge 1$) has a nontrivial zero,
     settling **all** $2 \otimes 4$ `IsPPT` states with $\min(\operatorname{rank}\rho, \operatorname{rank}\rho^{T_B}) \le 4$
     (unconditionally separable) and **all** $3 \otimes 4$ `IsPPT` states with
     $\min(\operatorname{rank}\rho, \operatorname{rank}\rho^{T_B}) \le 5$ — including **every
     birank-$(5, 5)$, $(5, k)$, and $(k, 5)$ edge and non-edge $3 \otimes 4$ PPT entangled state**
     — unconditionally in `InSchmidtCone 2`.
   - **`3 ⊗ 3 ↪ 4 ⊗ 3` Schur-graph dilation, exact trace cancellation, scale invariance, and Question 3.9 bridge**
     (`schurGraphMatrix`, `schurGraphDilate`, `conj_schurGraphMatrix_choiIdentityLift`,
     `trace_choiIdentityLift_mul_schurGraphDilate`, `inSchmidtCone_schurGraphDilate_smul_iff`,
     `inSchmidtCone_two_schurGraphDilate_of_isSeparable`,
     `isDecomposableMap_of_forall_isPPT_schurGraphDilate_inSchmidtCone_two`,
     `forall_fin3_fin4_isPPT_inSchmidtCone_two_of_schurGraphDilate`).
16. **`SchurGraphGaugeAndHyperplane.lean` — Homogeneous `5`-D Hyperplane Cone Duality, Full `GL` Schur-Graph Gauge Group, Unconditional Scalar-Plus-Rank-One Woronowicz–Gram Settlement Across All `3 ⊗ 3` Entangled PPT States, and `4 ⊗ 4` (`E35`) Rank-`≤ 5` & Hodge-Dual Block Structure**:
   - **Homogeneous `5`-D hyperplane Schur-graph `HasSchmidtRankAtMost 2` & Question 3.9 bridge**
     (`hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane`,
     `inSchmidtCone_two_schurGraphDilate_of_hyperplane_sum`,
     `choiMatrix_nonneg_on_qutrit_coupling_hyperplane`,
     `forall_fin3_fin4_isPPT_inSchmidtCone_two_of_hyperplane_nonneg`):
     eliminates the quadratic inhomogeneous term from the `St(2, 3)` `I_3`-Schur inequality, proving
     that `choiMatrix κ'` is nonnegative on the `≥ 5`-dimensional homogeneous complex hyperplane
     `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ` for *every* `u ∈ ℂ³ \ {0}`.
   - **Full local `GL_{d+1}(ℂ) × GL_n(ℂ)` gauge group of `schurGraphDilate`**
     (`schurGraphDilate_add_scalar_eq_localCongruence`,
     `inSchmidtCone_schurGraphDilate_add_scalar_iff`,
     `schurGraphDilate_bobSimilarity`,
     `inSchmidtCone_schurGraphDilate_bobSimilarity_iff`):
     proves exact two-way `InSchmidtCone k` invariance under scalar shifts `D_i ↦ D_i + α_i • 1`
     (allowing canonical traceless `𝔰𝔩_3(ℂ)` or zero-eigenvalue gauge fixing) and simultaneous
     similarity `D_i ↦ B_invᴴ * D_i * Bᴴ`.
   - **Complete unconditional Woronowicz–Gram settlement of all scalar-plus-rank-one-functional couplings `D'_i = α_i I_3 + ζ_i w_0ᴴ` across all `3 ⊗ 3` entangled PPT states**
     (`inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace`,
     `inSchmidtCone_two_schurGraphDilate_of_scalar_add_rankOne`,
     `isDecomposableMap_of_swapped_qutrit_identityLift_orthog_eigenspace`):
     combines scalar-shift gauge invariance, `3 ⊗ 2` Woronowicz separability, and unitary Gram
     freedom to settle **every** `3 ⊗ 3` `IsPPT` operator `ρ` (including all entangled UPB and edge
     states of arbitrary birank) unconditionally for all couplings acting as scalars on a `2`-plane
     `w_0ᗮ ⊂ ℂ³`.
   - **Unconditional `4 ⊗ 4` (`E35`) rank-`≤ 5` Krylov product-kernel & Lee Case-2 `InSchmidtCone 3` theorem and `Gr(2, 4)` full-map CP local-graph positivity**
     (`exists_product_kernel_of_hasOperatorRankAtMost_fin4_five`,
     `inSchmidtCone_three_of_isPPT_fin4_fin4_of_product_kernel`,
     `inSchmidtCone_three_of_isPPT_fin4_fin4_of_rank_or_ptRank_le_five`,
     `hodgeDual_fullMap_localGraph_choi_posSemidef_and_decomposable_iff`).
17. **`HyperplaneDualityAndWindingObstruction.lean` — Exact Two-Way Hyperplane Cone Equivalence, Automatic `1`-Positivity, Full Alice `GL` Schur-Graph Gauge, Topological `ℂP¹` Winding Obstruction Eliminating All `I_3`-Schur Lifts of Choi–Kye–Lee Maps, `Gr(2, 4)` Local-Graph `IsKPositive 2` Equivalence, and `2 ⊗ 4` Off-Diagonal Common-Kernel Separability**:
   - **Exact two-way hyperplane cone equivalence & automatic `1`-positivity**
     (`inSchmidtCone_two_schurGraphDilate_iff_exists_hyperplane_sum`,
     `isPositive_of_choiMatrix_nonneg_on_coupling_hyperplanes`,
     `forall_fin3_fin4_isPPT_inSchmidtCone_two_of_hyperplane_nonneg_hermitian`):
     proves the exact `↔` equivalence between `InSchmidtCone 2 (schurGraphDilate D ρ)` and
     rank-one decompositions along the homogeneous coupling hyperplanes
     `(ℂ^d ⊗ u_rᗮ) ∩ (Z u_r)ᗮ`, and proves that coupling-hyperplane nonnegativity automatically
     forces `IsKPositive 1 κ`.
   - **Full local Alice `GL_d(ℂ)` Schur-graph gauge & matrix-pencil settlement**
     (`aliceBlockLift`, `schurGraphDilate_aliceGL`, `inSchmidtCone_schurGraphDilate_aliceGL_iff`,
     `inSchmidtCone_two_schurGraphDilate_of_pencil_orthog_eigenspace`).
   - **Universal topological `ℂP¹` winding-number obstruction & unconditional elimination of `I_3`-Schur `2`-positive lifts for Choi–Kye–Lee maps across all `54`-real-parameter couplings**
     (`exists_hyperplane_nonneg_point_along_projective_line`,
     `choiKyeLeeChoi`, `choiKyeLeeMap`, `not_isTwoPositive_choiIdentityLift_choiKyeLeeMap`).
   - **Exact two-way `Gr(2, 4)` block-pencil & open-Schubert-cell local-graph `IsKPositive 2` equivalences (`3 ⊗ 4` & `4 ⊗ 4` `E35`)**
     (`isTwoPositive_iff_forall_hodgeDual_pencil_choi_posSemidef`,
     `isTwoPositive_iff_forall_hodgeDual_localGraph_choi_posSemidef`).
   - **Unconditional `2 ⊗ 4` off-diagonal common-kernel separability & two-ququart (`4 ⊗ 4`, `E35`) off-diagonal block `InSchmidtCone 3` Case-1 reduction**
     (`isSeparable_twoByFour_of_offDiag_common_kernel`,
     `inSchmidtCone_three_of_isPPT_fin4_fin4_of_twoFrame_offDiag_kernel`,
     formalizing Lemma 3 and Case 1 of Theorem 1 in Lee `arXiv:2612.11228`).
18. **`QuarticHyperplaneAndUPBObstruction.lean` — Universal Algebraic Quartic `ℂP²` Subspace-Hyperplane Intersection, Unconditional Elimination of All Morse-Index-`≥ 4` Maps & All Orthogonal/Non-Orthogonal `3 ⊗ 3` UPB Witness Lifts, Cauchy-Interlacing & Holomorphic Pencil Obstructions, and `[V | W]` Matrix-Quadratic `E35` Duality**:
   - **Universal algebraic quartic subspace-hyperplane intersection along every projective line in `ℂP²`**
     (`exists_nonzero_in_fourDim_subspace_inter_coupling_hyperplane`):
     proves that for *every* `4` linearly independent vectors in `ℂ³ ⊗ ℂ³`, *every* `54`-parameter
     coupling `D' : Fin 3 → M_3(ℂ)`, and *every* projective line `ℓ ⊂ ℂP²`, there is a point
     `u ∈ ℓ` where the `4`-dimensional subspace intersects `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ` nontrivially.
   - **Unconditional elimination of all Morse-index-`≥ 4` maps and all `3 ⊗ 3` UPB / rank-`≤ 5` Terhal–Horodecki witnesses across arbitrary couplings**
     (`not_isTwoPositive_choiIdentityLift_of_fourDim_neg_subspace`,
     `exists_ne_zero_orthog_family`,
     `exists_four_pairwise_orthog_in_orthog_five_fin3_prod`,
     `not_isTwoPositive_choiIdentityLift_of_five_family_witness`,
     `not_isTwoPositive_choiIdentityLift_upbWitness`).
   - **Cauchy-interlacing slice elimination (`λ_2(C_u) < 0`) & holomorphic quadratic `ℂP¹` pencil obstruction**
     (`not_isTwoPositive_choiIdentityLift_of_slice_twoDim_neg`,
     `exists_hyperplane_nonneg_point_along_holomorphic_pencil`).
   - **Exact `[V | W] ∈ U(4)` block-`T_A` commutation & `2m × 2m` matrix-quadratic `IsKPositive 2` equivalence (`3 ⊗ 4` & `4 ⊗ 4` `E35`)**
     (`partialTransposeA_localCongruence_one_right`,
     `choiCrossBlock`,
     `choiMatrix_codomainCongruence_hodgeDual_localGraph_eq`,
     `isTwoPositive_iff_forall_hodgeDual_matrixQuadratic_posSemidef`).
19. **`Main.lean` — Target Propositions, Two-Way Biconjugate, Choi-Lifting, Pure-Image Rank, Pseudoinverse-Free `Gr(2, 4)` Hodge-Dual & Choi-Swapped `I_3` Equivalences, and Cross-Dimensional Reductions**:
   - Defines `QuquartPPTSchmidtNumberThree`, `QuquartTwoPositiveMapsDecomposable`,
     `QutritQuquartPPTSchmidtNumberThree`, `FourByFivePPTSchmidtNumberAtMostThree`, and
     `QutritTwoPositiveMapsDecomposable`.
   - Proves `ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree` (`↔`),
     `qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3` (`↔`),
     `qutritQuquartSN3_iff_exists_choiLift_twoPositive_indecomposable` (`↔`),
     `ququartSN3_iff_exists_choiLift_twoPositive_indecomposable` (`↔`),
     `isDecomposableMap_of_isTwoPositive_fin4_rankAtMost_two_of_not_qutritQuquartSN3`,
     `qutritQuquartSN3_iff_exists_twoPositive_indecomposable_all_pure_rank_gt_two` (`↔`),
     `ququartSN3_iff_qutritQuquartSN3_or_exists_twoPositive_indecomposable_all_pure_rank_gt_two` (`↔`),
     `qutritQuquartSN3_iff_exists_canonical_schurLift` (`↔`),
     `ququartSN3_iff_qutritQuquartSN3_or_exists_canonical_schurLift` (`↔`),
     `ququart_twoPositive_decomposable_of_all_pure_rankAtMost_three_of_not_qutritQuquartSN3`,
     `ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift` (`↔`),
     `qutritQuquart_constant_rankThree_nonfactoring_isCompletelyPositive`,
     `qutritQuquartSN3_iff_exists_stiefel_schurLift` (`↔`),
     `ququartSN3_iff_qutritQuquartSN3_or_exists_stiefel_schurLift` (`↔`),
     `ququartSN3_iff_qutritQuquartSN3_or_exists_hodgeDual_anisotropic_obstruction` (`↔`),
     `qutritQuquartSN3_iff_exists_hodgeDual_anisotropic_obstruction` (`↔`),
     `twoQubit_ppt_isSeparable_and_positiveMap_isDecomposable`,
     `woronowicz_twoByThree_ppt_isSeparable_and_positiveMap_isDecomposable`,
     `qutritTwoPositiveMapsDecomposable_theorem`,
     `qutrit_ppt_inSchmidtCone_two_and_twoPositiveMap_isDecomposable`,
     `qutrit_ppt_product_kernel_inSchmidtCone_two`,
     `qubitQuquart_ppt_product_kernel_isSeparable`,
     `qutritQuquart_ppt_product_kernel_inSchmidtCone_two`,
     `qutritQuquart_ppt_four_orthog_product_kernels_inSchmidtCone_two`,
     `ququart_twoPositive_bicompress_fin3_isDecomposable`,
     `ququart_hodgeDual_twoFrame_compressions_decomposable_and_schurCP`,
     `qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift` (`↔`),
     `qutritQuquart_schurLift_nonneg_on_coupling_adj_ker`,
     `qutritQuquart_isPPT_inSchmidtCone_two_of_hook_compression_union`,
     `ququart_isPPT_inSchmidtCone_two_of_hook_compression_union`,
     `qutritQuquart_imp_ququart`, `not_ququartSN3_imp_fourByFive_atMostThree`,
     `not_isSeparable_all_hyperplaneProj_of_ququartSN3`, and
     `ququart_witness_certifies_sn3_and_indecomposable`.

## Computational Diagnostics, Structural Obstructions, and Next-Turn Plan

- **Analytic complex Gauss–Newton $R(\rho) \cap \Sigma_2$ manifold projection & kernel-witness diagnostics**
  (reported strictly as observed upper bounds on $\operatorname{dist}(\rho, \mathcal{S}_2(\mathbb{C}))$
  except where backed by an explicit dual witness or exact rational decomposition):
  - On `grid4x5SN3State` ($4 \otimes 5$, range dimension $p = 9$), rank-$\le 2$ vectors inside
    $R(\rho)$ span only $42 / 81$ Hermitian dimensions with exact in-range residual
    $3 / 31 \approx 9.677 \times 10^{-2}$, and kernel-penalized dual witnesses
    $W(M) = M P_{\ker(\rho)} - |\phi\rangle\langle\phi|$ achieve a certified positive gap
    $+8.283 \times 10^{-2}$ at $M = 10^4$.
  - Using analytic complex Gauss–Newton projection onto $W_\perp^\dagger \operatorname{vec}(A B) = 0$
    coupled with Riemannian nullspace-projected gradient pricing (`inSchmidtCone_iff_exists_ker_orthog`),
    every tested genuine birank-$(5, 5)$ $3 \otimes 4$ PPT edge state (`#SR1 = 0`, zero product
    vectors in $R(\rho)$) achieves full Hermitian span $25 / 25$ with $\mathcal{S}_2$ residual
    $\sim 1.2 \times 10^{-16}$, and every tested genuine birank-$(6, 6)$ $4 \otimes 4$ PPT edge
    state (`#SR1 = 0`), generalized $4 \times 4$ grid state, antisymmetric-overlap $\Lambda^2(\mathbb{C}^4)$
    boundary PPT state, and adversarial perturbation minimizing $\sigma_{36}$ achieves **full
    Hermitian span $36 / 36$** ($\sigma_{36} \in [0.204, 0.455]$) with machine-zero $\mathcal{S}_2$
    residual (`0.000e+00` to `1.4e-13`).
- **Choi-lifting negative-eigenvalue obstruction ($M_2(\mathbb{C}) \to M_4(\mathbb{C}) \hookrightarrow M_3(\mathbb{C}) \to M_4(\mathbb{C})$)**:
  - By `qutritQuquartSN3_iff_exists_choiLift_twoPositive_indecomposable`, any $3 \otimes 4$
    counterexample must arise as $C_\Phi = \operatorname{diag}(C_\kappa, 0_4) + B B^\dagger$ for an
    indecomposable $1$-positive map $\kappa : M_2(\mathbb{C}) \to M_4(\mathbb{C})$. A rank-$1$-negative
    $C_\kappa = P_+ - |\phi\rangle\langle\phi|$ would lift immediately to a non-CP $2$-positive map,
    but on P. Horodecki's birank-$(5, 5)$ $2 \otimes 4$ PPT state $\rho_{24}$, product vectors inside
    $R(\rho_{24})$ span all $5$ dimensions of $R(\rho_{24})$; keeping at most $1$ or $2$ negative
    eigenvalues of $W_{\mathrm{LKCH}}$ while maintaining $1$-positivity collapses
    $\operatorname{dist}_{\mathrm{dec}}(C_\kappa)$ to $\sim 3.3 \times 10^{-16}$, whereas lifting
    $3$-negative-eigenvalue indecomposable $C_\kappa$ via $B B^\dagger$ to $\mu_2(C_\Phi) \ge 0$
    collapses $\operatorname{dist}_{\mathrm{dec}}(C_\Phi)$ to $\sim 10^{-16}$.
- **Why single-vector peel-off fails while collective decompositions succeed**:
  - On generic entangled birank-$(6, 6)$ two-ququart PPT edge states, rank-$3$ hyperplane peel-off
    faces codimension $(9 - 6) + (9 - 6) = 6 > 4 = \dim_{\mathbb{C}} \mathrm{Gr}(2, 4)$, and
    single-vector rank-$2$ PPT subtraction $\rho - t |\psi\rangle\langle\psi| \in \mathrm{PPT}$ is
    likewise obstructed (`IsPureUnsubtractablePPT` proved unconditionally for UPB states in
    `DirectAndMapReductions.lean`).
  - Algebraically, because $\Sigma_2 = \{M \in M_4(\mathbb{C}) : \operatorname{rank}(M) \le 2\}$ has
    projective codimension $(4 - 2)^2 = 4$ in $\mathbb{P}^{15}$ (and degree $20$), *every*
    $6$-dimensional subspace $\mathbb{P}(R(\rho)) \cong \mathbb{P}^5 \subset \mathbb{P}^{15}$ meets
    $\mathbb{P}(\Sigma_2)$ in projective dimension $\ge 5 - 4 = 1$, furnishing the curve of in-range
    rank-$2$ vectors whose indefinite partial transposes cancel collectively as exemplified by
    `genTiles2QuquartState_theorem`.
- **Holomorphic polarization & $4 \otimes 4$ core-completion obstruction for deficient Hermitian span $\dim_{\mathbb{R}} \operatorname{HermSpan}(R(\rho) \cap \Sigma_2) < p^2$**:
  - By holomorphic polarization on the totally real diagonal, $H \in \operatorname{Herm}(V)$ vanishes
    on $V \cap \Sigma_2$ iff $P_{S_\ell} H P_{S_\ell} = 0$ on $S_\ell = \operatorname{span}_{\mathbb{C}}(X_\ell)$
    for every irreducible component $X_\ell \subseteq V \cap \Sigma_2$. Disjoint-block reducible
    $4 \times 4$ PPT grid subspaces realize deficient Hermitian span (e.g. $34 / 36$ at $p = 6$)
    only via block-diagonal direct sums that decompose into $\mathcal{S}_2$ with residual
    $\sim 10^{-16}$.
  - Testing low-rank $4 \otimes 4$ PPT completions $\rho = K_0 + G G^\dagger$ of the $3 \times 3$
    rank-$3$ entangled core $K_0$ of `grid4x5SN3State` ($\lambda_{\min}(K_0^{T_B}) = -\sqrt{3}$)
    shows that $\operatorname{rank}(G) \le 3$ has no PPT completions, while every feasible
    $4 \otimes 4$ PPT completion for $\operatorname{rank}(G) \in \{4, 5, 6\}$ ($p \in \{7, 8, 9\}$)
    achieves **full Hermitian span $p^2 / p^2$** ($49 / 49$, $64 / 64$, $81 / 81$,
    $\sigma_{p^2} \in [0.425, 0.894]$) and converges to machine-zero $\mathcal{S}_2$ residual
    (`0.000e+00`) because $4 \otimes 4$ lacks the second ancilla column required in $4 \otimes 5$ to
    lock both off-diagonal cross-terms simultaneously.
- **Resolution of non-block-diagonal hook-compression unions, $\mathrm{Skew}_3(\mathbb{C})$ extensions, and single-negative-eigenvalue Choi-1975 Schur lifts**:
  - **Atkinson–Lloyd rank-$\le 2$ component diagnostics**: by Atkinson & Lloyd (*Quart. J. Math.
    Oxford* **31**, 253–262, 1980), irreducible linear spaces of rank-$\le 2$ matrices are either
    $(2,0)/(1,1)/(0,2)$ compression spaces or $\mathrm{Skew}_3(\mathbb{C})$. Every tested PPT
    completion of $\mathrm{Skew}_3(\mathbb{C}) + \mathbb{C} I_3$ in $3 \otimes 4$ ($p \in \{6, 7, 8, 9\}$)
    achieves full Hermitian span $p^2 / p^2$ ($36/36, 49/49, 64/64, 81/81$) and machine-zero
    $\mathcal{S}_2$ residual. Conversely, non-block-diagonal $(2, 0) + (0, 2)$ hook-compression
    unions $V \subseteq S_1 + S_2$ *do* admit PPT states with strictly deficient Hermitian span
    ($43/49$ at $p = 7$, $56/64$ at $p = 8$, $77/81$ at $p = 9$ in $4 \otimes 4$; $45/49$ at $p = 7$
    in $3 \otimes 4$), even with $\operatorname{span}_{\mathbb{C}}(V \cap \Sigma_2) = V$ — and
    `inSchmidtCone_of_isPPT_general_hook_compression_union` now proves analytically that *every*
    such orthogonal or oblique hook-compression union PPT state splits chordally into
    $\mathcal{S}_2$.
  - **Blind $\Sigma_3 \to \mathrm{PPT}$ homotopy vs. dual single-negative-eigenvalue Choi-1975 Schur lifts**:
    blind homotopy continuation from $\Sigma_3 \setminus \mathcal{S}_2$ into the PPT cone
    rediscovers $\mathrm{PPT} \setminus \mathcal{S}_2$ states on $4 \otimes 5$
    ($\operatorname{dist}_{\mathcal{S}_2} \approx 4.6 \times 10^{-2}$), whereas on $3 \otimes 4$ and
    $4 \otimes 4$ driving $\lambda_{\min}(\rho^{T_B}) \to 0$ collapses onto low-rank separable
    partial-transpose boundary states ($\operatorname{birank} = (9, 3)$ on $3 \otimes 4$,
    $\operatorname{birank} = (13..16, 4)$ on $4 \otimes 4$). On the dual side, lifting S.-J. Choi's
    1975 single-negative-eigenvalue indecomposable $1$-positive map $D[1.02, 1, 0] : M_3(\mathbb{C}) \to M_4(\mathbb{C})$
    ($\lambda_{\min}(C_\kappa) = -0.98$, $\operatorname{dist}_{\mathrm{dec}} = 0.3277$) with rank-$4$
    or rank-$3$ corner blocks produces **genuinely non-CP $2$-positive maps**
    ($\lambda_{\min}(C_\Phi) \in [-0.415, -0.127] < 0$), yet every boundary-$2$-positive projection
    collapses to $\operatorname{dist}_{\mathrm{dec}}(C_\Phi) \le 1.2 \times 10^{-7}$ (decomposable
    via simultaneous $P + Q^{T_A}$ splitting).
- **Co-CP peel-off decomposability, complete elimination of the constant-rank-$3$ bundle for `E35` (`4 ⊗ 4`), and multi-component $(1, 1)$-compression / non-hook grid theorems**:
  - **Analytical elimination of the `A = rankThreeProj4` projective-bundle branch of `E35`**: via degree-$6$ and degree-$4$ determinant identities on $\Phi(\mathrm{pureProj}(u, t))$, bipartite Choi-swap rank peeling at $|e_3\rangle\langle e_3|$, and $\Lambda^2(\mathbb{C}^3)$ cross-product complete positivity, `not_exists_constant_rankThree_schurLift_fin4_of_qutritQuquartDecomposable` and `ququart_twoPositive_decomposable_of_all_pure_rankAtMost_three_of_not_qutritQuquartSN3` prove unconditionally (modulo $3 \otimes 4$) that *every* $2$-positive map $\Phi : M_4(\mathbb{C}) \to M_4(\mathbb{C})$ whose pure-state outputs all have operator rank $\le 3$ is decomposable—collapsing `E35` (`ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift`) to a single $I_4$-anchored branch.
  - **Zero-shift $I_4$ co-CP peel-off phenomenon**: vectorized Grassmannian L-BFGS tests on zero-shift $I_4$-lifts of strictly indecomposable $1$-positive maps (Choi-1975 on $3 \times 4$ with $\operatorname{dist}_{\mathrm{dec}}(\kappa) = 0.3388$; Cho–Kye–Lee $(0.5, 0.1, 2.6)$ with $\operatorname{dist}_{\mathrm{dec}}(\kappa) = 0.1808$) reveal that splitting $D_i = D_{1,i} + F_i^\dagger$ in `coCPPeeledMap` cancels the negative Choi eigenvalue of $C_\kappa$ via the transposed co-CP subtraction $-F_j A_2^+ F_i^\dagger$ (`dist_dec(C_Φ) = 0.000000`) while $\mu_2(C_\Phi) \le -0.425 < 0$, long before the rank-$\le 2$ Grassmannian residual penalty can make $\Phi$ $2$-positive.
  - **Multi-component $(1, 1)$-compression unions and non-hook grid configurations**: single oblique $(1, 1)$-compression spaces force separability (`isSeparable_of_isPPT_one_one_compression`), pairwise sums of $(1, 1)$-compression spaces force `InSchmidtCone 2` (`inSchmidtCone_two_of_isPPT_two_one_one_compression_sum`), and $(k_1, k_2)$-covered coordinate grids together with arbitrary row/column-isolated $(1, 1)$ matching components decouple into `InSchmidtCone (max (max k₁ k₂) 1)` (`inSchmidtCone_of_isPPT_grid_cover_with_isolated_cells`).
- **Unconditional `3 ⊗ 4` constant-rank-$3$ elimination without Woronowicz, $4 \otimes 5$ witness peel-off anatomy, and full-rank Breuer–Hall $I_4$-lift diagnostics**:
  - **Both `E35` ($4 \otimes 4$) and Question 3.9 ($3 \otimes 4$ modulo $3 \otimes 3$) collapse to $A = I_4$**: `IdentityLiftAndQutritReduction.lean` eliminates the $A = \operatorname{diag}(1,1,1,0)$ constant-rank-$3$ branch on $3 \otimes 4$ without appealing to Woronowicz's $2 \otimes 3$ theorem (`qutritQuquart_constant_rankThree_nonfactoring_isCompletelyPositive`), reducing both $3 \otimes 4$ (modulo $3 \otimes 3$) and $4 \otimes 4$ to the Stiefel $2d \times 2d$ matrix-PSD condition `(grassmannSchurMatrix κ D V).PosSemidef` vs. `gaugeCommutatorPeeledMap κ D K c s`.
  - **$4 \otimes 5$ witness peel-off vs. full-rank $3 \times 4 \to 4 \times 4$ Breuer–Hall $I_4$-lifts**: on `grid4x5SN3State` ($M = 200$), the $2$-positive indecomposable witness $C_{\Phi_{45}} = W_0 - \mu_2(W_0) I_{20}$ ($v_{\mathrm{PPT}} = -6.06 \times 10^{-3} < 0$) has rank-$5$ corner $A_{45} = \Phi_{45}(E_{3,3})$ and peels to a $1$-positive $3 \times 5$ map $C_{\kappa_{45}}$ with a single negative eigenvalue ($-0.9091$) and $v_{\mathrm{PPT}}(C_{\kappa_{45}}) = -9.81 \times 10^{-2}$. By contrast, on the $6$-negative-eigenvalue full-rank Breuer–Hall restriction $\kappa_{\mathrm{BH}} : M_3(\mathbb{C}) \to M_4(\mathbb{C})$ ($\mu_1 = 0$, $v_{\mathrm{PPT}} = -(3 - 2\sqrt{2}) \approx -0.1716$), maximizing $\mu_2(C_\Phi)$ over $\|D\|_F \le R$ ($R \in [0.5, 4.0]$) keeps $|\mu_2(C_\Phi)|$ strictly $5.8\times$ to $12.4\times$ larger than $|v_{\mathrm{PPT}}(C_\Phi)|$ ($\mu_2 = -0.840$ vs. $v_{\mathrm{PPT}} = -0.137$ at $R = 0.5$; $\mu_2 = -0.204$ vs. $v_{\mathrm{PPT}} = -0.0164$ at $R = 4.0$, with Ostrowski $O(1/R^2)$ decay as $R \to \infty$), while Horodecki's $2 \times 4 \to 3 \times 4$ $I_4$-lift already turns decomposable ($v_{\mathrm{PPT}} > 0$) at $R = 0.5$ with $\mu_2 = -0.726 < 0$.
- **Leinaas–Myrheim–Ovrum edge-PPT birank survey & anisotropic vs. isotropic operator-split co-CP peeling**:
  - **All tested $3 \otimes 4$ and $4 \otimes 4$ edge PPT biranks collapse to $\mathcal{S}_2$**: using analytic-gradient L-BFGS minimization of $\frac{1}{2}\sum_{k \ge 3}\sigma_k(B c)^2$ (`260` random restarts) paired with NNLS conic assembly on exact Leinaas–Myrheim–Ovrum edge PPT states ($\lambda_{\min} > -10^{-13}$), *every* tested $3 \otimes 4$ edge birank $(5, 5)$, $(5, 6)$, $(6, 6)$, $(6, 7)$, $(7, 7)$ and *every* tested $4 \otimes 4$ edge birank $(5, 5)$ (including deficient-span $17/25$ configurations containing an isolated $17$th rank-$2$ ray), $(6, 6)$ (including Breuer–Hall-seeded $(6, 6)$), $(7, 7)$, $(7, 8)$, and $(8, 8)$ converges to machine-zero $\mathcal{S}_2$ residual ($1.38 \times 10^{-16}$ to $3.64 \times 10^{-16}$).
  - **Anisotropic factor-split peeling explains why tight $I_4$-lifts decompose even when isotropic scalar peeling fails**: on tight $2$-positive $I_4$-lifts constructed from indecomposable Breuer–Hall and embedded-Choi $3 \to 4$ maps, isotropic scalar peeling `scalarCommutatorPeeledMap` remains indecomposable ($\operatorname{dist}_{\mathrm{dec}} = 0.1723$ and $1.5202$), whereas anisotropic corner splitting $I_4 = C C^\dagger + T T^\dagger$ (with non-scalar $X = C C^\dagger$ eigenvalues $[0.6307, 0.8864, 0.9269, 0.9634]$ and $[0.5265, 0.7760, 0.9109, 0.9832]$) and boundary split $N_i C^\dagger + T M_i^\dagger = D_i$ makes `anisotropicFactorPeeledMap` decomposable to machine precision ($8.84 \times 10^{-15}$ and $2.31 \times 10^{-14}$), matching the exact equivalence `isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit`.
- **Next campaign steps**:
  1. **Closed in `WoronowiczAndQutritDecomposability.lean`**:
     unconditional Woronowicz separability on $2 \otimes 3$ and $3 \otimes 2$ (`M_PPT(2, 3) = M_PPT(3, 2) = 1`)
     and unconditional Yang–Leung–Tang `2`-positive decomposability on $3 \otimes 3$
     (`qutritTwoPositiveMapsDecomposable_theorem`, `inSchmidtCone_two_of_isPPT_fin3_fin3`),
     eliminating all `2 ⊗ 3` and `3 ⊗ 3` hypotheses (`qutritQuquartSN3_iff_exists_stiefel_schurLift`,
     `qutritQuquartSN3_iff_exists_hodgeDual_anisotropic_obstruction`).
  2. **Closed in `HodgeDualAndFourDimensionalSplit.lean`**:
     unconditional decomposability of both Hodge-dual $2$-frame codomain compressions
     $V^\dagger \kappa(\cdot) V, W^\dagger \kappa(\cdot) W : M_d(\mathbb{C}) \to M_2(\mathbb{C})$
     ($d \in \{2, 3\}$) and every $3 \times 3$ Alice–Bob bi-compression of any $2$-positive map on
     $M_4(\mathbb{C})$; constructive pseudoinverse-free projection-complement and two-angle
     $[V \mid W]$ solutions of $C C^\dagger + T T^\dagger = I_4$, $N_i C^\dagger + T M_i^\dagger = D_i$
     (matching Dykstra's rank-$1$/rank-$3$ corner splits on random $4$-frame compressions of
     `grid4x5Raw` and asymmetric non-commuting Choi lifts); unconditional single-product-kernel
     separability on $2 \otimes 4$ and `InSchmidtCone 2` on $3 \otimes 4$ (covering all orthogonal
     and non-orthogonal $3 \otimes 4$ UPBs); and the Choi-swapped `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` `I_3`
     rank-$1$ `St(2, 3)` perturbation equivalence
     `qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift` (where every $V \in \mathrm{St}(2, 3)$
     forces $(I_3 \otimes V^\dagger) C_{\kappa'} (I_3 \otimes V)$ to be nonnegative on a
     $5$-dimensional hyperplane, explaining why neither Choi-1975 nor Tiles-UPB lifts to a
     $2$-positive map $M_4(\mathbb{C}) \to M_3(\mathbb{C})$).
  3. **Next target (`3 ⊗ 4` via `St(2, 3)` rank-`1` hyperplane obstruction & `4 ⊗ 4` `E35` universal split)**:
     prove via `swappedQutrit_compressedChoi_nonneg_on_rankOne_hyperplane` that no indecomposable
     $1$-positive two-qutrit map $\kappa' : M_3(\mathbb{C}) \to M_3(\mathbb{C})$ admits a
     everywhere-rank-$3$ $2$-positive `I_3`-lift `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` (settling
     `¬ QutritQuquartPPTSchmidtNumberThree`), and combine with hyperplane projection splits
     `isDecomposableMap_choiIdentityLift_of_projectionAnisotropicSplit` to close
     `QuquartTwoPositiveMapsDecomposable` (`¬ QuquartPPTSchmidtNumberThree`).
