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
  - C. Xiang ([`doi:10.5281/zenodo.25101117`](https://doi.org/10.5281/zenodo.25101117), Dec 2026):
    proves real-vs-complex separation
    $\mathrm{SN}_{\mathbb{C}}(\rho) = 2 < 3 = \mathrm{SN}_{\mathbb{R}}(\rho)$ on a $4 \otimes 4$ PPT
    state and collapse of Level-1 and $T_{BB'}$-only Level-2 ancilla-DPS relaxations over
    $\mathbb{C}$.
  - Multi-source scan via `tools/check_prior_art.py` confirms `E35` remains open across all 12
    tracked sources.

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
7. **`Questions.lean` — `@[open_question]` Frontier Statements, Two-Way Equivalences, and Cross-Dimensional Reductions**:
   - Registers `QuquartPPTSchmidtNumberThree`, `QuquartTwoPositiveMapsDecomposable`,
     `QutritQuquartPPTSchmidtNumberThree`, and `FourByFivePPTSchmidtNumberAtMostThree`.
   - Proves `ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree` (`↔`),
     `qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3` (`↔`), `qutritQuquart_imp_ququart`,
     `not_ququartSN3_imp_fourByFive_atMostThree`, `not_isSeparable_all_hyperplaneProj_of_ququartSN3`,
     and `ququart_witness_certifies_sn3_and_indecomposable`.

## Computational Diagnostics, Structural Obstructions, and Next-Turn Plan

- **Exact in-range $R(\rho) \cap \Sigma_2$ column-generation & kernel-witness diagnostics**
  (reported strictly as observed upper bounds on $\operatorname{dist}(\rho, \mathcal{S}_2(\mathbb{C}))$
  except where backed by an explicit dual witness or exact rational decomposition):
  - On `grid4x5SN3State` ($4 \otimes 5$, range dimension $p = 9$), rank-$\le 2$ vectors inside
    $R(\rho)$ span only $42 / 81$ Hermitian dimensions with exact in-range residual
    $3 / 31 \approx 9.677 \times 10^{-2}$, and kernel-penalized dual witnesses
    $W(M) = M P_{\ker(\rho)} - |\phi\rangle\langle\phi|$ achieve a certified positive gap
    $+8.283 \times 10^{-2}$ at $M = 10^4$.
  - By contrast, across all tested entangled $3 \otimes 4$ extremal PPT edge states (Leinaas–Myrheim–Sollid
    biranks $(5, 5), (5, 6), (6, 6), (6, 7)$) and all tested entangled $4 \otimes 4$ extremal/structured
    PPT bound-entangled states (generic entangled `1`-edge birank-$(6, 6)$ states — as distinct from
    trivial separable mixtures of $6$ computational-basis product states — plus biranks
    $(7, 7), (7, 8), (8, 8), (9, 9)$ with CCNR trace norms up to $1.1288$, Pál–Vértesi / Breuer
    symplectic states, and $(1, 1)$-extended $4 \times 4$ grid states), $R(\rho) \cap \Sigma_2$ has
    **full Hermitian span $p^2 / p^2$** and in-range NNLS residuals drop to **$3.1 \times 10^{-16}\text{--}1.4 \times 10^{-13}$**.
  - Note on Level-1 gauge-fixed ancilla-DPS: even after enforcing pointwise left-isometry decoupling
    $\operatorname{Tr}_A(\sigma) = \tfrac{1}{2} I_2 \otimes \operatorname{Tr}_{AA'}(\sigma)$ and
    right Schmidt-orthogonality, $\sigma = \rho_{AB} \otimes I_{A'} \otimes |0\rangle\langle 0|_{B'}$
    remains feasible whenever $\rho_{AB}$ is PPT, so dual separation requires either full multi-copy
    Level-2/3 PPT constraints or range/kernel-penalized witnesses.
- **Why single-vector peel-off fails while collective decompositions succeed**:
  - On generic entangled birank-$(6, 6)$ two-ququart PPT edge states, rank-$3$ hyperplane peel-off
    faces codimension $(9 - 6) + (9 - 6) = 6 > 4 = \dim_{\mathbb{C}} \mathrm{Gr}(2, 4)$, and
    single-vector rank-$2$ PPT subtraction $\rho - t |\psi\rangle\langle\psi| \in \mathrm{PPT}$ is
    likewise obstructed (`IsPureUnsubtractablePPT` proved unconditionally for UPB states in
    `DirectAndMapReductions.lean` and observed numerically with
    $\min_{\psi \in R(\rho) \cap \Sigma_2, \|\psi\|=1} \lambda_{\max}(|\psi\rangle\langle\psi|^{T_B}|_{\ker \rho^{T_B}}) \ge 7.98 \times 10^{-2} > 0$
    on birank-$(6, 6)$ states).
  - Algebraically, because $\Sigma_2 = \{M \in M_4(\mathbb{C}) : \operatorname{rank}(M) \le 2\}$ has
    projective codimension $(4 - 2)^2 = 4$ in $\mathbb{P}^{15}$ (and degree $20$), *every*
    $6$-dimensional subspace $\mathbb{P}(R(\rho)) \cong \mathbb{P}^5 \subset \mathbb{P}^{15}$ has
    nonempty intersection $\mathbb{P}(R(\rho)) \cap \mathbb{P}(\Sigma_2)$ of projective dimension
    $\ge 5 - 4 = 1$ (a degree-$20$ curve when $\mathbb{P}(R(\rho))$ meets $\mathbb{P}(\Sigma_2)$
    transversally in general position, or higher-dimensional in degenerate positions such as
    $2 \times 3$-supported subspaces where $\operatorname{rank} \le 2$ holds everywhere), furnishing
    the rich supply of in-range rank-$2$ vectors whose indefinite partial transposes cancel
    collectively as exemplified by `genTiles2QuquartState_theorem`.
- **Next campaign steps**:
  1. **Generalize collective cancellation / $2 \times 2$ CP dilation to $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ and $M_4(\mathbb{C}) \to M_4(\mathbb{C})$**:
     exploit `isKPositive_iff_forall_compressMap_isCompletelyPositive` and `ConeSeparation.lean` to
     analyze simultaneous global CP + co-CP liftings of `compressMap V Φ` on birank-$(5, 5)$
     $3 \otimes 4$ and birank-$(6, 6)$ $4 \otimes 4$ extremal faces.
  2. **Multi-copy Level-2/3 full-PPT SDP & algebraic grid/matrix-net search**:
     probe non-transversal determinantal matrix nets ($R(\rho)$ intersecting $\Sigma_2$ with
     deficient Hermitian span $< p^2$); if any witness $(C_\Phi, \rho)$ with
     $\operatorname{Tr}(C_\Phi \rho) < 0$ exists, export an exact rational certificate under
     `certificates/ququart_ppt_schmidt_number/manifest.toml` bridged to
     `ququart_witness_certifies_sn3_and_indecomposable`.
