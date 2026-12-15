# Open Quantum Problems E35 & Yang–Leung–Tang Question 3.9: Low-Rank Settlements, Single-Branch Schur-Lift Equivalences, and Universal Lift No-Go Theorems

Machine-checked Lean 4 results advancing **Open Quantum Problems E35**
([`openquantumproblems.com/p/E35`](https://openquantumproblems.com/p/E35), *"Smallest local
dimensions for a PPT state of Schmidt number three"*: whether $M_{\mathrm{PPT}}(4, 4) = 2$ or $3$)
and **Yang–Leung–Tang (2016) Question 3.9** (*Linear Algebra Appl.* **503**, 233–247,
[`arXiv:1603.03534`](https://arxiv.org/abs/1603.03534): whether $M_{\mathrm{PPT}}(3, 4) = 2$ or
$3$, equivalently whether every $2$-positive linear map $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ is
decomposable).

## Main Machine-Checked Results (`Main.lean`)

1. **Unconditional Low-Rank (`rank ≤ 5` / Birank-`(5, 5)`), Single-Product-Kernel (All `3 ⊗ 4` UPB
   States), and Oblique Hook-Compression Settlements**:
   - `qutritQuquart_ppt_rank_or_ptRank_le_five_inSchmidtCone_two`: every $3 \otimes 4$ `IsPPT`
     operator $\rho$ with $\operatorname{rank}\rho \le 5$ or
     $\operatorname{rank}\rho^{T_B} \le 5$ — covering all birank-$(5, 5)$, $(5, k)$, and $(k, 5)$
     edge and non-edge $3 \otimes 4$ PPT entangled states — lies unconditionally in
     `InSchmidtCone 2` ($\operatorname{SN}(\rho) \le 2$).
   - `qutritQuquart_ppt_product_kernel_inSchmidtCone_two`: every $3 \otimes 4$ `IsPPT` operator
     admitting a nonzero product vector $u \otimes w$ in $\ker\rho \cup \ker\rho^{T_B}$ — covering
     all orthogonal and non-orthogonal $3 \otimes 4$ unextendible-product-basis (UPB) states — lies
     unconditionally in `InSchmidtCone 2`.
   - `qubitQuquart_ppt_product_kernel_isSeparable`,
     `qubitQuquart_ppt_rank_or_ptRank_le_four_isSeparable`, and
     `ququart_ppt_rank_or_ptRank_le_five_inSchmidtCone_three`: unconditional $2 \otimes 4$
     single-product-kernel and rank-$\le 4$ PPT separability thresholds alongside unconditional
     $4 \otimes 4$ (`E35`) rank-$\le 5$ / birank-$(5, 5)$ `InSchmidtCone 3` settlement (built on
     first-principles proofs of Peres–Horodecki $2 \otimes 2$, Woronowicz $2 \otimes 3$, and
     Yang–Leung–Tang $3 \otimes 3$ with zero unproved literature assumptions).
   - `qutritQuquart_isPPT_inSchmidtCone_two_of_hook_compression_union` &
     `ququart_isPPT_inSchmidtCone_two_of_hook_compression_union`: every $3 \otimes 4$ or
     $4 \otimes 4$ `IsPPT` operator supported on an oblique $\mathrm{GL}_m(\mathbb{C}) \times
     \mathrm{GL}_4(\mathbb{C})$ rank-$(2, 2)$ hook-compression union lies unconditionally in
     `InSchmidtCone 2`.

2. **Canonical Single-Branch $I_3$ / $I_4$ Schur-Lift Equivalences (Eliminating the Constant-Rank-$3$
   Pure-Output Bundle)**:
   - `ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree`,
     `qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3`, `qutritQuquart_imp_ququart`, and
     `not_ququartSN3_imp_fourByFive_atMostThree`: exact closed-cone biconjugate equivalences and
     cross-dimensional reductions $3 \otimes 4 \to 4 \otimes 4 \to 4 \otimes 5$.
   - `qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift` &
     `ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift`: eliminates the constant-rank-$3$
     pure-output bundle unconditionally on $3 \otimes 4$ and on $4 \otimes 4$ modulo $3 \otimes 4$,
     proving (`↔`) that any Question 3.9 counterexample reduces to an $I_3$-anchored $2$-positive
     Schur lift $\kappa' \oplus 0 + \operatorname{choiRankLift}(I_3, D') : M_4(\mathbb{C}) \to
     M_3(\mathbb{C})$ of an indecomposable $1$-positive two-qutrit map
     $\kappa' : M_3(\mathbb{C}) \to M_3(\mathbb{C})$.
   - `qutrit_ppt_orthog_eigenspace_schurGraphDilate_inSchmidtCone_two`: settles unconditionally
     across all $3 \otimes 3$ entangled PPT states every coupling family
     $D' : \mathrm{Fin}\,3 \to M_3(\mathbb{C})$ admitting a common $2$-dimensional orthogonal
     eigenspace $w_0^\perp \subset \mathbb{C}^3$.

3. **Universal $I_3$-Schur $2$-Positive Lift No-Go Theorems Across All $54$-Parameter Couplings
   $D' : \mathrm{Fin}\,3 \to M_3(\mathbb{C})$ (`NoGoAndWindingObstructions.lean`)**:
   - `qutrit_fourDim_neg_subspace_no_twoPositive_identitySchurLift`: eliminates all maps
     $\kappa' : M_3(\mathbb{C}) \to M_3(\mathbb{C})$ with Morse index $\ge 4$ via algebraic quartic
     $\mathbb{CP}^2$ subspace-hyperplane intersection.
   - `qutrit_upbWitness_no_twoPositive_identitySchurLift`: eliminates all $5$-element orthogonal and
     non-orthogonal $3 \otimes 3$ UPB Terhal–Horodecki witness maps across arbitrary couplings $D'$.
   - `choiKyeLee_no_twoPositive_identitySchurLift`: eliminates the generalized Choi–Kye–Lee
     indecomposable positive map family $\Phi_{[a, b, c]}$ for all $6a + b + c < 10$,
     $0 \le 2a + 2 - b - c$ (including Choi's canonical $\Phi_{[1, 1, 0]}$) across arbitrary $D'$
     via discrete grid-plaquette $\mathbb{CP}^1$ winding-number obstruction.
   - `qutrit_slice_twoDim_neg_no_twoPositive_identitySchurLift`: eliminates all maps whose
     compressed slice $(I_3 \otimes V^\dagger) C_{\kappa'} (I_3 \otimes V)$ has $\ge 2$ negative
     eigenvalues along any nonzero direction $u \in \mathbb{C}^3 \setminus \{0\}$.

## Module Overview

| Module | Contents |
| --- | --- |
| `Basic.lean` | Bipartite tensor algebra, partial transposes, `IsPPT`, `HasSchmidtRankAtMost`, `InSchmidtCone`, and isometric embeddings |
| `Duality.lean` | Choi–Jamiołkowski isomorphism, `IsKPositive`, `IsCompletelyPositive`, `IsDecomposableMap`, and trace duality |
| `ConeSeparation.lean` | Closedness of `InSchmidtCone k` and decomposable Choi cones; Moreau biconjugate separation equivalences |
| `LocalProjection.lean` | `HasOperatorRankAtMost`, local projection Schmidt-cone decomposition, and $2 \otimes n$ Schur reduction |
| `DirectAndMapReductions.lean` | $k \times k$ CP matrix compressions and $2 \otimes 2$ product-kernel separability |
| `ChoiPeelOff.lean` | Rank-$1$ Choi peel-off preserving $k$-positivity and abstract Yang–Leung–Tang dimension drop |
| `RankBoundedPeelOff.lean` | Exact arbitrary-rank-$r$ Choi peel-off (`r ≤ k`) and unitary pure-input alignment |
| `SchurAndCompressionObstructions.lean` | Canonical $I_4$ vs. `rankThreeProj4` Schur-lift dichotomy and oblique hook-compression settlements |
| `CoCPAndRankThreeElimination.lean` | Co-CP peeling, `swapChoiMap`, and constant-rank-$3$ projective-bundle elimination |
| `TwoQubitAndAnisotropicPeel.lean` | Stiefel Schur matrix characterization, anisotropic factor-split equivalence, $2 \otimes 2$ PPT separability, and `ppt_product_rank_drop_step` |
| `WoronowiczAndQutritDecomposability.lean` | Discrete grid-plaquette winding theorem, unconditional Woronowicz ($2 \otimes 3$, $3 \otimes 2$) PPT separability, and Yang–Leung–Tang ($3 \otimes 3$) $2$-positive decomposability |
| `HodgeDualAndFourDimensionalSplit.lean` | Single-product-kernel settlements ($2 \otimes 4$, $3 \otimes 4$) and Choi-swapped $I_3$ equivalence for Question 3.9 |
| `KrylovLowRankAndSchurGraph.lean` | Krylov bilinear kernel zero existence, low-rank $2 \otimes 4$ ($\le 4$) & $3 \otimes 4$ ($\le 5$) settlements, and `schurGraphDilate` |
| `SchurGraphGaugeAndHyperplane.lean` | Coupling-hyperplane `SR ≤ 2` dilation, common-eigenspace coupling settlement, and $4 \otimes 4$ (`E35`) rank-$\le 5$ settlement |
| `NoGoAndWindingObstructions.lean` | Universal $I_3$-Schur $2$-positive lift no-go theorems (Choi–Kye–Lee, Morse index $\ge 4$, $3 \otimes 3$ UPB witnesses, and Cauchy-interlacing slice index $\ge 2$) |
| `Main.lean` | Top-level propositions and unconditional headline theorems |
