# Schmidt Number of Two-Ququart PPT States and `2`-Positive Maps (`QuquartPPTSchmidtNumber`)

Targets **Open Quantum Problems E35**
([`openquantumproblems.com/p/E35`](https://openquantumproblems.com/p/E35), *"Smallest local
dimensions for a PPT state of Schmidt number three"*): determining whether a bipartite quantum
state on $\mathbb{C}^4 \otimes \mathbb{C}^4$ with positive partial transpose (PPT) can attain
Schmidt number $3$ — equivalently, whether the maximum PPT Schmidt number satisfies
$M_{\mathrm{PPT}}(4, 4) = 3$ or $M_{\mathrm{PPT}}(4, 4) = 2$, and by Choi–Terhal–Horodecki duality
whether every $2$-positive linear map $\Phi : M_4(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable
($\Phi = \Phi_1 + \Phi_2 \circ T$ with $\Phi_1, \Phi_2$ completely positive) — together with the
companion thresholds $M_{\mathrm{PPT}}(3, 4) \in \{2, 3\}$ (Yang–Leung–Tang 2016, Question 3.9) and
$M_{\mathrm{PPT}}(4, 5) \in \{3, 4\}$.

## Prior-Art Baseline (`tools/check_prior_art.py` + Literature Audit)

- **$2 \otimes 2$, $2 \otimes 3$, and $3 \otimes 3$**:
  - Peres (1996), Horodecki–Horodecki–Horodecki (1996), Woronowicz (1976): $M_{\mathrm{PPT}}(2, 2) = M_{\mathrm{PPT}}(2, 3) = 1$, while $M_{\mathrm{PPT}}(2, n) = 2$ for $n \ge 4$ (P. Horodecki 1997).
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
    via Kiem–Kye–Na (*Commun. Math. Phys.* **338**, 621, 2015) and rank-$2$ local projections, leaving
    $M_{\mathrm{PPT}}(4, 4) \in \{2, 3\}$ open (no Lean formalization published).
  - C. Xiang ([`doi:10.5281/zenodo.25101117`](https://doi.org/10.5281/zenodo.25101117), Dec 2026):
    proves real-vs-complex separation $\mathrm{SN}_{\mathbb{C}}(\rho) = 2 < 3 = \mathrm{SN}_{\mathbb{R}}(\rho)$
    on a $4 \otimes 4$ PPT state, collapse of Level-1 and $T_{BB'}$-only Level-2 ancilla-DPS
    relaxations over $\mathbb{C}$, and codimension barriers to rank-$3$ local peel-off at low biranks.
  - Multi-source scan via `tools/check_prior_art.py` confirms `E35` remains open across all 12
    tracked sources (all external `open-math-agents` entries for
    `ppt-state-schmidt-number-three-two-ququarts` contain statement stubs only).

## Machine-Checked Lean 4 Modules (`0 sorry`, `0 native_decide`, standard axioms)

All definitions use exact Mathlib complex matrix and positive-semidefinite types
(`Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ`, `Matrix.PosSemidef`) with zero toy proxies or unproved
literature hypotheses baked into definitions:

1. **`Basic.lean` — Bipartite States, Partial Transposition, and Schmidt-Number Cones**:
   - Spectral outer-product characterization `posSemidef_iff_exists_sum_pureProj`, kernel
     quadratic-form equivalence `posSemidef_dotProduct_mulVec_eq_zero_iff`, and rank-one
     Cauchy–Schwarz Schur subtraction `posSemidef_sub_schur_rankOne`.
   - `partialTransposeB`, `partialTransposeA`, `IsPPT`, `IsDensityState`, subsystem invariance
     `isPPT_iff_partialTransposeA`, and local filtering invariance `isPPT_localCongruence`.
   - Exact Schmidt rank `HasSchmidtRankAtMost k ψ`, Schmidt-number cones `InSchmidtCone k ρ`,
     separability `IsSeparable ρ`, `isSeparable_isPPT`, universal dimension bound
     `inSchmidtCone_min_of_posSemidef`, and two-way isometric zero-padded embedding equivalences
     `isPPT_embedBipartite_iff` and `inSchmidtCone_embedBipartite_iff`.
2. **`Duality.lean` — Choi–Jamiołkowski Duality, `k`-Positivity, Decomposability, and Range Criterion**:
   - `choiMatrix`, `amplifiedMap k Φ`, `IsKPositive k Φ`, `IsCompletelyPositive Φ`, and
     `IsDecomposableMap Φ`.
   - Complete proof of **Choi's theorem** (`isCompletelyPositive_iff_choiMatrix_posSemidef`),
     Terhal–Horodecki pure- and mixed-state duality
     (`choiMatrix_dotProduct_nonneg_of_isKPositive`, `trace_choiMatrix_mul_nonneg_of_isKPositive`),
     positivity of decomposable maps on the PPT cone
     (`trace_choiMatrix_mul_nonneg_of_isDecomposableMap`), the joint witness theorem
     (`schmidtNumber_gt_and_not_decomposable_of_witness`), and the exact algebraic range criterion
     (`not_inSchmidtCone_of_range_orthog`).
3. **`LocalProjection.lean` — Unitary Gram Extension, Mixed-State Peel-Off, and `2 ⊗ n` Schur Reduction**:
   - Elementary complex pseudo-reflection proof of unitary freedom of pure-state decompositions
     (`exists_unitary_of_sum_pureProj_eq`).
   - Full mixed-state local-projection Schmidt-number bound on both subsystems
     (`inSchmidtCone_of_localProjectionA`, `inSchmidtCone_of_localProjectionB`:
     `(P ⊗ I) ρ (P ⊗ I)ᴴ ∈ S_k` with `rank(I - P) ≤ d` implies `ρ ∈ S_{k+d}`, Chen–Yang–Tang 2017
     Lemma 15(i) / Krebs–Gachechiladze 2026 Theorem 2).
   - Lee's product-kernel conjugation and common off-diagonal annihilation lemmas
     (`partialTransposeB_mulVec_conj_product_zero`, `offDiagBlock_common_kernel_of_product_kernel`)
     and two-block `2 ⊗ n` PPT Schur subtraction (`twoByN_ppt_schur_reduction`).
4. **`Benchmarks.lean` — Certified Non-Vacuous Lower-Bound Witnesses (`4 ⊗ 4` and `4 ⊗ 5`)**:
   - `twoQuquartSN2State_benchmark`: machine-checked normalized two-ququart (`4 ⊗ 4`) PPT density
     state of exact Schmidt number $2$ (`InSchmidtCone 2` via finite rank-$\le 2$ decomposition,
     integer sum-of-squares `partialTransposeB`, and `¬ IsSeparable` via the $4 \times 4$
     antisymmetric Pfaffian Plücker invariant), certifying $M_{\mathrm{PPT}}(4, 4) \ge 2$.
   - `grid4x5SN3State_benchmark`: machine-checked normalized $4 \otimes 5$ generalized grid PPT
     density state of exact Schmidt number $3$ (`InSchmidtCone 3`, explicit $10$-term sum-of-squares
     `partialTransposeB`, and `¬ InSchmidtCone 2` via five $3 \times 3$ minors of
     $\mathbf{\Psi}_{4 \times 5}$ and the exact polynomial Nullstellensatz identity
     $2\psi_{11}(m_5 - m_3 - m_4) - \psi_{02} m_1 - \psi_{20} m_2 = 2\psi_{11}^4$), certifying
     $M_{\mathrm{PPT}}(4, 5) \ge 3$.
5. **`Questions.lean` — `@[open_question]` Frontier Statements and Cross-Dimensional Reductions**:
   - Registers `QuquartPPTSchmidtNumberThree`, `QuquartTwoPositiveMapsDecomposable`,
     `QutritQuquartPPTSchmidtNumberThree`, and `FourByFivePPTSchmidtNumberAtMostThree`.
   - Proves `qutritQuquart_imp_ququart` ($3 \otimes 4 \implies 4 \otimes 4$),
     `not_ququartSN3_imp_fourByFive_atMostThree` ($\neg\,\mathrm{E35}$ in $4 \otimes 4$ implies
     $M_{\mathrm{PPT}}(4, 5) \le 3$, hence $M_{\mathrm{PPT}}(4, 5) = 3$ together with
     `grid4x5SN3State_benchmark`), `not_isSeparable_all_hyperplaneProj_of_ququartSN3` (every
     two-ququart $\mathrm{SN} \ge 3$ PPT witness must remain strictly entangled under all rank-$3$
     hyperplane projections on both $A$ and $B$), and
     `ququart_witness_certifies_sn3_and_indecomposable`.

## Computational Diagnostics, Central Obstructions, and Next-Turn Plan

- **Numerical $\mathcal{S}_2(\mathbb{C})$ distance diagnostics**: across full-rank Dykstra-projected
  boundary $4 \otimes 4$ PPT states, adversarial seesaw perturbations, and Leinaas–Myrheim–Sollid
  low-birank $(6, 6), (6, 7), (7, 7), (7, 8), (8, 8)$ bound-entangled states (with CCNR trace norms
  $> 1$ and $\operatorname{dist}(\rho, \mathcal{S}_1) \in [1.8 \times 10^{-2}, 3.8 \times 10^{-2}]$),
  $36$-term L-BFGS fitting to $\mathcal{S}_2(\mathbb{C})$ drives Frobenius residuals down to
  $7.5 \times 10^{-8}\text{--}1.2 \times 10^{-5}$ (calibrated against `grid4x5SN3State`, which sits
  at an unbreakable floor $\operatorname{dist}(\rho_{4 \times 5}, \mathcal{S}_2) \approx 4.0 \times 10^{-4}$).
  Similarly, $4 \otimes 5$ boundary PPT states fit $\mathcal{S}_3(\mathbb{C})$ down to
  $5.3 \times 10^{-7}\text{--}3.9 \times 10^{-6}$, consistent with $M_{\mathrm{PPT}}(4, 4) = 2$ and
  $M_{\mathrm{PPT}}(4, 5) = 3$.
- **Why rank-$3$ peel-off alone stalls at low birank**: by `not_isSeparable_all_hyperplaneProj_of_ququartSN3`,
  finding a single separable rank-$3$ hyperplane compression on $A$ or $B$ yields $\mathrm{SN}(\rho) \le 2$,
  but on birank-$(6, 6)$ two-ququart PPT states the holomorphic admissible-product incidence locus in
  $\mathrm{Gr}(2, 4)$ has expected complex codimension $(9 - 6) + (9 - 6) = 6 > 4 = \dim_{\mathbb{C}} \mathrm{Gr}(2, 4)$,
  leaving every rank-$3$ compression an entangled $3 \otimes 4$ PPT edge state (whose $\mathrm{SN} \le 2$
  only lifts via `inSchmidtCone_of_localProjectionA` to $2 + 1 = 3$).
- **Next campaign steps**:
  1. **Search for a genuine $\mathrm{SN} = 3$ counterexample or certify collapse at Level-2/3 DPS**
     using an external C++/Python SDP solver on symmetry-reduced full-PPT Level-2
     ($\tau^{T_{(AA')_1}} \succeq 0$) and Level-3 ($r = 3$, $\Lambda^3(\mathbb{C}^2) = 0$) ancilla-DPS
     relaxations; if a dual witness $(C_\Phi, \rho)$ with $\operatorname{Tr}(C_\Phi \rho) < 0$ is
     found, export exact rational SOS / positivity certificates under
     `certificates/ququart_ppt_schmidt_number/manifest.toml` bridged directly to
     `ququart_witness_certifies_sn3_and_indecomposable`.
  2. **Non-peel-off $\mathcal{S}_2(\mathbb{C})$ decomposition / $M_4(\mathbb{C})$ $2$-positivity route**:
     investigate direct rank-$2$ pure-tensor splittings on birank-$(6, 6)$ and $(7, 7)$ $4 \otimes 4$
     edge states (where $\sigma_2(\mathrm{Seg}(\mathbb{P}^3 \times \mathbb{P}^3))$ has complex
     codimension $4$ in $\mathbb{P}^{15}$, intersecting every $6$-dimensional range in a positive-dimensional
     projective curve of degree $20$) and Størmer-type dilation obstructions for extremal $2$-positive
     maps $M_4(\mathbb{C}) \to M_4(\mathbb{C})$.
