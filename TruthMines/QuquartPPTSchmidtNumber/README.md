# Qutrit–Ququart (`3 ⊗ 4`) PPT Schmidt Number (Yang–Leung–Tang Question 3.9)

Exploratory campaign modules toward **Yang–Leung–Tang (2016) Question 3.9** (*Linear Algebra Appl.*
**503**, 233–247, [`arXiv:1603.03534`](https://arxiv.org/abs/1603.03534): whether every
$2$-positive linear map $\Phi : M_3(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable, equivalently
whether $M_{\mathrm{PPT}}(3, 4) = 2$).

## Prior-Art Calibration & Open Frontier

- **Recent complete settlement of two-ququart (`4 ⊗ 4`, OQP `E35`) vs. open `3 ⊗ 4` Question 3.9:**
  - **Soojoon Lee (Dec 7, 2026)** ([`arXiv:2612.11228v2`](https://arxiv.org/abs/2612.11228v2),
    Theorem 1) proved unconditionally across all ranks that every $4 \otimes 4$ PPT state has
    Schmidt number at most $3$.
  - **Gurvir Singh (Dec 13, 2026)** ([`arXiv:2612.20617v1`](https://arxiv.org/abs/2612.20617v1))
    constructed an explicit rank-$8$ $4 \otimes 4$ PPT state of Schmidt number $3$ (and an
    indecomposable $2$-positive map $M_4(\mathbb{C}) \to M_4(\mathbb{C})$) by locally extending a
    rank-$5$ $2 \otimes 4$ PPT entangled state along a single linear hyperplane $f(y) = 0$,
    settling $M_{\mathrm{PPT}}(4, 4) = 3$ while explicitly leaving **$3 \otimes 4$
    (Yang–Leung–Tang Question 3.9)** as an open problem.
  - **T. H. Dinh, M. T. Ho, C. T. Le & T. D. Vuong (Sep 2026)**
    ([`arXiv:2609.09675v1`](https://arxiv.org/abs/2609.09675v1)) and **Krebs & Gachechiladze (2026)**
    (*Phys. Rev. A* **113**, 062428, [`arXiv:2509.07086`](https://arxiv.org/abs/2509.07086))
    likewise leave $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ open.
  - On $3 \otimes 4$, low-rank ($\min(r, s) \le 5$) and single-product-kernel PPT states are known
    to have Schmidt number $\le 2$ (Parthasarathy `quant-ph/0405077`, Kraus et al.
    `quant-ph/9912010`, Chen–Yang–Tang `arXiv:1609.05100`, [`doi:10.5281/zenodo.24092014`](https://doi.org/10.5281/zenodo.24092014));
    the genuinely open frontier of Question 3.9 lies at general birank-$\ge (6, 6)$ $3 \otimes 4$
    PPT edge states.

## Machine-Checked Reductions & Obstructions on This Branch

1. **Rank-Assumption-Free `3 ⊗ 4 → 2 ⊗ 4` Projection-Completion Reduction & Hyperplane-Coupling
   Settlement (`TwoByFourSchurReduction.lean`):**
   - `isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate` &
     `inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate`: reduces all of
     Question 3.9 unconditionally (with zero rank side conditions, via
     `choiRankLift P D + choiRankLift (1 - P) 0 = choiRankLift 1 D`) to showing
     `InSchmidtCone 2 (schurGraphDilate D τ)` for entangled $2 \otimes 4$ PPT states $\tau$ of
     birank $\ge (5, 5)$ and arbitrary couplings $D : \mathrm{Fin}\,2 \to M_4(\mathbb{C})$.
   - `inSchmidtCone_two_schurGraphDilate_twoByFour_of_orthog_eigenspace`: proves unconditionally
     across **all** entangled $2 \otimes 4$ PPT states $\tau$ (including Singh's birank-$(5, 8)$ and
     $(5, 6)$ states and all Horodecki / Chen–Đoković $2 \otimes 4$ edge states) that every
     scalar-plus-rank-one hyperplane coupling $D : \mathrm{Fin}\,2 \to M_4(\mathbb{C})$ acting as
     scalars on $w_0^\perp \subset \mathbb{C}^4$ ($\dim w_0^\perp = 3$) satisfies
     `InSchmidtCone 2 (schurGraphDilate D τ)` via $2 \otimes 3$ Woronowicz separability and
     Hughston–Jozsa–Wootters unitary Gram freedom—establishing rigorously why Singh's
     $2 \otimes 4 \hookrightarrow 4 \otimes 4$ hyperplane construction cannot produce a
     $3 \otimes 4$ state of Schmidt number $3$.
2. **Choi-Swapped `3 ⊗ 3` $I_3$-Schur-Lift Equivalence & Universal Lift Obstructions
   (`HodgeDualAndFourDimensionalSplit.lean`, `SchurGraphGaugeAndHyperplane.lean`,
   `NoGoAndWindingObstructions.lean`):**
   - `qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift`,
     `qutrit_ppt_orthog_eigenspace_schurGraphDilate_inSchmidtCone_two`, and universal $54$-parameter
     $I_3$-Schur lift no-go theorems for Morse-index-$\ge 4$, $3 \otimes 3$ UPB, Choi–Kye–Lee
     $\Phi_{[a,b,c]}$, and slice-negative maps.
3. **Remaining Open Step to Unconditional Resolution:**
   - Closing `InSchmidtCone 2 (schurGraphDilate D τ)` for entangled birank-$\ge (5, 5)$
     $2 \otimes 4$ PPT states $\tau$ across general rank-$\ge 2$ couplings
     $D : \mathrm{Fin}\,2 \to M_4(\mathbb{C})$.
