# Ququart & Qutrit–Ququart PPT Schmidt Number (`E35` & Yang–Leung–Tang Question 3.9)

Exploratory campaign modules toward **Open Quantum Problems E35**
([`openquantumproblems.com/p/E35`](https://openquantumproblems.com/p/E35): whether
$M_{\mathrm{PPT}}(4, 4) = 2$ or $3$) and **Yang–Leung–Tang (2016) Question 3.9** (*Linear Algebra
Appl.* **503**, 233–247, [`arXiv:1603.03534`](https://arxiv.org/abs/1603.03534): whether
$M_{\mathrm{PPT}}(3, 4) = 2$ or $3$, equivalently whether every $2$-positive linear map
$M_3(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable).

## Prior-Art Calibration & Remaining Open Frontier

- **Known upper & lower bounds in the literature:**
  - **Krebs & Gachechiladze (2026)** (*Phys. Rev. A* **113**, 062428,
    [`arXiv:2509.07086`](https://arxiv.org/abs/2509.07086)) constructed explicit PPT states of
    Schmidt number $3$ in **$4 \otimes 5$** and $5 \otimes 5$, leaving $3 \otimes 4$, $3 \otimes 5$,
    and $4 \otimes 4$ as the remaining low-dimensional cases where $\mathrm{SN} = 3$ is open.
  - **Lee (2026)** ([`arXiv:2612.11228v2`](https://arxiv.org/abs/2612.11228v2), Theorem 1) proved
    unconditionally for **all** ranks that every $4 \otimes 4$ PPT state has Schmidt number at most
    $3$ (`InSchmidtCone 3`), so `E35` asks strictly whether $M_{\mathrm{PPT}}(4, 4) = 2$ or $3$.
  - On **$3 \otimes 4$**, rank $\le 5$ and single-product-kernel PPT states follow from the Segre
    dimension bound of Parthasarathy (`quant-ph/0405077`), Kraus et al. (`quant-ph/9912010`),
    Chen–Yang–Tang (`arXiv:1609.05100`, Lemma 15(i)), and [`doi:10.5281/zenodo.24092014`](https://doi.org/10.5281/zenodo.24092014);
    the genuinely open frontier of Question 3.9 begins at **extreme birank-$(6, 6)$ PPT edge states**.

## Machine-Checked Reductions & Obstructions on This Branch

1. **Sharp Choi Morse-Index-$\le 2$ Bound on $3 \otimes 4$ / $4 \otimes 3$
   (`MorseIndexTwoObstruction.lean`):**
   - `exists_hasSchmidtRankAtMost_two_in_threeDim_subspace_fin3_fin4` &
     `qutritQuquart_threeDim_neg_subspace_not_isTwoPositive`: every $3$-dimensional subspace of
     $\mathbb{C}^3 \otimes \mathbb{C}^4$ contains a nonzero vector of Schmidt rank $\le 2$
     (matching $\operatorname{codim}(\Sigma_2 \subset \mathbb{P}^{11}) = 2$), so every $2$-positive
     linear map $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ (and $M_4(\mathbb{C}) \to M_3(\mathbb{C})$)
     has Choi Morse index at most $2$.
   - `qutrit_threeDim_neg_subspace_no_twoPositive_identitySchurLift` &
     `not_isTwoPositive_choiIdentityLift_of_six_family_witness`: eliminates all $I_3$-Schur
     $2$-positive lifts for two-qutrit maps of Choi Morse index $\ge 3$ and all $6$-vector witness
     maps across arbitrary $54$-parameter couplings $D' : \mathrm{Fin}\,3 \to M_3(\mathbb{C})$.
2. **Canonical Single-Branch $I_3$ / $I_4$ Schur-Lift Equivalences & Winding Obstructions:**
   - `qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift`: reduces Question 3.9 (`↔`) to
     whether an indecomposable $1$-positive two-qutrit map $\kappa'$ (necessarily of Choi Morse index
     $1$ or $2$) admits a $2$-positive $I_3$-Schur lift, or dually whether
     `schurGraphDilate D' ρ ∈ InSchmidtCone 2` holds for all $3 \otimes 3$ PPT states $\rho$.
   - `choiKyeLee_no_twoPositive_identitySchurLift`: rules out the generalized Choi–Kye–Lee
     Morse-index-$1$ family $\Phi_{[a, b, c]}$ ($6a + b + c < 10$, $0 \le 2a + 2 - b - c$) across
     all couplings $D'$ via discrete $\mathbb{CP}^1$ winding-number obstruction.
3. **Self-Contained Low-Dimension Foundations (`2 ⊗ 2`, `2 ⊗ 3`, `3 ⊗ 3`, Low-Rank `2 ⊗ 4` / `3 ⊗ 4`):**
   - First-principles proofs of Peres–Horodecki ($2 \otimes 2$), Woronowicz ($2 \otimes 3$),
     Yang–Leung–Tang ($3 \otimes 3$ $2$-positive decomposability), and product-kernel / low-rank
     Schur peel-off without external axioms.
