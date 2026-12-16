Status: open

# Qutrit-Ququart PPT Schmidt Number (Yang-Leung-Tang Question 3.9)

## External Problem
- **Source:** Y. Yang, D. H. Leung, and W.-S. Tang, "All 2-positive linear maps from $M_3(\mathbb{C})$ to $M_3(\mathbb{C})$ are decomposable," *Linear Algebra and its Applications* **503** (2016), 233-247 (`arXiv:1603.03534`), Question 3.9; highlighted as open in G. Singh (`arXiv:2612.20617`, Section VI).
- **Question:** Does there exist a $3 \otimes 4$ PPT state of Schmidt number $3$ (equivalently, an indecomposable $2$-positive linear map $\Phi : M_3(\mathbb{C}) \to M_4(\mathbb{C})$)?
- **Target Resolution:** Negative answer ($M_{\mathrm{PPT}}(3, 4) = 2$): every $2$-positive linear map $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable, and every $3 \otimes 4$ PPT state has Schmidt number at most $2$.
- **Active PR:** Draft PR #434 (`ququart-ppt-schmidt-number`, commit `45b6ca63fd`).

## Current Verified Progress (Lean 4, `0 sorry`)
1. **Choi Peel-Off & $2 \otimes 4$ Schur-Graph Dilation (`TwoByFourSchurReduction`):** Reduced Question 3.9 to showing `InSchmidtCone 2 (schurGraphDilate D tau)` for every $2 \times 2$ block coupling $D = (D_0, D_1)$ on $M_4(\mathbb{C})$ and every $\tau \in \mathrm{PPT}(2, 4)$.
2. **Kernel-PT Descent, Extremal Biranks & Low-Morse Reduction (`KernelPTDescent`, `ExtremalBirankCanonicalForm`, `HankelExtremalReduction`, `IrreducibleCramerAndThreeDimIntersection`, `LowMorseAndCoHankelReduction`):** Reduced general $\tau \in \mathrm{PPT}(2, 4)$ to extremal biranks $\{(5, 5), (5, 6), (6, 5)\}$ in canonical Hankel (`H G H^\dagger`) and strict-$(6, 5)$ Co-Hankel (`(H G H^\dagger)^{T_B}`) form, and eliminated all kernel-PT dual witnesses $Q_0 \ge 0$ of Morse index $\ge 3$.
3. **Coordinate-Drift-Free Fixed-Factor PPT Descent, Dense Factor-Coupling Transfer, Strict-$(6, 5)$ Co-Hankel Indefiniteness & Unified $4$-Column Subspace Pencil (`FixedRangeDescentAndHyperplaneCurve`, commit `45b6ca63fd`, `0 sorry`):**
   - Proved fixed-factor PSD range domination (`exists_factor_gram_of_posSemidef_sub`) and coordinate-drift-free rank-bounded PPT descent (`inSchmidtCone_two_schurGraphDilate_of_fixed_factor_ppt_descent`), keeping $\operatorname{range}(F)$ and Bob coupling $D$ invariant throughout descent.
   - Proved surjective $4 \times r$ factor-coupling transfer (`inSchmidtCone_two_schurGraphDilate_of_dense_factorCoupling`), allowing replacement of $D$ by any topologically dense subset $U \subseteq M_{4 \times r}(\mathbb{C})$.
   - Proved the $3$-square nonnegativity identity on the $5$-D shift subspace $P_5$ for $\ker(H^\dagger)$ (`coHankel_quad_partialTransposeB_posShift_sos`) and unconditional witness nonvanishing / strict indefiniteness $1 \le \mathrm{negEigCount}$ for all rank-$6$ Co-Hankel factors (`coHankel_factor_witness_ne_zero`).
   - Proved bottom-$4$ eigenvalue sum negativity (`sum_four_bottom_eigenvalues_neg_of_trace_zero`), hyperplane right-inverse `SR <= 2` embedding (`hasSchmidtRankAtMost_two_of_eigenvector_hankelHyperplaneRightInv`), the unified $4$-column subspace pencil `SR <= 2` theorem (`hasSchmidtRankAtMost_two_of_fourCol_pencil`) for $r \in \{5, 6\}$, and the coordinate-drift-free dense Low-Morse master reduction (`qutritQuquartQuestion39_denseLowMorse_reduction`).

## Validated Dead Ends (Do Not Repeat)
- All $0$-dimensional finite point subsets (single whitened $3$-plane $V_3$, all $10$ whitened $3$-planes $V_{ijk}$, the $10$ Bordiga $2$-planes, and single fixed-$z$ line slices) fail under adversarial Powell ascent on $C_2$; a $1$-dimensional projective curve is required.
- By contrast, the $1$-dimensional curve $X \cap W_4$ on the bottom-$4$ whitened eigenspace $W_4 = \mathrm{span}\{u_0, u_1, u_2, u_3\}$ (`(C_0 + z C_1) x = s C_2 x`, formalized in `hasSchmidtRankAtMost_two_of_fourCol_pencil`) stays strictly negative across multi-restart Powell ascent on both Hankel $(5, 5)/(5, 6)$ (including Horodecki $\sigma(b)$ and AGKL $\varrho(a, t)$) and strict-$(6, 5)$ Co-Hankel states, while failing for non-PPT joint $(C_0, C_1, C_2)$ triples—confirming that the remaining step must combine the $4 \times 4$ pencil $(C_0 + z C_1) x = s C_2 x$ on $W_4$ with the PPT kernel-witness shift/commutator constraint.

## Next Step
- Prove the Low-Morse (`1 <= negEigCount <= 2`) witness negativity inequality on the bottom-$4$ eigenspace pencil $(C_0 + z C_1) x = s C_2 x$ (`C_2` invertible on the Zariski-dense open set $U = \{\det(M B_4) \ne 0\}$) using the PPT kernel-witness structure on Hankel ($r = 5$) and strict-$(6, 5)$ Co-Hankel ($r = 6$).
- Once the unconditional $3 \otimes 4$ theorems compile with `0 sorry`, prune non-load-bearing exploratory side modules and promote PR #434 to Ready for Review.
