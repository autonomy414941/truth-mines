# Qutrit-Ququart PPT Schmidt Number (Yang-Leung-Tang Question 3.9)

## External Problem
- **Source:** Y. Yang, D. H. Leung, and W.-S. Tang, "All 2-positive linear maps from $M_3(\mathbb{C})$ to $M_3(\mathbb{C})$ are decomposable," *Linear Algebra and its Applications* **503** (2016), 233-247 (`arXiv:1603.03534`), Question 3.9; highlighted as open in G. Singh (`arXiv:2612.20617`, Section VI).
- **Question:** Does there exist a $3 \otimes 4$ PPT state of Schmidt number $3$ (equivalently, an indecomposable $2$-positive linear map $\Phi : M_3(\mathbb{C}) \to M_4(\mathbb{C})$)?
- **Target Resolution:** Negative answer ($M_{\mathrm{PPT}}(3, 4) = 2$): every $2$-positive linear map $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable, and every $3 \otimes 4$ PPT state has Schmidt number at most $2$.
- **Active PR:** Draft PR #434 (`ququart-ppt-schmidt-number`).

## Current Verified Progress (Lean 4, `0 sorry`)
1. **Choi Peel-Off & $2 \otimes 4$ Schur-Graph Dilation (`TwoByFourSchurReduction`):** Reduced Question 3.9 to showing that for every $2 \times 2$ block coupling $D = (D_0, D_1)$ on $M_4(\mathbb{C})$ and every $\tau \in \mathrm{PPT}(2, 4)$, the Schur-graph dilation $\widehat{\tau}_D \in M_3(\mathbb{C}) \otimes M_4(\mathbb{C})$ lies in $\mathrm{InSchmidtCone}\ 2$.
2. **Kernel-PT Descent & Extremal Birank Canonical Forms (`KernelPTDescent`, `ExtremalBirankCanonicalForm`, `HankelExtremalReduction`):** Reduced general $\tau \in \mathrm{PPT}(2, 4)$ via traceless $(2, 4)$ PPT perturbations (`k^2 + l^2 >= 66`) and rank-$\le 4$ separability to extremal biranks $\{(5, 5), (5, 6), (6, 5)\}$ in canonical Hankel (`H G H^\dagger`) or Co-Hankel (`(H G H^\dagger)^{T_B}`) form.
3. **Irreducible-Coupling Density, Degree-6 Bordiga Cramer Surface & 3D Intersection (`IrreducibleCramerAndThreeDimIntersection`):** Eliminated reducible couplings $(D_0, D_1)$ via Zariski-dense $GL_4(\mathbb{C})$ perturbation + compactness of the normalized `InSchmidtCone 2` cone, parameterized the affine Bordiga determinantal surface $X_D \subseteq \mathbb{CP}^4$ via exact Cramer polynomials, and eliminated all kernel-PT dual witnesses $Q_0 \ge 0$ of Morse index $\ge 3$ via projective Bezout intersection.

## Remaining Central Gap
- Unconditionally close the Morse-index-$\{1, 2\}$ kernel-PT witness case (equivalently, primal Bordiga-cone membership $G \in \mathcal{C}_D$) for jointly irreducible couplings $D = (D_0, D_1)$ on Hankel biranks $(5, 5), (5, 6)$ and strict birank-$(6, 5)$ Co-Hankel states, then prune all non-load-bearing exploratory side modules before Ready promotion.
