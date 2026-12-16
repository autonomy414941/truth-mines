Status: open

# Qutrit-Ququart PPT Schmidt Number (Yang-Leung-Tang Question 3.9)

## External Problem
- **Source:** Y. Yang, D. H. Leung, and W.-S. Tang, "All 2-positive linear maps from $M_3(\mathbb{C})$ to $M_3(\mathbb{C})$ are decomposable," *Linear Algebra and its Applications* **503** (2016), 233-247 (`arXiv:1603.03534`), Question 3.9; highlighted as open in G. Singh (`arXiv:2612.20617`, Section VI).
- **Question:** Does there exist a $3 \otimes 4$ PPT state of Schmidt number $3$ (equivalently, an indecomposable $2$-positive linear map $\Phi : M_3(\mathbb{C}) \to M_4(\mathbb{C})$)?
- **Target Resolution:** Negative answer ($M_{\mathrm{PPT}}(3, 4) = 2$): every $2$-positive linear map $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable, and every $3 \otimes 4$ PPT state has Schmidt number at most $2$.
- **Active PR:** Draft PR #434 (`ququart-ppt-schmidt-number`, commit `f2ce50882e`).

## Current Verified Progress (Lean 4, `0 sorry`)
1. **Choi Peel-Off & $2 \otimes 4$ Schur-Graph Dilation (`TwoByFourSchurReduction`):** Reduced Question 3.9 to showing `InSchmidtCone 2 (schurGraphDilate D tau)` for every $2 \times 2$ block coupling $D = (D_0, D_1)$ on $M_4(\mathbb{C})$ and every $\tau \in \mathrm{PPT}(2, 4)$.
2. **Kernel-PT Descent & Extremal Birank Canonical Forms (`KernelPTDescent`, `ExtremalBirankCanonicalForm`, `HankelExtremalReduction`):** Reduced general $\tau \in \mathrm{PPT}(2, 4)$ via traceless $(2, 4)$ PPT perturbations (`k^2 + l^2 >= 66`) and rank-$\le 4$ separability to extremal biranks $\{(5, 5), (5, 6), (6, 5)\}$ in canonical Hankel (`H G H^\dagger`) or Co-Hankel (`(H G H^\dagger)^{T_B}`) form.
3. **Irreducible-Coupling Density, Degree-6 Bordiga Cramer Surface & 3D Intersection (`IrreducibleCramerAndThreeDimIntersection`):** Eliminated reducible couplings $(D_0, D_1)$ via Zariski-dense $GL_4(\mathbb{C})$ perturbation + cone closedness, parameterized the affine Bordiga determinantal surface $X_D \subseteq \mathbb{CP}^4$ via exact Cramer polynomials, and eliminated all kernel-PT dual witnesses $Q_0 \ge 0$ of Morse index $\ge 3$.
4. **Unified Irreducible Low-Morse Hankel & Strict-$(6, 5)$ Co-Hankel Master Reduction (`LowMorseAndCoHankelReduction`, commit `f2ce50882e`, `0 sorry`):** Proved the Clebsch-Gordan shift identity for Hankel partial transposes, $8$-vector moment-curve elimination showing $H^\dagger Q_0^{T_B} H \ne 0$, the exact $3$-dimensional anti-symmetric kernel $\ker(H^\dagger)$ for Co-Hankel dual witnesses (`Q_0 * H = 0`) with maximum isotropic dimension $\le 5 < 6$, the rank-$1$ Co-Hankel $(6 - 3 = 3)$-dimensional nonpositive $\mathrm{SR} \le 2$ intersection theorem, and the unified reduction `qutritQuquartQuestion39_lowMorseIrreducible_reduction` reducing all of Question 3.9 to Morse-index-$\{1, 2\}$ traceless whitened witnesses on jointly irreducible couplings $D$.

## Next Step
- Formalize the remaining Morse-index-$\{1, 2\}$ witness negativity theorem on the incidence locus $X_D = \bigcup_{a \ne 0} \ker L_D(a)$ (Hankel) and the $2$-dimensional projective ruling $E_a = \ker L_{D, F_6}(a) \subseteq \mathbb{C}^6$ (strict-$(6, 5)$ Co-Hankel, where cutting-plane LP confirms interior containment $G \in \operatorname{int}(\mathcal{C}_D)$ and $I_6 \in \operatorname{int}(\mathcal{C}_{D, F_6})$).
- Once the unconditional $3 \otimes 4$ theorems compile with `0 sorry`, prune all non-load-bearing exploratory side modules and promote PR #434 to Ready for Review.
