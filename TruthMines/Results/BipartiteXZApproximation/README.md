# Sharp Product-State and Commuting-`XZ` Entangled Approximation Ratios for Bipartite `XX + ZZ` Hamiltonians

## Parent Open Problem & External Context

- **Parent problem:** Constant-factor approximation and classical $\mathsf{NP}$ witnessability vs. $\mathsf{QMA}$-hardness of traceless and positive $2$-local qubit Hamiltonians (the Quantum PCP Conjecture of Aharonov–Arad–Landau–Vazirani, `arXiv:1309.7495`, and the quantum Hamiltonian approximation program of Gharibian–Parekh, `arXiv:1909.08846`, §1; Bravyi–Gosset–König–Temme, *J. Math. Phys.* 60, 052206, 2019, `arXiv:1808.01734`).
- **Closest known primary sources:**
  1. **Bravyi–Gosset–König–Temme (2019, `arXiv:1808.01734`, Theorem 2 & Appendix B):** proves universal product-state approximation ratios $\ge \frac{1}{9}$ for general traceless $2$-local qubit Hamiltonians and $\ge \frac{1}{6}$ for bipartite traceless $2$-local qubit Hamiltonians (following Lieb 1973).
  2. **Gharibian–Parekh (2019, `arXiv:1909.08846`, Theorems 1 & 7) and Parekh–Thompson (*Quantum*, Dec 2026, `arXiv:2206.08342`, Theorem 1):** prove optimal $\frac{1}{2}$ product-state approximation for positive Quantum Max-Cut, `0.649` for uniform positive `XY`, and `0.609` for mixed two-family positive local terms $\frac{1}{4}(I - \alpha X_i X_j - \gamma Z_i Z_j)$ ($\alpha, \gamma \ge 0$).
  3. **King (*Quantum*, 2023, `arXiv:2209.02589`) and Apte–Lee–Marwaha–Parekh–(Sinjorgo–)Sud (ESA 2025 / Oct 2026, `arXiv:2504.15276`, `arXiv:2512.09896`):** use shallow commuting circuits $\prod_{(u, v)} e^{i \gamma_{uv} P_u P_v} |0\rangle^{\otimes n}$ ($P = \frac{X - Y}{\sqrt{2}}$) on positive stoquastic EPR (`0.809` / `0.8395`) and positive Quantum Max-Cut (`0.611`).
  4. **Lipardi–Mestel–Stamoulis (MFCS 2026, `arXiv:2601.13106`):** `0.8156` product-state approximation (upper bound $\frac{169}{180}$) for the Transverse-Field Ising Model (`1`-body $X_i$ plus `2`-body $Z_i Z_j$).
  5. **Brzezicki–Oleś (*Acta Phys. Pol. A* 114, 2008, `arXiv:0805.3904`):** exact spectrum of homogeneous 1D alternating `XX + ZZ` quantum compass chains, without inhomogeneous mixed-sign product-state or commuting-circuit approximation hierarchies.

## Exact Mathematical Delta

None of the prior works establish exact product-state or polynomial-time-verifiable commuting-circuit (`IQP-XZ` / `IQP-ZX`) approximation ratios for **traceless mixed-sign bipartite two-body `XX + ZZ` spin glasses**

$$S(A, B) = \sum_{i \in L} \sum_{j \in R} \bigl(A_{ij} Z_i Z'_j + B_{ij} X_i X'_j\bigr) \qquad (A_{ij}, B_{ij} \in \mathbb{R}),$$

which are non-stoquastic with arbitrary Harary sign frustration in both the $Z$ and $X$ sectors simultaneously and contain zero positive identity offset.

This package specifies two sharp, dimension-free theorems directly on the full $2^{n_L + n_R}$-dimensional Hilbert space `Vec (nL + nR)`:

1. **`Claim.compass_sharp_entanglement_hierarchy`:**
   - **Exact polynomial-time Hilbert-space evaluation identity:** For every angle matrix $\boldsymbol{\alpha} \in \mathbb{R}^{n_L \times n_R}$ and every $(n_L + n_R)$-qubit product state $|\Phi_0(\psi)\rangle$, the entangled states $|\Psi_{\mathrm{XZ}}(\boldsymbol{\alpha}, \psi)\rangle = \bigl(\prod_{i, j} e^{i \alpha_{ij} X_i Z'_j}\bigr)|\Phi_0(\psi)\rangle$ and $|\Psi_{\mathrm{ZX}}(\boldsymbol{\alpha}, \psi)\rangle = \bigl(\prod_{i, j} e^{i \alpha_{ij} Z_i X'_j}\bigr)|\Phi_0(\psi)\rangle$ have unit norm and exact expectation values given by explicit $O(n_L n_R (n_L + n_R))$-operation closed-form Bloch sums (`commutingXZEnergyFormula` and `commutingZXEnergyFormula`), making them deterministically verifiable classical $\mathsf{NP}$ witnesses despite volume-law entanglement across interleaved $L/R$ cuts.
   - **Sharp two-tier entanglement hierarchy on arbitrary-size inhomogeneous bipartite quantum compass Hamiltonians** (`IsBipartiteCompassInstance`, covering all arbitrary-length inhomogeneous Brzezicki–Oleś compass rings $C_{2k}$, open chains $P_\ell$, and disjoint unions with arbitrary real coupling signs):
     - pure product states achieve the universal approximation ratio $\frac{1}{\sqrt{2}} \approx 0.70710678$, and
     - commuting-`XZ`/`ZX` circuit states achieve the universal approximation ratio $\frac{5\sqrt{2}}{8} \approx 0.88388348$,
     - both ratios are simultaneously tight on the frustrated $2 \times 2$ CHSH four-cycle (`chshCompassA`, `chshCompassB`), where $\lambda_{\max} = 2\sqrt{2}$, the exact maximum over all pure product states is $2 = \frac{1}{\sqrt{2}}(2\sqrt{2})$, and the exact global 12-parameter maximum over all commuting-`XZ` and commuting-`ZX` states is $\frac{5}{2} = \frac{5\sqrt{2}}{8}(2\sqrt{2})$.

2. **`Claim.bounded_degree_bipartite_xz_escape`:**
   - For arbitrary dimensions $(n_L, n_R)$ and arbitrary real coupling matrices $(A, B)$ (allowing overlapping $Z$ and $X$ couplings $A_{ij} B_{ij} \ne 0$ on the same edge and arbitrary sign frustration in both sectors), pure product states achieve the sharp universal ratio $\frac{1}{2}$ (tight for every system size $m \ge 1$ on $m$-dimer Bell matchings `bellMatchingMatrix m`, where $\lambda_{\max} = 2m$ and optimal product energy is $m$).
   - Whenever the active interaction graph $\{(i, j) : A_{ij} \ne 0 \lor B_{ij} \ne 0\}$ has maximum vertex degree $\le \Delta$ ($\Delta \ge 1$), commuting-`XZ`/`ZX` entangled witnesses strictly surpass the $\frac{1}{2}$ product-state barrier for every fixed $\Delta \ge 1$, achieving exact ratio $1$ at $\Delta = 1$ and at least $\frac{1}{2} + \frac{1}{8\Delta(\Delta - 1)}$ for all $\Delta \ge 2$ ($\frac{9}{16} = 0.5625$ at $\Delta = 2$).
