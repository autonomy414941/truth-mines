# QuaternionicSelmerSwanObstruction

Formal specification (`Statement.lean`) resolving the `2`-primary and global integral quadratic free-presentation obstruction over the non-maximal quaternionic group ring $\mathbb{Z}[Q_8]$ ($Q_8 = \mathrm{QuaternionGroup}\;2$), advancing the non-abelian **Integral Equivariant Tamagawa Number Conjecture (`ETNC`)** (Burns–Flach, *Doc. Math.* 6, 2001, Conjecture 4(iv)) and removing the inversion of $2$ ($\mathbb{Z}' = \mathbb{Z}[1/2]$) in **Burns–Macias Castillo**, *On refined conjectures of Birch and Swinnerton-Dyer type for Hasse–Weil–Artin $L$-series* (*Mem. Amer. Math. Soc.*, `arXiv:1909.03959v3`, Proposition 7.1(i)–(ii), pp. 61–62).

## Main Specification (`Claim.quaternionic_casselsTate_swan_entanglement`)

1. **Local $2$-Adic Well-Definedness, Universal Fröhlich-Coset Elimination, and Symmetric Sharpness**:
   - Every finite $2$-primary cohomologically trivial $\mathbb{Z}[Q_8]$-module $M_2$ admits a local $2$-adic quadratic free presentation $0 \to \mathbb{Z}_2[Q_8]^{d+1} \xrightarrow{\cdot\Phi_2} \mathbb{Z}_2[Q_8]^{d+1} \to M_2 \to 0$ on which the reduced-norm defect invariant
     $$\Theta_{Q_8}(\Phi_2) \;:=\; \Big(\prod_{r=0}^3 u_r(\Phi_2)\Big) \cdot \big(2 u_\psi(\Phi_2) - 1\big) \;\in\; (\mathbb{Z}/8\mathbb{Z})^\times \;\simeq\; DT(\mathbb{Z}_2[Q_8]) \;\simeq\; C_2 \times C_2$$
     is unit-valued and independent of the presentation $(d, \Phi_2)$.
   - Whenever $M_2$ carries a non-degenerate $Q_8$-equivariant **alternating** (Cassels–Tate) pairing $M_2 \times M_2 \to \mathbb{Q}/\mathbb{Z}$, $\Theta_{Q_8}(\Phi_2)$ lies in the Swan subgroup $\{1, 5\} \subset (\mathbb{Z}/8\mathbb{Z})^\times$ (universally killing the Fröhlich-kernel cosets $\{3, 7\}$) and realizes both classes $1$ and $5 \bmod 8$.
   - Conversely, replacing alternating self-duality by **symmetric** Pontryagin self-duality realizes $\Theta_{Q_8} = 7 \bmod 8 \notin \{1, 5\}$ (witnessed by $\Phi_{\mathrm{sym}} = \begin{pmatrix} 1 & 1 + i + j \\ 1 - i - j & 5 \end{pmatrix} \in M_2(\mathbb{Z}[Q_8])$).
2. **Exact Cross-Prime Global Quadratic Free-Presentability Criterion Over $\mathbb{Z}[Q_8]$**:
   - For every finite cohomologically trivial alternating $\mathbb{Z}[Q_8]$-module $M$, $M$ admits a global quadratic free presentation $0 \to \mathbb{Z}[Q_8]^{d+1} \xrightarrow{\cdot\Phi} \mathbb{Z}[Q_8]^{d+1} \to M \to 0$ over $\mathbb{Z}[Q_8]$ **if and only if**
     $$\Theta_{Q_8}\!\big(M[2^\infty]\big) \;=\; 5^{\,\sum_{\ell \equiv 3 \pmod 4} m_{\psi, \ell}(M)} \;\in\; \mathbb{Z}/8\mathbb{Z}, \qquad \#\big(M[\ell^\infty]_-\big) = \ell^{2 m_{\psi, \ell}(M)}.$$
   - Exhibits an explicit $p = 2 \leftrightarrow p = 3$ cross-prime cancellation pair $(M_2, M_3)$ of finite cohomologically trivial alternating $\mathbb{Z}[Q_8]$-modules where neither $M_2$ ($\Theta_{Q_8}(M_2) = 5 \bmod 8$) nor $M_3$ ($m_{\psi, 3}(M_3) = 1$) admits a global quadratic free presentation over $\mathbb{Z}[Q_8]$, whereas $M_2 \times M_3$ is globally presented by an explicit $2 \times 2$ skew-Hermitian matrix $\Phi_{\mathbb{Z}} \in M_2(\mathbb{Z}[Q_8])$.
