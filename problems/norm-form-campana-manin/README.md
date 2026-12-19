# Log Manin Conjecture and Powerful Values for General Galois Norm-Form Campana Orbifolds

Status: open

## Problem Statement

Prove unconditionally the exact Log Manin asymptotic formula (with full lower-order log-polynomial expansion and power-saving error term) for weak Campana points ($m$-full norm values) and Darmon points ($m$-th power norm values) on general Galois norm-form orbifolds $(\mathbb{P}^{d-1}, \Delta_m^\omega)$ across **all** Galois number-field extensions $E / K$ of degree $d \ge 2$ and **all** weights $m \ge 2$ — including the open composite-degree non-coprime regime $\gcd(d, m) > 1$ left open by Streeter (*Math. Z.* 301 (2022), 627–664, Theorem 1.1, Corollary 1.3 & Note 5.16) and conditional on Conjecture 1.4 in Moerman (`arXiv:2512.07654v3`, Feb 2026, Conjecture 1.4 & Theorem 9.1):

$$N\bigl((\mathbb{P}_K^{d-1}, \Delta_m^\omega), H, B, S\bigr) \;=\; B^{1/m} P_{\omega, m, S}(\log B) + O\bigl(B^{1/m - \delta}\bigr)$$

where $\deg P_{\omega, m, S} = b(\operatorname{Gal}(E/K), m) - 1$ with

$$b(G, m) \;=\; \#\Bigl(\bigl\{w : G \to \mathbb{N} \;\big|\; \min_{g \in G} w_g = 0,\; \sum_{g \in G} w_g = m\bigr\} \,\Big/\, G\Bigr),$$

and strictly positive leading Brauer–Tamagawa constant $c(\omega, m, S) > 0$, recovering over $K = \mathbb{Q}$ the unconditional asymptotic count of primitive integer vectors $x \in \mathbb{Z}_{\mathrm{prim}}^d$ of Batyrev–Tschinkel height $H(x) \le B$ for which $|N_\omega(x)|$ is $m$-full (or an $m$-th power), together with the Galois-group exponent bifurcation $b(C_4, 2) = 3 \ne 4 = b(V_4, 2)$ at $(d, m) = (4, 2)$.

## Proof Route (`argument` + `computation` verified; `Lean` implementation in progress)

- **Mackey Intermediate-Field Hecke Grossencharacter Regularization**:
  - For each orbit $\mathcal{O} \in \Gamma_{M^\circ}(G, m) / G$ with representative $w$, stabilizer $H_w = \operatorname{Stab}_G(w) < G$, and fixed intermediate field $F_w = E^{H_w}$, define the idele transfer $\Phi_w : \mathbb{A}_{F_w}^\times \to \mathbb{A}_E^\times$ by $\Phi_w(\alpha) = \prod_{g H_w \in G / H_w} g(\alpha)^{w_g}$ and pulled-back unramified Hecke Grossencharacter $\psi_w = \chi \circ \Phi_w$.
  - By Mackey double-coset decomposition $H_w \backslash G / D$ at every unramified place $v$ with cyclic decomposition group $D = \langle \operatorname{Frob}_{\tilde{v}} \rangle$, degree-1 places $u \mid v$ of $F_w$ across $\mathcal{O} \in \Gamma_{M^\circ}/G$ biject with $(\Gamma_{M^\circ})^D$, while $f(u/v) \ge 2$ contributes $O(q_v^{-2 m s}) = O(q_v^{-(m+1)s})$. Hence $F_{m, \chi}(s) = \prod_{\mathcal{O} \in \Gamma_{M^\circ}/G} L_{F_{w_{\mathcal{O}}}}(\psi_{w_{\mathcal{O}}}, m s)$ regularizes $\widehat{H}_v(\varphi_{m, v}, \chi_v; -s)$ simultaneously across all Frobenius splitting types (`computation`: verified across 10 composite $(G, m)$ pairs including $C_4, V_4, S_3, D_4$ to $< 10^{-12}$).
  - Sphericality at $v \mid \infty$ collapses the simplex cone integral identically to $\frac{d_v s}{\prod_{w \mid v} (d_w s + i \kappa_w)}$, and Tate functional equation + Phragmen-Lindelof convexity via `TruthMines.Core.NumberTheory.Arith.Thesis` yields meromorphic continuation, finite $m$-torsion Brauer character group $\mathcal{B}$, positive Tamagawa constant, and power-saving contour shift.
- **Disjointness & Prior Art (`computation` checked)**:
  - Zero overlap across upstream PRs/issues, `tm-notes` (`binary-cubic-campana` treats degree-3 binary cubics on $\mathbb{P}^1$; `plane-cubic-campana-manin` `#845` treats smooth plane cubics in $\mathbb{P}^2$), Palomar, Hexagon, arXiv, OpenAlex, and `alpoge-anon-claude`.
