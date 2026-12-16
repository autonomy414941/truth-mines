# Absolute PPT vs. Absolute Separability (Open Quantum Problem 15)

Status: open

## Target
Unconditional resolution of Open Quantum Problem 15 (Arunachalam, Johnston, Russo 2015, `arXiv:1405.5853`; Johnston & Patterson 2018, *Linear Algebra Appl.* 550:1-27): determine whether every absolutely PPT quantum state is absolutely separable ($\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$), starting with an unconditional equivalence proof in the minimal open dimension $3 \otimes 3$ (`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)` for `ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`), which automatically settles $3 \otimes 3$ Werner states on $[-\frac{1}{2}, -\frac{1}{3})$.

## Central gap
Two active analytic routes to close a 100% gap-free paper proof of $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$ (with zero incremental subproblem PRs):
1. **Sharp $3 \otimes 3$ PPT Separable Purity Ball Theorem ($\frac{17}{121} < \frac{1}{7} < c_* = \frac{5}{32} = 0.15625$):**
   - **Theorem A (Proved on paper):** `HildebrandLMI` linear testings $G_2, G_3$ already yield $\operatorname{Tr}(\rho^2) \le \frac{1}{7}$ for all $\rho \in \mathrm{APPT}_{3,3}$, and adding $H_1$ yields the exact maximum purity $\frac{17}{121} = \frac{119}{847} < \frac{121}{847} = \frac{1}{7}$.
   - **Rank-$\le 1$ KKT Reduction (Turn 14 advance):** For any $W \in \mathrm{BP}_1(3,3) \setminus \mathrm{DEC}(3,3)$, minimizing $\operatorname{Tr}(\sigma^2)$ over $\{\sigma \in \mathrm{PPT}_1(3,3) : \operatorname{Tr}(W \sigma) \le 0\}$ gives $\widehat{W} = c_W I_9 - \sigma_W + P + Q^{\Gamma_B} \in \mathrm{BP}(3,3) \setminus \mathrm{DEC}(3,3)$ with $P \sigma_W = 0$, $Q \sigma_W^{\Gamma_B} = 0$, and $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$. Because $\operatorname{rank}(\sigma_W) \le 7$ or $\operatorname{rank}(\sigma_W^{\Gamma_B}) \le 7$ immediately implies $c_W \ge \frac{1}{7} > \frac{17}{121}$ by Cauchy-Schwarz, any putative counterexample with $c_W < \frac{1}{7}$ must have $\operatorname{rank}(P) \le 1$ ($P = \alpha |\psi\rangle\langle\psi|$) and $\operatorname{rank}(Q) \le 1$ ($Q = \gamma |\phi\rangle\langle\phi|$), vanishing identically on a 4-real-dimensional product-vector subvariety $\mathcal{Z}(\Psi, \Phi) \subset S(\mathbb{C}^3)^2$ that meets every fiber $x \in S(\mathbb{C}^3)$.
   - **Exact 12-MUB 2-Design Frobenius Deficit Identity (Proved on paper, Turn 14):** For all $W \in \mathrm{Herm}(\mathbb{C}^3 \otimes \mathbb{C}^3)$,
     $$2\big((\operatorname{Tr} W)^2 - \operatorname{Tr}(W^2)\big) \equiv \sum_{m=1}^{12} 2 e_2(\langle e_m | W | e_m \rangle_A) + \sum_{m=1}^{12} 2 e_2(\langle e_m | W | e_m \rangle_B),$$
     strengthening Gurvits-Barnum to $\operatorname{Tr}(W^2) + |\operatorname{Tr}(W_A^2) - \operatorname{Tr}(W_B^2)| \le (\operatorname{Tr} W)^2$ and expressing the Frobenius deficit via $2 \times 2$ principal minors of the 12 MUB slices.
   - Remaining gap: derive $c_W \ge \frac{1}{7}$ (or sharp $\frac{5}{32}$) analytically from the rank-$\le 1$ KKT system $\widehat{W} = c_W I_9 - \sigma_W + \alpha |\psi\rangle\langle\psi| + \gamma (|\phi\rangle\langle\phi|)^{\Gamma_B} \in \mathrm{BP}(3,3)$ with $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$.
2. **12-Subspace 4-MUB 2-Design Cone $\mathcal{P}_{\mathrm{4MUB}}(3,3) \subseteq \mathrm{SEP}_{3,3}$:**
   - 20-start exact alternating global bilinear audit (`min_{W \in (\mathcal{P}_{\mathrm{4MUB}})^*}` $\leftrightarrow$ `min_{\sigma \in \mathrm{APPT}_{3,3}}` across all curved $\Lambda_{\mathrm{AJR}}$ and $U \in U(9)$) converged solely to `+2.48e-9 >= 0` on decomposable witnesses (`Tr(W^2) = 1`).
   - Remaining gap: explicit $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ construction for $W \in (\mathcal{P}_{\mathrm{4MUB}}(3,3))^*$ via our 15-line Abel-Hildebrand identity.

## Ruled out
- 1-row controlled unitaries, fixed-$U_A = I_3$ 3-subspace cone on $k=5, 7$, equal-trace DFT Alice basis, marginal eigenbasis $U_A = \operatorname{eig}(\operatorname{Tr}_B(\sigma))$, and pure scalar $M_{\mathrm{comp}}(\sigma, U_A) \succeq 0$.
- Scalar diagonal blocks for extreme points of $\mathcal{B}_0(m,n)$, single pure-state PT majorization for mixed $(X, Y)$, uniform $N(W) < 1$ or $\operatorname{Tr}(W^2) < 1$ on bi-optimal $3 \otimes 3$ witnesses, and CCNR realignment detection at the $\frac{5}{32}$ Ha-Kye limit ($\|\mathcal{R}(\sigma_*)\|_1 \approx 0.92564 \le 1$).
- Bare $L^2$ PPT purity ball inclusion inside finite-$M$ subspace cones (`0.1260`–`0.1364`), outer $\mathrm{DPS}_2$ relaxation without inner projection, and brute-force $U(9)/T^9$ $\varepsilon$-net certificates.

## Next
Close the rank-$\le 1$ KKT contradiction ($c_W < \frac{1}{7} \implies c_W I_9 - \sigma_W \in \mathrm{DEC}(3,3)$ or violation of block-positivity on $\mathcal{Z}(\Psi, \Phi)$ / 12-MUB slices) on paper before writing Lean 4 files.

## Branch / PR
Branch `appt-absolute-separability` (clean at `upstream/main`; zero open PRs; holding `.lean` commits until a complete gap-free proof is closed).
