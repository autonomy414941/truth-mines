# Absolute PPT vs. Absolute Separability (Open Quantum Problem 15)

Status: open

## Target
Unconditional resolution of Open Quantum Problem 15 (Arunachalam, Johnston, Russo 2015, `arXiv:1405.5853`; Johnston & Patterson 2018, *Linear Algebra Appl.* 550:1-27): determine whether every absolutely PPT quantum state is absolutely separable ($\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$), starting with an unconditional equivalence proof in the minimal open dimension $3 \otimes 3$ (`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)` for `ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`), which automatically settles $3 \otimes 3$ Werner states on $[-\frac{1}{2}, -\frac{1}{3})$.

## Central gap
Two active analytic routes to close a 100% gap-free paper proof of $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$ (with zero incremental subproblem PRs):
1. **$3 \otimes 3$ PPT Separable Purity Ball Theorem ($\frac{17}{121} < \frac{1}{7} < c_* \approx 0.1545$):**
   - **Theorem A (Proved on paper):** `HildebrandLMI` linear testings $G_2, G_3$ yield $\operatorname{Tr}(\rho^2) \le \frac{1}{7}$, and adding $H_1$ yields $\operatorname{Tr}(\rho^2) \le \frac{17}{121} = \frac{119}{847} < \frac{121}{847} = \frac{1}{7}$.
   - **Equivalent $M \ge \frac{1}{2}$ Operator Formulation & Simultaneous Negativity Bound (Turn 18 advance):** Rescaling $X_* := \frac{c_W I_9 - \sigma_W}{9 c_W - 1}$ ($M := \frac{c_W}{9 c_W - 1} = \operatorname{Tr}(X_*^2)$, $\lambda_{\max}(X_*), \lambda_{\max}(X_*^{\Gamma_B}) \le M$), $c_W > \frac{1}{7}$ is equivalent to proving that no $X_* \notin \mathrm{DEC}(3,3)$ with $M \ge \frac{1}{2}$ admits rank-$\le 1$ $M$-eigenspace multipliers $P, Q \succeq 0$ making $X_* + P + Q^{\Gamma_B} \in \mathrm{BP}(3,3)$. Because $2 M > 1$ for $M \in (\frac{1}{2}, 1)$, proved in 4 lines that **both** negativities $N = N(X_*)$ and $N = N(X_*^{\Gamma_B})$ must satisfy $2 N^2 + 2(1-M)N \ge (1-M)(2M-1) > 0$, plus the exact 4-MUB complementarity identity $\operatorname{Tr}(\sigma_W \widehat{P}) + \operatorname{Tr}(\sigma_W^{\Gamma_B} \widehat{Q}) \equiv \operatorname{Tr}((\sigma_W)_B W_B)$.
   - **Schmidt-MUB Polynomial & Cross-Product Machinery (Turns 16–17):** In Case $(8,9)/(9,8)$, $\|\psi_{b,i}\|^2 \equiv \frac{1}{3}$ and $e_2(B_{b,i}) \equiv 3\langle\psi_{b,i}|\operatorname{adj}(A_{b,i})|\psi_{b,i}\rangle$ reduce $c_W > \frac{1}{7}$ to square-root-free endpoint inequalities $8 S_1 - 64 S_2 > 9$ and $7 S_1 - 49 S_2 > 9$ (`MIN LB = 0.1480 > 1/7`); in Case $(8,8)$, $|v_u\rangle := \psi_u^* \times \widetilde{\phi}_u^*$ achieves `>= 0.1510 >> 1/7`.
   - Remaining gap: combine the simultaneous negativity bound on $(X_*, X_*^{\Gamma_B})$ with the rank-$\le 1$ product-vector annihilators to force a block-positivity violation whenever $M \ge \frac{1}{2}$ and $X_* \notin \mathrm{DEC}(3,3)$.
2. **12-Subspace 4-MUB 2-Design Cone $\mathcal{P}_{\mathrm{4MUB}}(3,3) \subseteq \mathrm{SEP}_{3,3}$:**
   - Exact global bilinear audit confirms zero negative margin; remaining gap is nonlinear $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ construction via the 15-line Abel-Hildebrand identity.

## Ruled out
- 1-row controlled unitaries, fixed-$U_A = I_3$ 3-subspace cone on $k=5, 7$, equal-trace DFT Alice basis, marginal eigenbasis $U_A = \operatorname{eig}(\operatorname{Tr}_B(\sigma))$, and pure scalar $M_{\mathrm{comp}}(\sigma, U_A) \succeq 0$.
- Scalar diagonal blocks for extreme points of $\mathcal{B}_0(m,n)$, single pure-state PT majorization for mixed $(X, Y)$, uniform $N(W) < 1$ or $\operatorname{Tr}(W^2) < 1$ on bi-optimal $3 \otimes 3$ witnesses, CCNR realignment detection near $\theta \to \pi$, unwhitened $\|\psi_u\|^4$ Haar weighting, and unweighted 1D trace averaging in birank $(8,8)$.
- Linear maps $(W, P_m, Q_m) \mapsto (X, Y) \in \mathrm{Pos}(\mathbb{R}^3)^2$ (ruled out in 4 lines since pure product states span $\mathrm{Herm}(\mathbb{C}^9)$ and force $z_{01} = 0$), exterior-power $D_k(W)$ SDP linearization (dualizes back to Coleman $k$-fermion projectors), finite-$M$ $L^2$-ball inclusion, finite-$k$ continuous de Finetti maps, and $U(9)/T^9$ $\varepsilon$-nets.

## Next
Combine the simultaneous negativity bound $2 N^2 + 2(1-M)N \ge (1-M)(2M-1)$ on $(X_*, X_*^{\Gamma_B})$ with the rank-$\le 1$ product-vector annihilator to prove $X_* + P + Q^{\Gamma_B} \notin \mathrm{BP}(3,3)$ for $M \ge \frac{1}{2}, X_* \notin \mathrm{DEC}(3,3)$ before writing Lean 4 files.

## Branch / PR
Branch `appt-absolute-separability` (clean at `upstream/main`; zero open PRs; holding `.lean` commits until a complete gap-free proof is closed).
