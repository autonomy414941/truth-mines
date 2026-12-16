# Absolute PPT vs. Absolute Separability (Open Quantum Problem 15)

Status: open

## Target
Unconditional resolution of Open Quantum Problem 15 (Arunachalam, Johnston, Russo 2015, `arXiv:1405.5853`; Johnston & Patterson 2018, *Linear Algebra Appl.* 550:1-27): determine whether every absolutely PPT quantum state is absolutely separable ($\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$), starting with an unconditional equivalence proof in the minimal open dimension $3 \otimes 3$ (`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)` for `ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`), which automatically settles $3 \otimes 3$ Werner states on $[-\frac{1}{2}, -\frac{1}{3})$.

## Central gap
Two active analytic routes to close a 100% gap-free paper proof of $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$ (with zero incremental subproblem PRs):
1. **$3 \otimes 3$ PPT Separable Purity Ball Theorem ($\frac{17}{121} < \frac{1}{7} < c_* \approx 0.1545$):**
   - **Theorem A (Proved on paper):** `HildebrandLMI` linear testings $G_2, G_3$ yield $\operatorname{Tr}(\rho^2) \le \frac{1}{7}$, and adding $H_1$ yields $\operatorname{Tr}(\rho^2) \le \frac{17}{121} = \frac{119}{847} < \frac{121}{847} = \frac{1}{7}$.
   - **Rank-$\le 1$ KKT & Simultaneous Negativity Bound:** Any counterexample with $c_W < \frac{1}{7}$ ($M := \frac{c_W}{9 c_W - 1} > \frac{1}{2}$) forces $\operatorname{rank} P \le 1, \operatorname{rank} Q \le 1$, and simultaneous negativity $2 N^2 + 2(1-M)N \ge (1-M)(2M-1) > 0$ on both $X_* = \frac{c_W I_9 - \sigma_W}{9 c_W - 1}$ and $X_*^{\Gamma_B}$.
   - **Universal $2 \times 2$ Schmidt-Pair Annihilators, $\frac{14}{32}$ Diagonal Cap & Finite-$\alpha$ Coupling (Turn 19 advance):**
     - Constructed universal 2-component product vectors $|x_{jk,\phi}\rangle = (\sqrt{s_k}|j\rangle + e^{i\phi}\sqrt{s_j}|k\rangle)/\sqrt{s_j+s_k}$, $|y_{jk,\phi}\rangle = (\sqrt{s_k}|j\rangle - e^{-i\phi}\sqrt{s_j}|k\rangle)/\sqrt{s_j+s_k}$ satisfying $\langle \psi | x_{jk,\phi} \otimes y_{jk,\phi} \rangle \equiv 0$ identically for all $(s_0, s_1, s_2)$. When $s_0 = s_1 = s_2 = \frac{1}{\sqrt{3}}$ ($Q = 0$), averaging over $(j,k)$ and $\phi \in \{0, \pi\}$ proves $\sum_{i=0}^2 \sigma_{ii,ii} \le \frac{12 c_W - 1}{2}$ in 4 lines (reproducing $\frac{14}{32}$ at $c_W = \frac{5}{32}$ and driving $\max \operatorname{Tr}(\sigma \tau_{\mathrm{HK}}) - c_{\mathrm{cap}}$ to `0.0000000` on $c_{\mathrm{cap}} \in [\frac{17}{121}, \frac{5}{32}]$).
     - Showed the $(U_A \otimes U_A^*)$ stabilizer gauge of $|\Phi_3\rangle$ acts by similarity $\Xi \mapsto U_A \Xi U_A^\dagger$ on any $|\xi\rangle \perp |\Phi_3\rangle$ (fixing $U_A$ via the top eigenvector of $\sigma_W$), and proved that dropping finite-$\alpha$ constraints (`\alpha = \infty` relaxation alone) leaves a `+0.0010` gap on interior BE states $\tau_{2.8}$ where $\langle \Phi_3 | \tau_{2.8} | \Phi_3 \rangle > 0$ — so retaining finite $(\alpha, \gamma)$ in $Y_W = \sigma_W - P - Q^{\Gamma_B}$ is essential.
   - Remaining gap: combine the finite-$(\alpha, \gamma)$ slices of $Y_W = \sigma_W - P - Q^{\Gamma_B}$ across the 12 MUB + 12 $2 \times 2$ Schmidt-pair directions with $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$ to prove $c_W \ge \frac{1}{7}$.
2. **12-Subspace 4-MUB 2-Design Cone $\mathcal{P}_{\mathrm{4MUB}}(3,3) \subseteq \mathrm{SEP}_{3,3}$:**
   - Exact global bilinear audit confirms zero negative margin; remaining gap is nonlinear $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ construction via the 15-line Abel-Hildebrand identity.

## Ruled out
- 1-row controlled unitaries, fixed-$U_A = I_3$ 3-subspace cone on $k=5, 7$, equal-trace DFT Alice basis, marginal eigenbasis $U_A = \operatorname{eig}(\operatorname{Tr}_B(\sigma))$, and pure scalar $M_{\mathrm{comp}}(\sigma, U_A) \succeq 0$.
- Scalar diagonal blocks for extreme points of $\mathcal{B}_0(m,n)$, single pure-state PT majorization for mixed $(X, Y)$, uniform $N(W) < 1$ or $\operatorname{Tr}(W^2) < 1$ on bi-optimal $3 \otimes 3$ witnesses, CCNR realignment detection near $\theta \to \pi$, unwhitened $\|\psi_u\|^4$ Haar weighting, unweighted 1D trace averaging in birank $(8,8)$, and pure $\alpha = \infty$ projection without finite-$\alpha$ non-annihilating product constraints (`+0.0010` gap on $\tau_{2.8}$).
- Linear maps $(W, P_m, Q_m) \mapsto (X, Y) \in \mathrm{Pos}(\mathbb{R}^3)^2$, exterior-power $D_k(W)$ SDP linearization, finite-$M$ $L^2$-ball inclusion, finite-$k$ continuous de Finetti maps, and $U(9)/T^9$ $\varepsilon$-nets.

## Next
Keep finite $(\alpha, \gamma)$ explicitly inside the gauge-fixed 24-slice system (12 MUB + 12 $2 \times 2$ Schmidt-pair slices, or $2 \otimes 3$ DEC subspaces) to close the `+0.0010` finite-$\alpha$ gap and complete the paper proof of $c_W \ge \frac{1}{7}$ before writing Lean 4 files.

## Branch / PR
Branch `appt-absolute-separability` (clean at `upstream/main`; zero open PRs; holding `.lean` commits until a complete gap-free proof is closed).
