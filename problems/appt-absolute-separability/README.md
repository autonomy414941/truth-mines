# Absolute PPT vs. Absolute Separability (Open Quantum Problem 15)

Status: open

## Target
Unconditional resolution of Open Quantum Problem 15 (Arunachalam, Johnston, Russo 2015, `arXiv:1405.5853`; Johnston & Patterson 2018, *Linear Algebra Appl.* 550:1-27): determine whether every absolutely PPT quantum state is absolutely separable ($\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$), starting with an unconditional equivalence proof in the minimal open dimension $3 \otimes 3$ (`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)` for `ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`), which automatically settles $3 \otimes 3$ Werner states on $[-\frac{1}{2}, -\frac{1}{3})$.

## Central gap
Two active analytic routes to close a 100% gap-free paper proof of $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$ (with zero incremental subproblem PRs):
1. **Sharp $3 \otimes 3$ PPT Separable Purity Ball Theorem ($\frac{17}{121} < \frac{1}{7} < c_* = \frac{7}{45} = 0.15555\dots$):**
   - **Theorem A (Proved on paper):** `HildebrandLMI` linear testings $G_2, G_3$ yield $\operatorname{Tr}(\rho^2) \le \frac{1}{7}$, and adding $H_1$ yields $\operatorname{Tr}(\rho^2) \le \frac{17}{121} = \frac{119}{847} < \frac{121}{847} = \frac{1}{7}$.
   - **Sharp Asymmetric Infimum & Rank-$\le 1$ KKT Reduction:** Breaking $b \leftrightarrow c$ symmetry in Ha-Kye's exposed witness family $W[1-s, s t^2, s t^{-2}; \theta]$ at $b/c = 4, \theta \uparrow \pi$ reveals the true sharp rational infimum $c_* = \frac{7}{45} = 0.15555\dots$ (dual ratio $\frac{7}{18} < \frac{1}{2} < \frac{17}{32}$; symmetric $b=c$ gives $\frac{5}{32} = 0.15625$, and $P=Q=0$ stays at $\ge 0.16657 \approx \frac{1}{6}$). Any counterexample with $c_W < \frac{1}{7}$ forces birank $\in \{(9,9), (8,9), (9,8), (8,8)\}$, i.e., $\operatorname{rank} P \le 1$ and $\operatorname{rank} Q \le 1$.
   - **Constant-Norm 9-Schmidt-MUB Quadratic Polynomial Bound (Turn 16 advance):** In the 9 vectors $\{e_{b,i}\}_{b=1..3, i=0..2}$ of the 3 MUBs mutually unbiased to Alice's Schmidt basis of $|\psi\rangle \in \ker(\sigma_W)$, proved $\|\psi_{b,i}\|^2 \equiv \frac{1}{3}$ identically for all $(s_0, s_1, s_2)$, so $\Pi_{b,i}^\perp = I_3 - 3 |\psi_{b,i}\rangle\langle\psi_{b,i}|$ has zero denominators and $B_{b,i} := \Pi_{b,i}^\perp A_{b,i} \Pi_{b,i}^\perp$ satisfies $\sum_{b=1}^3 \sum_{i=0}^2 \operatorname{Tr}(B_{b,i}) \equiv 3 - 3 \sum_{j=0}^2 s_j^2 \sum_{k \ne j} \sigma_{kj, kj}$. Summing $(c_W - \lambda_{1,b,i})(c_W - \lambda_{2,b,i}) \ge 0$ (when $Q = 0$) gives the exact degree-2 polynomial inequality:
     $$9 c_W^2 - c_W \sum_{b=1}^3 \sum_{i=0}^2 \operatorname{Tr}(B_{b,i}) + \frac{1}{2} \sum_{b=1}^3 \sum_{i=0}^2 \big[(\operatorname{Tr} B_{b,i})^2 - \operatorname{Tr}(B_{b,i}^2)\big] \ge 0,$$
     which factors as $(96 c_W - 11)(32 c_W - 5) \ge 0$ at $b = c$, hits $c_* = \frac{7}{45}$ to 7 decimal places at $b/c = 4$, and stays $\ge 0.1490 > \frac{1}{7}$ across all tested rotated and filtered witnesses.
   - Remaining gap: closed-form evaluation of $\sum_{b=1}^3 \sum_{i=0}^2 e_2(B_{b,i})$ in the Schmidt basis and analytic lower bound across biranks $(9,9)$, $(8,9)$, and $(8,8)$ using $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$.
2. **12-Subspace 4-MUB 2-Design Cone $\mathcal{P}_{\mathrm{4MUB}}(3,3) \subseteq \mathrm{SEP}_{3,3}$:**
   - Exact global bilinear audit confirms zero negative margin; remaining gap is explicit $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ construction via the 15-line Abel-Hildebrand identity.

## Ruled out
- 1-row controlled unitaries, fixed-$U_A = I_3$ 3-subspace cone on $k=5, 7$, equal-trace DFT Alice basis, marginal eigenbasis $U_A = \operatorname{eig}(\operatorname{Tr}_B(\sigma))$, and pure scalar $M_{\mathrm{comp}}(\sigma, U_A) \succeq 0$.
- Scalar diagonal blocks for extreme points of $\mathcal{B}_0(m,n)$, single pure-state PT majorization for mixed $(X, Y)$, uniform $N(W) < 1$ or $\operatorname{Tr}(W^2) < 1$ on bi-optimal $3 \otimes 3$ witnesses, CCNR realignment detection near $\theta \to \pi$, and unwhitened $\|\psi_u\|^4$ Haar weighting (`0.13595 < 1/7` on strongly filtered witnesses due to $b=0$ overweighting).
- Bare $L^2$ PPT purity ball inclusion inside finite-$M$ subspace cones, continuous polynomial-density de Finetti moment maps $\mathcal{M}_k$, and brute-force $U(9)/T^9$ $\varepsilon$-net certificates.

## Next
Evaluate $\sum_{b=1}^3 \sum_{i=0}^2 e_2(B_{b,i})$ algebraically in the Schmidt basis of $|\psi\rangle$ and close the birank $(9,9) / (8,9) / (8,8)$ proof of $c_W \ge \frac{1}{7}$ on paper before writing Lean 4 files.

## Branch / PR
Branch `appt-absolute-separability` (clean at `upstream/main`; zero open PRs; holding `.lean` commits until a complete gap-free proof is closed).
