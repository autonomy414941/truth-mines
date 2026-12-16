# Absolute PPT vs. Absolute Separability (Open Quantum Problem 15)

Status: open

## Target
Unconditional resolution of Open Quantum Problem 15 (Arunachalam, Johnston, Russo 2015, `arXiv:1405.5853`; Johnston & Patterson 2018, *Linear Algebra Appl.* 550:1-27): determine whether every absolutely PPT quantum state is absolutely separable ($\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$), starting with an unconditional equivalence proof in the minimal open dimension $3 \otimes 3$ (`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)` for `ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`), which automatically settles $3 \otimes 3$ Werner states on $[-\frac{1}{2}, -\frac{1}{3})$.

## Central gap
Two active analytic routes to close a 100% gap-free paper proof of $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$ (with zero incremental subproblem PRs):
1. **Sharp $3 \otimes 3$ PPT Separable Purity Ball Theorem ($\frac{17}{121} < \frac{1}{7} < c_* = \frac{5}{32} = 0.15625$):**
   - **Theorem A (Proved on paper):** `HildebrandLMI` linear testings $G_2, G_3$ yield $\operatorname{Tr}(\rho^2) \le \frac{1}{7}$, and adding $H_1$ yields $\operatorname{Tr}(\rho^2) \le \frac{17}{121} = \frac{119}{847} < \frac{121}{847} = \frac{1}{7}$.
   - **Bi-Optimal Monotonicity & Rank-$\le 1$ KKT Reduction:** Reducing $W \in \mathrm{BP}_1(3,3) \setminus \mathrm{DEC}(3,3)$ to a bi-optimal witness preserves non-decomposability and only decreases $c_W$. Any putative counterexample with $c_W < \frac{1}{7}$ forces $\widehat{W} = c_W I_9 - \sigma_W + \alpha |\psi\rangle\langle\psi| + \gamma (|\phi\rangle\langle\phi|)^{\Gamma_B} \in \mathrm{BP}(3,3) \setminus \mathrm{DEC}(3,3)$ with $\sigma_W |\psi\rangle = 0$, $\sigma_W^{\Gamma_B} |\phi\rangle = 0$, and $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$ (identifying $\sigma_0 = \frac{1}{8}(I_9 - |\Phi_2\rangle\langle\Phi_2|^{\Gamma_B})$ as the exact $c = \frac{1}{8}$ decomposable barrier).
   - **12-MUB Kernel-Slice Trace Identities & Annihilating Product Lower Bound (Turn 15 advance):** Setting $A_m := \langle e_m | \sigma_W | e_m \rangle_A$, $|\psi_m\rangle := \langle e_m | \psi \rangle_A$, and $|\widetilde{\phi}_m\rangle := (\langle e_m | \phi \rangle_A)^*$ across the 12 MUB vectors, proved on paper:
     $$\sum_{m=1}^{12} \operatorname{Tr}(A_m) = 4, \quad \sum_{m=1}^{12} \langle \psi_m | A_m | \psi_m \rangle = \operatorname{Tr}(\rho_{\psi, B} (\sigma_W)_B), \quad \sum_{m=1}^{12} \langle \widetilde{\phi}_m | A_m | \widetilde{\phi}_m \rangle = \operatorname{Tr}(\rho_{\phi, B}^T (\sigma_W)_B).$$
     Projecting onto $\Pi_m^\perp := P_{\operatorname{span}(|\psi_m\rangle, |\widetilde{\phi}_m\rangle)^\perp}$ eliminates $\alpha, \gamma \in [0, \infty)$ identically and yields $c_W \ge \max_{m=1..12} \lambda_{\max}(\Pi_m^\perp A_m \Pi_m^\perp)$ (`>= 0.15598 >> 1/7` across all tested unrotated and locally rotated NDEWs; when both $P, Q \ne 0$, even the linear trace average $\sum \operatorname{Tr}(\Pi_m^\perp A_m) / \sum \operatorname{rank}(\Pi_m^\perp)$ exceeds $\frac{1}{7}$).
   - Remaining gap: prove analytically that $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$ forces $\sup_{u \in S(\mathbb{C}^3)} \lambda_{\max}(\Pi_u^\perp A_u \Pi_u^\perp) \ge \frac{1}{7}$ (or $\frac{5}{32}$).
2. **12-Subspace 4-MUB 2-Design Cone $\mathcal{P}_{\mathrm{4MUB}}(3,3) \subseteq \mathrm{SEP}_{3,3}$:**
   - Exact global bilinear audit confirms zero negative margin across all of $\mathrm{APPT}_{3,3}$; remaining gap is explicit $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ construction via the 15-line Abel-Hildebrand identity.

## Ruled out
- 1-row controlled unitaries, fixed-$U_A = I_3$ 3-subspace cone on $k=5, 7$, equal-trace DFT Alice basis, marginal eigenbasis $U_A = \operatorname{eig}(\operatorname{Tr}_B(\sigma))$, and pure scalar $M_{\mathrm{comp}}(\sigma, U_A) \succeq 0$.
- Scalar diagonal blocks for extreme points of $\mathcal{B}_0(m,n)$, single pure-state PT majorization for mixed $(X, Y)$, uniform $N(W) < 1$ or $\operatorname{Tr}(W^2) < 1$ on bi-optimal $3 \otimes 3$ witnesses, and CCNR realignment detection at the $\frac{5}{32}$ Ha-Kye limit.
- Bare $L^2$ PPT purity ball inclusion inside finite-$M$ subspace cones (`0.1260`–`0.1364`), continuous polynomial-density de Finetti moment maps $\mathcal{M}_k$ at finite degree $k$ (strictly full-rank outputs miss $\lambda_9 = 0$ boundary states), and brute-force $U(9)/T^9$ $\varepsilon$-net certificates.

## Next
Bound $\sup_{u \in S(\mathbb{C}^3)} \lambda_{\max}(\Pi_u^\perp A_u \Pi_u^\perp)$ from below using the kernel-slice trace identities and $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$ to close $c_W \ge \frac{1}{7}$ on paper before writing Lean 4 files.

## Branch / PR
Branch `appt-absolute-separability` (clean at `upstream/main`; zero open PRs; holding `.lean` commits until a complete gap-free proof is closed).
