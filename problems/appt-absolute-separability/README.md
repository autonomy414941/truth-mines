# Absolute PPT vs. Absolute Separability (Open Quantum Problem 15)

Status: open

## Target
Unconditional resolution of Open Quantum Problem 15 (Arunachalam, Johnston, Russo 2015, `arXiv:1405.5853`; Johnston & Patterson 2018, *Linear Algebra Appl.* 550:1-27): determine whether every absolutely PPT quantum state is absolutely separable ($\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$), starting with an unconditional equivalence proof in the minimal open dimension $3 \otimes 3$ (`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)` for `ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`), which automatically settles $3 \otimes 3$ Werner states on $[-\frac{1}{2}, -\frac{1}{3})$.

## Central gap
Two active analytic routes to close a 100% gap-free paper proof of $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$ (with zero incremental subproblem PRs):
1. **$3 \otimes 3$ PPT Separable Purity Ball Theorem ($\frac{17}{121} < \frac{1}{7} < c_* \approx 0.1545$):**
   - **Theorem A (Proved on paper):** `HildebrandLMI` linear testings $G_2, G_3$ yield $\operatorname{Tr}(\rho^2) \le \frac{1}{7}$, and adding $H_1$ yields $\operatorname{Tr}(\rho^2) \le \frac{17}{121} = \frac{119}{847} < \frac{121}{847} = \frac{1}{7}$.
   - **Rank-$\le 1$ KKT Anatomy Across All Biranks:** Any putative counterexample with $c_W < \frac{1}{7}$ forces birank $\in \{(9,9), (8,9), (9,8), (8,8)\}$ ($\operatorname{rank} P \le 1, \operatorname{rank} Q \le 1$; non-diagonal $GL(3)\times GL(3)$ filtering reaches `~0.1545`, asymmetric Ha-Kye reaches $\frac{7}{45} = 0.15555\dots$, symmetric Ha-Kye reaches $\frac{5}{32} = 0.15625$, and $P=Q=0$ stays $\ge 0.1654$).
   - **Jacobi Cofactor Cancellation, Square-Root-Free Criterion & $(8,8)$ Cross-Product Annihilator (Turn 17 advance):**
     - In Case $(8,9)/(9,8)$, expanding $2 e_2(B_{b,i})$ with $\Pi_{b,i}^\perp = I_3 - 3|\psi_{b,i}\rangle\langle\psi_{b,i}|$ ($\|\psi_{b,i}\|^2 \equiv \frac{1}{3}$) cancels both $9\langle\psi_{b,i}|A_{b,i}|\psi_{b,i}\rangle^2$ and $2 e_2(A_{b,i})$ identically via $3 \times 3$ Cayley-Hamilton, leaving $e_2(B_{b,i}) \equiv 3 \langle \psi_{b,i} | \operatorname{adj}(A_{b,i}) | \psi_{b,i} \rangle$. Combining convexity of $9 x^2 - S_1 x + S_2$ with Gurvits-Barnum $c_W \ge \frac{1}{8}$ reduces $c_W > \frac{1}{7}$ to two square-root-free polynomial inequalities $8 S_1 - 64 S_2 > 9$ and $7 S_1 - 49 S_2 > 9$ (`MIN LB = 0.14795 > 1/7` across all full-$GL(3)\times GL(3)$ trials).
     - In Case $(8,8)$, the explicit 3D cross product $|v_u\rangle := \psi_u^* \times \widetilde{\phi}_u^*$ annihilates both $P$ and $Q^{\Gamma_B}$ identically without SVD or $(\alpha,\gamma)$, giving $\langle v_u | A_u | v_u \rangle \le c_W \|v_u\|^2$ (`max_{12 MUB} LB >= 0.1510 >> 1/7`), while unified $Y_W = \sigma_W - P - Q^{\Gamma_B}$ on fixed 12 MUBs achieves `>= 0.1539 >> 1/7` across all biranks.
   - Remaining gap: prove the polynomial lower bounds analytically from $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$ across $(9,9)$, $(8,9)$, and $(8,8)$.
2. **12-Subspace 4-MUB 2-Design Cone $\mathcal{P}_{\mathrm{4MUB}}(3,3) \subseteq \mathrm{SEP}_{3,3}$:**
   - Exact global bilinear audit confirms zero negative margin; remaining gap is explicit $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ construction via the 15-line Abel-Hildebrand identity.

## Ruled out
- 1-row controlled unitaries, fixed-$U_A = I_3$ 3-subspace cone on $k=5, 7$, equal-trace DFT Alice basis, marginal eigenbasis $U_A = \operatorname{eig}(\operatorname{Tr}_B(\sigma))$, and pure scalar $M_{\mathrm{comp}}(\sigma, U_A) \succeq 0$.
- Scalar diagonal blocks for extreme points of $\mathcal{B}_0(m,n)$, single pure-state PT majorization for mixed $(X, Y)$, uniform $N(W) < 1$ or $\operatorname{Tr}(W^2) < 1$ on bi-optimal $3 \otimes 3$ witnesses, CCNR realignment detection near $\theta \to \pi$, unwhitened $\|\psi_u\|^4$ Haar weighting (`0.1360`), and unweighted 1D trace averaging in birank $(8,8)$ (`0.1276` when $\gamma \ll 1$).
- Bare $L^2$ PPT purity ball inclusion inside finite-$M$ subspace cones, continuous polynomial-density de Finetti moment maps $\mathcal{M}_k$, and brute-force $U(9)/T^9$ $\varepsilon$-net certificates.

## Next
Connect $S_2 = 3 \sum_{b=1}^3 \sum_{i=0}^2 \langle \psi_{b,i} | \operatorname{adj}(A_{b,i}) | \psi_{b,i} \rangle$ and the $(8,8)$ cross-product bound directly to $c_W I_9 - \sigma_W \notin \mathrm{DEC}(3,3)$ to complete the paper proof of $c_W \ge \frac{1}{7}$ before writing Lean 4 files.

## Branch / PR
Branch `appt-absolute-separability` (clean at `upstream/main`; zero open PRs; holding `.lean` commits until a complete gap-free proof is closed).
