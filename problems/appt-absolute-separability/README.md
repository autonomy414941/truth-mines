# Absolute PPT vs. Absolute Separability (Open Quantum Problem 15)

Status: open

## Target
Unconditional resolution of Open Quantum Problem 15 (Arunachalam, Johnston, Russo 2015, `arXiv:1405.5853`; Johnston & Patterson 2018, *Linear Algebra Appl.* 550:1-27): determine whether every absolutely PPT quantum state is absolutely separable ($\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$), starting with an unconditional equivalence proof in the minimal open dimension $3 \otimes 3$ (`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)` for `ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`), which automatically settles $3 \otimes 3$ Werner states on $[-\frac{1}{2}, -\frac{1}{3})$.

## Central gap
Two active analytic routes to close a 100% gap-free paper proof of $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$ (with zero incremental subproblem PRs):
1. **Sharp $3 \otimes 3$ PPT Separable Purity Ball Theorem ($\frac{17}{121} < \frac{1}{7} < c_* = \frac{5}{32} = 0.15625$):**
   - **Theorem A (Proved on paper):** Three 1-line integer-vector testings of `HildebrandLMI` ($G_2, G_3, H_1$) confine $\mathrm{APPT}_{3,3}$ to a 49-vertex rational polytope $\Pi_3$ with exact maximum purity $\frac{17}{121} \approx 0.140496$ (and $G_2, G_3$ alone already give $\le \frac{1}{7} \approx 0.142857$).
   - **Theorem B & Exact KKT Structure (Turn 13 advance):** For any $W \in \mathrm{BP}_1(3,3) \setminus \mathrm{DEC}(3,3)$, minimizing $\operatorname{Tr}(\sigma^2)$ over $\{\sigma \in \mathrm{PPT}_1(3,3) : \operatorname{Tr}(W \sigma) \le 0\}$ yields exact KKT decomposition $X_* := W - \widetilde{P} - \widetilde{Q}^{\Gamma_B} = \beta^{-1}(c_W I_9 - \sigma_W)$ with $\widetilde{P}\sigma_W = 0$, $\widetilde{Q}\sigma_W^{\Gamma_B} = 0$, and $\operatorname{Tr}(X_*^2)/(\operatorname{Tr} X_*)^2 = \frac{c_W}{9 c_W - 1}$.
   - **Low-Rank Multiplier Reduction (Proved on paper):** Cauchy-Schwarz gives $c_W \ge \max(1/\operatorname{rank}\sigma_W, 1/\operatorname{rank}\sigma_W^{\Gamma_B})$, so any witness with $c_W < \frac{1}{6}$ must have birank $(\operatorname{rank}\sigma_W, \operatorname{rank}\sigma_W^{\Gamma_B}) \in \{7, 8, 9\}^2$, forcing $\operatorname{rank}(\widetilde{P}) \le 2$ and $\operatorname{rank}(\widetilde{Q}) \le 2$.
   - **Sharp Threshold Identified:** Across all $GL(3) \times GL(3)$-filtered Ha-Kye exposed phase witnesses $W[2-p_\theta, b, c; \theta]$, the sharp infimum is $c_* = \frac{5}{32} = 0.15625$ (dual ratio $\frac{5}{13} \approx 0.384615 < \frac{1}{2} < \frac{17}{32}$), attained as $\theta \uparrow \pi$ at spectrum $\frac{1}{32}(0, 3 \times 6, 5, 9)$.
   - Remaining gap: prove analytically from $\beta W = c_W I_9 - \sigma_W + \beta \widetilde{P} + \beta \widetilde{Q}^{\Gamma_B}$ ($\operatorname{rank}\widetilde{P}, \operatorname{rank}\widetilde{Q} \le 2$) and block-positivity of $W$ that $c_W \ge \frac{17}{121}$ (or $\frac{1}{7}$, or sharp $\frac{5}{32}$).
2. **12-Subspace 4-MUB 2-Design Cone $\mathcal{P}_{\mathrm{4MUB}}(3,3) \subseteq \mathrm{SEP}_{3,3}$:**
   - Proved compactness of $\{W \in (\mathcal{P}_{\mathrm{4MUB}}(3,3))^* : \operatorname{Tr} W = 1\}$ ($\sum_{m=1}^{12} (\operatorname{Tr} P_m + \operatorname{Tr} Q_m) = 8$), exact 2-design & single-basis pinching identities, and the 15-line Abel-Hildebrand identity $\lambda_8 \operatorname{Tr}(X+Y) + \sum_{k=0}^7 (\lambda_k - \lambda_{k+1}) C_{k+1}(X,Y) \equiv \frac{1}{2}\operatorname{Tr}(X L_1(\lambda)) + \frac{1}{2}\operatorname{Tr}(Y L_2(\lambda))$.
   - Remaining gap: construct $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ satisfying $S_k(\mu(W)) \ge C_k(X,Y)$ from $(W, P_1..P_{12}, Q_1..Q_{12})$.

## Ruled out
- 1-row controlled unitaries $\mathcal{G}_{\mathrm{1\text{-}row}}(3,3)$, fixed-$U_A = I_3$ 3-subspace cone on $k=5, 7$, equal-trace DFT Alice basis, and 1-body marginal eigenbasis $U_A = \operatorname{eig}(\operatorname{Tr}_B(\sigma))$.
- Pure scalar $M_{\mathrm{comp}}(\sigma, U_A) \succeq 0$ across all $3 \otimes 3$ APPT states (fails on $k=1$ and $k=5$).
- Conjecture that extreme points of $\mathcal{B}_0(m,n)$ have scalar diagonal blocks $\sigma_{ii} = d_i I_n$ (falsified on $\mathcal{B}_0(2,2)$), and single pure-state PT majorization covering all mixed $(X, Y) \in \mathrm{Pos}(\mathbb{R}^3)^2$.
- Uniform bound $N(W) < 1$ or $\operatorname{Tr}(W^2) < 1$ on bi-optimal $3 \otimes 3$ witnesses (falsified on Ha-Kye exposed phase witnesses as $\theta \to \pi$), and single-pass 2-step spectral capping.
- Inclusion of the bare $L^2$ PPT purity ball $\{\operatorname{Tr}(\sigma^2) \le \frac{17}{121}\}$ inside finite-$M$ subspace cones $\mathcal{P}_{12}(3,3)$ (`0.1260`), $\mathcal{P}_{24}^{A+B}(3,3)$ (`0.1263`), or $\operatorname{eig}(\sigma_A)$-aligned $\mathcal{P}_{12}(3,3)$ (`0.1364` on isotropic 3-hole mixture), as well as brute-force $U(9)/T^9$ $\varepsilon$-net SDP certificates ($\dim_{\mathbb{R}} = 72$).

## Next
Attack the low-rank KKT inequality ($c_W \ge \frac{1}{7}$ or $\frac{5}{32}$ for block-positive $W$ with $\operatorname{rank}\widetilde{P}, \operatorname{rank}\widetilde{Q} \le 2$) on paper before creating Lean 4 files.

## Branch / PR
Branch `appt-absolute-separability` (clean at `upstream/main`; zero open PRs; holding `.lean` commits until a complete gap-free proof is closed).
