# Absolute PPT vs. Absolute Separability (Open Quantum Problem 15)

Status: open

## Target
Unconditional resolution of Open Quantum Problem 15 (Arunachalam, Johnston, Russo 2015, `arXiv:1405.5853`; Johnston & Patterson 2018, *Linear Algebra Appl.* 550:1-27): determine whether every absolutely PPT quantum state is absolutely separable ($\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$), starting with an unconditional equivalence proof in the minimal open dimension $3 \otimes 3$ (`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)` for `ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`), which automatically settles $3 \otimes 3$ Werner states on $[-\frac{1}{2}, -\frac{1}{3})$.

## Central gap
Two active analytic routes to close a 100% gap-free paper proof of $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$ (with zero incremental subproblem PRs):
1. **12-Subspace 4-MUB 2-Design Cone $\mathcal{P}_{\mathrm{4MUB}}(3,3) \subseteq \mathrm{SEP}_{3,3}$:**
   - Defined $\mathcal{P}_{\mathrm{4MUB}}(3,3) := \sum_{m=1}^{12} E_m \mathrm{PPT}(\mathbb{C}^2 \otimes \mathbb{C}^3) E_m^\dagger \subseteq \mathrm{SEP}_{3,3}$ (and its Woronowicz-free Gurvits-Barnum counterpart $\overline{\mathcal{C}_{\mathrm{GB}}(2,3)}$) using the 12 rank-6 subspace embeddings from the 4 mutually unbiased bases of $\mathbb{C}^3$.
   - Exact interior-point linear-slack SDP audit (`1e-13` tolerance) shows 1 MUB covers $k=1,2,3,4,6,8$, 2 MUBs cover $k=1,2,3,4,5,6,8$, and all 4 MUBs (hole overlap$^2 = 1/9$) cover 100% of $\mathrm{APPT}_{3,3}$ (`t <= 9e-12` across all 8 extreme two-level rays $k=1..8$, curved AJR boundary spectra, and hole-aligned unequal-Schmidt perturbations).
   - Proved exact 12-term 2-design identity $\sum_{m=1}^{12} E_m (E_m^\dagger X E_m) E_m^\dagger = 5 X + I_3 \otimes \operatorname{Tr}_A(X)$ and single-basis pinching identity $W \equiv (\mathrm{id} - \frac{1}{2}\mathcal{D}_{U_A})(\widehat{P}) + [(\mathrm{id} - \frac{1}{2}\mathcal{D}_{U_A})(\widehat{Q})]^{\Gamma_B}$.
   - Remaining gap: construct $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ in Johnston-Patterson Eq. (19) ($S_k(\mu(W)) \ge C_k(X,Y)$) directly from $E_m^\dagger W E_m = P_m + Q_m^{\Gamma_B}$, or construct explicit primal kernel shifts $\Delta Z_m(\sigma)$.
2. **$3 \otimes 3$ PPT Separable Purity Ball ($\frac{17}{121} < \frac{1}{7} < c_* \approx 0.15878$):**
   - Proved on paper from three integer-vector testings of `HildebrandLMI` ($G_2, G_3, H_1$) that $\mathrm{APPT}_{3,3}$ lies in a 49-vertex rational polytope $\Pi_3$ with exact maximum purity $\frac{17}{121}$ (attained at $\frac{1}{11}(3,1,\dots,1)$).
   - Remaining gap: analytic proof of Theorem B ($\forall W \in \mathrm{BP}(3,3), \exists P, Q \succeq 0$ such that $X = W - P - Q^{\Gamma_B}$ satisfies $\operatorname{Tr}(X) \ge 0$ and $\operatorname{Tr}(X^2) \le \frac{17}{32}(\operatorname{Tr} X)^2$).

## Ruled out
- 1-row controlled unitaries $\mathcal{G}_{\mathrm{1\text{-}row}}(3,3)$, fixed-$U_A = I_3$ 3-subspace cone on $k=5, 7$, equal-trace DFT Alice basis, and 1-body marginal eigenbasis $U_A = \operatorname{eig}(\operatorname{Tr}_B(\sigma))$.
- Pure scalar $M_{\mathrm{comp}}(\sigma, U_A) \succeq 0$ across all $3 \otimes 3$ APPT states (fails on $k=1$ and $k=5$).
- Conjecture that extreme points of $\mathcal{B}_0(m,n)$ have scalar diagonal blocks $\sigma_{ii} = d_i I_n$ (falsified on $\mathcal{B}_0(2,2)$).
- Single pure-state PT majorization covering all mixed $(X, Y) \in \mathrm{Pos}(\mathbb{R}^3)^2$ (fails on rank-2 pairs).
- Uniform bound $N(W) < 1$ or $\operatorname{Tr}(W^2) < 1$ on bi-optimal $3 \otimes 3$ witnesses (falsified on Ha-Kye exposed phase witnesses $W[1,b,b;\theta]$ as $\theta \to \pi$), and single-pass 2-step spectral capping when non-orthogonal $P$ and $Q^{\Gamma_B}$ spikes coexist.

## Next
Close a complete analytic paper proof via $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$ construction on $(\mathcal{P}_{\mathrm{4MUB}}(3,3))^*$ / $\mathrm{BP}_1(3,3)$ or optimal convex projection KKT analysis for Theorem B before writing Lean 4 files.

## Branch / PR
Branch `appt-absolute-separability` (clean at `upstream/main`; zero open PRs; holding `.lean` commits until a complete gap-free proof is closed).
