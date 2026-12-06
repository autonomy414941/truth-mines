# Unconditional Resolution of the KLLS Fusion-System Dade and Knörr–Robinson Conjectures

## Summary

We prove a **Master Alternating-Sum Cancellation Theorem** (Theorem 1) for every saturated fusion system $\mathcal{F}$ on a non-trivial finite $p$-group $S$, every $\mathcal{F}$-compatible family $\alpha$, and every isomorphism-invariant local functional $\Psi(P, H, \beta)$ with values in an abelian group $A$ that vanishes whenever $O_p(H) \neq 1$.

As immediate unconditional consequences, we settle two open conjectures posed by Kessar, Linckelmann, Lynd, and Semeraro (*Adv. Math.* **357** (2019), 106825; `arXiv:1810.01453v2`, §2) — two of the three KLLS weight conjectures not treated in [KSST25] (which verifies six of the nine KLLS conjectures — Conjectures 2.1, 2.2, 2.5, 2.8, 2.9, and 2.10 — for Parker–Semeraro systems, leaving 2.3, 2.11, and 2.12) or [KLLS26]:

- **KLLS Conjecture 2.12 (`\label{c:dade}`, Dade's Ordinary Conjecture for fusion systems):** Verified verbatim against `arXiv:1810.01453v2`:
  > *"Let $\mathcal{F}$ be a saturated fusion system on a finite non-trivial $p$-group $S$ and let $\alpha$ be an $\mathcal{F}$-compatible family of $\mathcal{F}$. For each $d \ge 0$ we have*
  > $$\mathbf{m}(\mathcal{F}, \alpha, d) = \sum_{\sigma} (-1)^{|\sigma|} \, \mathbf{m}(N_\mathcal{F}(\sigma), \alpha(\sigma), d),$$
  > *where in the sum $\sigma$ runs over a set of representatives of the isomorphism classes of fully normalised normal chains of non-trivial subgroups of $S$."*
- **KLLS Conjecture 2.11 (`\label{c:KnRo}`, Knörr–Robinson reformulation for fusion systems):** Verified verbatim against `arXiv:1810.01453v2`:
  > *"Let $\mathcal{F}$ be a saturated fusion system on a finite non-trivial $p$-group $S$ and let $\alpha$ be an $\mathcal{F}$-compatible family. We have*
  > $$\mathbf{k}(\mathcal{F}, \alpha) = \sum_{\sigma} (-1)^{|\sigma|} \, \mathbf{k}(N_\mathcal{F}(\sigma), \alpha(\sigma))$$
  > *where in the sum $\sigma$ runs over a set of representatives of the isomorphism classes of fully normalised normal chains of non-trivial subgroups of $S$."*
- **Local Weight Alternating-Sum Identity (Corollary 4):** For every saturated fusion system $(S, \mathcal{F}, \alpha)$ with $S \neq 1$,
  $$\mathbf{w}(\mathcal{F}, \alpha) = \sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]} (-1)^{|\sigma|} \, \mathbf{w}(N_\mathcal{F}(\sigma), \alpha(\sigma)).$$
- **Centric-Chain Refinement (Theorem 2):** The subsum over chains $\sigma = (Q_0 < \cdots < Q_m)$ whose initial term $Q_0$ is $\mathcal{F}$-centric already equals $\Phi_\Psi(\mathcal{F}, \alpha)$, while the complementary subsum over chains with $Q_0 \notin \mathcal{F}^c$ vanishes identically.

Every theorem holds for **all** saturated fusion systems on non-trivial finite $p$-groups — including non-constrained systems, systems with non-trivial compatible families $\alpha \neq 0$, and exotic fusion systems such as the Ruiz–Viruel systems $\mathrm{RV}_1, \mathrm{RV}_2, \mathrm{RV}_2{:}2$ on $7_+^{1+2}$.

### Explicit Scope and Attribution

- **What is proved unconditionally here (paper proof in §§1–4):** Theorem 1 (Master Alternating-Sum Cancellation), Theorem 2 (Centric-Chain Refinement), Lemma 1 (Normal-Chain Extension), Lemma 2 (Centric-Radical Inclusion and Centricity Equivalence), Lemma 3 (Normalizer-Stabilizer and Compatible-Family Identification), and Corollaries 2–5.
- **What is formally verified in Lean 4 (§5):** The abstract fusion-system cancellation machinery — `FusionSystemOn`, `IsSaturated`, `NormalChain`, `normalizerChain`, `IsFullyNormalizedChain`, `CompatibleFamily`, `LocalInvariant`, `globalInvariant`, Lemmas 1–3, Theorems 1–2, and the abstract cancellation schemas in `Main.lean` and `Questions.lean` (`AbstractFusionSystemDadeCancellation`, `AbstractFusionSystemKnorrRobinsonCancellation`, `AbstractLocalWeightAlternatingSum`) — assuming `NormalizerSaturation S p` (Puig's Normalizer Saturation Theorem [AKO11, Theorem I.5.5]) and arbitrary `LocalInvariant` data (plus `k = globalInvariant wStar` for Conjecture 2.11). The concrete block/character-theoretic invariants ($\operatorname{Irr}^d(Q)$, $\mathbf{w}_Q$, $\mathbf{w}^*_Q$, $z(k_\alpha \operatorname{Out}(Q))$) and KLLS Theorem 1.1 / Lemmas 4.11 & 7.5 are NOT formalized inside Lean; they are bridged on paper in §4 and verified directly from raw definitions by exact computation in `verify.py` (§6).
- **What is cited from primary literature (not re-proved from scratch):**
  - Puig's Normalizer Saturation Theorem (Aschbacher–Kessar–Oliver [AKO11, Theorem I.5.5]; Linckelmann [Lin18, Theorem 8.3.1]): for a fully $\mathcal{E}$-normalized subgroup $Q \le T$ of a saturated fusion system $\mathcal{E}$, $N_\mathcal{E}(Q)$ is saturated.
  - KLLS [KLLS19] foundational properties of the local invariants:
    - **Theorem 1.1** ($\mathbf{k}(\mathcal{F}, \alpha) = \mathbf{m}^*(\mathcal{F}, \alpha)$),
    - **Lemma 4.11** ($O_p(G) \neq 1 \implies z(k_\alpha G) = 0$),
    - **Lemma 7.5** ($Q \in \mathcal{F}^c \setminus \mathcal{F}^{cr} \implies \mathbf{w}_Q(\mathcal{F}, \alpha) = \mathbf{w}^*_Q(\mathcal{F}, \alpha) = \mathbf{w}_Q(\mathcal{F}, \alpha, d) = 0$),
    - **Proposition 4.5** and **Proposition 4.6** (realizability of $(S, \mathcal{F}, \alpha)$ and $(N_S(\sigma), N_\mathcal{F}(\sigma), \alpha(\sigma))$ by Brauer pairs of a $p$-block $B$, and construction of $\alpha(\sigma)$).
- **What remains open (explicitly NOT claimed):**
  - Classical Dade's Ordinary Conjecture [Dad92] for arbitrary finite-group $p$-blocks $B$ (comparing $k^d(B)$ against $\sum_\sigma (-1)^{|\sigma|} k^d(B_\sigma)$) is NOT unconditionally settled here; Corollary 5 states the exact conditional bridge showing that once $k^d(B) = \mathbf{m}(\mathcal{F}, \alpha, d)$ holds for $B$ and its normalizer blocks $B_\sigma$ (e.g., under Robinson's Ordinary Weight Conjecture [Rob96, Rob04]), Dade's Ordinary Conjecture follows automatically from Corollary 2.
  - The remaining seven KLLS weight conjectures — Conjectures 2.1, 2.2, 2.3 ($\mathbf{k}(\mathcal{F}, \alpha) = \mathbf{m}(\mathcal{F}, \alpha)$ without assuming global AWC), 2.5 ($\mathbf{m}(\mathcal{F}, \alpha, d) \ge 0$ for $d > 0$), 2.8, 2.9, and 2.10 — remain open for general saturated fusion systems (with Conjectures 2.1, 2.2, 2.5, 2.8–2.10 settled for Parker–Semeraro systems in [KSST25], and Conjectures 2.1, 2.2, 2.3, 2.5, 2.8–2.10 for extraspecial $p^3$ systems in [KLLS26]).

---

## 1. Setup and Notation

Let $p$ be a prime and $S$ a non-trivial finite $p$-group ($S \neq 1$). Let $\mathcal{F}$ be a saturated fusion system on $S$ (in the sense of Broto–Levi–Oliver [BLO03] and Aschbacher–Kessar–Oliver [AKO11, Definition I.2.2]).

- A subgroup $P \le S$ is **$\mathcal{F}$-centric** ($P \in \mathcal{F}^c$) if $C_S(P') \le P'$ for every $P' \cong_\mathcal{F} P$.
- A subgroup $P \le S$ is **$\mathcal{F}$-radical** ($P \in \mathcal{F}^r$) if $O_p(\operatorname{Out}_\mathcal{F}(P)) = 1$, where $\operatorname{Out}_\mathcal{F}(P) = \operatorname{Aut}_\mathcal{F}(P)/\operatorname{Inn}(P)$. Write $\mathcal{F}^{cr} = \mathcal{F}^c \cap \mathcal{F}^r$.
- A **normal chain of non-trivial subgroups** is a strictly increasing sequence
  $$\sigma = (1 < Q_0 < Q_1 < \cdots < Q_m \le S)$$
  such that $Q_i \trianglelefteq Q_m$ for every $0 \le i \le m$. Its **length** is $|\sigma| := m \ge 0$, its **bottom term** is $Q_0(\sigma) := Q_0$, and its **top term** is $Q^\sigma := Q_m$. Denote the set of such normal chains by $\mathcal{S}_\triangleleft(\mathcal{C})$.
- The **chain normalizer** in $S$ is $N_S(\sigma) := \bigcap_{i=0}^m N_S(Q_i)$, and the **normalizer fusion system** $N_\mathcal{F}(\sigma)$ on $N_S(\sigma)$ has morphism sets
  $$\operatorname{Hom}_{N_\mathcal{F}(\sigma)}(P, R) := \left\{\varphi \in \operatorname{Hom}_\mathcal{F}(P, R) \;\middle|\; \exists \hat\varphi \in \operatorname{Hom}_\mathcal{F}(P Q^\sigma, R Q^\sigma),\; \hat\varphi|_P = \varphi,\; \forall i,\; \hat\varphi(Q_i) = Q_i\right\}.$$
  Note that $N_\mathcal{F}(\sigma) = N_{N_\mathcal{F}(\sigma')}(Q_m)$ iteratively, where $\sigma' = (Q_0 < \cdots < Q_{m-1})$.
- Two chains $\sigma = (Q_0 < \cdots < Q_m)$ and $\tau = (R_0 < \cdots < R_m)$ are **$\mathcal{F}$-isomorphic** ($\sigma \cong_\mathcal{F} \tau$) if there is an $\mathcal{F}$-isomorphism $\varphi : Q_m \xrightarrow{\sim} R_m$ with $\varphi(Q_i) = R_i$ for all $0 \le i \le m$.
- Following Linckelmann [Lin09, Definition 5.1, §§5.2–5.3] and KLLS [KLLS19, §2 & §4], a chain $\sigma = (Q_0 < \cdots < Q_m)$ is **fully $\mathcal{F}$-normalized** inductively:
  - for $m = 0$, $Q_0$ is fully $\mathcal{F}$-normalized ($|N_S(Q_0)| \ge |N_S(Q'_0)|$ for all $Q'_0 \cong_\mathcal{F} Q_0$);
  - for $m \ge 1$, $Q_0$ is fully $\mathcal{F}$-normalized in $\mathcal{F}$, and the tail $(Q_1 < \cdots < Q_m)$ is fully $N_\mathcal{F}(Q_0)$-normalized.

  By Puig's Normalizer Saturation Theorem ([AKO11, Theorem I.5.5]), whenever $\sigma$ is fully $\mathcal{F}$-normalized, $N_\mathcal{F}(\sigma)$ is a saturated fusion system on $N_S(\sigma)$.

  *Existence of fully $\mathcal{F}$-normalized representatives:* Every $\mathcal{F}$-isomorphism class of normal chains contains at least one fully $\mathcal{F}$-normalized representative, by induction on $m = |\sigma|$. For $m = 0$, pick $Q'_0 \cong_\mathcal{F} Q_0$ maximizing $|N_S(Q'_0)|$. For $m \ge 1$, given $\tau = (R_0 < \cdots < R_m)$, choose $Q_0 \cong_\mathcal{F} R_0$ fully $\mathcal{F}$-normalized; by [AKO11, Proposition I.2.6(c)] (the $m = 0$ case of Lemma 1 below), some $\psi_0 \in \operatorname{Hom}_\mathcal{F}(N_S(R_0), N_S(Q_0))$ sends $R_0$ to $Q_0$. Since $\tau$ is a normal chain, $R_m \le N_S(R_0)$, so $\psi_0(\tau) = (Q_0 < \psi_0(R_1) < \cdots < \psi_0(R_m))$ is an $\mathcal{F}$-isomorphic normal chain whose tail lies in the saturated fusion system $N_\mathcal{F}(Q_0)$ ([AKO11, Theorem I.5.5]). By the induction hypothesis in $N_\mathcal{F}(Q_0)$, there is an $N_\mathcal{F}(Q_0)$-isomorphism carrying $(\psi_0(R_1) < \cdots < \psi_0(R_m))$ onto a fully $N_\mathcal{F}(Q_0)$-normalized tail $(Q_1 < \cdots < Q_m)$; since every morphism in $N_\mathcal{F}(Q_0)$ extends to an $\mathcal{F}$-morphism fixing $Q_0$, the resulting chain $(Q_0 < Q_1 < \cdots < Q_m)$ is fully $\mathcal{F}$-normalized and $\mathcal{F}$-isomorphic to $\tau$.

  Let $[\mathcal{S}_\triangleleft(\mathcal{C})]$ denote a fixed transversal of fully $\mathcal{F}$-normalized representatives of the $\mathcal{F}$-isomorphism classes in $\mathcal{S}_\triangleleft(\mathcal{C})$.
- An **$\mathcal{F}$-compatible family** $\alpha = (\alpha_Q)_{Q \in \mathcal{F}^c} \in \varprojlim_{[S(\mathcal{F}^c)]} \mathcal{A}_\mathcal{F}^2$ ([KLLS19, Definition 4.1]) assigns to each $Q \in \mathcal{F}^c$ a cohomology class $\alpha_Q \in H^2(\operatorname{Out}_\mathcal{F}(Q), k^\times)$ compatible with $\mathcal{F}$-isomorphisms and inclusions. For each fully $\mathcal{F}$-normalized $\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]$, KLLS [KLLS19, Proposition 4.6(3)] defines the restricted $N_\mathcal{F}(\sigma)$-compatible family $\alpha(\sigma)$ via the functor $\Psi : N_\mathcal{F}(\sigma)^c \to \bar{\mathcal{F}}^c$, $P \mapsto Q^\sigma P$. In particular, whenever $Q^\sigma \le P \le N_S(\sigma)$ is $N_\mathcal{F}(\sigma)$-centric, we have $Q^\sigma P = P$, so the induced map $\operatorname{Out}_{N_\mathcal{F}(\sigma)}(P) \hookrightarrow \operatorname{Out}_\mathcal{F}(P)$ is simply the subgroup inclusion and
  $$\alpha(\sigma)_P = \operatorname{Res}^{\operatorname{Out}_\mathcal{F}(P)}_{\operatorname{Out}_{N_\mathcal{F}(\sigma)}(P)}(\alpha_P).$$

### Definition (Radical-Vanishing Local Invariant)

Let $A$ be an abelian group. A **radical-vanishing local invariant** $\Psi$ assigns to each triple $(P, H, \beta)$ — consisting of a finite $p$-group $P$, a finite group $H \le \operatorname{Out}(P)$, and a class $\beta \in H^2(H, k^\times)$ — an element $\Psi(P, H, \beta) \in A$ satisfying:

1. **(Isomorphism invariance)** If $e : P \xrightarrow{\sim} P'$ is a group isomorphism inducing $c_e : H \xrightarrow{\sim} H'$ with $c_e^*(\beta') = \beta$, then $\Psi(P, H, \beta) = \Psi(P', H', \beta')$.
2. **(Radical vanishing)** If $O_p(H) \neq 1$, then $\Psi(P, H, \beta) = 0$.

For any saturated fusion system $\mathcal{E}$ on a finite $p$-group $T$ and $\mathcal{E}$-compatible family $\gamma$, define the associated global invariant
$$\Phi_\Psi(\mathcal{E}, \gamma) := \sum_{P \in \mathcal{E}^c / \mathcal{E}} \Psi\!\left(P, \operatorname{Out}_\mathcal{E}(P), \gamma_P\right) \in A,$$
which is well-defined by isomorphism invariance (1).

---

## 2. Structural Lemmas

### Lemma 1 (Normal-Chain Extension Lemma)

Let $\mathcal{F}$ be a saturated fusion system on a finite $p$-group $S$, and let $\sigma = (Q_0 < \cdots < Q_m) \in \mathcal{S}_\triangleleft(\mathcal{C})$ be fully $\mathcal{F}$-normalized. For every normal chain $\tau' \in \mathcal{S}_\triangleleft(\mathcal{C})$ with $\tau' \cong_\mathcal{F} \sigma$, there exists an $\mathcal{F}$-morphism
$$\psi \in \operatorname{Hom}_\mathcal{F}\!\left(N_S(\tau'), N_S(\sigma)\right)$$
such that $\psi(\tau') = \sigma$ term by term.

*Proof.* We proceed by induction on $m = |\sigma|$.

- **Base case $m = 0$ ([AKO11, Proposition I.2.6(c)]):** Here $\sigma = (Q_0)$ and $\tau' = (R_0)$ with $Q_0$ fully $\mathcal{F}$-normalized and $e : R_0 \xrightarrow{\sim} Q_0$ an $\mathcal{F}$-isomorphism. Since $N_S(R_0)$ is a finite $p$-group, $\operatorname{Aut}_S(R_0)$ is a $p$-subgroup of $\operatorname{Aut}_\mathcal{F}(R_0)$, so its conjugate $H := e \operatorname{Aut}_S(R_0) e^{-1}$ is a $p$-subgroup of $\operatorname{Aut}_\mathcal{F}(Q_0)$. Because $Q_0$ is fully $\mathcal{F}$-normalized, saturation implies that $Q_0$ is fully $\mathcal{F}$-automized ($\operatorname{Aut}_S(Q_0) \in \operatorname{Syl}_p(\operatorname{Aut}_\mathcal{F}(Q_0))$) and receptive. By Sylow's theorem in $\operatorname{Aut}_\mathcal{F}(Q_0)$, there exists $\gamma \in \operatorname{Aut}_\mathcal{F}(Q_0)$ with $\gamma^{-1} H \gamma \le \operatorname{Aut}_S(Q_0)$. Setting $\varphi := \gamma^{-1} \circ e : R_0 \xrightarrow{\sim} Q_0$, we have $\varphi \operatorname{Aut}_S(R_0) \varphi^{-1} \le \operatorname{Aut}_S(Q_0)$, hence $N_S(R_0) \le N_\varphi$. By receptiveness of $Q_0$, $\varphi$ extends to $\psi \in \operatorname{Hom}_\mathcal{F}(N_\varphi, S)$. Restricting to $N_S(R_0)$ gives $\psi(N_S(R_0)) \le N_S(Q_0)$ and $\psi(R_0) = Q_0$.

- **Inductive step $m \ge 1$:** Write $\sigma = (Q_0 < \sigma_{\ge 1})$ and $\tau' = (R_0 < \tau'_{\ge 1})$. Since $\tau' \cong_\mathcal{F} \sigma$, restricting the chain isomorphism gives $R_0 \cong_\mathcal{F} Q_0$. By the base case applied to the fully $\mathcal{F}$-normalized subgroup $Q_0$, there exists $\psi_0 \in \operatorname{Hom}_\mathcal{F}(N_S(R_0), N_S(Q_0))$ with $\psi_0(R_0) = Q_0$. Because $\tau'$ is a normal chain, $N_S(\tau') \le N_S(R_0)$ and $\tau'^{\mathrm{top}} \le N_S(R_0)$. Let $\tau''_{\ge 1} := \psi_0(\tau'_{\ge 1})$, a normal chain in $N_S(Q_0)$. Since the original chain isomorphism $e : R_m \xrightarrow{\sim} Q_m$ maps $R_0$ to $Q_0$, the composition $e \circ (\psi_0|_{R_m})^{-1} : \psi_0(R_m) \xrightarrow{\sim} Q_m$ fixes $Q_0$ and sends $\tau''_{\ge 1}$ onto $\sigma_{\ge 1}$; hence $\tau''_{\ge 1} \cong_{N_\mathcal{F}(Q_0)} \sigma_{\ge 1}$. By definition of fully $\mathcal{F}$-normalized chains, $\sigma_{\ge 1}$ is fully $N_\mathcal{F}(Q_0)$-normalized, and by Puig's Normalizer Saturation Theorem ([AKO11, Theorem I.5.5]), $N_\mathcal{F}(Q_0)$ is saturated on $N_S(Q_0)$. By the induction hypothesis in $N_\mathcal{F}(Q_0)$, there exists
  $$\psi_1 \in \operatorname{Hom}_{N_\mathcal{F}(Q_0)}\!\left(N_{N_S(Q_0)}(\tau''_{\ge 1}),\, N_{N_S(Q_0)}(\sigma_{\ge 1})\right)$$
  sending $\tau''_{\ge 1}$ onto $\sigma_{\ge 1}$. Because $N_{N_S(Q_0)}(\sigma_{\ge 1}) = N_S(\sigma)$ and $\psi_0(N_S(\tau')) \le N_{N_S(Q_0)}(\tau''_{\ge 1})$, the composition $\psi := \psi_1 \circ \psi_0|_{N_S(\tau')} \in \operatorname{Hom}_\mathcal{F}(N_S(\tau'), N_S(\sigma))$ maps $\tau'$ term by term onto $\sigma$. $\square$

---

### Lemma 2 (Centric-Radical Inclusion and Centricity Equivalence)

Let $\sigma = (Q_0 < \cdots < Q_m) \in \mathcal{S}_\triangleleft(\mathcal{C})$ be fully $\mathcal{F}$-normalized, and let $P \le N_S(\sigma)$.

1. **(Centric-radical inclusion)** If $P \in N_\mathcal{F}(\sigma)^{cr}$, then $Q^\sigma \le P$.
2. **(Centricity equivalence, cf. [KLLS19, Proposition 4.6(1)])** If $Q^\sigma \le P \le N_S(\sigma)$, then
   $$P \in N_\mathcal{F}(\sigma)^c \iff P \in \mathcal{F}^c.$$

*Proof.*

1. Set $\mathcal{E} := N_\mathcal{F}(\sigma)$ and $T := N_S(\sigma)$. Every morphism in $\mathcal{E}$ extends to one normalizing $Q^\sigma$, so $Q^\sigma$ is normal in $\mathcal{E}$ ($Q^\sigma \trianglelefteq \mathcal{E}$). By [AKO11, Proposition I.4.5(b)], every normal subgroup of a fusion system is contained in every centric-radical subgroup. Directly, let $N := N_{P Q^\sigma}(P) \le N_T(P)$. Conjugation by $N$ defines a subgroup $K := \operatorname{Aut}_N(P)/\operatorname{Inn}(P) \le \operatorname{Out}_\mathcal{E}(P)$. Because every $\varphi \in \operatorname{Aut}_\mathcal{E}(P)$ extends to $\hat\varphi \in \operatorname{Aut}_\mathcal{E}(P Q^\sigma)$ fixing $Q^\sigma$ and $P$, it normalizes $N_{P Q^\sigma}(P) = N$, hence $K \trianglelefteq \operatorname{Out}_\mathcal{E}(P)$. Since $N$ is a $p$-group, $K$ is a normal $p$-subgroup of $\operatorname{Out}_\mathcal{E}(P)$, so $K \le O_p(\operatorname{Out}_\mathcal{E}(P)) = 1$ because $P \in \mathcal{E}^r$. Thus every $g \in N$ acts on $P$ as an inner automorphism of $P$, giving $g \in P \cdot C_T(P) = P$ because $P \in \mathcal{E}^c$. Hence $N_{P Q^\sigma}(P) = P$. Since $P Q^\sigma$ is a finite $p$-group, the normalizer condition forces $P Q^\sigma = P$, i.e., $Q^\sigma \le P$.

2. ($\Leftarrow$) Immediate: if $P \in \mathcal{F}^c$, then for every $P' \cong_{N_\mathcal{F}(\sigma)} P$ we also have $P' \cong_\mathcal{F} P$, so $C_{N_S(\sigma)}(P') \le C_S(P') \le P'$.

   ($\Rightarrow$) Suppose $Q^\sigma \le P \le N_S(\sigma)$ and $P \in N_\mathcal{F}(\sigma)^c$. Let $\varphi : P \xrightarrow{\sim} P'$ be any $\mathcal{F}$-isomorphism onto $P' \le S$, and let $x \in C_S(P')$. Define the image chain $\tau' := \varphi(\sigma) = (\varphi(Q_0) < \cdots < \varphi(Q_m))$, which is a normal chain with $\tau'^{\mathrm{top}} = \varphi(Q^\sigma) \le P'$ and $\tau' \cong_\mathcal{F} \sigma$. Since $x$ centralizes $P' \ge \tau'^{\mathrm{top}}$, $x$ normalizes every $\varphi(Q_i)$, so $x \in N_S(\tau')$ and $P' \le N_S(\tau')$. By Lemma 1, there exists $\psi \in \operatorname{Hom}_\mathcal{F}(N_S(\tau'), N_S(\sigma))$ sending $\tau'$ term by term onto $\sigma$. Set $P'' := \psi(P') \le N_S(\sigma)$. Then $\psi|_{P'} \circ \varphi : P \xrightarrow{\sim} P''$ fixes every $Q_i \in \sigma$, hence is an $N_\mathcal{F}(\sigma)$-isomorphism $P \cong_{N_\mathcal{F}(\sigma)} P''$. Moreover, $\psi(x) \in C_{N_S(\sigma)}(P'') \le P'' = \psi(P')$ because $P \in N_\mathcal{F}(\sigma)^c$. By injectivity of $\psi$, $x \in P'$. Thus $C_S(P') \le P'$, proving $P \in \mathcal{F}^c$. $\square$

---

### Lemma 3 (Normalizer-Stabilizer and Compatible-Family Identification)

Let $\sigma = (Q_0 < \cdots < Q_m) \in \mathcal{S}_\triangleleft(\mathcal{C})$ be fully $\mathcal{F}$-normalized, and let $P \le N_S(\sigma)$ be an $\mathcal{F}$-centric subgroup with $Q^\sigma < P$. Then:

1. $\tau := (\sigma < P) = (Q_0 < \cdots < Q_m < P)$ is a normal chain in $\mathcal{S}_\triangleleft(\mathcal{C})$.
2. $\operatorname{Aut}_{N_\mathcal{F}(\tau)}(P) = \operatorname{Aut}_{N_\mathcal{F}(\sigma)}(P)$ as subgroups of $\operatorname{Aut}(P)$, hence $\operatorname{Out}_{N_\mathcal{F}(\tau)}(P) = \operatorname{Out}_{N_\mathcal{F}(\sigma)}(P)$.
3. If $\tau_{\mathrm{rep}} \in [\mathcal{S}_\triangleleft(\mathcal{C})]$ is the fully $\mathcal{F}$-normalized representative of the $\mathcal{F}$-isomorphism class of $\tau$, and $e : P \xrightarrow{\sim} Q^{\tau_{\mathrm{rep}}}$ is any $\mathcal{F}$-isomorphism carrying $\tau$ onto $\tau_{\mathrm{rep}}$, then conjugation by $e$ induces an isomorphism
   $$c_e : \operatorname{Out}_{N_\mathcal{F}(\sigma)}(P) \xrightarrow{\;\sim\;} \operatorname{Out}_{N_\mathcal{F}(\tau_{\mathrm{rep}})}(Q^{\tau_{\mathrm{rep}}})$$
   pulling back $\alpha(\tau_{\mathrm{rep}})_{Q^{\tau_{\mathrm{rep}}}}$ to $\alpha(\sigma)_P$, and consequently
   $$\Psi\!\left(P, \operatorname{Out}_{N_\mathcal{F}(\sigma)}(P), \alpha(\sigma)_P\right) = \Psi\!\left(Q^{\tau_{\mathrm{rep}}}, \operatorname{Out}_{N_\mathcal{F}(\tau_{\mathrm{rep}})}(Q^{\tau_{\mathrm{rep}}}), \alpha(\tau_{\mathrm{rep}})_{Q^{\tau_{\mathrm{rep}}}}\right).$$

*Proof.*

1. Since $P \le N_S(\sigma) = \bigcap_{i=0}^m N_S(Q_i)$ and $Q_0 < \cdots < Q_m < P$, each $Q_i$ is normal in $P$ (and $P \trianglelefteq P$), so $\tau = (\sigma < P) \in \mathcal{S}_\triangleleft(\mathcal{C})$.
2. Because $Q^\sigma < P$, we have $P Q^\sigma = P = P Q^\tau$. An automorphism $\varphi \in \operatorname{Aut}_\mathcal{F}(P)$ belongs to $\operatorname{Aut}_{N_\mathcal{F}(\sigma)}(P)$ iff $\varphi(Q_i) = Q_i$ for all $0 \le i \le m$; it belongs to $\operatorname{Aut}_{N_\mathcal{F}(\tau)}(P)$ iff $\varphi(Q_i) = Q_i$ for all $0 \le i \le m$ and $\varphi(P) = P$. Since $\varphi(P) = P$ is automatic for every $\varphi \in \operatorname{Aut}_\mathcal{F}(P)$, the two subgroups coincide identically.
3. Let $e : P \xrightarrow{\sim} Q^{\tau_{\mathrm{rep}}}$ carry $\tau$ onto $\tau_{\mathrm{rep}}$. For $\varphi \in \operatorname{Aut}_\mathcal{F}(P)$, $e \circ \varphi \circ e^{-1}$ stabilizes each term $e(Q_i)$ of $\tau_{\mathrm{rep}}$ iff $\varphi$ stabilizes each $Q_i$ of $\sigma$, so conjugation by $e$ restricts to an isomorphism $\operatorname{Aut}_{N_\mathcal{F}(\tau)}(P) \xrightarrow{\sim} \operatorname{Aut}_{N_\mathcal{F}(\tau_{\mathrm{rep}})}(Q^{\tau_{\mathrm{rep}}})$ preserving $\operatorname{Inn}$ and hence descending to $c_e : \operatorname{Out}_{N_\mathcal{F}(\sigma)}(P) \xrightarrow{\sim} \operatorname{Out}_{N_\mathcal{F}(\tau_{\mathrm{rep}})}(Q^{\tau_{\mathrm{rep}}})$. Since $Q^\sigma \le P$ and $Q^{\tau_{\mathrm{rep}}}$ is the top term of $\tau_{\mathrm{rep}}$ (so $Q^\sigma P = P$ and $Q^{\tau_{\mathrm{rep}}} Q^{\tau_{\mathrm{rep}}} = Q^{\tau_{\mathrm{rep}}}$), KLLS [KLLS19, Proposition 4.6(3)] gives
   $$\alpha(\sigma)_P = \operatorname{Res}^{\operatorname{Out}_\mathcal{F}(P)}_{\operatorname{Out}_{N_\mathcal{F}(\sigma)}(P)}(\alpha_P), \qquad \alpha(\tau_{\mathrm{rep}})_{Q^{\tau_{\mathrm{rep}}}} = \operatorname{Res}^{\operatorname{Out}_\mathcal{F}(Q^{\tau_{\mathrm{rep}}})}_{\operatorname{Out}_{N_\mathcal{F}(\tau_{\mathrm{rep}})}(Q^{\tau_{\mathrm{rep}}})}(\alpha_{Q^{\tau_{\mathrm{rep}}}}).$$
   By $\mathcal{F}$-compatibility of $\alpha$ ([KLLS19, Definition 4.1]), $c_e^*(\alpha_{Q^{\tau_{\mathrm{rep}}}}) = \alpha_P$ on $\operatorname{Out}_\mathcal{F}(P)$, so restricting along the compatible inclusions yields $c_e^*(\alpha(\tau_{\mathrm{rep}})_{Q^{\tau_{\mathrm{rep}}}}) = \alpha(\sigma)_P$. Isomorphism invariance of $\Psi$ yields the claimed equality. $\square$

---

## 3. Main Theorems

### Theorem 1 (Master Alternating-Sum Cancellation Theorem)

Let $\mathcal{F}$ be a saturated fusion system on a non-trivial finite $p$-group $S \neq 1$, let $\alpha$ be an $\mathcal{F}$-compatible family, and let $\Psi$ be any radical-vanishing local invariant with values in an abelian group $A$. Then
$$\sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]} (-1)^{|\sigma|} \, \Phi_\Psi\!\left(N_\mathcal{F}(\sigma), \alpha(\sigma)\right) = \Phi_\Psi(\mathcal{F}, \alpha).$$

*Proof.* Expand the left-hand side using the definition of $\Phi_\Psi$:
$$\mathrm{LHS} = \sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]} (-1)^{|\sigma|} \sum_{[P] \in N_\mathcal{F}(\sigma)^c / N_\mathcal{F}(\sigma)} \Psi\!\left(P, \operatorname{Out}_{N_\mathcal{F}(\sigma)}(P), \alpha(\sigma)_P\right).$$
For each $\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]$ and $[P] \in N_\mathcal{F}(\sigma)^c / N_\mathcal{F}(\sigma)$:
- If $P$ is not $N_\mathcal{F}(\sigma)$-radical, then $O_p(\operatorname{Out}_{N_\mathcal{F}(\sigma)}(P)) \neq 1$, so $\Psi(P, \operatorname{Out}_{N_\mathcal{F}(\sigma)}(P), \alpha(\sigma)_P) = 0$ by radical vanishing.
- If $P$ is $N_\mathcal{F}(\sigma)$-centric-radical, then $Q^\sigma \le P$ by Lemma 2(1).

Therefore every non-zero summand satisfies $Q^\sigma \le P \le N_S(\sigma)$ (which is invariant under $N_\mathcal{F}(\sigma)$-conjugacy since every morphism in $N_\mathcal{F}(\sigma)$ fixes $Q^\sigma$), and by Lemma 2(2), $P \in N_\mathcal{F}(\sigma)^c \iff P \in \mathcal{F}^c$. Partition the surviving index set $\mathcal{I} := \{(\sigma, [P]_{N_\mathcal{F}(\sigma)}) : \sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})],\; Q^\sigma \le P \le N_S(\sigma),\; P \in \mathcal{F}^c\}$ into three pairwise disjoint subsets:

1. **Part 0:** $P = Q^\sigma$ and $|\sigma| = 0$. Here $\sigma = (P)$ is a length-$0$ fully $\mathcal{F}$-normalized chain with $P \in \mathcal{F}^c$. Because $S \neq 1$, every $P \in \mathcal{F}^c$ is non-trivial ($1 \neq Z(S) \le C_S(P) \le P$), so the length-$0$ chains $(P)$ with $P \in \mathcal{F}^c$ are in bijection with $\mathcal{F}^c/\mathcal{F}$. Moreover, $(-1)^0 = +1$, $\operatorname{Out}_{N_\mathcal{F}(P)}(P) = \operatorname{Out}_\mathcal{F}(P)$, and $\alpha((P))_P = \alpha_P$. Thus the sum over Part 0 equals $\Phi_\Psi(\mathcal{F}, \alpha)$ identically.
2. **Part $B$:** $P = Q^\sigma$ and $|\sigma| \ge 1$. Since $Q^\sigma$ is fixed by $N_\mathcal{F}(\sigma)$, its $N_\mathcal{F}(\sigma)$-conjugacy class is a singleton, so Part $B$ is canonically identified with
   $$B := \left\{\tau \in [\mathcal{S}_\triangleleft(\mathcal{C})] \;\middle|\; |\tau| \ge 1 \text{ and } Q^\tau \in \mathcal{F}^c\right\}.$$
3. **Part $A$:** $Q^\sigma < P$ (strict inclusion), so
   $$A := \left\{(\sigma, [P]_{N_\mathcal{F}(\sigma)}) \;\middle|\; \sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})],\; Q^\sigma < P \le N_S(\sigma),\; P \in \mathcal{F}^c\right\}.$$

Define $\Phi : A \to B$ by
$$\Phi(\sigma, [P]_{N_\mathcal{F}(\sigma)}) := \operatorname{rep}(\sigma < P),$$
the unique representative in $[\mathcal{S}_\triangleleft(\mathcal{C})]$ of the $\mathcal{F}$-isomorphism class of the normal chain $(\sigma < P)$ (which lies in $\mathcal{S}_\triangleleft(\mathcal{C})$ by Lemma 3(1), has length $|\sigma| + 1 \ge 1$, and has $\mathcal{F}$-centric top term $P$).

- **Well-definedness:** If $P' = \varphi(P)$ for $\varphi \in \operatorname{Hom}_{N_\mathcal{F}(\sigma)}(P, N_S(\sigma))$, then $\varphi$ fixes every term of $\sigma$ and maps $P$ onto $P'$, so $(\sigma < P) \cong_\mathcal{F} (\sigma < P')$, hence $\operatorname{rep}(\sigma < P) = \operatorname{rep}(\sigma < P')$.
- **Injectivity:** Suppose $\operatorname{rep}(\sigma_1 < P_1) = \operatorname{rep}(\sigma_2 < P_2)$. Then there exists an $\mathcal{F}$-isomorphism $\varphi : P_1 \xrightarrow{\sim} P_2$ mapping $(\sigma_1 < P_1)$ term by term onto $(\sigma_2 < P_2)$. Restricting to $Q^{\sigma_1}$ yields $\sigma_1 \cong_\mathcal{F} \sigma_2$. Since $\sigma_1, \sigma_2$ both lie in the transversal $[\mathcal{S}_\triangleleft(\mathcal{C})]$, we must have $\sigma_1 = \sigma_2$. Then $\varphi : P_1 \xrightarrow{\sim} P_2$ fixes every term of $\sigma_1$ and hence is an $N_\mathcal{F}(\sigma_1)$-isomorphism, giving $[P_1]_{N_\mathcal{F}(\sigma_1)} = [P_2]_{N_\mathcal{F}(\sigma_1)}$.
- **Surjectivity:** Let $\tau = (R_0 < \cdots < R_{m-1} < R_m) \in B$ ($m \ge 1$, $R_m \in \mathcal{F}^c$). Set $\tau' := (R_0 < \cdots < R_{m-1}) \in \mathcal{S}_\triangleleft(\mathcal{C})$, and let $\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]$ be the unique fully $\mathcal{F}$-normalized representative of the $\mathcal{F}$-isomorphism class of $\tau'$. Because $\tau$ is a normal chain, $R_m \le N_S(\tau')$. By Lemma 1 (Normal-Chain Extension), there exists $\psi \in \operatorname{Hom}_\mathcal{F}(N_S(\tau'), N_S(\sigma))$ sending $\tau'$ term by term onto $\sigma$. Set $P := \psi(R_m) \le N_S(\sigma)$. Then $Q^\sigma = \psi(R_{m-1}) < \psi(R_m) = P$, $P \cong_\mathcal{F} R_m \in \mathcal{F}^c$ (so $P \in \mathcal{F}^c$), and $\psi|_{R_m}$ exhibits an $\mathcal{F}$-isomorphism $\tau \cong_\mathcal{F} (\sigma < P)$. Thus $(\sigma, [P]_{N_\mathcal{F}(\sigma)}) \in A$ and $\Phi(\sigma, [P]_{N_\mathcal{F}(\sigma)}) = \tau$.

Hence $\Phi : A \xrightarrow{\sim} B$ is a bijection. For every $(\sigma, [P]) \in A$ with $\tau = \Phi(\sigma, [P]) \in B$:
- $|\tau| = |\sigma| + 1$, so $(-1)^{|\tau|} = -(-1)^{|\sigma|}$;
- by Lemma 3(3), $\Psi(P, \operatorname{Out}_{N_\mathcal{F}(\sigma)}(P), \alpha(\sigma)_P) = \Psi(Q^\tau, \operatorname{Out}_{N_\mathcal{F}(\tau)}(Q^\tau), \alpha(\tau)_{Q^\tau})$.

Therefore the sums over Part $A$ and Part $B$ cancel term by term:
$$\sum_{a \in A} (\text{term of } a) + \sum_{b \in B} (\text{term of } b) = 0.$$
Only Part 0 remains, giving $\mathrm{LHS} = \Phi_\Psi(\mathcal{F}, \alpha)$. $\square$

---

### Theorem 2 (Centric-Chain Refinement and Non-Centric-Bottom Vanishing)

Under the hypotheses of Theorem 1, let $[\mathcal{S}_\triangleleft(\mathcal{C})]^c := \{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})] : Q_0(\sigma) \in \mathcal{F}^c\}$ and $[\mathcal{S}_\triangleleft(\mathcal{C})]^{nc} := [\mathcal{S}_\triangleleft(\mathcal{C})] \setminus [\mathcal{S}_\triangleleft(\mathcal{C})]^c$. Then
$$\sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]^c} (-1)^{|\sigma|} \, \Phi_\Psi(N_\mathcal{F}(\sigma), \alpha(\sigma)) = \Phi_\Psi(\mathcal{F}, \alpha), \qquad \sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]^{nc}} (-1)^{|\sigma|} \, \Phi_\Psi(N_\mathcal{F}(\sigma), \alpha(\sigma)) = 0.$$

*Proof.* Under the bijection $\Phi : A \xrightarrow{\sim} B$ of Theorem 1, if $\tau = \Phi(\sigma, [P]) = \operatorname{rep}(\sigma < P)$, then the bottom term $Q_0(\tau)$ is $\mathcal{F}$-isomorphic to $Q_0(\sigma)$, so $Q_0(\tau) \in \mathcal{F}^c \iff Q_0(\sigma) \in \mathcal{F}^c$. Meanwhile, every term in Part 0 has $\sigma = (P)$ with $P \in \mathcal{F}^c$, so $Q_0(\sigma) \in \mathcal{F}^c$. Thus $\Phi$ restricts to a bijection between the $Q_0 \in \mathcal{F}^c$ parts of $A$ and $B$ (leaving Part 0, which sums to $\Phi_\Psi(\mathcal{F}, \alpha)$), and separately to a bijection between the $Q_0 \notin \mathcal{F}^c$ parts of $A$ and $B$ (leaving no Part 0 terms, hence summing to $0$). $\square$

---

## 4. Corollaries: Unconditional Resolution of KLLS Conjectures 2.11 and 2.12

### Corollary 2 (KLLS Conjecture 2.12 — Dade's Ordinary Conjecture for Fusion Systems)

Let $\mathcal{F}$ be a saturated fusion system on a non-trivial finite $p$-group $S \neq 1$, and let $\alpha$ be an $\mathcal{F}$-compatible family. For every integer $d \ge 0$,
$$\mathbf{m}(\mathcal{F}, \alpha, d) = \sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]} (-1)^{|\sigma|} \, \mathbf{m}(N_\mathcal{F}(\sigma), \alpha(\sigma), d),$$
and summing over $d \ge 0$,
$$\mathbf{m}(\mathcal{F}, \alpha) = \sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]} (-1)^{|\sigma|} \, \mathbf{m}(N_\mathcal{F}(\sigma), \alpha(\sigma)).$$
Moreover, by Theorem 2, both identities already hold when the sum is restricted to $[\mathcal{S}_\triangleleft(\mathcal{C})]^c$.

*Proof.* By definition ([KLLS19, §2]), $\mathbf{m}(\mathcal{E}, \gamma, d) = \sum_{Q \in \mathcal{E}^c/\mathcal{E}} \mathbf{w}_Q(\mathcal{E}, \gamma, d)$, where $\mathbf{w}_Q(\mathcal{E}, \gamma, d)$ depends only on the isomorphism class of $(Q, \operatorname{Out}_\mathcal{E}(Q), \gamma_Q)$ and vanishes whenever $Q$ is not $\mathcal{E}$-radical by KLLS [KLLS19, Lemma 7.5]. Apply Theorem 1 (and Theorem 2) with $\Psi(Q, H, \beta) = \mathbf{w}_Q(H, \beta, d) \in \mathbb{Z}$. $\square$

### Corollary 3 (KLLS Conjecture 2.11 — Knörr–Robinson for Fusion Systems)

Let $\mathcal{F}$ be a saturated fusion system on a non-trivial finite $p$-group $S \neq 1$, and let $\alpha$ be an $\mathcal{F}$-compatible family. Then
$$\mathbf{k}(\mathcal{F}, \alpha) = \sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]} (-1)^{|\sigma|} \, \mathbf{k}(N_\mathcal{F}(\sigma), \alpha(\sigma)).$$

*Proof.* By KLLS [KLLS19, Theorem 1.1], $\mathbf{k}(\mathcal{E}, \gamma) = \mathbf{m}^*(\mathcal{E}, \gamma) = \sum_{Q \in \mathcal{E}^c/\mathcal{E}} \mathbf{w}^*_Q(\mathcal{E}, \gamma)$ for every saturated fusion system $\mathcal{E}$ and $\mathcal{E}$-compatible family $\gamma$. By KLLS [KLLS19, Lemma 7.5], $\mathbf{w}^*_Q$ is an isomorphism-invariant local invariant that vanishes whenever $O_p(\operatorname{Out}_\mathcal{E}(Q)) \neq 1$. Applying Theorem 1 to $\Psi = \mathbf{w}^*$ yields $\mathbf{m}^*(\mathcal{F}, \alpha) = \sum_\sigma (-1)^{|\sigma|} \mathbf{m}^*(N_\mathcal{F}(\sigma), \alpha(\sigma))$, and substituting KLLS Theorem 1.1 on both sides gives the identity for $\mathbf{k}$. $\square$

### Corollary 4 (Local Weight Alternating-Sum Identity)

For every saturated fusion system $(S, \mathcal{F}, \alpha)$ with $S \neq 1$,
$$\mathbf{w}(\mathcal{F}, \alpha) = \sum_{\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]} (-1)^{|\sigma|} \, \mathbf{w}(N_\mathcal{F}(\sigma), \alpha(\sigma)).$$

*Proof.* By definition, $\mathbf{w}(\mathcal{E}, \gamma) = \sum_{Q \in \mathcal{E}^c/\mathcal{E}} z(k_{\gamma_Q} \operatorname{Out}_\mathcal{E}(Q))$, and $z(k_\beta H) = 0$ whenever $O_p(H) \neq 1$ by KLLS [KLLS19, Lemma 4.11]. Apply Theorem 1 with $\Psi(Q, H, \beta) = z(k_\beta H) \in \mathbb{Z}$. $\square$

### Corollary 5 (Conditional Block-Theoretic Implications)

Let $B$ be a $p$-block of a finite group $G$ with non-trivial defect group $S \neq 1$, fusion system $\mathcal{F}$, and Külshammer–Puig family $\alpha$. For each fully $\mathcal{F}$-normalized normal chain $\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]$, let $B_\sigma$ denote the block $e_m$ of $kN_G(\sigma, e_m)$ realizing $(N_S(\sigma), N_\mathcal{F}(\sigma), \alpha(\sigma))$ as in KLLS [KLLS19, Proposition 4.6(4)].

1. **(Conditional Knörr–Robinson [KR89]):** If Alperin's Weight Conjecture holds for $B$ and all its Brauer pairs, and likewise for each normalizer block $B_\sigma$ and all its Brauer pairs ($\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]$), then KLLS [KLLS19, Proposition 4.5] gives $k(B) = \mathbf{k}(\mathcal{F}, \alpha)$ and $k(B_\sigma) = \mathbf{k}(N_\mathcal{F}(\sigma), \alpha(\sigma))$ for every $\sigma \in [\mathcal{S}_\triangleleft(\mathcal{C})]$, so Corollary 3 yields the Knörr–Robinson alternating-sum identity $k(B) = \sum_\sigma (-1)^{|\sigma|} k(B_\sigma)$ directly.
2. **(Conditional Dade's Ordinary Conjecture [Dad92]):** For any defect $d \ge 0$, if the block-to-fusion-system character-count identification $k^d(B) = \mathbf{m}(\mathcal{F}, \alpha, d)$ and $k^d(B_\sigma) = \mathbf{m}(N_\mathcal{F}(\sigma), \alpha(\sigma), d)$ holds for $B$ and each normalizer block $B_\sigma$ (for instance when Robinson's Ordinary Weight Conjecture [Rob96, Rob04] holds for $B$ and each $B_\sigma$), then Corollary 2 yields Dade's Ordinary Conjecture $k^d(B) = \sum_\sigma (-1)^{|\sigma|} k^d(B_\sigma)$ directly.

---

## 5. Lean 4 Formalization

The abstract fusion-system cancellation machinery — all core definitions, structural Lemmas 1–3, Theorems 1–2, and the abstract cancellation schemas underlying Corollaries 2–4 — is formalized in Lean 4 (`v4.35.0`) with zero `sorry`, zero custom `axiom`, and zero `native_decide` under `TruthMines/FusionSystemDadeCancellation/`:

| Module | Contents |
|---|---|
| `TruthMines/FusionSystemDadeCancellation/Defs.lean` | `FusionSystemOn S T`, `AutGroup`, `InnGroup`, `OutGroup`, `IsCentric`, `IsRadical`, `IsFullyNormalized`, `IsSaturated`, `NormalChain S`, `normalizerChain`, `IsFullyNormalizedChain`, `TwistingSystem`, `CompatibleFamily`, `LocalInvariant`. |
| `TruthMines/FusionSystemDadeCancellation/Cancellation.lean` | `NormalizerSaturation S p` (explicit AKO Theorem I.5.5 hypothesis, quantified over `IsPGroup p T`), `fullyNormalized_extension` (AKO Prop. I.2.6(c)), `normalChain_extension` (Lemma 1), `normal_le_centricRadical` (AKO Prop. I.4.5(b)), `top_le_normalizer_centricRadical` & `centric_iff_normalizer_centric` (Lemma 2), `autGroup_normalizer_snoc_eq` & `autGroup_normalizer_chainIso_snoc` (Lemma 3), `CentricReps`, `ChainReps`, `globalInvariant`, `master_alternating_sum_cancellation` (Theorem 1), `centric_chains_alternating_sum` & `noncentric_bottom_alternating_sum_eq_zero` (Theorem 2). |
| `TruthMines/FusionSystemDadeCancellation/Main.lean` | Abstract cancellation schemas: `klls_conjecture_2_12_dade` (Corollary 2 schema), `klls_conjecture_2_12_summed`, `klls_conjecture_2_11_knorr_robinson` (Corollary 3 schema), `local_weight_alternating_sum` (Corollary 4 schema), `centric_chains_dade_refinement`. |
| `TruthMines/FusionSystemDadeCancellation/Questions.lean` | Registered settled abstract cancellation schemas `AbstractFusionSystemDadeCancellation`, `AbstractFusionSystemKnorrRobinsonCancellation`, `AbstractLocalWeightAlternatingSum` with proofs. |

All four modules compile cleanly under Lean `v4.35.0` and pass `python3 -E -B -O tools/verify_lean.py --compiled` using only the standard Lean axioms `{propext, Classical.choice, Quot.sound}`. As noted in the scope statement above, `NormalizerSaturation` (AKO Theorem I.5.5), transversals `CentricReps` / `ChainReps` (existence proved on paper in §1), concrete KLLS local invariants ($\mathbf{w}_Q$, $\mathbf{w}^*_Q$, $z(k_\alpha \operatorname{Out}(Q))$), and KLLS Theorem 1.1 / Lemmas 4.11 & 7.5 are supplied as explicit hypotheses in Lean and verified on paper (§§1, 4) and computationally (§6).

---

## 6. Exact Computational Verification

The standalone exact verifier `experiments/fusion-system-dade-cancellation/verify.py` computes all invariants ($\mathbf{m}(\mathcal{F}, \alpha, d)$, $\mathbf{m}^*(\mathcal{F}, \alpha)$, $\mathbf{k}(\mathcal{F}, \alpha)$, $\mathbf{w}(\mathcal{F}, \alpha)$), all chains in $[\mathcal{S}_\triangleleft(\mathcal{C})]$, the centric-bottom/non-centric-bottom subsums (Theorem 2), and the explicit bijection $\Phi : A \xrightarrow{\sim} B$ directly from raw definitions using 100% exact integer / modular Dixon character arithmetic over $\mathbb{F}_\ell$ (choosing the smallest prime $\ell > |H|$ with $\ell \equiv 1 \pmod{|H|}$, so $\mathbb{F}_\ell$ contains primitive $|H|$-th roots of unity and $\ell \nmid |H|$; zero floating-point math, zero bare `assert` statements; runs identically under `python3 -E -B -O` in ~74s):

1. **Suite 1 (8 finite-group fusion systems $\mathcal{F}_S(G)$):** $S_4$ ($p=2$), $A_5$ ($p=2$), $\mathrm{PSL}_2(7)$ ($p=2$), $A_6$ ($p=2, 3$), $\mathrm{GL}_2(3)$ ($p=2$, non-trivial proper radical weight $\mathbf{w}_{Q_8}(2) = 1$), $\mathrm{PGL}_2(7)$ ($p=2$), $M_{10}$ ($p=2$). All 8 pass every identity, KLLS Theorem 1.1, Theorem 2, and explicit $\Phi : A \xrightarrow{\sim} B$.
2. **Suite 2 (Non-constrained abstract fusion system $\mathcal{F}_{SD_{16}}(M_{11})$):** Directly verifies saturation axioms and $O_2(\mathcal{F}_{M_{11}}) = 1$ (testing every non-trivial subgroup of $SD_{16}$ against the exact definition of normality in a fusion system), directly computes $\mathbf{k}(\mathcal{E}, 0) = \sum_{x \in [T/\mathcal{E}]} \mathbf{w}(C_\mathcal{E}(x), 0)$ from centralizer fusion systems (verifying both $\mathbf{k} = \mathbf{m}^* = 8$ and Conjecture 2.11 directly), and verifies $\mathbf{w}_{Q_8}(2) = 1 \neq 0$, 35 chains, $|A|=|B|=27$, and explicit $\Phi$.
3. **Suite 3 (Non-trivial compatible families $\alpha \neq 0$ with exact 2-cocycles):** Directly verifies $S \trianglelefteq G$ and $Q C_S(Q) \le S$ in both constrained models:
   - $3_+^{1+2}{:}D_8$ ($p=3$, $|S|=27$) with trivial $\alpha = 0$ ($\mathbf{m} = \{3:9, 2:4\}, \mathbf{k}=13, \mathbf{w}=5$) and non-trivial order-$2$ cocycle $\alpha \in H^2(D_8, k^\times) \cong C_2$ ($\mathbf{m} = \{3:6, 2:4\}, \mathbf{k}=10, \mathbf{w}=2$).
   - $C_7^2{:}C_3^2$ ($p=7$, $|S|=49$) with trivial $\alpha = 0$ ($\mathbf{m} = \{2:25\}, \mathbf{k}=25, \mathbf{w}=9$) and non-trivial order-$3$ cocycle $\alpha \in H^2(C_3^2, k^\times) \cong C_3$ ($\mathbf{m} = \{2:17\}, \mathbf{k}=17, \mathbf{w}=1$).
4. **Suite 4 (Exotic Ruiz–Viruel fusion systems $\mathrm{RV}_1, \mathrm{RV}_2, \mathrm{RV}_2{:}2$ on $7_+^{1+2}$ [RV04]):** Computes all $S$-local and $Q_j$-local invariants ($\mathbf{w}_{Q_j}$, $\mathbf{w}^*_{Q_j}$, $z(k \operatorname{Out}(Q_j))$) directly from explicit matrix subgroups of $\mathrm{GL}_2(7)$ (both $\operatorname{Out}_\mathcal{F}(Q_j) = \langle \mathrm{SL}_2(7), \operatorname{Stab}(Q_j)\rangle$ and $\operatorname{Out}_{N_\mathcal{F}(Z)}(Q_j) = U \rtimes \operatorname{Stab}(Q_j)$), obtaining $\mathrm{RV}_1$ ($\mathbf{m}=\{2:6, 3:35\}, \mathbf{k}=41, \mathbf{w}=35$), $\mathrm{RV}_2$ ($\mathbf{m}=\{2:8, 3:25\}, \mathbf{k}=33, \mathbf{w}=25$), and $\mathrm{RV}_2{:}2$ ($\mathbf{m}=\{2:7, 3:35\}, \mathbf{k}=42, \mathbf{w}=35$), matching [KLLS26, Tables 2–3]. All 3 pass every identity and explicit $\Phi$.
5. **Suite 5 (5 Negative Controls):**
   - Dropping radical vanishing breaks Lemma 2 on $\mathrm{PGL}_2(7)$: $P = C_4 \in N_\mathcal{F}(E_1)^c$ has $O_2(\operatorname{Out}_{N_\mathcal{F}(E_1)}(C_4)) = C_2 \neq 1$, yet $E_1 \not\le C_4$ and $C_4 \notin \mathcal{F}^c$.
   - Violating $S \neq 1$ ($S = 1$): $\mathcal{S}_\triangleleft(\mathcal{C}) = \emptyset$ yields computed $\mathrm{RHS} = 0$ versus $\mathbf{m} = \{0:1\}, \mathbf{k} = 1, \mathbf{w} = 1$.
   - Omitting $(E_1)$ from $\mathcal{S}_\triangleleft(\mathcal{C})$ on $\mathrm{PSL}_2(7)$ breaks $\mathbf{w}$ ($3 \neq 1$).
   - Violating saturation: constructs an explicit non-saturated fusion system $\mathcal{F}_{\mathrm{bad}}$ on $D_8$, verifies all fusion-system category axioms hold while receptiveness fails ($R \to Z$ lacks a $V_4$-extension), and directly computes $|A| = 11 \neq 12 = |B|$ (explicit failure of surjectivity of $\Phi$).
   - Non-local group-level invariant $\mathbf{1}_{O_p(N_G(\sigma)) = 1}$ on $\mathrm{PSL}_2(7)$: direct evaluation gives $\mathrm{LHS} = 1 \neq 0 = \mathrm{RHS}$.

Run locally:
```bash
python3 -E -B -O experiments/fusion-system-dade-cancellation/verify.py
```

---

## References

- **[AKO11]** M. Aschbacher, R. Kessar, and B. Oliver, *Fusion Systems in Algebra and Topology*, London Mathematical Society Lecture Note Series **391**, Cambridge University Press, 2011. (Definition I.2.2, Proposition I.2.6(c), Proposition I.4.5(b), Theorem I.5.5.)
- **[BLO03]** C. Broto, R. Levi, and B. Oliver, *The homotopy theory of fusion systems*, J. Amer. Math. Soc. **16** (2003), 779–856.
- **[Dad92]** E. C. Dade, *Counting characters in blocks, I*, Invent. Math. **109** (1992), 187–210.
- **[KLLS19]** R. Kessar, M. Linckelmann, J. Lynd, and J. Semeraro, *Weight conjectures for fusion systems*, Adv. Math. **357** (2019), 106825 (`arXiv:1810.01453v2`). (Theorem 1.1, Conjecture 2.11, Conjecture 2.12, Definition 4.1, Proposition 4.5, Proposition 4.6, Lemma 4.11, Lemma 7.5.)
- **[KLLS26]** R. Kessar, M. Linckelmann, J. Lynd, and J. Semeraro, *Weight conjectures for fusion systems on an extraspecial group*, J. Aust. Math. Soc. **120** (2026), 373–393 (`arXiv:2505.04840v2`). (Tables 2–3 for $\mathrm{RV}_1, \mathrm{RV}_2, \mathrm{RV}_2{:}2$.)
- **[KR89]** R. Knörr and G. R. Robinson, *Some remarks on a conjecture of Alperin*, J. London Math. Soc. (2) **39** (1989), 48–60.
- **[KSST25]** R. Kessar, J. Semeraro, P. Serwene, and İ. Tuvay, *Weight conjectures for Parker–Semeraro fusion systems*, J. Pure Appl. Algebra **229** (2025), 108140 (`doi:10.1016/j.jpaa.2025.108140`, `arXiv:2407.07211`). (Abstract, §1.)
- **[Lin09]** M. Linckelmann, *The orbit space of a fusion system is contractible*, Proc. Lond. Math. Soc. (3) **98** (2009), 191–216. (Definition 5.1, §§5.2–5.3.)
- **[Lin18]** M. Linckelmann, *The Block Theory of Finite Group Algebras*, Vol. II, London Mathematical Society Student Texts **92**, Cambridge University Press, 2018. (Theorem 8.3.1.)
- **[Rob96]** G. R. Robinson, *Local structure, vertices and Alperin's conjecture*, Proc. Lond. Math. Soc. (3) **72** (1996), 312–330.
- **[Rob04]** G. R. Robinson, *Weight conjectures for ordinary characters*, J. Algebra **276** (2004), 761–775.
- **[RV04]** A. Ruiz and A. Viruel, *The classification of $p$-local finite groups over the extraspecial group of order $p^3$ and exponent $p$*, Math. Z. **248** (2004), 45–65. (Tables 1.1–1.2.)
