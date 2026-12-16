# One-Dimensional and Finite Cyclic Fuglede Conjecture

Status: open

## Target
Prove or refute Fuglede's spectral-set conjecture in dimension one: a bounded measurable set $\Omega \subset \mathbb{R}$ of positive Lebesgue measure is spectral if and only if it tiles $\mathbb{R}$ by translations (equivalently, by Dutkay–Lai 2014 and Fu–Song `arXiv:2607.19858`, prove or refute the spectral-to-tiling direction $S\text{-}T(\mathbb{Z}_N)$ for all finite cyclic groups $\mathbb{Z}_N$).

## Literature baseline (as of 2026-12-16)
- **Continuous-to-cyclic reduction (`S-T(R) <=> S-T(Z_N)` and `T-S(R) <=> T-S(Z_N)`):** Dutkay–Lai (2014) + Fu–Song (`arXiv:2607.19858`, Jul 2026, rationality of normalized 1D spectra).
- **Tiling-to-spectral (`T-S(Z_N)` for all $N$):** Coven–Meyerowitz `(T1)` + Łaba (2002) + unrestricted `(T2)` necessity for integer/cyclic tiles (`arXiv:2609.14026`, `arXiv:2609.22280`, Sep 2026).
- **Known `S-T(Z_N)` families:**
  - Square-free $N$: Tan–Zhang (`arXiv:2610.02218`, Sep 2026).
  - At most two distinct primes $N = p^a q^b$: Song–Wang (`arXiv:2611.38476`, Nov 2026).
  - At most one repeated prime $N = p^n m$ ($m$ square-free, $\gcd(p, m) = 1$), and $N = p^n q^a m$ under $p > \gcd(2, m) q^{a-1}$ (odd $q$) or $p > 2^a$ ($q = 2$, $p$ odd): Uyar (`doi:10.5281/zenodo.25109611`, `PALOMAR-2026-12-13-000046`, Dec 2026).
  - Smallest open cyclic order: $N = 180 = 2^2 \cdot 3^2 \cdot 5$ (and smallest open three-repeated-prime order: $N = 900 = 2^2 \cdot 3^2 \cdot 5^2$).

## Central gap
Eliminating Uyar's operator-norm condition $b < p c$ (where $N = p^n b$, $\gcd(p, b) = 1$, $|A| = |B| = k = p^v c$, $p \nmid c$) in `S-T(Z_N)` when $p \mid k$ ($v \ge 1$), without relying on Lam–Leung's two-prime vanishing-sum decomposition (which fails for three primes due to Schoenberg's 6-term minimal vanishing sum `[0, 1, 7, 13, 19, 20]` in $\mathbb{Z}_{30}$).

## Established structure & numerical evidence
- **Exact kernel-splitting algebra on $\mathbb{C}_p \times \mathbb{C}_b$ ($p$ odd, $\gcd(p, b) = 1$):** Writing the column-block character Grams as $Q_t = W_t W_t^* = D_t + E \in M_k(\mathbb{Z}[\zeta_b])$ ($0 \le t < p$) with $Q_t^2 = k Q_t$ and $\sum_t D_t = k I_k$, the matrix $Z = \operatorname{blockdiag}(E^2)$ has $\ker Z = \ker E$ and at most one nonzero eigenvalue $\frac{p-1}{p^2} k^2$ of common block multiplicity $d \ge 0$, while $W W^* = k I_k + p E$ has spectrum $\{0^{(p-1)d},\ (pk)^d,\ k^{k - pd}\}$. Writing $r_{t, u} = \dim \ker(k I - D_{t, u})$,
  $$|A_u| = d + \sum_{t'} r_{t', u}, \qquad |B_t| = d + \sum_{u'} r_{t, u'}, \qquad \frac{|A_u|\,|B_t|}{k} = \frac{d}{p} + r_{t, u}.$$
  In particular, when $p \mid k$, $R = \dim \ker E = k - p d$ satisfies $p \mid R$, and $\ker E = \{0\}$ simultaneously forces $|A_u| = |B_t| = k/p$ ($1 \in J_p(A) \cap J_p(B)$) and $Q_0 = \dots = Q_{p-1}$.
- **Complementary-cut orthogonal projection identity (`Lemma 5` setup at matched levels $i + j = n + 1$):** Even without $b < p c$ (and including $p = 2$), $\frac{1}{k} \Omega_t Q_t \Omega_t^*$ ($0 \le t < p$) are mutually orthogonal projections summing to the block-diagonal projection $\frac{1}{k} S$ ($S^2 = k S$), directly satisfying the `(3.2)` hypothesis of Song–Wang (`arXiv:2611.38476`, Section 3.2).
- **Extensive finite verification (zero counterexamples):** Audited $100{,}000+$ spectral pairs across $\mathbb{Z}_{30}, \mathbb{Z}_{36}, \mathbb{Z}_{48}, \mathbb{Z}_{72}, \mathbb{Z}_{96}, \mathbb{Z}_{180}$ (including $k = 5, 15$ where all odd primes violate $b < p c$ and 6,988 Schoenberg/mixed-cycle trials), and $\mathbb{Z}_{900}$ (500 Szabó non-subgroup spectral/dual pairs), plus $245{,}178$ direct unmatched-digit erasures $(e_{i-1}(z), e_{j-1}(w))$ ($i \notin J_p(A), n+1-i \notin J_p(B)$):
  1. $|J_p(A)| = |J_p(B)| = v_p(k)$, reflection $i \in J_p(A) \iff n+1-i \in J_p(B)$, matched-digit equality $Q_0 = \dots = Q_{p-1}$ ($\max \|D_t\|/k = 1/p$), and Uyar's explicit digit-product complement $\prod_{p^n \parallel N} C_{J_p(B)}$ held in $100\%$ of pairs.
  2. Direct unmatched-digit erasure preserved injectivity and spectrality in $245{,}178 / 245{,}178$ checks.

## Ruled out
- **Pure cyclotomic-ring / block-matrix / operator-norm elimination of $b < p c$ when $p \mid k$ (`verified explicit counterexample`):** Using the $6 \times 6$ circulant-core Butson–Hadamard matrix $BH(4, 6)$ over $\{\pm 1, \pm i\} \subset \mathbb{Z}[i] = \mathbb{Z}[\zeta_4]$ realized as a $6$-point spectral pair $(O, Y)$ in $(\mathbb{Z}_4)^5$, we constructed an explicit $12$-point spectral pair $(A, B)$ in $\mathbb{C}_3 \times (\mathbb{Z}_4)^6$ (which has exponent $4$, coprime to $p = 3$, and the exact same character-value ring $\mathbb{Z}[i]$ as cyclic $\mathbb{C}_4$) with $\mathbb{C}_3$-fiber sizes $(|A_0|, |A_1|, |A_2|) = (8, 2, 2)$, $J_3(A) = \emptyset$, $d = 2$, $r_{t, 0} = 2$ ($\dim \ker E = 6$), $Q_t^2 = 12 Q_t$ over $\mathbb{Z}[i]$, $\sum_{t=0}^2 D_t = 12 I_{12}$, and $Q_0 \ne Q_1 \ne Q_2$. Thus no argument operating solely on $Q_t = D_t + E \in M_k(\mathbb{Z}[\zeta_b])$ can prove $|J_p(A)| = v_p(k)$ or $Q_0 = \dots = Q_{p-1}$ once $p \mid k$ and $b > p c$; any proof must use the rank-1 subgroup structure of cyclic $\mathbb{C}_b$.
- **Naive proof of universal digit-complement $T(B) = \prod_q C_{J_q(B)}$ from `(T2)` on $D_B$ alone:** At composite orders $d$ (e.g. $N = 30$, $B' = \{0, 2, 3, 4, 6\}$, $D_{B'} = 5 \mathbb{Z}_{30}$, $d = 6$), $\Phi_6(X)$ can divide both $M_{B'}(X)$ and $M_{D_{B'}}(X)$ simultaneously in $\mathbb{Z}[X]$ (since $1 + (X - 1) Q(X)$ can vanish at $\zeta_6$). Common-complement existence for tiling spectra requires either Pedersen–Wang universal tiling (`2308.16277` Lemma 3.6) or direct digit-erasure transfer.

## Next
To close `S-T(Z_N)` beyond $b < p c$ (starting at $\mathbb{Z}_{p^a q^b m}$ such as $N = 180, 1080$ and three-repeated-prime $N = 900$), either:
1. Prove $\ker E = \{0\}$ (or denominator control $\mathcal{R}_v$ for `(3.2)` character projections) over multi-prime **cyclic** $\mathbb{C}_b$ ($\gcd(p, b) = 1$) without Lam–Leung two-prime cycle decomposition, or
2. Prove unmatched-digit erasure $(e_{i-1}(z), e_{j-1}(w))$ directly on cyclic groups so every prime factor $q^{n_q}$ compresses to $q^{v_q(k)}$ before matched-digit erasure (which automatically restores $\widetilde{b} \le 2 c < p c$ for every odd prime $p$).

## Branch / PR
None (exploratory analysis only).
