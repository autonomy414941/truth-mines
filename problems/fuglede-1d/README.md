# One-Dimensional and Finite Cyclic Fuglede Conjecture

Status: open

## Target
Prove or refute Fuglede's spectral-set conjecture in dimension one: a bounded measurable set $\Omega \subset \mathbb{R}$ of positive Lebesgue measure is spectral if and only if it tiles $\mathbb{R}$ by translations (equivalently, by Dutkay–Lai 2014 and Fu–Song `arXiv:2607.19858`, prove or refute the spectral-to-tiling direction $S\text{-}T(\mathbb{Z}_N)$ for all finite cyclic groups $\mathbb{Z}_N$).

## Literature baseline (as of 2026-12-16)
- **Continuous-to-cyclic reduction (`S-T(R) <=> S-T(Z_N)` and `T-S(R) <=> T-S(Z_N)`):** Dutkay–Lai (2014) + Fu–Song (`arXiv:2607.19858`, Jul 2026).
- **Tiling-to-spectral (`T-S(Z_N)` for all $N$):** Coven–Meyerowitz `(T1)` + Łaba (2002) + unrestricted `(T2)` necessity for integer/cyclic tiles (`arXiv:2609.14026`, `arXiv:2609.22280`, Sep 2026).
- **Known `S-T(Z_N)` families:**
  - Square-free $N$: Tan–Zhang (`arXiv:2610.02218`, Sep 2026).
  - At most two distinct primes $N = p^a q^b$: Song–Wang (`arXiv:2611.38476`, Nov 2026).
  - At most one repeated prime $N = p^n m$ ($m$ square-free, $\gcd(p, m) = 1$), and $N = p^n q^a m$ under $p > \gcd(2, m) q^{a-1}$ (odd $q$) or $p > 2^a$ ($q = 2$, $p$ odd): Uyar (`doi:10.5281/zenodo.25109611`, `PALOMAR-2026-12-13-000046`, Dec 2026).
  - All three-prime orders $N = P^2 Q^2 R$ across all prime orderings (including $N = 180$): Long (`hexagon:2612.00680v1`, Dec 2026).
  - Smallest open cyclic orders: $N = 360 = 2^3 \cdot 3^2 \cdot 5$ (two repeated primes + square-free cofactor) and $N = 900 = 2^2 \cdot 3^2 \cdot 5^2$ (three repeated primes).

## Central gap
Excluding the mixed outer-cut state ($\dim \mathcal{D} > 0$ and $\dim \mathcal{K} > 0$ simultaneously) on $\mathbb{C}_{p^n} \times \mathbb{C}_b$ ($p$ odd, $\gcd(p, b) = 1$, $p \mid k$) over multi-prime cyclic $\mathbb{C}_b$.

## Established structure & numerical evidence
- **Equivalence to Outer-Cut Dichotomy (no middle cuts or level-reflection needed):** At the outer cut $(1, n)$ of $\mathbb{C}_{p^n} \times \mathbb{C}_b$ ($p$ odd, $\gcd(p, b) = 1$), the projections $\widetilde{P}(\beta) = \frac{1}{k} \Delta_\beta S(\beta) \Delta_\beta^*$ ($0 \le \beta < p^{n-1}$) are mutually orthogonal with sum $I_k$, splitting $\mathbb{C}^A = \mathcal{D} \oplus \mathcal{K}$ orthogonally where $\dim \mathcal{D} = p \sum_\beta d(\beta)$ and $\dim \mathcal{K} = \sum_{\beta, t, u} r_{t, u}(\beta)$, and mapping unitarily under $k^{-1/2} H^*$ onto $\widetilde{\mathcal{D}} \oplus \widetilde{\mathcal{K}} = \mathbb{C}^B$.
  - If $\mathcal{D} = \{0\}$ ($\forall \beta,\, d(\beta) = 0$), $(z \bmod p^{n-1}, x)$ at the dual outer cut $(n, 1)$ is an injective group homomorphism into $\mathbb{C}_{p^{n-1}} \times \mathbb{C}_b$ preserving spectrality of size $k$, lifting common complements by inverse image.
  - If $\mathcal{K} = \{0\}$ ($\forall \beta, t, u,\, r_{t, u}(\beta) = 0$), then $1 \in J_p(A)$, $n \in J_p(B)$, and $Q_0(\beta) = \dots = Q_{p-1}(\beta)$ for all $\beta$, reducing to $(k/p)$-point spectral pairs in $\mathbb{C}_{p^{n-1}} \times \mathbb{C}_b$ and lifting common complements via $p \cdot D_0$ (or top-digit-$0$ lift at $(n, 1)$).
  - Thus `S-T(Z_N)` (with common complements) for all $N \ge 1$ follows by strong induction on $N$ from the single dichotomy $\mathcal{D} = \{0\} \lor \mathcal{K} = \{0\}$ (`MIXED = 0`). Verified across $94{,}741$ spectral pairs in $\mathbb{Z}_{36}, \mathbb{Z}_{72}, \mathbb{Z}_{900}$ (`MIXED = 0` in $94{,}741 / 94{,}741$).
- **Weighted Cyclic Fourier Three-Eigenvalue Reformulation ($n = 1$):** Compressing duplicate $\mathbb{C}_b$-projections via $m_A, m_B : \mathbb{C}_b \to \{0, \dots, p\}$ ($\sum m_A = \sum m_B = k$), $\widehat{M}_{x, y} = \sqrt{m_A(x) m_B(y)}\,\zeta_b^{x y}$ satisfies $\operatorname{Spec}(\widehat{M} \widehat{M}^*) \subseteq \{0,\, k,\, p k\}$ with $\operatorname{mult}(p k) = d$ and $\operatorname{mult}(k) = R = k - p d$ ($p \mid R$ when $p \mid k$). Moreover, every $v \in V_{\beta, t, u}$ has $(H \widetilde{y})_{(z, x)} = \zeta_{p^n}^{z w_0} F(x)$ supported exclusively on $x \in \pi_b(A_u) \setminus \bigcup_{u' \ne u} \pi_b(A_{u'})$.
- **Mod-$p$ cyclotomic fiber constraint:** Whenever $y_1 \ne y_2 \in \pi_b(B)$ has $\operatorname{ord}_b(y_1 - y_2) = e > 1$, reduction modulo $(1 - \zeta_{p^n})$ gives $\Phi_e(X) \mid M_{\pi_b(A)}(X)$ in $\mathbb{F}_p[X]$. In particular, on a minimal counterexample with $p \mid k$, $\pi_b(B) - \pi_b(B)$ must omit at least one divisor order $e_B \mid b$ ($e_B > 1$), and $\pi_b(A) - \pi_b(A)$ must omit at least one $e_A \mid b$ ($e_A > 1$) (immediately yielding a 10-line absorption-free proof of $p \mid m_A(x)$ when $b = q^a$).
- **All-level kernel-splitting identity:** $\frac{|A_{\alpha_u}|\,|B_{\beta_t}|}{k} = \frac{d(\alpha, \beta)}{p} + r_{t, u}(\alpha, \beta)$ at every complementary cut $i + j = n + 1$; $100{,}000+$ spectral pairs and $245{,}178$ unmatched erasures verified with zero counterexamples.

## Ruled out
- **Pure cyclotomic-ring / block-matrix elimination of $b < p c$ when $p \mid k$:** Explicit $12$-point spectral pair in $\mathbb{C}_3 \times (\mathbb{Z}_4)^6$ from $BH(4, 6)$ over $\mathbb{Z}[i]$ achieving `MIXED` state $(|A_0|, |A_1|, |A_2|) = (8, 2, 2)$, $(|B_0|, |B_1|, |B_2|) = (4, 4, 4)$, $d = 2$, $r_{t, 0} = 2$ ($R = 6$).
- **Positive-definite weak-tiling LP relaxation (`1_A * f = 1`, $f \ge 0, \widehat{f} \ge 0$):** Ruled out by the $60$-element cyclic lonely PD-tile in $\mathbb{Z}_{1800}$ (`Pullagurla` `zenodo.24881465`; `Fan–Kiss` `arXiv:2612.15147`; formalized in `TruthMines.FugledeLonelyPdTiles`), which PD-tiles $\mathbb{Z}_{1800}$ without tiling or being spectral. Booleanity of $B$ is essential.
- **Local single-block cyclic row-Gram exclusion of $r_{t, u} > 0$:** $222$-element set in $\mathbb{Z}_{1729}$ with $3$ orthogonal characters achieving row-Gram $222 I_3$.
- **Unmatched-digit compression prior to reflection & direct multi-prime Song–Wang Lemma 2.2:** Blocked by $J_p(A)=J_p(B)=\{2\}$ at $n=2, v=1$ and $\mathbb{Z}_{15}$ cross-order partition.

## Next
Rule out the `MIXED` outer-cut state ($d > 0$ and $R = k - p d > 0$ with $p \mid R$, where $\pi_b(A) - \pi_b(A)$ and $\pi_b(B) - \pi_b(B)$ must omit divisor orders $e_A, e_B \mid b$) for the three-eigenvalue weighted cyclic Fourier submatrix $\widehat{M}$ on multi-prime cyclic $\mathbb{C}_b$ using full spectral unitarity and Booleanity of $(A, B)$.

## Branch / PR
None (exploratory analysis only).
