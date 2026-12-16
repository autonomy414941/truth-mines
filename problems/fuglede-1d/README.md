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
  - All three-prime orders $N = P^2 Q^2 R$ across all three prime orderings ($P < Q < R$, $P < R < Q$, $R < P < Q$, odd or even, including $N = 180$): Long (`hexagon:2612.00680v1`, Dec 2026; also closes partial 4-factor divisor branches `D03`/`pq^2r` in $\mathbb{Z}_{p^2 q^2 r^2}$).
  - Smallest open cyclic orders: $N = 360 = 2^3 \cdot 3^2 \cdot 5$ (two repeated primes + square-free cofactor) and $N = 900 = 2^2 \cdot 3^2 \cdot 5^2$ (three repeated primes).

## Central gap
Eliminating Uyar's operator-norm condition $b < p c$ ($N = p^n b$, $\gcd(p, b) = 1$, $k = p^v c$, $p \nmid c$) in level reflection $i \in J_p(A) \iff n + 1 - i \in J_p(B)$ and matched-digit equality $Q_0 = \dots = Q_{p-1}$ when $p \mid k$ over multi-prime cyclic $\mathbb{C}_b$.

## Established structure & numerical evidence
- **All-level kernel-splitting algebra on $\mathbb{C}_{p^n} \times \mathbb{C}_b$ ($p$ odd, $\gcd(p, b) = 1$, any $i + j = n + 1$):** For every prefix pair $(\alpha \bmod p^{i-1},\, \beta \bmod p^{j-1})$, $Q_t = W_t W_t^* = D_t + E(\alpha, \beta)$ ($0 \le t < p$) satisfies $Q_t^2 = k Q_t$, $S = \sum_t D_t$ satisfies $S^2 = k S$ and $E S = S E = k E$, and $D_t E + E D_t = \frac{2k}{p} E$. Consequently $\operatorname{Spec}(D_{t, u}) \subseteq \{0, k/p, k\}$ with common $(k/p)$-multiplicity $d(\alpha, \beta)$ independent of $u, t$ and $k$-multiplicity $r_{t, u}(\alpha, \beta) \in \mathbb{Z}_{\ge 0}$, giving at every complementary cut
  $$\frac{|A_{\alpha_u}|\,|B_{\beta_t}|}{k} = \frac{d(\alpha, \beta)}{p} + r_{t, u}(\alpha, \beta).$$
  In particular: (i) matched-digit equality $Q_0 = \dots = Q_{p-1}$ is equivalent to $r_{t, u}(\alpha, \beta) = 0$ for all $t, u$; (ii) direct unmatched-digit erasure $(e_{i-1}(z), e_{j-1}(w))$ is injective and preserves spectrality of size $k$ in $\mathbb{C}_{p^{n-1}} \times \mathbb{C}_b$ if and only if $E(\alpha, \beta) = 0$ ($d(\alpha, \beta) = 0$) for all $(\alpha, \beta)$; and (iii) any empty child $A_{\alpha_u} = \emptyset$ or $B_{\beta_t} = \emptyset$ forces $d(\alpha, \beta) = 0$ immediately (though both sides can have all $p$ children nonempty with $d = 0$, e.g. $k = 105$ in $\mathbb{C}_9 \times \mathbb{C}_{25} \times \mathbb{C}_{49}$ with child counts `[63, 21, 21]` and `[25, 5, 5]`).
- **Extensive finite verification (zero counterexamples):** $100{,}000+$ spectral pairs across $\mathbb{Z}_{30} \dots \mathbb{Z}_{180}$, $500$ Szabó twisted pairs in $\mathbb{Z}_{900}$, and $245{,}178$ unmatched-digit erasures all satisfied reflection, matched-digit equality, unmatched $E = 0$, and Uyar's universal digit-product complement.

## Ruled out
- **Pure cyclotomic-ring / block-matrix elimination of $b < p c$ when $p \mid k$:** Explicit $12$-point spectral pair in $\mathbb{C}_3 \times (\mathbb{Z}_4)^6$ from $BH(4, 6)$ with $(|A_0|, |A_1|, |A_2|) = (8, 2, 2)$, $(|B_0|, |B_1|, |B_2|) = (4, 4, 4)$, $J_3(A) = \emptyset$, $J_3(B) = \{1\}$, $d = 2$, $r_{t, 0} = 2$.
- **Local single-block cyclic row-Gram exclusion of $r_{t, u} > 0$ when $p \mid k$ and $\gcd(p, b) = 1$:** In cyclic $\mathbb{Z}_{1729} \cong \mathbb{Z}_7 \times \mathbb{Z}_{13} \times \mathbb{Z}_{19}$ ($\gcd(3, 1729) = 1$), the $222$-element subset $M = ((\mathbb{Z}_7 \setminus \{0\}) \times \{0\} \times \{0\}) \sqcup (\{0\} \times (\mathbb{Z}_{13} \setminus \{0\}) \times (\mathbb{Z}_{19} \setminus \{0\}))$ has $3 \mid |M| = 222$ and admits three pairwise orthogonal characters $(0,0,0), (1,1,1), (2,2,2)$ achieving row-Gram eigenvalue $k = 222$ ($222 I_3$). Any proof excluding $r_{t, u} > 0$ on cyclic $\mathbb{C}_b$ must use full $k \times k$ spectral unitarity of $(A, B)$.
- **Unmatched-digit compression prior to proving reflection:** Uyar's unconditional valuation bound $|I \cap [1, h]| + |J \cap [1, n-h]| \le v_p(k)$ ($0 \le h \le n$) permits $J_p(A) = J_p(B) = \{2\}$ at $n = 2, v_p(k) = 1$, leaving zero unmatched levels $(i, 3 - i)$ (and collapsing when $d = 0$ to the $n = 1$ one-sided obstruction $J_p = \{1\}$ vs $\emptyset$).
- **Direct multi-prime extension of Song–Wang (`arXiv:2611.38476`) Lemma 2.2:** On $\mathbb{Z}_{15} \cong \mathbb{Z}_3 \times \mathbb{Z}_5$, the partition $Y_1 = \{(0,0), (1,1)\}$, $Y_2 = \{(1,0), (0,1)\}$ has minimal containing coset $L = 15$ while all cross-differences have orders $3$ or $5$ (never $15$).

## Next
Prove level reflection $i \in J_p(A) \iff n + 1 - i \in J_p(B)$ (equivalently exclude the $n = 1$ one-sided state $1 \in J_p(B), 1 \notin J_p(A)$ with $d > 0$ and $r_{u_0} > 0$) using full spectral unitarity on cyclic $\mathbb{C}_b$ under strong induction on $N$.

## Branch / PR
None (exploratory analysis only).
