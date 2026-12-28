# Zero exclusion for symmetric powers against quadratic Asai transfers

[Statement](Statement.lean) specifies the analytic trace system `AsaiSystem` and
the uniform exceptional-zero exclusion claim `Claim.asaiSymmetric` on the disk
`w = 200 (s - 1)`. **The Lean result is a theorem about analytic trace systems on
`w = 200 (s - 1)`, not a proof of GRH or a Lean construction of automorphic
representations.**

## Mathematical overview and comparison with prior art

Let $E / F$ be a quadratic extension of number fields and $\pi'$ a non-dihedral
tempered cuspidal automorphic representation of $\mathrm{GL}_2(\mathbb{A}_E)$
with $\pi'^\sigma \not\sim \pi'$ whose central character restricts on
$\mathbb{A}_F^\times$ to a square $\omega_{\pi'}|_{\mathbb{A}_F^\times} = \chi^2$.
By Ramakrishnan (*Duke Math. J.* 114 (2002), 235–298, Theorems A and D),
Krishnamurthy (*J. Reine Angew. Math.* 564 (2003), 161–222), and
Anandavardhanan–Rajan (*Math. Ann.* 348 (2010), 941–963), the twisted degree-four
Asai transfer $\Pi_4 = \mathrm{As}^+_{E/F}(\pi') \otimes \chi^{-1}$ is a
self-dual ($\widetilde{\Pi_4} \cong \Pi_4$, orthogonal of determinant
$\eta_{E/F}$) cuspidal automorphic representation of $\mathrm{GL}_4(\mathbb{A}_F)$.
Examples over totally real fields $F$ include:

1. arbitrary non-dihedral holomorphic Hilbert modular cusp forms $\pi'$ of
   weights $\ge 2$ over quadratic extensions $E / F$ with
   $\pi'^\sigma \not\sim \pi'$ and $\omega_{\pi'}|_{\mathbb{A}_F^\times} = \chi^2$
   (tempered at all unramified places by Blasius, *Ann. of Math.* 163 (2006));
2. parallel-weight-one Hilbert modular forms attached to totally odd icosahedral
   representations over totally real quadratic subfields $K_2 / F$ of
   $(1, 2)$-signature $S_5$-quintic extensions, where $\Pi_4$ realizes the
   four-dimensional orthogonal $S_5$-representation $\rho_4$ (Sasaki,
   *Invent. Math.* 215 (2019), 593–671, Theorem 2).

In [Thorner, IMRN 2025](https://arxiv.org/abs/2404.06482v2),
[Thorner–Zhao, arXiv:2601.04189v1](https://arxiv.org/abs/2601.04189v1),
[Wattanawanichkul, arXiv:2504.05606v3](https://arxiv.org/abs/2504.05606v3)
(Theorem 1.3, which allows one possible real simple Landau–Siegel zero),
[SymmetricTensor](../SymmetricTensor/README.md), and
[SymplecticSpinor](../SymplecticSpinor/README.md), self-dual degree-four
partners are either $\mathrm{GL}_2 \boxtimes \mathrm{GL}_2$ tensor products over
$F$ (`(2 - A) Q ≤ 4`), $\mathrm{GL}_2$ symmetric cubes, or $\mathrm{GSp}_4$
symplectic spinor transfers (`4 (3 - 2 w) Q ≤ 27`, $\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$).
Quadratic Asai transfers $\Pi_4$ fall outside all of these classes:

* **Exterior-square decomposition without extra non-isomorphism hypotheses:**
  $\Pi_4 \times \Pi_4 = \mathbf{1}_F \boxplus \Lambda^2(\Pi_4) \boxplus (\mathrm{As}^+_{E/F}(\mathrm{Ad}(\pi')) \otimes \mathbf{1})$,
  where the degree-nine summand has no known automorphy in general, while the
  degree-six exterior square $\Lambda^2(\Pi_4) \cong \mathrm{Ind}_E^F(\mathrm{Ad}(\pi'))$
  is unconditionally automorphic (Arthur–Clozel 1989; Gelbart–Jacquet 1978):
  either cuspidal of degree $6$ (when $\mathrm{Ad}(\pi')^\sigma \not\cong \mathrm{Ad}(\pi')$)
  or an isobaric sum $\Sigma_3 \boxplus (\Sigma_3 \otimes \eta_{E/F})$ of two
  cuspidal degree-$3$ representations. For any non-CM regular algebraic cuspidal
  representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_F)$ ($F$ totally real), let
  $\rho_k = \mathrm{Sym}^{2k}(\pi) \otimes \omega_\pi^{-k}$ (cuspidal of odd
  degree $2k + 1$ by [Newton–Thorne, Theorem A](https://arxiv.org/abs/2212.03595)).
  Then every mixed companion $L(s, \rho_k \times \Lambda^2(\Pi_4))$ ($0 \le k \le 4$,
  odd degrees $1, 3, 5, 7, 9$) is **unconditionally entire with no extra
  isobaric-exclusion assumption**: degrees $1, 5, 7, 9$ cannot match $6$ or $3$,
  and at $k = 1$ ($\deg \rho_1 = 3$) an isomorphism $\rho_1 \cong \Sigma_3 \otimes \eta_{E/F}^\varepsilon$
  would base-change to $\mathrm{Ad}(\mathrm{BC}_{E/F}(\pi)) \cong \mathrm{Ad}(\pi')$,
  forcing $\pi' \cong \mathrm{BC}_{E/F}(\pi) \otimes \psi$ (Ramakrishnan,
  *Ann. of Math.* 152 (2000)) and contradicting cuspidality of $\Pi_4$.
  Likewise, $L(s, \mathrm{Sym}^m(\pi) \times (\Pi_4 \otimes \xi))$ is
  **unconditionally entire for every $m \ge 1$ and unitary $\xi$**: unequal
  ranks handle $m \ne 3$, while at $m = 3$ an isomorphism
  $\Pi_4 \otimes \xi \cong \widetilde{\mathrm{Sym}^3(\pi)}$ would give a
  one-dimensional constituent inside $\Lambda^2(\Pi_4 \otimes \xi) = \mathrm{Ind}_E^F(\mathrm{Ad}(\pi')) \otimes \xi^2$,
  impossible since $\mathrm{Ind}_E^F(\mathrm{Ad}(\pi'))$ is cuspidal of degree
  $6$ or $3 \boxplus 3$.
* **Nontrivial `Gal(E/F)`-coset collapse at odd powers of inert primes:**
  At split primes $v = w_1 w_2$ of $E / F$ ($|b_1|, |b_2| \le 2$), $Q = (b_1 b_2)^2 \in [0, 16]$
  and $A = b_1^2 + b_2^2 - 2 \in [-2, 6]$. At inert primes $v$ ($w \mid v$),
  tensor induction has Frobenius eigenvalues $\pm\{\gamma, \gamma^{-1}, 1, -1\}$
  ($|\gamma| = 1$). For even exponents $k = 2r$, Frobenius lies in $W_{E_w}$ with
  $b_w = \gamma^k + \gamma^{-k} \in [-2, 2]$, yielding $Q = (b_w + 2)^2$ and
  $A = 2 b_w + 2$, which coincides with the diagonal split locus
  $b_1 = b_2 = \sqrt{b_w + 2} \in [0, 2]$. For **odd** exponents $k = 2r + 1$
  (`coset = true`), $1^k + (-1)^k = 0$, so $Q = (\gamma^k + \gamma^{-k})^2 = b_1^2 \in [0, 4]$
  while $A = 1^k + (-1)^k + \gamma^k + (-\gamma)^k + \gamma^{-k} + (-\gamma^{-1})^k = 0$.
  At $(Q, A) = (4, 0)$, `(2 - A) Q = 8 > 4` breaks `SymmetricTensor` and
  `4 (3 - 2 A) Q = 48 > 27` breaks `SymplecticSpinor`.

## Exact proof blueprint for `Solution.lean`

1. **All-coset linear Asai envelope (`Envelope.lean`):**
   For all `c : Bool` and `|b₁| ≤ 2`, `|b₂| ≤ 2`,
   `asaiSq coset b₁ b₂ j ≤ 2 * asaiExterior coset b₁ b₂ j + 4`:
   - `coset j = true`: `b₁² ≤ 2 * 0 + 4 = 4` from `|b₁| ≤ 2`.
   - `coset j = false`: `2 * (2 * (b₁² + b₂² - 2) + 4 - (b₁ * b₂)²) = b₁² * (4 - b₂²) + b₂² * (4 - b₁²) ≥ 0`.

2. **Linear Cauchy penalty inequality (`Envelope.lean`):**
   For `p, q, v ≥ 0`, `z² ≤ p q`, and `q ≤ 2 A + 4` (with `d := p + q + 2 z ≥ 0`):
   - `v * (p - 4) - 2 * v * A = v * (p - q) + v * (q - 2 * A - 4) ≤ v * (p - q)`.
   - If `p ≤ q`, `v * (p - q) ≤ 0 ≤ 65536 * d + v² * p / 65536`.
   - If `q < p`, `4 * p * d - (p - q)² = d² + 2 * (p - q) * d + 4 * (p * q - z²) ≥ 0`,
     hence `(65536 * d + v² * p / 65536)² - (v * (p - q))² = (65536 * d - v² * p / 65536)² + v² * (4 * p * d - (p - q)²) ≥ 0`,
     giving pointwise:
     $$0 \le 65536\,(P_m(a) + Q + 2 z) + 2\,v(a)\,A - v(a)\,(P_m(a) - 4) + \frac{v(a)^2 P_m(a)}{65536}.$$

3. **Positive-$U_k$ square multiplier $v(a) = (2 a^4 - 3 a^2)^2$ (`Window.lean`):**
   Choose $v(a) = (2 a^4 - 3 a^2)^2 \ge 0$ (`∀ a : ℝ, 0 ≤ v(a)`). Its exact
   Chebyshev-$U$ expansions have strictly positive integer coefficients:
   $$v(a) = 14 + 31\,U_1(a) + 29\,U_2(a) + 16\,U_3(a) + 4\,U_4(a)$$
   (sum $94$, requiring `A * U a k` **only** for $0 \le k \le 4$ without
   multiplying by $P_m(a)$!), and
   $$v(a)^2 = 2270 + 5796\,U_1 + 6964\,U_2 + 5887\,U_3 + 3753\,U_4 + 1808\,U_5 + 632\,U_6 + 144\,U_7 + 16\,U_8$$
   (sum $27270$; since $i + j \le 8 + m \le 2m + 14$ for all $m \ge 0$ and
   $i \le 8, j \le m$, `Upper14` gives $E(v^2 P_m) \le 27270 + 463590\,(m + 1)\,\varepsilon$,
   contributing constant $27270 / 65536 \approx 0.416107$).

4. **Quadruple-endpoint $30$-of-$36$ window for $m \ge 2$ (`Window.lean`):**
   In the six-character square $(\sum_{p=2}^7 U_{m+p}(a))^2 \ge 0$, for every
   $m \ge 2$ and every ordered pair $(p, q) \in \{2, \dots, 7\}^2$ with
   $d = |p - q| \le 3$, we have $d \le 3 \le m + 1$ and
   $m + 4 \le 2(m + \min(p, q)) + d \le 2m + 14$, so **30 of the 36 ordered
   pairs** ($6$ diagonal, $10$ with $d = 1$, $8$ with $d = 2$, $6$ with $d = 3$)
   simultaneously cover $\{m + 1, m + 2, m + 3, m + 4\}$, while the $6$ corner
   pairs ($|p - q| \in \{4, 5\}$) have $E(U_{m+p} U_{m+q}) \le 15\,(m + 1)\,\varepsilon$:
   $$0 \le 6 + 540\,(m + 1)\,\varepsilon + 30\,\bigl(E(U_{m+1}) + E(U_{m+2}) + E(U_{m+3}) + E(U_{m+4})\bigr)$$
   (penalty $6 / 30 = 1 / 5$ per unit weight).

5. **Exact remainder identities for $400\,P_m(a) - v(a)(P_m(a) - 4)$ (`Margin.lean`):**
   - For $m = 2$ (direct `simp [P, U, V]; ring`):
     $$400\,P_2 - v\,(P_2 - 4) = 382\,U_0 + 343\,U_1 + 317\,U_2 - 81\,(U_3 + U_4 + U_5 + U_6) + 24\,U_4 + 57\,U_5 + 77\,U_6,$$
     giving constant $65136 + 382 + 81 / 5 = 65536 - 9 / 5$ (net gain $+1.8$).
   - For $m = 3$ (direct `simp [P, U, V]; ring`):
     $$400\,P_3 - v\,(P_3 - 4) = 366\,U_0 + 294\,U_1 + 237\,U_2 + 225\,U_3 - 137\,(U_4 + U_5 + U_6 + U_7) + 64\,U_5 + 113\,U_6 + 133\,U_7,$$
     giving constant $65136 + 366 + 137 / 5 = 65536 - 33 / 5$ (net gain $+6.6$).
   - For all $m \ge 4$ (`m = n + 4`, iterating `SymmetricTensor.times_square` and
     `SymmetricTensor.next` once beyond `SymplecticSpinor.sixth_expansion_ge_two`
     to `a^8 * P (n + 4) a = 256 * P (n + 4) a - 186 - 74 * U a 1 - 18 * U a 2 - 2 * U a 3 - U a (n + 1) - 9 * U a (n + 2) - 37 * U a (n + 3) - 93 * U a (n + 4) + 93 * U a (n + 5) + 37 * U a (n + 6) + 9 * U a (n + 7) + U a (n + 8)`):
     $$\begin{aligned}
     400\,P_m - v\,(P_m - 4) &= 362\,U_0 + 270\,U_1 + 164\,U_2 + 72\,U_3 + 16\,U_4 \\
     &\quad + 4\,U_{m-3} + 24\,U_{m-2} + 73\,U_{m-1} + 153\,U_m \\
     &\quad - 153\,(U_{m+1} + U_{m+2} + U_{m+3} + U_{m+4}) + 80\,U_{m+2} + 129\,U_{m+3} + 149\,U_{m+4}.
     \end{aligned}$$
     Because $m \ge 4 \implies m - 3 \ge 1 \ne 0$, none of $U_{m-3}, \dots, U_m$
     hits $U_0$, giving constant $65136 + 362 + 153 / 5 = 65536 - 37 / 5$
     (net gain $+7.4$).

6. **Final contradiction at $u = 1 / (10^{11} L)$ (`Margin.lean`, `Solution.lean`):**
   With $(m + 1)\,\varepsilon = 10^{-9}$ on `Upper14`, $\varepsilon_0 = 10^{-9}$
   on the five fixed mixed companions ($E(2 v A) \le 188 \cdot 10^{-9}$),
   $E(Q) \le 1 + 10^{-9}$, and $E(z) \le -999999 / 1000000$ for
   $0 \le h \le 1 / (10^{18} L)$ via `SymmetricTensor.sample_zero`, the linear
   combination is bounded above across every $m \ge 2$ by
   $$-\frac{9}{5} + \frac{27270}{65536} + 65536\Bigl(\frac{2}{10^6} + 10^{-9}\Bigr) + \frac{78000}{10^9} = -\frac{41047985068173}{32768000000000} \approx -1.252685 < 0,$$
   contradicting $0 \le E(\cdots)$.

## Double sharpness (degree $m \ge 2$ and symmetric-power height at $m = 2$)

* **Failure at $m = 1$ across the infinite symmetric-power tower:** On
  $d\mu_{\mathrm{ST}}(a) = \frac{\sqrt{4 - a^2}}{2\pi}\,da$ ($a \in [-2, 2]$), set
  `coset ≡ true` ($A \equiv 0$, $t_{\mathrm{As}} = b_1 := -a \in [-2, 2]$, $Q = a^2$)
  and $z = a t_{\mathrm{As}} = -a^2$. Then $\mathbb{E}[1] = \mathbb{E}[Q] = 1$,
  $\mathbb{E}[V_k(a)] = 0$ ($\forall k \ge 1$), $\mathbb{E}[A \cdot V_k(a)] = 0$
  ($\forall k \ge 0$), $\mathbb{E}[V_k(a) t_{\mathrm{As}}] = 0$ ($\forall k \ne 1$),
  and $\mathbb{E}[z] = -1$.
* **Failure of $\mathrm{Sym}^{2k}$ for $k \le 5$ at $m = 2$ (explaining why
  Kim–Shahidi + Takeda do not suffice for $m = 2$):** On the five-point measure
  $$\mu_* = \frac{1}{3}\,\delta_{a=0} + \frac{1}{4}\bigl(\delta_{a=1} + \delta_{a=-1}\bigr) + \frac{1}{12}\bigl(\delta_{a=\sqrt{3}} + \delta_{a=-\sqrt{3}}\bigr)$$
  with `coset ≡ true` ($A \equiv 0$, $b_1(a) := -U_1(a) = 1 - a^2 \in \{-2, 0, 1\} \subset [-2, 2]$)
  and $z(a) = U_1(a) b_1(a) = -U_1(a)^2$, one has $\mathbb{E}_{\mu_*}[1] = \mathbb{E}_{\mu_*}[Q] = \mathbb{E}_{\mu_*}[1 + U_2 + U_4] = 1$,
  $\mathbb{E}_{\mu_*}[U_k] = 0$ for $1 \le k \le 4$, $\mathbb{E}_{\mu_*}[U_5] = -1 \le 0$,
  $\mathbb{E}_{\mu_*}[b_1] = \mathbb{E}_{\mu_*}[U_2 b_1] = \mathbb{E}_{\mu_*}[U_3 b_1] = 0$,
  and $\mathbb{E}_{\mu_*}[z] = -1$; the first positive violation occurs at
  $k = 6$ ($\mathbb{E}_{\mu_*}[U_6] = +1 > 0$, i.e., $\mathrm{Sym}^{12}\pi$).
