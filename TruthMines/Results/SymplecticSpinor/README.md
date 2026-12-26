# Zero exclusion for symmetric powers and Maaß adjoints against symplectic spinor lifts

[Statement](Statement.lean) of `Claim.symplecticSpinor` and `Claim.adjointSpinor`.

For two real reciprocal-pair traces $s_1, s_2$ of a degree-four unitary symplectic
parameter, write the standard (spinor) trace $x = s_1 + s_2$, its square
$Q = (s_1 + s_2)^2$, and the reduced degree-five exterior-square trace
$w = 1 + s_1 s_2$ from $\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$.

1. **`Claim.symplecticSpinor` (all symmetric powers $m \ge 1$ up to the sharp
   complementary-series threshold $M < 1 + \sqrt{2}$, and $M \le 1 + \sqrt{2}$ for
   $m \ge 2$):**
   Assume $|s_1|, |s_2| \le M$ while the degree-two trace $a$ is an arbitrary
   unbounded real sequence, and $z^2 \le P_m(a) Q$ with $P_m(a) = V_m(a)^2$.
   For every $m \ge 1$ and $0 \le M < 1 + \sqrt{2}$ (and also at $M = 1 + \sqrt{2}$
   whenever $m \ge 2$), the pole-cleared function representing $z$ has no real
   zero on $[-16^{-(2D+12)}/L, 0]$, where $D = 6$ uniformly for all $m \ge 2$ and
   $D = \lceil 16 / (4 - (\max(M,2) - \max(M,2)^{-1})^2) \rceil$ for $m = 1$.

2. **`Claim.adjointSpinor` (diagonal-free Maaß adjoint convolution using only
   $U_1, U_2$):**
   Assume $|s_1|, |s_2| \le 2$, $|\lambda| \le 1$, and arbitrary unbounded real $a$.
   Using only $\zeta_F$ (pole $1$) and the eight pole-free companions for
   $U_1, U_2, \lambda x, \lambda U_2 x, w, w U_1, w U_2$ together with the target
   $z_1 = \lambda U_1 x$, the function representing $z_1$ has no real zero on
   $[-10^{-14}/L, 0]$ without requiring higher symmetric powers or the diagonal
   companion $Q$.

## Number-theoretic realization and exact delta over prior art

In `TruthMines.Results.SymmetricTensor`, Thorner ([IMRN 2025](https://arxiv.org/abs/2404.06482v2)),
Thorner–Zhao ([arXiv:2601.04189v1](https://arxiv.org/abs/2601.04189v1), Proposition 1.1 and Theorem 1.3),
and Zhao ([arXiv:2508.06423v3](https://arxiv.org/abs/2508.06423v3)), every self-dual Rankin–Selberg
product without an exceptional zero has both factors constructed from $\mathrm{GL}_2$
symmetric powers or $\mathrm{GL}_2 \times \mathrm{GL}_2$ tensor transfers, where the
local trace ratio is at most $2$ (`(2 - A) Q ≤ 4`) and the $a^4$ multiplier
suffices. A genuine cuspidal symplectic representation $\Sigma$ on $\mathrm{GL}_4(\mathbb{A}_F)$
(such as the spinor transfer of a non-CAP holomorphic genus-two Siegel modular
cusp form $F$ on $\mathrm{GSp}_4$, for which $\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$
by Kim, *J. Amer. Math. Soc.* 16 (2003), Theorem 5.3.1, and $|s_i| \le 2$ holds
at every unramified prime power by Weissauer, *Lecture Notes in Math.* 1968 (2009))
attains the sharp envelope
$$
\Big(\frac{M^2 - 1}{2} - w\Big) Q \le \frac{M^2 - 1}{2}\Big(M - \frac{1}{M}\Big)^2 .
$$
Even at the tempered boundary $M = 2$, the ratio is $(2 - 1/2)^2 = 9/4 = 2.25$,
which strictly exceeds the maximum ratio $95/43 \approx 2.2093$ reachable by an
$a^4$ multiplier at $m = 1$.

* **All symmetric powers against genus-two Siegel spinor transfers (`Claim.symplecticSpinor`):**
  For a non-CM regular algebraic Hilbert cusp form $\pi$ over a totally real field
  $F$ (Newton–Thorne, *Invent. Math.* 225 (2021)) and any cuspidal symplectic
  $\Sigma$ on $\mathrm{GL}_4(\mathbb{A}_F)$ whose reduced exterior square $W_5$
  contains no even symmetric power $\mathrm{Sym}^{2k}\pi \otimes \omega_\pi^{-k}$
  (automatic whenever $W_5$ is cuspidal and $\Sigma$ is not a quadratic twist of
  $\mathrm{Sym}^3\pi$), this excludes Landau–Siegel zeros for
  $L(s, \mathrm{Sym}^m(\pi) \times (\Sigma \otimes \chi))$ uniformly for all $m \ge 1$
  (including $m = 1$, Furusawa's degree-eight $\mathrm{GL}_2 \times \mathrm{GSp}_4$
  spinor $L$-function) across all $M < 1 + \sqrt{2}$ (and up to $M \le 1 + \sqrt{2}$
  for $m \ge 2$).
* **Sharpness of $M_* = 1 + \sqrt{2}$ at $m = 1$:**
  At $M = 1 + \sqrt{2}$ ($r + r^{-1} = 1 + \sqrt{2}, \; 2\cos\phi = 1 - \sqrt{2}$),
  the unitary complementary-series parameter
  $B_* = \mathrm{diag}(r, r^{-1}, e^{i\phi}, e^{-i\phi}) \in \mathrm{Sp}_4(\mathbb{C})$
  satisfies $x = 2$ and $w = 0$ simultaneously (while satisfies Kim–Sarnak
  $r \le Nv^{7/64}$ for all $Nv \ge 331$), killing all $W_5$-companions while
  matching $a = -2, \; P_1(-2) = 4 = Q, \; z = -4$. For $m \ge 2$,
  $P_m(\pm 2) = (m + 1)^2 \ge 9 > 4 = Q$ breaks this coincidence and allows fixed
  $D = 6$ to cross $M = 1 + \sqrt{2}$.
* **General $\mathrm{GL}_2$ Maaß cusp forms over arbitrary number fields (`Claim.adjointSpinor`):**
  For any non-polyhedral cuspidal representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_F)$
  over an arbitrary number field $F$ (including non-algebraic Maaß cusp forms
  without Ramanujan or Newton–Thorne) and any tempered cuspidal symplectic $\Sigma$
  on $\mathrm{GL}_4(\mathbb{A}_F)$ with $W_5$ containing neither $\mathrm{Ad}(\pi)$
  nor $\mathrm{Sym}^4\pi \otimes \omega_\pi^{-2}$, the bilinear factorization
  $$
  0 \le (3 + 2 \lambda x + w)(13 + 21 U_1(a) + 9 U_2(a))
      = (3 + 2 \lambda x + w)(3 a^2 - 1)^2
  $$
  yields weight $42$ on $z_1 = \lambda U_1(a) x$ against sole pole weight $39$ on
  $\zeta_F$, eliminating exceptional zeros of the degree-twelve convolution
  $L(s, \mathrm{Ad}(\pi) \times (\Sigma \otimes \chi))$ using only Gelbart–Jacquet
  $\mathrm{Sym}^2$ and Kim $\mathrm{Sym}^4$.
