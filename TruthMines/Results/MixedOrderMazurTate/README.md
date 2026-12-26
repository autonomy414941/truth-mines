# Mixed-order Fourier coefficients of Mazur–Tate elements

Let $\phi$ be an integral weight-two modular symbol of level $N$, an eigenvector
for the good Hecke operators at a finite set $S$ of primes. Write $a_i$ for
these eigenvalues. Use the symbol from infinity to $x/m$. At $m=\prod_{i\in S}i$
consider the primitive Fourier coefficient
\[
 F_S=\sum_{x\in(\mathbf Z/m)^\times}\phi(\{\infty,x/m\})
                \prod_{i\in S}\chi_i(x).
\]
Here each $\chi_i$ is a nontrivial local character of $p$-power order, for
odd $p$, with values in a common cyclotomic integer ring at $p$. Use
$\pi=\zeta_{p^a}-1$ for the largest order $p^a$, and $v(\pi)=1$.
Suppose $a_i\equiv 2\bmod p$ at each prime. Put
\[
 w_i=v(\chi_i(g_i)-1),\qquad
 k_i=\min_{j\in S-\{i\}}v(\chi_j(i)-1),\qquad
 d_i=\min(w_i,2k_i),\qquad A=\{i:w_i<2k_i\}
\]
for generators $g_i$ of the local unit groups. One can cap infinite $k_i$
at any integer larger than $w_i$. The weights $w_i$ are powers of $p$,
so ties are impossible. In particular $v(p)>w_i$. Set $D=\sum_i d_i$.

**Leading term.** In the residue field,
\[
 \frac{F_S}{\pi^D}\equiv
 \delta_A\prod_{i\in A}\frac{\chi_i(g_i)-1}{\pi^{w_i}}
 \prod_{i\in S-A}
   \frac{a_i-X_i-X_i^{-1}}{\pi^{2k_i}},
 \qquad X_i=\prod_{j\in S-\{i\}}\chi_j(i).
\]
Here $\delta_A$ is the modular symbol moment **at the smaller conductor**
$\prod_{i\in A}i$ with weight $\prod_{i\in A}\log_{g_i}(x)$, the Kurihara
number in the elliptic plus-symbol specialization. Thus $v(F_S)=D$ exactly
when this moment is nonzero modulo $\pi$ and the minimal cross evaluations
do not cancel at any discarded prime. Indeed the corresponding Euler
residue is $-((X_i-1)/\pi^{k_i})^2$. This criterion allows arbitrarily many
primes and arbitrarily many local orders, including interactions among
discarded components. It does not give the next term when this residue is zero.

## Exact scope of the verification

[Statement.lean](Statement.lean) states the undivided congruence modulo
$\pi^{D+1}$ over **any commutative ring**, using Core's actual
[theta elements](../../Core/NumberTheory/EllipticArithmetic/LFunction/MazurTateElements.lean)
and Hecke operator. It takes lower bounds for the cross precisions
and functions $L_i$ with $\chi_i-1=\pi^{w_i}L_i$. The retained moment has
weights $L_i$. In the specialization above,
$L_i(g_i^b)\equiv b(\chi_i(g_i)-1)/\pi^{w_i}\pmod{\pi}$ by the geometric sum.
The formula over the ring is the single Lean claim. Cyclotomic valuations,
the interpretation via periods and Birch interpolation, and the numerical
example below are explanations of the application, outside that claim.

[Projection.lean](Projection.lean) expands the product of character
differences. Each term with surviving set $U$ is projected down by
the [good-prime norm law](../../Core/NumberTheory/EllipticArithmetic/LFunction/MazurTateConductorNorms.lean),
so its Euler factors are evaluated on $U$, not on the full set.
[Inversion.lean](Inversion.lean) inverts this triangular system to one
extra digit. For a discarded component of largest weight, toggling it
preserves every other discarded Euler multiplier to the required precision.
The proposed leading terms therefore cancel in pairs in the mixed
difference. [Solution.lean](Solution.lean) proves this precision gain from
the reciprocal symmetry of the Euler factor and assembles the congruence.

## Comparison and application

[Kriz–Nordentoft, *Horizontal p-adic L-functions*, Proposition 2.22 and
Corollary 5.16](https://arxiv.org/abs/2310.20678) use an indivisible mixed
derivative to bound a minimum over characters and identify such a derivative
from a Kurihara number. Here the character is fixed, the local orders can
differ, and the formula determines which lower-conductor derivative survives
and the extra Euler multipliers. The coefficient of the product of all
variables can vanish even when the displayed leading term is nonzero.
For the arithmetic meaning of these moments see
[Kim, Theorems 1.8 and 3.11](https://arxiv.org/abs/2203.12159).
The claim does not identify an absolute BSD leading coefficient.

For example, a direct modular-symbol check on the rank-two curve
$y^2+y=x^3+x^2-2x$ (389a1) uses $p=5$ and primes $(251,751,41)$,
with traces $(22,-38,-3)$. Send the least positive primitive roots
to $(\zeta_{25},\zeta_{25},\zeta_5)$ with $\zeta_5=\zeta_{25}^5$.
The weights are $(1,1,5)$, and the indices of 41 at the first two primes
are $(4,0)$ modulo 5. Thus $A=\{251,751\}$ and $D=4$.
In the normalization of the positive symbol returned by PARI's
`msfromell(E,1)`, the two-prime moment is 2 modulo 5 and the three-prime
moment is 0. A separate sum over the full conductor gives initial term
$3\pi^4$, agreeing with $-2\cdot4^2$ modulo 5.

More generally keep the first two components and adjoin **any** finite set
of distinct further good primes $q\equiv1\bmod5$ with $a_q\equiv2\bmod5$
and $\chi_{251}(q)\chi_{751}(q)$ of order 25. Every choice of order-five
characters there gives exact valuation $2+2\#\{q\}$, regardless of their
mutual residue symbols. The extra primes exist by Chebotarev, for example
using the Frobenius class of 41 in the compositum of the 5-division field
and the two character fields. Under the standard Birch formula this gives
nonvanishing of all these twisted central values.
