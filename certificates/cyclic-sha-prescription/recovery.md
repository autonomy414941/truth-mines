# Recovering twisted Selmer groups by Fourier coefficients in auxiliary primes

Let $E:y^2+y=x^3-7x+6$ (5077a1), of rank three. In this result $p=7$. We recover the **elementary divisors, including the free part**, for all finite Dirichlet characters $\chi$ of $7$-power order. The inputs are ordinary complex central values in families, in their algebraic modular-symbol normalization. At primes with no local 7-torsion there is a sharp uniform result using just **two separate one-prime expansions**.

## Definitions

Let $F_\chi$ be the cyclic field cut out by $\chi$. For $\chi\ne1$ let $B_\chi$ be the kernel of the norm on Weil restrictions of $E$ from $F_\chi$ to its subfield of index 7, both restrictions to $\mathbf Q$. Put $B_1=E$ and write
$$
 O=\mathbf Z_7[\chi],\qquad M_\chi=\mathrm{Sel}_{7^\infty}(B_\chi/\mathbf Q)^\vee,\qquad
 e=[\mathrm{Frac}(O):\mathbf Q_7].
$$
Use the action in [the determinant argument](presentation.md) §2. Take $\pi$ a uniformizer of $O$ and normalize $v(\pi)=1$, $v(0)=\infty$. Fix compatible complex and 7-adic evaluations of algebraic numbers.

Write $m=\mathrm{cond}(\chi)$. Each $q\ne 7$ dividing $m$ occurs to the first power, satisfies $q\equiv1\bmod7$ and is good since $7\nmid5076$. For good such primes write
$$
 d_q=\dim_{\mathbf F_7}E(\mathbf F_q)[7].
$$
Call $q$ **silent** if $d_q=0$. Only primes $q\ne7$, $q\equiv1\bmod7$ are considered as auxiliary primes.

For a nonempty finite set $U$ of silent primes away from $m$, let $7^n$ divide $q-1$ for each $q\in U$. Fix a primitive root at each $q$ and write $\ell_q(a)$ for the discrete logarithm reduced to $[0,7^n-1]$. Let $s(x)$ be the positive path sum of [base.md](base.md) from the [primitive integer vector](plus.txt). Set $L=m\prod_{q\in U}q$ and form
$$
 F_{\chi,U}(\mathbf X)
   =\sum_{a\in(\mathbf Z/L)^\times}s(a/L)\chi(a)
               \prod_{q\in U}(1+X_q)^{\ell_q(a)}.
                                                        \tag{1}
$$
These are Fourier data. Evaluating $1+X_q$ at $7^n$th roots gives the twists by those local characters. At the primitive conductor the value for $\eta$ is $u\tau(\eta)L(E,\bar\eta,1)/\Omega$ for a common rational 7-unit $u$, by the Gauss sum formula. Omitting a tame conductor prime $q$ in such an evaluation adds the factor $a_q-\eta(q)-\eta(q)^{-1}$ where $\eta$ is now the remaining character, by the Hecke relation. Fourier inversion at the roots recovers (1). One may equivalently sum the paths directly.

Define the weighted minimum
$$
 H_j(\chi,U;b)=
 \min_{|\nu|\le b}\Big(j|\nu|+v\big([\mathbf X^\nu]F_{\chi,U}\big)\Big)
 \qquad(j\ge1).
$$

## Theorem

**Two separate expansions.** For every $n\ge1$ there are infinitely many pairs of distinct silent primes $q,r$ supporting order $7^n$ such that, simultaneously for **every** $\chi$ supported at 7 and arbitrary silent primes different from $q,r$,
$$
 \boxed{\displaystyle
 \ell_O(M_\chi/\pi^j M_\chi)
   =\min\{H_j(\chi,\{q\};3),H_j(\chi,\{r\};3)\},\qquad
                  2j<en.} \tag{2}
$$
In particular one only needs the first four coefficients at each prime. Here are certified choices.

| $n$ | $q$ | $r$ | $j$ covered for a character of order 7 |
|--:|--:|--:|--:|
| 1 | 337 | 43 | 1 to 2 |
| 2 | 16073 | 491 | 1 to 5 |
| 3 | 63799 | 30871 | 1 to 8 |

The count of primes in (2) is optimal. For **each** single proposed silent prime $q$ and each allowed $n$, there is a character $\chi$ of order 7 supported on other silent primes for which
$$
           \ell_O(M_\chi/\pi^2 M_\chi)=4,\qquad
           H_2(\chi,\{q\};3)\ge5. \tag{3}
$$
This is sharpness for the displayed minimum formula with a fixed choice uniform in the twists. It does not preclude choosing one prime after learning a particular twist's lifting filtration.

**General support.** Fix any finite set $\Sigma$ of nonsilent good primes $q\equiv1\bmod7$. Put $b=3+\sum_{q\in\Sigma}d_q$, $t=\lceil b/2\rceil$. For every $n>\lfloor\log_7 b\rfloor$ there exist infinitely many sets $U$ of $t$ silent primes supporting order $7^n$, simultaneously valid for all $\chi$ away from $U$ with nonsilent tame support contained in $\Sigma$. The formula uses the joint expansion
$$
 \boxed{\displaystyle
 \ell_O(M_\chi/\pi^j M_\chi)=H_j(\chi,U;b)-c(\chi),\qquad
           (b-1)j<e(n-\lfloor\log_7 b\rfloor).}                 \tag{4}
$$
For each nonsilent $q\mid m$ let $\chi_q$ be its local Dirichlet factor, $g_q$ a generator of the units modulo $q$, $w_q=v(\chi_q(g_q)-1)$ and $k_q=v((\chi/\chi_q)(q)-1)$. Then
$$
  c(\chi)=\sum_{\substack{q\mid m,\ q\ne7\\ d_q=1}}\min(w_q,2k_q)
       +\sum_{\substack{q\mid m,\ q\ne7\\ d_q=2}}2\min(w_q,k_q).
$$
For any choice of $t$ auxiliary silent primes of this order, split at $7,5077$ and $\Sigma$ as in [the proof](forms.md), the right side of (4) is an **upper bound**. The same is true with no splitting requirement in (2), even using a single prime. Thus one can also use the minimum over all permitted choices. In particular the sets need not be fixed simultaneously at all precisions.

The successive differences of the recovered lengths, starting at length zero, count factors of exponent at least $j$, including free factors. Each difference bounds the rank over $O$ from above and the limit gives that rank. For an abelian $7$-extension the ranks over $O$ for representatives of the rational character orbits, weighted by their degrees $e$, sum to the Selmer corank by the norm-kernel isogeny decomposition. In particular this gives upper bounds for Mordell–Weil rank without a Sha hypothesis. A bounded precision alone need not distinguish a free factor from a long finite one.

## Context and proof

[Kurihara, Theorems 1.1.1 and 2.2.2](https://kurihara.math.keio.ac.jp/StrSelmer3.pdf) and [Kim, Theorem 1.8](https://arxiv.org/abs/2203.12159) relate the base structure to systems of modular symbols and the equivariant initial Fitting ideal to modified analytic elements. A determinant at a single character sees a product of factors. [Shaibat, Theorem 5 and Corollary 6](https://hexagonmath.org/pdf/2612.03059v1) uses one auxiliary prime for a *fixed* filtration on the base Selmer space. We use the Frobenius idea there, proving the version needed here with simultaneous local conditions. The quantifiers in (2) require controlling all the filtrations before knowing the twists. Even the number of their tame primes is unbounded. The obstruction (3) is to precisely this change of quantifiers.

The [rank-two calculation at 11](../relative-bsd-389/semisimple.md) uses anisotropy of a binary form to obtain a cyclotomic eigenbasis. A ternary form over the residue field necessarily has an isotropic vector. We give an optimal replacement with two separately evaluated tame directions and no semisimplicity hypothesis. The terms in (4) also handle ramification with local torsion, including the distinction between one and two invariant dimensions.

1. [The analytic determinant and the local correction](presentation.md) identifies (1) with the determinant of an integral Selmer presentation up to a unit and the stated factor.
2. [Uniform control of the lifting subspaces](forms.md) proves the minimum argument, the simultaneous Frobenius construction and existence in (2) and (4).
3. [The cubic and sharpness](cubic.md) proves the certified examples and (3) using a basis of symmetric forms identified **from the analytic cubic alone**.

The standard claim **two-primes** in [manifest.toml](manifest.toml) checks the finite data, including 101841208 unit paths. The cohomological and uniformity arguments are the written reductions below the headline. This is a statement about the ranks and elementary divisors at 7. No equality of higher complex and algebraic ranks is presumed.
