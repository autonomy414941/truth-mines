# Universality criteria for monomial square forms

A *monomial square form* in $n$ variables is a polynomial

$$
F(x_1,\dots,x_n) = \sum_{i=1}^k M_i(x_1,\dots,x_n)^2 \in \mathbb{Z}[x_1,\dots,x_n]
$$

where $M_1,\dots,M_k$ are $k\ge 1$ pairwise distinct nonconstant squarefree
monomials ($M_i = \prod_{j\in s_i} x_j$ for nonempty $s_i\subseteq \{1,\dots,n\}$);
equivalently, $F\ne 0$ has constant term $0$, every coefficient in $\{0,1\}$, and
every variable exponent in $\{0,2\}$. Such a form $F$ is *universal* if for every
positive integer $m\ge 1$ there exists $x\in\mathbb{Z}^n$ with $F(x)=m$.

By the Conway–Schneeberger 15-theorem
([J. H. Conway (2000)](https://doi.org/10.1090/conm/272/04393);
[M. Bhargava (2000)](https://doi.org/10.1090/conm/272/04394)), a single finite test
set $\{1,2,3,5,6,7,10,14,15\}$ decides universality across all classically integral
positive-definite quadratic forms in any number of variables and terms. In
[Stefan Maubach, *Universality of monomial square forms*, §6, Problem 9, p. 19
(2 November 2026, `arXiv:2611.03057v1`)](https://arxiv.org/abs/2611.03057),
Maubach asked whether a finite test set of positive integers also exists for
monomial square forms when the number of monomials is unbounded:

> *Problem 9.* Is there a finite set $S$ of positive integers such that a
> monomial square form, with any number of monomials, is universal if and only
> if it represents every element of $S$?

We resolve Problem 9 in the negative and prove that a finite universality
criterion set exists for a set $K\subseteq\mathbb{N}$ of allowed monomial counts
if and only if $K$ is finite, together with an unconditional exponential lower
bound on the largest element of any valid criterion set for fixed $k$.

## Main formalized results

| Result | File | Declaration |
|---|---|---|
| Negative resolution of Maubach's Problem 9 (`MvPolynomial` coefficient/exponent statement with zero custom definitions) | [UniversalityCriterion.lean](UniversalityCriterion.lean) | `no_finite_universality_criterion_set_mvPolynomial` |
| Negative resolution of Maubach's Problem 9 (`IsMonomialSquareForm` formulation) | [UniversalityCriterion.lean](UniversalityCriterion.lean) | `no_finite_universality_criterion_set`, `not_exists_universalityCriterionSet_all` |
| Logarithmic counterexample form ($k \le 2\lfloor\log_2(\max S + 2)\rfloor + 1$, natural density $0$, explicit missed bound $\le 4^{(k+1)(k+4)}$) | [UniversalityCriterion.lean](UniversalityCriterion.lean) | `exists_nonuniversal_monomialSquareForm_representing_finset` |
| Exact finite-vs-infinite dichotomy: a finite universality criterion set exists for $K\subseteq\mathbb{N}$ iff $K$ is finite | [UniversalityCriterion.lean](UniversalityCriterion.lean) | `universality_criterion_set_exists_iff_finite` |
| Unconditional fixed-$k$ criterion set across all variable counts $n$ | [UniversalityCriterion.lean](UniversalityCriterion.lean) | `isUniversalityCriterionSet_fixedKCriterionSet` |
| Exponential lower bound $\max(k+1,\, 2^{\lfloor k/2\rfloor+1}-1) \le \max S$ on every fixed-$k$ criterion set $S$ | [UniversalityCriterion.lean](UniversalityCriterion.lean) | `fixed_k_criterion_max_lower_bound` |
| Intrinsic polynomial characterization and one-shot fingerprint compression to $2^k$ variables (Maubach §1.1 and Lemma 2.2) | [Basic.lean](Basic.lean) | `exists_monomialSquareForm_iff_coeff_shape`, `exists_compressed_form_fin_2_pow` |
| Exponential initial coverage $[0, B_k]$ ($B_k \ge 2^{\lfloor k/2\rfloor+1}-2$) and dyadic density-$0$ bound ($\#([0,N]\cap H_k(\mathbb{Z}^k)) \le 2^L(L+1)^k$ for $N < 4^L$) | [PrefixChainBounds.lean](PrefixChainBounds.lean) | `represents_prefixSquareForm_of_le_coverBound`, `card_prefixValSet_le`, `tendsto_represented_density_prefixSquareForm` |

## Proof overview

### 1. Prefix-product forms and Horner interval stretching

For $k\ge 1$, [PrefixChainBounds.lean](PrefixChainBounds.lean) defines the
$k$-variable, $k$-monomial prefix-product square form

$$
H_k(X_0,\dots,X_{k-1}) = \sum_{i=0}^{k-1} \left(\prod_{j=0}^i X_j\right)^2
\in \mathbb{Z}[X_0,\dots,X_{k-1}].
$$

Because every variable enters only through squares, $H_k(\mathbb{Z}^k) = H_k(\mathbb{N}^k)$
(`represents_monomialSquareForm_iff_nat`). Factoring out $X_0^2$ yields the
Horner recursion (`sum_prefixSubset_sq_eq_prefixEval`)

$$
H_{k+1}(u_0,u_1,\dots,u_k) = u_0^2\big(1 + H_k(u_1,\dots,u_k)\big),
$$

while setting $u_k=0$ embeds $H_k(\mathbb{N}^k) \subseteq H_{k+1}(\mathbb{N}^{k+1})$
(`represents_prefixSquareForm_mono`).

Direct evaluation shows that $H_3$ covers $[0,6]$. Whenever $H_k$ covers $[0,B_k]$,
any integer $m\in [4, 4B_k+7]$ can be written as $m = 4q + r$ with
$q - 1 \in [0, B_k]$ and $r\in\{0,1,2,3\}$. Prepending $u_0=2$ maps $q-1$ to
$2^2(1 + (q-1)) = 4q \in H_{k+1}(\mathbb{N}^{k+1})$, and $r\le 3$ applications of
$v \mapsto 1^2(1+v) = v+1$ place $4q + r = m$ into $H_{k+4}(\mathbb{N}^{k+4})$.
Combining this with $[0,3]\subseteq H_3(\mathbb{N}^3)\subseteq H_{k+4}(\mathbb{N}^{k+4})$
shows that $H_k$ represents every integer in $[0, B_k]$ where $B_0=0$, $B_1=1$,
$B_2=2$, $B_3=6$, and $B_{k+4} = 4B_k + 7$, satisfying

$$
B_k \ge \max\big(k,\, 2^{\lfloor k/2\rfloor + 1} - 2\big)
$$

(`represents_prefixSquareForm_of_le_coverBound`, `le_prefixCoverBound`,
`pow2_le_prefixCoverBound_add_2`).

### 2. Dyadic divisor-product counting and natural density zero

Let $V_k(N) = [0,N]\cap H_k(\mathbb{Z}^k)$. By the same Horner identity, every
nonzero $m\in V_{k+1}(N)$ has the form $m = a^2(1+v)$ with $1\le a < B$ (whenever
$N < B^2$) and $v\in V_k(\lfloor N/a^2\rfloor)$. Taking $B = 2^L$ and partitioning
$a\in [1, 2^L)$ into the $L$ disjoint dyadic intervals $[2^j, 2^{j+1})$ for
$0\le j < L$, we have $\lfloor N/a^2\rfloor < 2^{2(L-j)}$ on the $j$-th interval,
which yields by induction on $k$ (`card_prefixValSet_le`)

$$
\#V_k(N) \le 2^L (L+1)^k \qquad \text{whenever } N < 4^L.
$$

Setting $L = \lfloor \frac{1}{2}\log_2 X\rfloor + 1$ shows that

$$
\frac{\#\big([1,X]\cap H_k(\mathbb{Z}^k)\big)}{X}
\le 8\,\frac{(L+1)^k}{2^{L+1}} \xrightarrow{X\to\infty} 0
$$

(`tendsto_represented_density_prefixSquareForm`), while squares $a^2$ give
$\#([1,X]\cap H_k(\mathbb{Z}^k)) \ge \lfloor\sqrt{X}\rfloor$ for $k\ge 1$
(`sqrt_le_card_represented_prefixSquareForm_Icc`). Evaluating the dyadic bound at
$L = (k+1)(k+4)$ gives $\#([1, 4^L-1]\cap H_k(\mathbb{Z}^k)) < 4^L - 1$ purely
arithmetically, producing a missed positive integer $m \le 4^{(k+1)(k+4)}$
(`exists_unrepresented_pos_prefixSquareForm`, `not_isUniversal_prefixSquareForm`).

Given any finite set $S\subset\mathbb{N}$ with $M = \max(S\cup\{0\})$, setting
$k = 2\lfloor\log_2(M+2)\rfloor + 1$ satisfies $M < 2^{\lfloor k/2\rfloor+1}-2 \le B_k$,
so $H_k$ represents all of $S$ while missing a positive integer and having natural
density $0$.

### 3. Fingerprint compression and the fixed-$k$ converse

In [Basic.lean](Basic.lean), `exists_compressed_form_fin_2_pow` formalizes
Lemma 2.2 of Maubach (`arXiv:2611.03057v1`): grouping variables $x_j$ of a
$k$-monomial square form $F = \sum_{i=1}^k (\prod_{j\in s_i} x_j)^2$ by their
incidence fingerprint $\{i\in\mathrm{Fin}\,k : j\in s_i\} \subseteq \mathrm{Fin}\,k$
produces a $k$-monomial square form $F'$ in $2^k$ variables representing the
exact same subset of $\mathbb{N}$ (multiplying variables within each fiber in one
direction, and assigning fiber minima with $1$ elsewhere in the reverse direction).

Because there are at most $2^{2^k}$ subset families in $\mathrm{Fin}(2^k)$, only
finitely many represented-value sets arise among all $k$-monomial square forms across
*all* variable counts $n\ge 0$. Selecting one missed positive integer from each
non-universal compressed form yields an unconditional finite criterion set
`fixedKCriterionSet k` for fixed $k$ (`isUniversalityCriterionSet_fixedKCriterionSet`),
and taking finite unions completes `universality_criterion_set_exists_iff_finite`.

## References

* Stefan Maubach, *Universality of monomial square forms*, arXiv preprint
  [`arXiv:2611.03057v1`](https://arxiv.org/abs/2611.03057), 2 November 2026.
* John H. Conway, *Universal quadratic forms and the fifteen theorem*, in
  *Quadratic Forms and Their Applications*, Contemporary Mathematics **272**,
  American Mathematical Society, 2000, pp. 23–26.
* Manjul Bhargava, *On the Conway–Schneeberger fifteen theorem*, in
  *Quadratic Forms and Their Applications*, Contemporary Mathematics **272**,
  American Mathematical Society, 2000, pp. 27–37.
