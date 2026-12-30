# Projected circuit lower bounds down to the diagonal alphabet

2026-12-30 · [How assignments are summed](aggregation.md) · [Price, entropy and errors](information.md) · [A limit of the full star sum](obstruction.md) · [Lean proofs of finite steps](../../TruthMines/Results/RepeatedSites/README.md) · [Reproducible checks](check.py)

Let $d$ be even and let $q\ge d$ be a prime power. The half-rate Nisan–Wigderson table has a nonzero entry at precisely the evaluations of polynomials of degree less than $d/2$ at $d$ distinct points of $\mathbb F_q$. Give those entries **any nonzero weights** in the computation field. There is no relation required between the computation field and $\mathbb F_q$.

**Projected lower bound.** For every growing even $d\le q$, a general arithmetic circuit matching these $q^d$ coefficients has superpolynomial size in $dq$, even in projected Zariski closure. In particular, when $q=d$ the bound here is

$$
\boxed{\qquad s\ \ge\ \exp\big(\Omega((\log d)^{5/4})\big).\qquad}
$$

We allow arbitrary other coefficients, any output and intermediate degrees, arbitrary depth and reuse, and free affine inputs. One-hot **values** have the same superpolynomial guarantee when the actual output degree is at most $d+o(d)$. At any fixed polynomial size exponent there is a constant fractional tolerance for extra degree, for the loss of hits in the exponent and for the logarithm of support inflation divided by $d$.

[Zhu and Ren, v2](https://arxiv.org/abs/2612.29936v2), abbreviated ZR, already obtain superpolynomial size for the full polynomial throughout this alphabet range by shortening, with a better quantitative estimate in some regimes. Their Theorem 1.2 for projected closure gives superpolynomial size for $(\log d)^{3/2}=o(\log q)$. Shortening a projected table by substituting constants can mix unwanted coefficients into the answer. The argument here keeps the original blocks. The external inputs are ZR's Euclidean prices, field transfer, network comparison, support entropy and Gaussian median estimate. The paper proof uses these as stated. The finite Lean proofs cover neither those external results nor the full lower bound.

## 1. The table models

Write $r=d/2$, $w=\log_2 q$, all unmarked logs in bits. For the general theorem, $q$ can be any integer at least two. Use variables $X_{i,a}$, $i\in[d]$ and $a\in[q]$. A size-$s$ circuit has at most $s$ binary $+,-,\times$ gates, with free affine forms as inputs. Take $s\ge1$. We consider three types of output table on $[q]^d$.

1. The coefficient of $\prod_i X_{i,x_i}$ in the output $P$, for each $x$. This is the **projected** model.
2. For an integer $h\ge0$, the table
   $$
   Y_h(P)(x)=
   \sum_{\substack{\alpha_i\ge1\\ \sum_i\alpha_i\le d+h}}
   \left[\prod_i X_{i,x_i}^{\alpha_i}\right]P.
   $$
   This includes the first case at $h=0$. For an output of degree at most $d+h$, this table is also the full mixed difference in the selected entries, evaluated between zero and one.
3. The **one-hot** values $P(e_{x_1},\ldots,e_{x_d})$ for an output of degree at most $d+h$. This is the same sum with $\alpha_i\ge0$, including absent positions. Nothing is required on other inputs.

Take the closure **after** passing to the indicated table, over the algebraic closure. In case 3 the output degree bound is imposed before taking this closure. Every size lower bound below holds for this border model, hence also without closure.

## 2. The information criterion

For a nonzero table let $X$ be uniform on its actual support. Average over all $r$-sets $A$ of positions and put

$$
D=r-\mathbb E_A I(X_A;X_{A^c})/w\ \ge0 .
$$

No field magnitudes enter. Define, for positive integer $b\le d$,

$$
\ell_b=\min\{64b,\log(1+2d/b)\},\qquad
L_b=1+\ell_b+\sqrt{\log(1+b)}.
$$

Let $B$ be the largest integer $b\in[1,d]$ satisfying

$$
 bL_b\le w,\qquad b\le (d/(h+1))^2,\qquad b(1+D)\le d.             \tag{1}
$$

Use $B=0$ for an empty set.

**Theorem A.** In each table model, as $B\to\infty$,

$$
\log_q s=\Omega(\sqrt B).
$$

In particular it suffices to use the simpler bound
$$
\log_q s=\Omega\!\left(\min\left\{w^{1/4},\frac d{h+1},
               \sqrt{\frac d{1+D}}\right\}\right)                 \tag{2}
$$
when the minimum grows. Indeed $L_b=O(b)$. The less simplified (1) gives the square-root exponent for $D=O(1)$, $h=O(\sqrt d)$ and $d\sqrt{\log d}=O(w)$.

For example, if $w\ge c\log d$ with fixed $c>0$, $h=o(d)$ and $D=o(d)$, then $s$ is superpolynomial in $dq$. The proof uses **mean** information. One bad half cut, or a large fiber in a half projection, need not matter. It would in general be false to replace the uniform law of the support by a convenient distribution on some of its entries. An all-ones table already demonstrates the problem.

## 3. Codes, missing words and spurious entries

Let $C$ have $q^r$ words with any $r$ coordinates determining a word. Every half projection is bijective. A table supported on any $M>0$ of these words has $D=\theta=\log_q(q^r/M)$. This applies to nonlinear codes as well. Even $E$ additional entries outside $C$ cost at most
$$
D\le\theta + d\frac{E}{M+E}+\log_q(1+E/M).
$$
Indeed each half entropy is at least $(M/(M+E))\log M$ by conditioning on membership, and the full entropy is $\log(M+E)$.

Now suppose $q\ge d$ is a prime power and $C$ is additive over its prime field, including the evaluation example above. Count hits $M=|\operatorname{supp}Y\cap C|$ and errors $E=|\operatorname{supp}Y\setminus C|$ in the **final table**, with
$$
R=1+E/M,\qquad M>0 .
$$

**Theorem B.** In all three models the following hold.

* If $\theta\le1$, take $B$ in (1) with $D=0$. As $B$ grows,
  $$
  \log_q(sR)=\Omega(\sqrt B).
  $$
* For each fixed $A>0$ there is $\delta_A>0$ such that for all sufficiently large $d$, uniformly for $q\ge d$,
  $$
  s\le(dq)^A,\quad 0\le h\le\delta_A d,\quad M\ge q^{r-\delta_A d}
  \quad\Longrightarrow\quad R\ge q^{\delta_A d}.                  \tag{3}
  $$

Thus a circuit of fixed polynomial size cannot even simultaneously retain a $q^{-\delta_A d}$ fraction of the words and avoid a $q^{\delta_A d}$ inflation in support. The earlier [single-code functional bound](../functional-screening/README.md) required a larger alphabet and had exponent $d/\sqrt{\log d}$ for this inflation. The [three-part comparison](../sparse-table-screening/README.md) still has the stronger leading constant in its large-alphabet regime.

## 4. What changes in the argument

A direct sum over all partitions pays for very many essentially different terms. [The obstruction](obstruction.md) shows that for $q\le d^{O(1)}$ a full family of balanced stars cannot give superpolynomial size by ZR's comparison (32), even with arbitrary separate placements, all the indicated secret shares, and the exponential sum in place of a maximum.

Instead, give many output indices the **same** location. Cut the tree of nonempty multiplications into pieces with at most $b$ letters. Move each piece toward the colours it sees. With gate labels fixed, assignments of positions to slots have a product weight. Sum them locally by specifying subsets of positions and their letters on links to the colour sites. The receiving tables reject overlaps. The number of ways to describe the sizes of these packets uses $O(d)$ bits before dealing with repeated powers. The information on the links costs at most $O(1+\ell_b)$ extra bits per letter. Dependence of different terms on the same gates is preserved in this regrouping. We then relax the resulting vertex tables to arbitrary tables for the field transfer.

The [finite comparison](information.md) works for arbitrary supports because randomizing the assignment of positions to the repeated sites incurs only the **mean** half-cut information deficit. Additive codes allow a further low-cost filter before comparison. In the exact evaluator example the growth of $w$ can be as slow as $\log d$.

**Scope.** These are unconditional arithmetic arguments based on the cited preprints. They leave open a uniform $q^{\Omega(\sqrt d)}$ bound when $q=d$. For Boolean computation [low-cost parity tests](../functional-screening/compiler.md) implement the relevant one-hot values in small size with high formal degree. The degree assumption in model 3 is essential. None of these statements separates NP from P/poly, supplies a Boolean natural property, or establishes a relativizing or algebrizing separation. The obstruction concerns precisely a pricing step in a specified proof method.
