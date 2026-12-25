# A strict entropy gap for uniquely decodable binary adder codes

For every $h\ge3$ there is an explicit $\varepsilon_h>0$ such that
$h$ binary codebooks of length $n$ whose coordinatewise integer sums
are all distinct satisfy

$$
\ln\prod_{i=1}^h |C_i|
\le n \left(H(\operatorname{Bin}(h,1/2))-\varepsilon_h\right).
$$

All entropies here are in nats. The gap holds for every length and
unequal codebook sizes. [Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves `binary_adder_gap` via [Gap.lean](Gap.lean). Its quantifiers use independently
chosen message indices, one encoder per user, and injectivity of the
integer sum on the full product. No assumptions on the individual
rates or dependencies between coordinates are needed.

[Balogh, Nguyen, Östergård, White and Wigal, equation (1) and Table 1](https://arxiv.org/pdf/2312.11723#page=2)
give the Lindström–Liao entropy upper bound for the $h$-user problem.
The result here separates the zero-error sum rate from that bound at
every fixed $h\ge3$. The [two-user problem](../../AdderRate) has a different,
stronger numerical converse. The gap in this proof can become very small
as $h$ grows. The exact zero-error rates remain open.

## Two estimates for the same weighted count

Write $H=H(\operatorname{Bin}(h,1/2))$, $L=h\ln 2-H$ and
$q=2^{1-h}$. A **column** is the vector $x\in\{0,1\}^h$ of bits sent
in one coordinate. Let $g(x)$ be one when the column is constant and
zero otherwise. Write $G$ for the number of constant columns in a tuple
of messages and $D=G-nq$.

Complementing the words of any fixed set of users preserves unique
decoding. A collision would give an original collision by exchanging
the messages of just those users between the two tuples. We call such a
choice of users an orientation $s$. Under a uniform random orientation,
each column has probability $q$ of becoming constant.

Fix $\beta>0$, set $t=\ln(1+\beta)$ and let

$$
S=\sum_z e^{tD(z)},\qquad
d=\frac{1}{S}\sum_z e^{tD(z)}D(z)
$$

where $z$ ranges over the message product. By averaging over orientations
and using $e^u\ge 1+u$, some orientation gives $S\ge\prod_i|C_i|$.
We work in that orientation.

A score with exponential sum at most one on the possible integer outputs
can be used in any orientation by injectivity. More generally, if $F$
is a score on a finite space with weights $J$ of total mass $S$, then

$$
\ln S\le \ln\sum J e^F-\mathbb E_{J/S}F.
$$

This is the weighted log inequality from [Core/InformationTheory/ExponentialPacking.lean](../../Core/InformationTheory/ExponentialPacking.lean).

### First estimate, using the full set of orientations

Write $f(x)=\ln\binom h{|x|}-h\ln 2$ for the log binomial probability
of the output. We construct a law on orientations such that

$$
\mathbb E_s f(s\oplus x)=-H+\delta(g(x)-q),\qquad \delta>0.
$$

The law is common to all columns. Using an orientation whose total
expected score is at least this average and subtracting $tD$ from
the score gives [Plain.lean](Plain.lean),

$$
\ln S-nH\le -(\delta-t)d.
$$

To construct the law, take Walsh characters
$\chi_v(x)=(-1)^{v\cdot x}$. For nonzero even-weight $v$,
$c_v=-\mathbb E_{\rm unif} \chi_v f$ is strictly positive.
Indeed, expand the logarithm of the binomial coefficient into log
factorials. The two variable factorials have the same transform by
complementation. Summing over the selected bits takes an iterated
difference of log factorial, with operator $F(k)-F(k+1)$. Each
difference of order at least two is strictly positive. After the first
difference the function is $-\ln(k+1)$, and each iterated difference
of $\ln x$ is strictly increasing on $x>0$ by the explicit derivative
from [Difference.lean](Difference.lean). See [Spectrum.lean](Spectrum.lean).

Use the following density relative to uniform, then normalize it.

$$
1+2^{-h}\!\!\sum_{v\ne0,\ |v|\ {\rm even}}\frac{2(1-\chi_v(s))}{c_v}.
$$

Each term is nonnegative. Before normalization the centered expected
score is exactly $g(x)-q$, by character orthogonality.
Thus $\delta$ is the reciprocal of the mean density.
[Reweight.lean](Reweight.lean) proves this identity.

### A bound for independent inputs

Suppose the input words are independent under some law. Write $y_i$
for the mean of $(-1)^{x_i}$ in a given column and put $A=\sum_i y_i^2$.
In orientation $s$ use the log score

$$
f(s\oplus x) + u\sum_i (-1)^{s_i+x_i} - h u^2/2,
\qquad u=h^{-1}\sum_i(-1)^{s_i}y_i .
$$

Its exponential sums to at most one over the $h+1$ possible outputs
by $\cosh u\le e^{u^2/2}$. Its mean over the input and uniform
orientation is $-H+A/(2h)$ by orthogonality. See
[Quadratic.lean](Quadratic.lean).

By independence, $\mathbb E g=q F$ where
$F=(\prod_i(1+y_i)+\prod_i(1-y_i))/2$.
[Deficit.lean](Deficit.lean) proves $1-F\le cA$ with

| Users | $c$ |
| --- | --- |
| 3 | $1/2$ |
| 4 | $5/8$ |
| 5 | $3/4$ |
| at least 6 | $1$ |

For the general inequality use $F\ge\prod_i(1-y_i^2)\ge1-A$.
In the small cases the quadratic term in $F$ is at least $-A/2$.
The quartic term for four users is at least $-A^2/16$. For five users
some fourfold product is nonnegative since all five multiply to a
fourth power. The other four share a variable of absolute value $v$.
Their sum is at least $-v(A-v^2)^{3/2}/2\ge-3A^2/16$. Combine
with $F\ge0$. See [Quartic.lean](Quartic.lean).

Set $\lambda=1/(2hqc)$. The expected score is therefore at least
$-H+\lambda(q-\mathbb E g)$. Crucially,
$\Delta=\lambda(1-q)-L>0$. [Loss.lean](Loss.lean) proves this using
log bounds for $3\le h\le6$ and $L\le(h-1)\ln2$ thereafter.

### Second estimate, by marking the constant columns

Put $p=\beta/(1+\beta)$. Given a tuple, independently mark each constant
column with probability $p$ and record its common bit. With marks $m$,
the joint unnormalized weight is

$$
J(m,z)=e^{-tnq}\,\beta^{|m|}[z\text{ agrees with all marks}].
$$

Its marginal at $z$ is $e^{tD(z)}$. Conditional on a pattern of positive
mass, users are independent since each mark prescribes each user's
bit separately. Apply the preceding independent estimate to unmarked
columns, choosing one orientation for the pattern by averaging.
At each marked column the oriented sum is forced. Give this output the
score $-h\ln2$ and all other outputs weight zero.

The total conditional mean score is at least
$-nH-\lambda\mathbb E[D\mid m]+\Delta |m|$. An unmarked letter has
budget one, and summing the marked budgets over the two common bits
gives $2\beta e^{-h\ln2}=\beta q$. Thus the total weighted exponential
sum is at most $e^{-tnq}(1+\beta q)^n$.
Since $\mathbb E|m|=p(d+nq)$, [Joint.lean](Joint.lean) gives

$$
\ln S-nH\le (\lambda-p\Delta)d-nr,\qquad
r=\Delta p q-\ln(1+\beta q)+tq .
$$

Take $\beta=\min(\delta,\Delta)/2$. Then $\delta-t>0$,
$\lambda-p\Delta\ge0$ and $r\ge(\Delta-\beta)pq>0$ since
$p\le t\le\beta$. Eliminate $d$ between the two estimates to obtain

$$
\varepsilon_h=\frac{(\delta-t)r}{\delta-t+\lambda-p\Delta}>0.
$$
