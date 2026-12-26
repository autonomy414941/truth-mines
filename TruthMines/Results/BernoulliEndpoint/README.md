# A dimension-free bound for the number of subset sums

Let $w_1,\ldots,w_n$ be any elements of an abelian group. Write $N$
for the number of distinct subset sums and $\rho$ for the largest
fraction of the $2^n$ subsets giving the same sum. Then

$$
N\rho^{512}\le 1.
$$

In particular, a fiber of density at least $\exp(-\varepsilon n)$
forces $N\le\exp(512\varepsilon n)$. The dependence on $\varepsilon$
in the exponent was $O(\sqrt\varepsilon)$ in
[Jain, Sah and Sawhney](https://arxiv.org/abs/2101.07726) and
$O(\varepsilon\log(1/\varepsilon))$ in
[Li, Theorem 1.5 and Remark 1.6](https://arxiv.org/abs/2609.01529).
Li's bound has better constants in many regimes. The conjecture of
Madiman, recorded as Li's Conjecture 1.1 for real weights, asks for
the sharp exponent **2**. This remains open.
[Schubr, edition 8](https://doi.org/10.5281/zenodo.25217662)
reports the sharp inequality in special cases including at most four
distinct nonzero absolute weights.

The result follows from a single inequality for arbitrary independent
summands $X_j$ of finite support in any abelian group. Suppose each
positive atom of each summand is at least $\delta$, with
$0<\delta\le 1/2$. For $S=\sum_j X_j$,

$$
H_0(S)=\log|\operatorname{supp} S|
\le \frac{256}{\delta} H_\infty(S),
\qquad H_\infty(S)=-\log\max_t\Pr(S=t).
$$

This covers biased bits and uniform $q$-ary variables with arbitrary
weights as in Li's Section 4. In the latter case take $\delta=1/q$
for $q\ge 2$. Merging coincident values can only increase the atom
bound. Dependence of order $1/\delta$ is necessary even for one bit
of bias $\delta$. The [positive-order comparison](../FiniteSums)
has a constant growing as the order goes to zero.

In the Lean namespace **TruthMines.Results.BernoulliEndpoint**,
[support_minEntropy](Finite.lean) is the general statement. It uses
the exact finite mass functions **Law** and repeated independent
convolution **Law.roll**. The theorem [endpoint](Endpoint.lean)
specializes to fair bits and clears denominators. It bounds the
cardinality of the image of the powerset times the 512th power of
the size of **any** fiber by $(2^n)^{512}$.

## Fourier reduction

It suffices to work in a finite group. The finitely generated subgroup
containing the supports is a product of a free part and a finite part.
Reduce the free coordinates modulo a sufficiently large number so that
all possible sums stay distinct, then use the double dual embedding.
See [Reduction](Reduction.lean).

Write $G$ for the dual group, $U$ for its uniform law, and $\chi_a(x)$
for evaluation at $a$ of a character $x\in G$. For a summand of law
$q$, let $F_q(x)=\sum_a q(a)\chi_a(x)$ and set

$$
V_q(x)=\frac{1-|F_q(x)|^2}{2}
=\frac14\mathbb E_{a,b\sim q}|\chi_{b-a}(x)-1|^2
$$

using independent draws. By Fourier inversion and $|F_q|\le e^{-V_q}$,
the largest atom of $S$ is at most $\mathbb E_U e^{-V}$ for
$V=\sum_j V_{q_j}$. Take $p$ proportional to $e^{-V}$ on $G$. Then

$$
L+\mathbb E_p V\le H_\infty(S),
\qquad L=\log |G|-H(p),
$$

where $H$ is Shannon entropy. See [Spectrum](Spectrum.lean) and
[Tilt](Tilt.lean).

For each summand choose a reference $a$ minimizing
$\mathbb E_{b\sim q}\mathbb E_p|\chi_{b-a}-1|^2$. Its minimum is at most
$4\mathbb E_p V_q$. Include one character $\chi_{b-a}$ for each $b$
in the support of $q$. All possible sums, up to a common translation,
now occur among the subset sums of these characters (written as
products). For the resulting list $\chi_i$,

$$
\sum_i \mathbb E_p|\chi_i-1|^2 \le (4/\delta)\mathbb E_p V.
$$

See [Spanning](Spanning.lean). It therefore suffices to bound the number
$M$ of distinct products, for **any** probability $p$ on $G$, by

$$
\log M\le 512L+64\sum_i b_i,\qquad
b_i\ge\mathbb E_p\eta_i^2,\quad \eta_i(x)=|\chi_i(x)-1|.
\tag{1}
$$

We work with $b_i>0$ and remove the slack at the end.

## Counting distinct products

Choose one subset $A$ for each distinct product $\chi_A$. Expand
$1=\chi_A\prod_{i\in A}(1+(\overline{\chi_i}-1))$ and sum over these
representatives. Group terms by the subset $T$ of factors where the
second term was selected. Cauchy–Schwarz with weights
$c_T=\prod_{i\in T}32b_i$ gives

$$
M^2 e^{-d(x)} \le \sum_T c_T\left|\sum_{A\supseteq T}\chi_A(x)\right|^2,
\qquad d(x)=\sum_i\frac{\eta_i(x)^2}{32b_i}.
$$

Indeed the other Cauchy–Schwarz factor is at most $e^{d(x)}$.
Orthogonality bounds the uniform mean of each squared norm on the
right by $M$. Hence

$$
\log M\le 32\sum_i b_i - \log\mathbb E_U e^{-d}.
\tag{2}
$$

See [Orthogonal](Orthogonal.lean), [Cauchy](Cauchy.lean) and
[Representatives](Representatives.lean).

## Controlling the exponential average

Say a function $d$ has price at most $R$ if some random label $a$ and
penalties $f(a,x)$ satisfy

$$
d(x-y)\le f(a,x)+f(a,y),\qquad
\mathbb E_{x\sim p}[-\log\mathbb E_a e^{-f(a,x)}]\le R.
$$

Prices add as upper bounds for sums by taking independent labels.
For each fixed label, averaging the first inequality after negative
exponentiation over two independent uniform points gives
$(\mathbb E_U e^{-f(a,x)})^2\le\mathbb E_U e^{-d}$.
Average the square-root bound over labels and use the Gibbs variational
inequality with $p$ to get

$$
-\log\mathbb E_U e^{-d}\le 2(L+R).
\tag{3}
$$

See [Price](Price.lean) and [Uniform](Uniform.lean). We will show that
$d$ in (2) has price at most $255L+16\sum_i b_i$.

### Noisy observations

Let $u$ be the law of $mX+Y$ for independent $X\sim p,Y\sim q$.
For any collection of directions with nonnegative weights $\lambda_i$,
the price of $\sum_i\lambda_i{\bf1}_{D\eta_i(m x)>2}$ is at most

$$
5(H(u)-H(q)) + 10\sum_i\lambda_i (D^2\mathbb E_q\eta_i^2)^3.
\tag{4}
$$

Use a label of five independent observations from $u$. For input $x$,
charge $\lambda_i$ for each triple of observations $a_j$ all having
$D\eta_i(a_j-mx)>1$. If $D\eta_i(m(x-y))>2$, every observation is
bad for at least one of $x,y$. One input therefore pays for a triple.

In the logarithm change measure to five independent observations of
$mx+Y$ with $x$ fixed. Jensen's inequality bounds the price by the
expected penalties plus the mean relative entropy of the conditional
law against the label law. The latter is $5(H(u)-H(q))$. The ten
triples, independence and Markov's inequality give the remaining term.
See [Channel](Channel.lean), [Five](Five.lean) and
[Readings](Readings.lean).

### Paying for all scales at once

For $b_i>1/16$, the contribution to $d$ is at most $32b_i$, so charge
each point $16b_i$. For smaller $b_i$, assign a scale $D=D_j=2^{2^j}$
with $16D^{-16}\le b_i\le16D^{-8}$. Test the phases at multipliers
$m=D^r$ for $0\le r\le16$.

If the first failure $D\eta_i(D^r x)>2$ is at $r>0$, then
$D^r\eta_i(x)\le4$. To see this, on doubling the argument the error
changes from $a$ to $a'=a\sqrt{4-a^2}$. When both are at most one,
$a'/(1-a'/2)\ge 2a/(1-a/2)$. Between two successive passed tests
every intermediate doubling has error at most one by the triangle
inequality, since its multiplier relative to the first is at most
$D/2$. Apply the ratio inequality through the last passed test.
If all tests pass, $D^{17}\eta_i(x)\le4$, hence $\eta_i(x)\le b_i$.
See [Unwrap](Unwrap.lean).

Take $F_0=4$, $F_r=16$ for $r>0$. Thus the $i$th term of $d$ is at
most $b_i$ plus the sum of the failure indicators weighted by
$\lambda_i=F_r/(32b_i D^{2r})$. For each fixed $r$, process each of
the three residue classes of $j$ modulo three in increasing order.
Start with noise law $q=p$. At scale $D$ apply (4) simultaneously to
all directions at that scale and replace $q$ by the output law $u$.
The next scale in the sequence is $D^8$. The entropy costs telescope,
contributing in total at most $5\cdot3\cdot17L=255L$.

For $R_0=1$, $R_r=2$ for $r>0$, and $a=\mathbb E_q\eta_i^2$, the
invariant used at scale $D$ is

$$
F_r a^3\le R_r D^{r+2} b_i^3.
$$

It holds initially since $D\ge2$. It implies $a\le D^{2r+1}b_i$, so
the output energy is at most $2D^{2r}b_i+2a\le 4D^{2r+1}b_i$.
This suffices at the next scale since $16\cdot4^3\le D^{10}$
and $10+3(2r+1)\le8(r+2)$. See [Schedule](Schedule.lean).

The error term per direction in (4) is therefore at most
$10\lambda_i (D^2a)^3\le5 R_r 2^{-r} b_i$ by $D^8 b_i\le16$.
Summing over $r$ costs at most $15 b_i$. Including the residual
$b_i$ proves the required price bound. See [Band](Band.lean) and
[Distortion](Distortion.lean). Equations (2) and (3) now give (1).
