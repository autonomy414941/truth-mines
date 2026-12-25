# Additive noise bounds for integer Sidon codes

Let $C\subseteq\{0,\ldots,q-1\}^n$ have distinct unordered sums, including repeated summands, with ordinary integer addition in each coordinate. For every fixed $q\ge2$,

$$
\limsup_{n\to\infty}\frac1n\log_q |C|
\le \frac12\log_q\big(q+0.9\sqrt q-0.5\big).
$$

[Solution.lean](Solution.lean), theorem `integer_sidon_rate` (statement [`Claim.integer_sidon_rate`](Statement.lean)), states the uniform bound on cardinalities for every positive slack in nats and all sufficiently large $n$. [Statement.lean](Statement.lean) defines the property by quantifying over four words.

## Comparison

[Della Fiore, Definition 1.1, Theorem 4.3 and Table I](https://arxiv.org/pdf/2603.27639#page=6) gives upper bounds from Fourier constraints on the difference law in a prefix–suffix argument. The table compares with [Lindström](https://doi.org/10.1016/0022-314X(72)90052-2), Wang and [Della Fiore and Dalai, Theorem 3.2](https://arxiv.org/abs/2106.13196). Here are all five alphabet sizes from that table. The new row evaluates the formula above, rounded up to five places.

| $q$ | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Della Fiore | 0.55792 | 0.55611 | 0.55457 | 0.55323 | 0.55206 |
| Additive noise | 0.54977 | 0.54577 | 0.54248 | 0.53971 | 0.53735 |

In nats the correction to $\tfrac12\ln q$ is $0.45/\sqrt q+O(1/q)$. For comparison, uniform noise in a box of side $k=\lceil\sqrt q+1\rceil$ with the trivial output count gives $\tfrac12\ln(q+k-1)$ by the argument below, with leading correction $0.5/\sqrt q$. For small alphabets other methods can be stronger, in particular [the binary bound](../../BinarySidon/README.md).

## Collision inequality

Write $M=|C|>0$ and take $X$ uniform on $C$, independently of a noise word $Z$ of finite law $p$. Set $Y=X+Z$. For every fixed $z$,

$$
\sum_{x\in C}\Pr(Y=x+z)\le (1+Mp(z))/M .
$$

Indeed $z$ itself contributes $p(z)$. Each other $w$ contributes at most $p(w)/M$, since $x+z=x'+w$ fixes a nonzero signed difference and hence at most one ordered pair. By concavity of log applied separately at each $z$,

$$
\begin{aligned}
H(Y)&\ge 2\ln M-\mathbb E\ln(1+Mp(Z))\\
&\ge\min(2\ln M,\ln M+H(Z))-\ln 2-\sqrt{\mathrm{Var}(\ln p(Z))}.
\end{aligned}
$$

The second estimate uses $\ln(1+e^a)\le\ln 2+\max(0,a)$ and bounds the mean absolute deviation of $\ln p(Z)$ by its standard deviation. See [Collision](Collision.lean) and [Entropy](Entropy.lean).

A scalar noise experiment supplies two numbers $D,U>0$. Its entropy is at least $\ln D$, and a positive weight $v$ on possible outputs has sum at most $U$ with $\mathbb E\ln v(x+Z)\ge0$ for every input letter $x$. The product weight bounds output entropy by the sum of the $\ln U$ terms by the Gibbs inequality, even for dependent input coordinates. Use independent noise in all coordinates, choosing between two experiments in fixed proportions, rounded to integer block lengths. The variance above is $O(n)$ by independence. Thus if the proportions give mean $\ln D$ at least $R$ and mean $\ln U$ at most $2R$, the rate in nats is at most $R$. See [Blocks](Blocks.lean) and [Converse](Converse.lean).

## Boundary weights and dilation

A [profile](Envelope.lean) consists of a symmetric law on $0,\ldots,m-1$ of entropy at least $\ln D$ and a positive weight $u$ on the nonnegative integers. We require $u(j)=1$ for $j\ge d$ and $\mathbb E\ln u(x+Z)\ge0$ for every $x\ge0$. Only $x<d$ need checking. Take

$$
K\ge m+2\sum_{j<d}(u(j)-1).
$$

Replace $Z$ by $kZ+B$ with $B$ independent uniform on $0,\ldots,k-1$. The entropy rises by $\ln k$. With $L=q+mk-1$ possible output letters use

$$
v(y)=u\left(\left\lfloor y/k\right\rfloor\right)
     u\left(\left\lfloor(L-1-y)/k\right\rfloor\right).
$$

Each factor has nonnegative expected log by conditioning on $B$, using symmetry for the second factor. When $2dk\le L$ the two boundary regions are disjoint, giving a total weight at most $q-1+kK$. Hence the effective pair is $(kD,kK)$ with output budget $q-1+kK$. See [Dilation](Dilation.lean).

## Interpolation and arithmetic

Let $t=\sqrt{q+0.9\sqrt q-0.5}$. Choose two effective pairs with $D$ bracketing $t$ and a common $b$ satisfying

$$
KD+0.9(b-D)^2\le(0.9D+0.095)D+0.28 .
$$

Use proportions making the mean of $1/D$ equal to $1/t$. Jensen gives mean $\ln D\ge\ln t$. Dividing the inequality by $D$ gives a common affine upper bound on $K$ in $1/D$. Its value at $1/t$ is at most $0.9t+0.095+0.28/t$. Adding $q-1$ gives at most $t^2$, since $e=\sqrt q+0.45$ satisfies $e^2-t^2=0.7025$ and $t\le e\le1.25t$. Thus the mean of $\ln U$ is at most $2\ln t$. See [Interpolation](Interpolation.lean).

The 17 profiles in [ShortProfiles](ShortProfiles.lean), [MediumProfiles](MediumProfiles.lean) and [LongProfiles](LongProfiles.lean) were found by numerical search for small $K/\exp H(Z)$ subject to the shift inequalities. Their validity only uses integer computations in the Lean kernel. A probability row records the probability and a lower bound for its negative log. A boundary row records a weight and a lower bound for ten plus its log. Both entries are scaled by $10^9$. The additional integer $H$ bounds $\ln D$ from above at that scale. [Arithmetic](Arithmetic.lean) and [Validation](Validation.lean) check all inequalities, including the logs, and [Profile](Profile.lean) packages the result with $D,K$ expressed in ten-thousandths.

[Lower](Lower.lean), [Middle](Middle.lean) and [Upper](Upper.lean) check 57 consecutive intervals beginning at $1.6103\le t$. [Large](Large.lean) covers the entire remaining range by using consecutive dilations $k,k+1$ of a single 33-symbol profile with $D=16.8216$ and $K=15.1316$, taking $b=16.8216(k+1/2)$ for every $k\ge17$.
