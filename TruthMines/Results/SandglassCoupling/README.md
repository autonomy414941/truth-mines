# An antithetic second draw for the sandglass problem

For any two recovering families of subsets of an $n$-set,

$$
|\mathcal A|\,|\mathcal B|\le (2199/1000)^n.
$$

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) gives the real and integer versions in
`TruthMines.Results.SandglassCoupling`. The [hypothesis](../Sandglass/Statement.lean)
is that each directed difference determines its left operand over
all pairs. The conjectured optimum $2^n$ remains open.

[Costa](https://arxiv.org/abs/2610.03851) gives the bound $2.23949^n$.
The [Agentic Information Theory page](https://www.gokhanmergen.com/agentic-information-theory/problems/sandglass-conjecture.html)
also gives unverified claims down to $2.2257^n$. The
[previous two-draw argument](../Sandglass/README.md) obtains $2.209^n$.
Here we change the joint law of the two draws. The goal is to **reduce
the number of coordinates missed by both draws**. A negative covariance
at one bit can create positive covariance elsewhere, so we control the
effect on every real-valued function of a draw.

## The coupling

Fix a law $P$ on the first family and a list of coordinates to expose.
Start with independent draws $A,A'$ of law $P$. Write $Q(f)=\mathbb
E[f(A)f(A')]$ and $\rho=0.36$. Maintain the inequalities

$$
-\rho\,\operatorname{Var}_P f\le Q(f)-(\mathbb E_P f)^2
 \le \rho^2\operatorname{Var}_P f.
$$

At the next coordinate, keep the prefixes already exposed. Given these
two prefixes, resample from the respective [conditional finite laws](../../Core/InformationTheory/FiniteConditional.lean), multiplying
their product by $1-U(A)U'(A')$. Each score depends on the corresponding
prefix. It has mean zero, absolute value at most one, and second moment
at most $\rho$ under that conditional law. The multiplier is nonnegative
and preserves each marginal. See [Tilt](Tilt.lean) and [Preserve](Preserve.lean).

Let $F=\mathbb E[f\mid\text{prefix}]$ and $G=\mathbb E[Uf\mid\text{prefix}]$.
Then $Q_{\rm new}(f)=Q(F)-Q(G)$ and
$\mathbb E G^2\le\rho(\operatorname{Var} f-\operatorname{Var} F)$.
Using the lower bound on $Q(F)$ and upper bound on $Q(G)$ gives the same
lower bound on $Q_{\rm new}$. In the other direction [Spectrum](Spectrum.lean)
gives the stronger inequality

$$
Q_{\rm new}(f)\le(\mathbb E f)^2+\rho^2\operatorname{Var} f
 -(1+\rho)(\mathbb E G)^2.
$$

Apply this to the current absence bit $X$, of conditional mean $p$.
[Signal](Signal.lean) uses $U=r(p)(X-p)/(p(1-p))$, zero at the endpoints.
Here $r$ is the positive part of

$$
0.3-\tfrac23(p-1/2)^2-\tfrac94\operatorname{dist}(p,[1/3,2/3])^2.
$$

[Gain](Gain.lean) proves $r(p)\le\min(p,1-p,\sqrt{\rho p(1-p)})$.
Thus the score satisfies all three requirements and $G=r(p)$.
Since future steps keep this coordinate, the gain persists.

## Accounting for information

Write $a=\mathbb E p$ and use binary entropy $h$ in nats. By the
supporting quadratic for $r$ and the entropy tangent with remainder,
[Average](Average.lean) and [Charge](Charge.lean) give

$$
r(a)^2-(\mathbb E r(p))^2\le 1.8\operatorname{Var} p
\le 1.8(h(a)-\mathbb E h(p)).
$$

Fix $B_0$ in the second family. The projection of $A$ outside $B_0$
is injective by recovery, so exposing these coordinates accounts for
all $H(A)$. For any $B$, knowing $A$ and $A\setminus B$ already
reveals $B$ inside $A$. To identify $B$ it suffices to find
$B\setminus A'$, so the remaining coordinates to send are outside
both draws. Apply the coupling bound and then average $B_0$ under
the same marginal law as $B$.

More explicitly, take independent $A,B$ of arbitrary laws. At each
coordinate let $a,b$ be their absence probabilities. Put
$T=H(B)-H(A\setminus B\mid A)$. [Pairs](Pairs.lean) proves

$$
0.594H(A)+0.203T\le\sum_i
\left[0.594\,b h(a)+0.203\left(a^2+0.1296a(1-a)-1.36\,b r(a)^2\right) h(b)\right].
$$

The term with $b r(a)^2$ is the persistent gain on exposed coordinates.
The $0.1296a(1-a)$ term pays for possible positive correlations.
The entropy deficit above suffices since $0.203\cdot1.36\cdot1.8<0.594$
and $h(b)\le 1$.

## From the local inequality to the product bound

Apply this estimate in both directions conditional on the same
[thinned vacant mask](../Sandglass/README.md) as before. [Combine](Combine.lean)
mixes the difference entropy, mask identity and independent comparison
with weights $0.203,0.519,0.278$. [Linear](Linear.lean) takes entropy
tangents at $0.199$ for differences and $0.305$ for the mask.

[Certificate](Certificate.lean) checks a 35-node mesh in the Lean kernel.
Besides the entropy and insertion-cost bounds, the test needs lower
interpolants for $r(a)^2$ and $b$ times the chosen entropy ceiling.
[Node](Node.lean) checks both diagonal terms and the mixed term in
each product. [Profile](Profile.lean) proves monotonicity in these
bounds and convexity along an interpolated edge. Hence all 1,225
pairs suffice, including the boundary of the probability square.
The resulting cost per coordinate is at most
$0.698619+0.089383\le\log(2.199)$.
