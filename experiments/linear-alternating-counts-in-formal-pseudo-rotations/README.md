# Linear alternating counts in formal Reeb pseudo-rotations

Let $Q(n)$ be the largest number of alternating labels in an ultra-formal pseudo-rotation with $n$ non-alternating labels. We prove that every pair of integers $q\ge1$, $n\ge11q+4$ occurs, already in rational rank two. In particular,
\[
 \left\lfloor\frac{n-4}{11}\right\rfloor \le Q(n)\le n-3\qquad(n\ge4).
\]
The upper bound is due to Çineli, Ginzburg and Gürel. Their construction for $q\ge3$ uses $n=2((q+1)^q-1)$, and they ask how small $n$ can be for prescribed $q$. The construction below determines the order of growth in both directions. [Theorems 5.4–5.5](https://arxiv.org/html/2611.17542v1#S5.SS1) · [Remark 6.4](https://arxiv.org/html/2611.17542v1#S6.ThmTheorem4)

## Reusable core & next barrier

Take an interval of integer slopes on the first row of a lattice. A second row supplies partners for the negative half-labels at the two ends. Moving one step inward can lose one such partner, but gains a disjoint pair of first-row points symmetric about the new slope. Away from the ends, counting symmetric pairs survives all deletions needed to keep the slopes distinct.

Axioms (I) and (P) therefore allow linearly many alternating labels, even with only the multipliers $1$ and $2$ in the matching certificates. The optimal linear coefficient and dynamical realization remain open. A sublinear bound for actual Reeb flows would require information beyond these axioms.

## Matching model

Write $U=X\sqcup Y$ for a set of positive reals, with $|X|=n$ and $|Y|=q$. Condition (I) requires irrational ratios between distinct labels. For each $z\in U$, condition (P) requires $q$ disjoint unordered pairs of distinct elements of
\[
 W_z=(U\setminus\{z\})\sqcup\{-y/2:y\in Y,\ y\ne z\}
\]
whose sums lie in $\mathbb Z z$. Disjointness is required within the matching for each target. Common positive scaling preserves both axioms. [Definition 5.1](https://arxiv.org/html/2611.17542v1#S5.ThmTheorem1)

We use integer vectors $(r,k)$ with $r=1,2$ and $k\ge0$ as labels, and call $s=k/r$ their slope. Evaluation by $(r,k)\mapsto r+k\sqrt2$ is positive on these vectors and injective on $\mathbb Q^2$. Distinct slopes give irrational ratios, and integer vector identities give the required identities of real numbers.

## The two rows

Fix $q\ge1$ and $n\ge11q+4$. Let $M$ be the largest odd integer at most $n-1$, so $M\ge11q+2$. Begin with first-row indices $I=\{0,\ldots,M\}$. Set
\[
 a=\left\lfloor\frac{M-q+1}{2}\right\rfloor,\qquad
 J=\{a,\ldots,a+q-1\},\qquad
 B=J\ \cup\ (M+J)\ \cup\ \{2j:j\in J\}.
\]
Place a second-row point $(2,k)$ for every $k\in B$. If $n$ is odd, also place $(2,M)$. Designate $Y=\{(2,2j):j\in J\}$. Keep $(1,i)$ for every $i\in I$ except the indices in the set of holes
\[
 H=J\ \cup\ \{k/2:k\in J\cup(M+J),\ k\text{ even}\}.
\]
All other placed points belong to $X$.

Here are the counts and spacings used below. Each central index in $J$ is at distance at least $(M-q)/2$ from either endpoint of $I$. The slopes in $J/2$ and $(M+J)/2$ lie respectively to the left and right of $J$, since $M\ge11q+2$. These three intervals of slopes have disjoint convex hulls. Each outer interval starts at distance at least $(M-q)/4$ from its nearer endpoint of $I$ and at least $(3M-q)/4$ from the opposite endpoint. The optional slope $M/2$ lies strictly between the outer intervals and is a half-integer distinct from the slopes in $J$.

The $q$ integer slopes in $J$ and the integer slopes in the two outer intervals of second-row points account for all holes. Exactly $q$ of the $2q$ indices in $J\cup(M+J)$ are even, as $M$ is odd. Each outer interval accounts for at most $h=\lceil q/2\rceil$ holes. Thus $|H|=2q$. All slopes are distinct, and the total label count before the optional point is $(M+1-2q)+3q=M+1+q$. The optional point gives exactly $n+q$ labels in either parity. The two surviving first-row endpoints are independent over $\mathbb Q$, so the rational rank is exactly two.

## Matchings

Fix a target of slope $s$. Two distinct surviving first-row points of indices $i,i'$ with $i+i'=2s$ sum to $(2,2s)$. This is the target if it is on row two, and twice the target otherwise. Neither point is the target. All distinct unordered pairs with this sum are disjoint.

Put $d=\min(s,M-s)$. Before deleting the holes, there are exactly $\lceil d\rceil$ unordered pairs of distinct indices from $I$ with sum $2s$. Indeed, after reflecting about $M/2$ if needed, the smaller index varies from $0$ up to but excluding $d=s$. All these pairs use only the first $2d$ units from the nearer endpoint, including both ends of that interval. Each deleted index destroys at most one pair.

We use the spacing inequalities
\[
 (M-q)/4\ \ge\ 2q+h,\qquad (M-q)/2\ \ge\ 4q+2h,\qquad (3M-q)/4>6q.
\]
They follow from $M\ge11q+2$ and $h\le(q+1)/2$. For $d\ge q+h$, the following count leaves at least $q$ pairs in all cases.

| Distance of the target from the nearer endpoint | Holes that can destroy pairs | Number of such holes, at most |
|---|---|---:|
| $d\ge3q$ | all three intervals | $2q$ |
| $2q+h\le d<3q$ | near outer interval and central interval, since $2d<6q$ | $h+q$ |
| $q+h\le d<2q+h$ | near outer interval, since $2d<4q+2h$ | $h$ |

If $d<q+h$, the target is on the first row since every second-row slope has distance at least $2q+h$ from either end. Write it as $(1,i)$, with $d$ integral. Take the $\min(d,q)$ first-row pairs at offsets $\pm t$ about $i$, for $1\le t\le\min(d,q)$. Their indices belong to $I$ and lie at distance at most $d+q<2q+h$ from the nearer endpoint, so all survive. This suffices if $d\ge q$.

Finally suppose $d<q$, and let $e\in\{0,M\}$ be the nearer endpoint. The intervals $i+J$ and $e+J$ overlap in exactly $q-d$ integers. For each $j\in J$ with $i+j\in e+J$, take
\[
 (2,i+j)+(-1,-j)=(1,i).
\]
The positive point is present by the definition of $B$, and $(-1,-j)$ is the negative half of $(2,2j)\in Y$. Both are allowed at this first-row target. These pairs are disjoint from each other and from the $d$ pairs of positive first-row points. This proves (P) and the construction.

## Extremal and dynamical consequences

For fixed $q\ge1$, let $n_{\min}(q)$ be the least possible number of non-alternating labels. The construction and the published upper bound on $Q(n)$ give
\[
 q+3\le n_{\min}(q)\le 11q+4,\qquad Q(n)=\Theta(n).
\]
For $n\ge4$ with $\lfloor(n-4)/11\rfloor=0$, the displayed lower bound at the outset follows by taking $Y$ empty.

Scaling by $(2\sum_{x\in X}x+\sum_{y\in Y}y)^{-1}$ gives condition (N) of Çineli–Ginzburg–Gürel. Their converse then realizes these labels as reciprocals of mean indices of **formal** pseudo-rotations with the stated counts. The conversion from a Reeb flow to formal data runs in the other direction. Existence of a flow with alternating orbits and the bound for actual flows in Theorem A remain as before. [Theorem 5.2](https://arxiv.org/html/2611.17542v1#S5.ThmTheorem2) · [Theorem A](https://arxiv.org/html/2611.17542v1#S1.SS2.SSS1)

## Exact replay

Run `python3 -E -B -O verify.py` in this directory. It computes the maximum matching size for each target from the actual signed labels modulo $\mathbb Z z$, independently of the interval proof. It also checks that removing an endpoint partner destroys (P) and that restoring a deleted first-row slope destroys (I). The proof above covers unbounded parameters.
