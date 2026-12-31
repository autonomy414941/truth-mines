# The sharp effect of moment weights on recovery from Fourier distance

The Results entry points in `TruthMines.Results.WeightedFourier` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Let $d\ge1$ be an integer, $p\ge1$ real and $u=d/(2p)$. Let $W$ be any finite nondecreasing function on $[1,\infty)$ with $W(1)=1$. Consider probability laws on $\mathbb R^d$ with
$$
\int G(x)\,d\mu(x)\le 1,\qquad
G(x)=|x|^p W(\max(1,|x|)).
$$
The question is how much $p$-transport two such laws can require under the Fourier constraint
$$
|\varphi_\mu(\xi)-\varphi_\nu(\xi)|\le D|\xi|^p\qquad(\xi\in\mathbb R^d).
$$
Here $\varphi$ denotes the characteristic function. Write $R_i=2^i$, $w_i=W(R_i)$ and $Z_n=\sum_{i=0}^n w_i^{-u}$.

**The worst possible $W_p^p$ has order**
$$
\boxed{F(D)=\sup_{n\ge0}\min\big\{1/w_n,\ (D Z_n)^{1/(1+u)}\big\}.}
$$
This holds for every $D>0$, with constants depending only on $d,p$. In particular, they are uniform in the whole weight function, including arbitrarily large jumps and arbitrarily slow growth.

## Exact scope

* [Upper](Upper.lean) assumes only the root mean square bound over Haar rotations and reflections of each $\xi$, with right hand side $D|\xi|^p$. It produces a probability coupling with integrable cost $|x-y|^p$ and integral at most $C_{d,p} F(D)$.
* [Lower](Lower.lean) constructs compactly supported laws for each $W,D$ satisfying the pointwise Fourier constraint. Every probability coupling has integrable cost with integral at least $c_{d,p} F(D)$.

Thus the same formula applies under either constraint. The budget $D$ is an upper bound. The Wasserstein notation abbreviates taking the infimum over couplings. [Profile](Profile.lean) uses a globally monotone extension of $W$, which can always be taken constant below one. [Modulus](Modulus.lean) uses a sum with an exclusive upper limit, so $Z_n$ is `partialSum u (n+1)`.

[Carrillo and Toscani, Corollary 2.17](https://mate.unipv.it/toscani/publi/Notes_PE_CarrilloToscani.pdf) and [Terzioglu and Murray, Proposition 4.4 and §7](https://arxiv.org/abs/2605.00375) study quadratic transport under an excess power moment. The latter ask about sharper comparisons and weaker moment assumptions. [FourierTransport](../FourierTransport) gives the optimal exponent for each fixed excess power, with constants allowed to depend on that power. [FourierCritical](../FourierCritical) treats a different endpoint where the transport order strictly exceeds the Fourier order. Neither comparison gives the recovery rate at the moment threshold here.

### Reading the formula

The following calculations explain the numerical expression. The Lean statements are the two bounds above. Set $b=1/(1+u)$.

* A bounded $W$ leaves a positive error floor, since $Z_n$ then tends to infinity and $1/w_n$ is bounded below. For an unbounded $W$, choose a fixed index with $1/w_n$ small and let $D$ decrease on the preceding finite prefix.
* The rate is $O(D^b)$ precisely when $\sum_i w_i^{-u}$ converges. Indeed, the second entry in the minimum gives sufficiency. For necessity, fix any $n$ and take $D$ small enough to make that entry the minimum. The ratio to $D^b$ is then at least $Z_n^b$.
* For example, take $w_i=(1+i)^\theta$ with $\theta>0$. Above $\theta=1/u$ the sum converges. At equality $Z_n$ grows like $\log(n+2)$ and the cost has order $(D\log(1/D))^b$ as $D\downarrow0$. Below this threshold $Z_n$ has order $(1+n)^{1-\theta u}$ and the cost has order $D^{\theta/(1+\theta)}$. These estimates follow by balancing the two entries, one decreasing and the other increasing.

## Upper bound

Put $m=d/2$, $F=F(D)$. [Stopping](Stopping.lean) finds the first $k$ with $F w_k\ge1$. Such an index exists even for bounded weights. Otherwise every prefix would satisfy both $Z_n\ge(n+1)F^u$ and $D Z_n\le F^{1+u}$. At the stopping index,
$$
D\sum_{i<k} w_i^{-u}\le F^{1+u}.
$$

Work in the ball of radius $L=R_k$ and send the outside to a distinguished point. The [compact plan argument](../MomentSlicing/PowerPlan.lean) bounds the cost by a sum of smoothed test discrepancies multiplied by $x^p$, at geometric physical scales $x=L\cdot256^{-j}$ for $j\ge1$.

1. For $x^p\le F$, just use the height of the test. The sum costs $O(F)$. At larger scales [Windows](Windows.lean) chooses the first $j$ with $x^p\le F w_j R_j^p$. Then $1\le j\le k$ and $x\le R_j$. [Estimate](Estimate.lean) uses [localized Fourier inversion](../FourierTransport/Localized.lean) to charge at most a constant times
   $$
   D (R_j/x)^m + x^p(\mu+\nu)\{|z|\ge R_j\}.
   $$
2. The first charge decreases geometrically with $x$ for fixed $j$. Its sum for this $j$ is at most a constant times $D F^{-u} w_{j-1}^{-u}$ by the strict inequality at $j-1$. [Frequencies](Frequencies.lean) sums this over the prefix using the stopping bound. The use of $j-1$ avoids any dependence on ratios of consecutive weights.
3. For each fixed $z$ in the second charge one has $x^p\le F G(z)$. [Spatial](Spatial.lean) sums over these scales before integration, giving a total of order $F$. Both sums use [GeometricBand](../../Core/Analysis/GeometricBand.lean) to majorize the scale contributions by geometric series.
4. [Compact](Compact.lean) constructs the plan. [Tail](Tail.lean) and [Marked](Marked.lean) control resampling at the distinguished point. Its probability in either marginal is at most $F/L^p$, and beyond $L$ one has $|z|^p\le F G(z)$. [Restore](Restore.lean) recovers the full marginals at additional cost $O(F)$.

## Lower bound

Choose $n$ such that the minimum $s$ in the formula is at least $F/2$. For $0\le i\le n$, use relative mesh size $r_i=(s w_i)^{1/p}\le1$ and mass
$$
a_i=\frac{(1-2^{-p})w_i^{-u}}{24 Z_n R_i^p w_i}.
$$
[Portions](Portions.lean) and [Assembly](Assembly.lean) realize these by retaining a separate fraction of each geometric mass and putting all remaining mass at zero. Put a pair of [compact meshes](../../Core/Analysis/TransportDual/Fourier/Mesh.lean) at radii between $4R_i$ and $6R_i$, then shrink the whole construction by six. This ensures $G\le R_i^p w_i$ on that layer. The sum of $a_i R_i^p w_i$ equals $(1-2^{-p})/24$.

[Pitch](Pitch.lean) proves the two identities that make this allocation work. Write $\ell_i=R_i r_i$, so that $\ell_{i+1}\ge2\ell_i$.

* The transport contributions satisfy $\sum_i a_i\ell_i^p=s(1-2^{-p})/24$. A source point in layer $i$ has distance at least $c_{d,p}\ell_i$ from every target layer and the origin. [Witness](Witness.lean) and [Separated](Separated.lean) apply this to all couplings.
* The Fourier amplitudes satisfy $a_i r_i^m\ell_i^p=(1-2^{-p})s^{1+u}/(24Z_n)\le D/24$ independently of $i$. Before shrinking, each layer contributes at most four times this amplitude times $\min(\ell_i|\xi|,1/(\ell_i|\xi|))$ to the normalized error for $\xi\ne0$. The extra cancellation at low frequencies and the geometric growth of $\ell_i$ allow [Char](../FourierCritical/Char.lean) to sum the factors with bound six. Shrinking only improves the bound. [Uniform](Uniform.lean) gives the pointwise constraint.

The common mesh selection, separation and frequency estimates in [FourierCritical](../FourierCritical) also serve its original power-moment examples. Their public results are unchanged.
