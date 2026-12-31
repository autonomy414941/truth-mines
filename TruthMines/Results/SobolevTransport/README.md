# Optimal transport from a homogeneous negative Sobolev norm

The Results entry points in `TruthMines.Results.SobolevTransport` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

In the plane, two probability laws with bounded second moments can have first Wasserstein distance of order
$$
\big(D\sqrt{\log(1/D)}\big)^{2/3}
$$
when their energy distance is at most $D$. This is also the best possible upper bound. The square root of the logarithm comes from the number of spatial scales that contribute at equal strength.

This example is one specialization of the two uniform bounds below. The Lean results use a Fourier integral as the discrepancy, and actual couplings for the transport cost.

## Statement

Let $d\ge1$, $m=d/2$, $h>0$ and $1\le p<h+m$. All orders may be real. Let $W$ be any finite nondecreasing function on $[1,\infty)$ with $W(1)=1$. Consider Borel probabilities $\mu,\nu$ on $\mathbb R^d$, each satisfying
$$
\int G(x)\,d\mu(x)\le1,\qquad G(x)=|x|^p W(\max(1,|x|)).
$$
For $D>0$ impose the additional constraint
$$
T^2=\int_{\mathbb R^d}\frac{|\varphi_\mu(2\pi\xi)-\varphi_\nu(2\pi\xi)|^2}
{|\xi|^{2h+d}}\,d\xi\le D^2,
$$
where $\varphi$ denotes the characteristic function. Write
$$
R_i=2^i,\quad w_i=W(R_i),\quad b=p-h,\quad u=\frac{h+m-p}{p},\quad
z_i=R_i^b w_i^{-u},\qquad Z_n=\sum_{i=0}^n z_i^2.
$$

**The supremum of $W_p^p$ up to factors depending only on $d,h,p$ is**
$$
\boxed{F(D)=\sup_{n\ge0}\min\left\{\frac1{w_n},\ \big(D\sqrt{Z_n}\big)^{1/(1+u)}\right\}.}
$$
The constants are uniform over all $D>0$ and all $W$, including bounded weights and weights with arbitrary jumps.

* [Upper](Upper.lean) constructs a coupling for every such pair, with integrable cost $|x-y|^p$ and integral at most $C_{d,h,p}F(D)$.
* [Lower](Lower.lean) constructs a compactly supported pair for every $W,D$. Every coupling has integrable cost and integral at least $c_{d,h,p}F(D)$.

[Energy](Energy.lean) requires integrability of the displayed density, with its irrelevant value at zero given by real division in Lean. In particular no divergence at zero is hidden by the integral convention. For large $h$, members of the moment class need not have finite discrepancy from one another. Only pairs satisfying the discrepancy constraint enter the result. [Profile](../WeightedFourier/Profile.lean) uses a globally monotone extension of $W$, which may be set to one below one. [Modulus](Modulus.lean) uses an exclusive upper limit, so $Z_n$ is `squares W b u (n+1)`.

## Context and consequences

For $0<h<1$ and finite $2h$ moments, $T$ agrees up to a dimension and order dependent factor with the maximum mean discrepancy for the kernel $|x|^{2h}+|y|^{2h}-|x-y|^{2h}$. This classical correspondence is external, see [Mohammadi, Lemma 40](https://arxiv.org/abs/2609.23163). The planar example uses $h=1/2$ and the square-root convention for energy distance.

[Modeste and Dombry, Proposition 17](https://jmlr.org/papers/volume25/22-1338/22-1338.pdf) and [Mohammadi, Theorem 43](https://arxiv.org/abs/2609.23163) bound $W_1$ on classes with an ordinary $q$ moment by a constant times $T^{(q-1)/(q(d+h+1)-h)}$ for $0<h<1$. [Pegoraro](https://arxiv.org/abs/2612.02715) studies sharp inverse bounds for Fourier kernels on a fixed ball. The result here determines how an entire moment profile affects recovery without a common bounded support. [WeightedFourier](../WeightedFourier) treats a frequency-by-frequency constraint with a different prefix statistic.

The following evaluations of the formula explain its content. The Lean theorems are the two uniform inequalities.

* For $W(r)=r^{q-p}$ and $q>p$, the moment is $\max(|x|^p,|x|^q)$. Its unit class is contained in the unit $q$-moment class. Conversely, halving a random variable with unit $q$-moment bound puts it in this class and multiplies $T$ by $2^{-h}$. The rates thus apply to ordinary $q$ moments. Here $z_i=2^{i(b-(q-p)u)}$. For $h<p$, the sharp power on $D$ is the smaller of $p/(h+m)$ and $(q-p)/(q-h)$. At equality replace $D$ by $D\sqrt{\log(1/D)}$ as $D\downarrow0$. Indeed $Z_n$ then equals $n+1$ and balancing the two entries gives $n$ of order $\log(1/D)$. For negative exponent in $z_i$ the sum stays bounded, and for positive exponent the last term controls the sum. When $h\ge p$, every $q>p$ gives the power $p/(h+m)$.
* The compact rate $O(D^{1/(1+u)})$ holds exactly when $\sum_i z_i^2$ converges. For necessity, fix $n$ and take $D$ small enough to select the second entry in the minimum. This bounds every $Z_n$ uniformly. For $h>p$ convergence is automatic, even with $W\equiv1$.
* For $h\le p$ a bounded weight leaves a positive error floor, since $Z_n\to\infty$. Any unbounded weight gives recovery by first making $1/w_n$ small and then decreasing $D$ on the finite preceding prefix.

## Upper bound

[Energy](Energy.lean) assigns each physical transport scale $x$ a number $e_x$ whose square is the Fourier integral weighted by
$$
\min\{2/(x|\xi|),\ x|\xi|/2\}.
$$
On any geometric progression of the scales used by the plan, $\sum_x e_x^2\le4D^2$. [Absorb](Absorb.lean) and [Filter](Filter.lean) compare the Fourier transform of the smoothing kernel at scale $x$ with this weight. Fourier inversion and Cauchy–Schwarz then bound the localized part of the transport charge inside radius $R$ by a constant times
$$
e_x x^{p-h}(R/x)^m.
$$

Write $F=F(D)$. [Stopping](Stopping.lean) uses the first index $k$ with $F w_k\ge1$. Such an index might fail to exist when $h>p$. To handle every case, first halve both random variables and add $1/F$ to the weight above a sufficiently remote radius. [Slack](Slack.lean) proves by dominated convergence that the new moment conditions still hold. The altered weight forces stopping and every index before stopping has its original weight. Consequently
$$
D^2\sum_{i<k} z_i^2\le F^{2(1+u)}.
$$

Use the [compact transport construction](../MomentSlicing/PowerPlan.lean) at radius $R_k$. The scales $x^p\le F$ cost $O(F)$ by the height of the tests. For larger scales take the first index $j$ with $x^p\le F w_j R_j^p$. It satisfies $1\le j\le k$. The [spatial error](../WeightedFourier/Spatial.lean) is bounded up to a constant by the mass of the tail beyond $R_j$ times $x^p$, summed geometrically before integration. This contributes $O(F)$.

At the preceding index $i=j-1$, put $a=h+m-p$ and $y_i=(Fw_i R_i^p)^u$. The spatial factor in the Fourier charge satisfies
$$
x^{p-h}(R_j/x)^m=2^m F^{-u} z_i\, y_i/x^a,\qquad 0<y_i/x^a\le1.
$$
[Spectrum](Spectrum.lean) separates the product into charges proportional to
$$
F(e_x/D)^2\quad\text{and}\quad
\frac{D^2}{F^{1+2u}}z_i^2\min\{y_i/x^a,x^a/y_i\}.
$$
The first sums against the energy bound. For fixed $i$ the last factor sums to a constant by geometric decay. [Sum](Sum.lean) uses the prefix bound to finish the estimate. [Plan](Plan.lean) and [Dilation](Dilation.lean) recover both original marginals, including the tails, and undo the initial contraction.

## Sharpness

Choose a prefix whose minimum $s$ is at least $F/2$. For $i\le n$ use relative mesh size $r_i=(s w_i)^{1/p}\le1$, physical scale $\ell_i=R_i r_i$, and mass
$$
a_i=\frac{(1-2^{-p})\lambda z_i^2}{Z_n R_i^p w_i}.
$$
Here $0<\lambda\le1$ depends only on $d,h$. [Allocation](Allocation.lean) puts the unused mass at zero. Each side of the [mesh](../../Core/Analysis/TransportDual/Fourier/Mesh.lean) is moved to the annulus $2R_i/3\le |x|\le R_i$. The total charged moment is $\sum_i a_i R_i^p w_i=(1-2^{-p})\lambda$. Separation holds against the entire opposite support, even if the two sides are swapped independently in every layer. The transport cost is therefore bounded below by a constant times $\sum_i a_i\ell_i^p=s(1-2^{-p})\lambda$.

[Radial](Radial.lean) and [Signal](Signal.lean) use cancellation through order $\lceil h+m\rceil$ and the uniform Fourier bound for the mesh. The squared energy of the signed contribution of a single layer is at most a constant times $A_i^2$, where [Amplitude](Amplitude.lean) proves
$$
A_i=a_i r_i^m \ell_i^h=(1-2^{-p})\lambda s^{1+u} z_i/Z_n,\qquad
\sum_i A_i^2\le\lambda^2 D^2.
$$
[Signs](Signs.lean) uses the parallelogram identity at every step to choose the sign that adds at most the new layer's squared energy. [Swap](Swap.lean) realizes these signs by interchanging the measures within layers. [Choose](Choose.lean) selects $\lambda$ to meet the desired discrepancy budget. Thus the squared contributions add in the upper bound for energy, while the transport contributions add in the lower bound for every coupling.
