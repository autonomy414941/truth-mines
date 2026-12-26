# Sharp critical transport from mixed projected first distances

The Results entry points in `TruthMines.Results.AngularMoments` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

What is the price of passing from a fixed ball to measures with only a moment or tail bound? At the critical exponent, even a unit ordinary moment bound forces a logarithmic loss. Replacing it by a weak tail bound increases the power of the logarithm.

## Theorem

Fix an integer $d\ge 3$, an angular order $1<r<2$ and a tail order $q>1$. Write

$$
m=1+\frac{d-2}{r},\qquad a=\frac q{q+m},\qquad s=(m+1)a.
$$

Here $1<s<q$. For Borel probabilities $\mu,\nu$ on $\mathbb R^d$, write $\ell(\theta)=W_1(\mu_\theta,\nu_\theta)$ for the first distance after scalar projection onto a unit direction $\theta$. Let $\sigma$ be uniform probability measure on the sphere and put $S_r=\|\ell\|_{L^r(\sigma)}$. Lean uses the supremum of scalar 1-Lipschitz test gaps with the test zero at the origin and the image of probability Haar measure under rotation of a fixed vector. The usual identification with the primal line distance is external.

Take any $\delta>0$ with $L=\log(1/\delta)\ge4q$, and any $B\ge1$. Require $S_r\le\delta$ and impose on each input $\lambda=\mu,\nu$ the bounds

$$
\lambda\{|x|\ge R\}\le R^{-q}\quad (R>0),\qquad
\int |x|^q\,d\lambda\le B\quad\text{if }B<L.
$$

[`sharp`](Sharp.lean) gives the two-sided law

$$
\boxed{\displaystyle
\sup_{\mu,\nu} W_s(\mu,\nu)^s
\asymp_{d,r,q}
\min(B,L)^{1-a}\big(\delta\,L^{1-1/r}\big)^a.}
$$

The upper bound produces a probability measure on the product with the required marginals and an integrable cost. The lower bound produces a compactly supported pair for every allowed $\delta,B$ and bounds the cost of **every** probability coupling from below. The pair even has both ordinary moments at most $\min(B,L)$. Its support radius can grow as $\delta$ decreases. The discrepancy is an upper budget. The constants can depend on $d,r,q$ and the upper coupling can depend on the exponents.

* At $B=1$ the ordinary moment implies the tail bound by Markov's inequality. The logarithmic exponent is $a(1-1/r)$.
* At $B\ge L$ only the weak tail bound is required. The logarithmic exponent is $1-a/r$.

For example, $d=4$, $r=4/3$, $q=5$ give $s=7/3$. The worst cost has order $\delta^{2/3}L^{1/6}$ under the unit ordinary moment and $\delta^{2/3}L^{1/2}$ under the weak tail alone.

## Comparison

[Zighem, Remark 3.6 and §5](https://arxiv.org/abs/2612.02888) studies mixed sliced distances on a fixed ball and raises the extension to unbounded supports with moments. His slice order here is 1, his angular order is $r$, and our $q$ describes the input tails. The compact critical order is $m+1$. [MixedSlicing](../MixedSlicing/README.md) removes the compact critical logarithm for these orders. The critical order here is smaller, at the intersection $s/(m+1)=(q-s)/(q-1)$. The theorem determines both the power and the full moment-dependent logarithmic factor at this intersection.

[Letrouit and Mérigot](https://arxiv.org/abs/2610.12029) give first-distance estimates under finite moments for angular order one. [Zhang, Theorem 5.3](https://hexagonmath.org/2611.01367v1) treats quadratic slices on a fixed ball. [MomentSlicing](../MomentSlicing/README.md) and [SlicingSharpness](../SlicingSharpness/README.md) concern the angular mean. [FourierCritical](../FourierCritical/README.md) treats a frequency-by-frequency constraint with a different scale summation. None of the endpoint angular orders $r=1,2$ is claimed here.

## Proof guide

[Budget.lean](Budget.lean) solves $\delta=D H^{1/r}$ with $H=\log(1/D)\in[L,2L]$ by the intermediate value theorem. Work first with a moment parameter $1\le B\le H$, dropping the ordinary bound at $B=H$. In these variables the required cost is $(DH)^a B^{1-a}$. The final theorem compares the two parametrizations in both directions, including at the switch to weak tails.

### Upper bound

Truncate and rescale at $T=(B/(DH))^{1/(q-1)}$. At a relative smoothing scale $h$ localize the test to a ball of radius proportional to $R=h^{s/q}$. For a test bounded by one and an angular splitting $\ell\le u+v$, [Local.lean](Local.lean) bounds the smoothed gap by a constant times

$$
\frac1{Th}\left[(R/h)^{d-1}\|u\|_1+(R/h)^{d/2}\|v\|_2\right].
$$

Set $\beta=(d-2)/r$ and $\kappa=(1-s/q)\beta$. Put the part of $\ell$ above $D h^{-\kappa}$ into $u$ and the rest into $v$. Multiplying by $Th^s$ leaves terms

$$
A_h=h^{-\kappa(r-1)}\|u\|_1,\qquad
B_h=h^{\kappa(2-r)/2}\|v\|_2.
$$

For each fixed direction the two geometric sums run on opposite sides of its cutoff. Integrating gives $\sum_h(A_h+B_h^2/D)\lesssim D^{1-r}\int\ell^r\le DH$. The threshold uses $D$, which is smaller than the full mixed budget by $H^{1/r}$. This is where the angular improvement enters. Use $B_h\le D+B_h^2/D$ and the trivial gap bound for the constant part. [Prices.lean](Prices.lean) controls this clipped sum and the spatial localization error by the same budget $B/T^q=DH/T$ after rescaling. [Upper.lean](Upper.lean) applies the transport plan bound and lifts the plan to the original measures.

### Separated layers and angular concentration

[`Fan.exists_model`](Average.lean) constructs two probabilities on the unit ball with carriers separated by $c_d h$, for each $0<h\le1$. Their line discrepancy $\ell_h$ satisfies

$$
\|\ell_h\|_\infty\lesssim_d h^2,\qquad \|\ell_h\|_1\lesssim_d h^d.
$$

Take $\lceil1/h\rceil$ stacks of the alternating layers from [SlicingSharpness](../SlicingSharpness/README.md). Their normals are proportional to $e+jh\,w$ for orthonormal $e,w$. Translate each stack by a sufficiently large fixed multiple of $jh\,e$ and rescale all stacks by one constant. Parity separates the two carriers in a stack. Testing the difference of two points against the first stack's unnormalized normal separates different stacks despite the changing tilt.

The individual directional bound is proportional to $h(1+(\tau_j/h)^2)^{-(d-1)}$, with $\tau_j$ the sine of the angle to the normal. Its mean is $O_d(h^d)$. For an index $j_0$ of smallest sine, $|j-j_0|h\le 8\tau_j$. The sum of the angular factors is uniformly bounded by a convergent one-dimensional series. The equal mixture therefore gains a factor $h$ in the supremum bound.

### Summing the annuli

Take $N=\lfloor H/(2q)\rfloor$, $E=DH/B$, $R_i=2^i$, and meshes $h_i$ determined by $R_i^{1-q}h_i^{m+1}=E$ for $0\le i<N$. Place the preceding pairs on disjoint annuli of radii comparable to $R_i$, with masses proportional to $(B/H)R_i^{-q}$ and common leftover mass at zero. The carrier separation forces each annulus to pay a multiple of $(B/H)E^a$ in **every** plan. The shared separation and cost arguments in [Carriers.lean](../FourierCritical/Carriers.lean) and [Families.lean](../FourierCritical/Families.lean) apply to both constructions.

The angular signals can overlap. Before the common dilution by a constant times $B/H$, the $i$th nonnegative signal $f_i$ satisfies

$$
f_i\le C E h_i^{-\beta}=:w_i,\qquad
\int f_i\le C E h_i^{\beta(r-1)}.
$$

The $w_i$ decrease geometrically, so $\sum_{j\ge i} f_j\lesssim w_i$. Telescoping the $r$th powers of these sums from the last annulus back to the first gives

$$
\int\left(\sum_i f_i\right)^r
\lesssim\sum_i w_i^{r-1}\int f_i
\lesssim N E^r.
$$

This costs only $N^{1/r}$ in the angular norm while all $N$ costs add. See [PowerSum.lean](PowerSum.lean), [Signals.lean](Signals.lean) and [Lower.lean](Lower.lean). Choosing the fixed dilution constant small enough enforces the discrepancy, moments and tails simultaneously.
