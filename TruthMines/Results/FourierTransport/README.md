# Sharp recovery of transport from Fourier distance

The Results entry points in `TruthMines.Results.FourierTransport` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

For probability measures on $\mathbb R^d$, write $\varphi_\mu$ for the characteristic function with phase $e^{i\langle x,\xi\rangle}$, and

$$
d_p(\mu,\nu)=\sup_{\xi\ne0}
\frac{|\varphi_\mu(\xi)-\varphi_\nu(\xi)|}{|\xi|^p}.
$$

## The quadratic problem

For equal barycentres and $q$-moments at most one, **the optimal exponent in $W_2\le C_{d,q} d_2^\beta$ is $\beta=2/(d+4)$**, for every $d\ge1$ and every real $q>2$. The upper bound allows arbitrary finite moment bounds, with the appropriate scaling. The lower examples are supported in the unit ball.

* [`quadratic`](Quadratic.lean) constructs a probability coupling whose integral of squared distance is at most $C_{d,q}M^{(2-8/(4+d))/q}d_2^{4/(4+d)}$ when each $q$-moment is at most $M$.
* [`quadratic_lower`](Sharpness.lean) gives, for **every** $0<D\le1$, equal-barycentre probabilities in the unit ball with $d_2\le D$ such that **every** probability coupling has squared cost at least $c_d D^{4/(4+d)}$. A uniform larger exponent would contradict this as $D\downarrow0$.

These statements use the cost integrals themselves, with integrability and both marginals in the theorem types. Passing to the infimum and taking the square root gives the usual Wasserstein formulation.

[Carrillo and Toscani, Corollary 2.17](https://mate.unipv.it/toscani/publi/Notes_PE_CarrilloToscani.pdf) give a comparison by positive powers using interpolation through first transport cost. [Terzioglu and Murray, Proposition 4.4 and Remark 4.6](https://arxiv.org/abs/2605.00375) give the Hölder comparison, note that the exponent cannot exceed $1/2$ and discuss sharpening comparisons in section 7. Here the exact power depends on dimension and stays the same for every available moment order above two.

## Real orders and one coupling

Let $1\le p<q$, $m=d/2$, $a=q/(q+m)$ and $s=(m+p)a$. Assume that each law places mass at most $M R^{-q}$ outside the open ball of radius $R$, for every $R>0$. Assume also that $D\ge0$ and

$$
\left(\mathbb E_g |\varphi_\mu(g\xi)-\varphi_\nu(g\xi)|^2\right)^{1/2}
\le D|\xi|^p\quad\text{for all }\xi,
$$

where $g$ is Haar uniform on the orthogonal group. This is [`Angular`](../../Core/Analysis/TransportDual/Fourier/Basic.lean). A pointwise bound $d_p\le D$ (`Uniform`) suffices. For arbitrary measures the supremum can be infinite. We use the real-valued `fourierDistance` only with a proof of a finite uniform bound. [Means](../../Core/Analysis/TransportDual/Fourier/Means.lean) proves both implications between existence of that bound at order two and equality of barycentres under finite second moments.

[`comparison`](Comparison.lean) constructs **one** probability coupling $\eta$ with both estimates below. Write $Z=|x-y|$.

$$
\sup_{r>0} r^s \eta\{Z\ge r\}\le C_{d,p,q}M^{1-a}D^a,
$$

$$
\int Z^t\,d\eta\le C_{d,p,q,t}\,M^{(t-pu)/q}D^u,\qquad
u=\min\left(\frac{t}{m+p},\frac{q-t}{q-p}\right)
\quad(0<t<q,\ t\ne s).
$$

The exponents in Lean are [`Scaling.point` and `Scaling.power`](../../Core/Analysis/TransportDual/PowerTailScaling.lean). The costs are [`Scaling.weakCost` and `Scaling.momentCost`](../../Core/Analysis/TransportDual/PowerTailScaling.lean). The strong estimate here excludes $s$. [FourierCritical](../FourierCritical) gives matching upper and lower bounds for the strong cost at $s$, with sharp logarithmic factors. In particular $p<s$, and [`same_order`](Comparison.lean) has $u=2p/(2p+d)$ at $t=p$.

[`sharp_examples`](Sharpness.lean) gives unit-ball pairs for every $p>0$ and every $0<D\le1$ with $d_p\le D$ and, for all couplings,

$$
Z\ge c_{d,p}D^{1/(m+p)}\quad\text{almost surely}.
$$

Thus the power of $D$ is optimal throughout the lower branch $0<t<s$ and in the weak estimate at $s$, even for pointwise observations. No sharp constants are claimed.

## Upper argument

1. [Bump](Bump.lean) and [Convolution](Convolution.lean) average twice against a smooth compact probability kernel with radius $r/2$. In normalized coordinates $x/L$, consider tests of height $H$ supported within radius $5R$, with $r\le R$.
2. [Decay](../../Core/Analysis/TransportDual/Fourier/Decay.lean), [Radial](../../Core/Analysis/TransportDual/Fourier/Radial.lean) and [Estimate](Estimate.lean) majorize a squared Fourier transform by a radial Schwartz decay bound. Rotation averaging uses the mean-square hypothesis on each sphere. Fourier inversion and Cauchy–Schwarz put one kernel in that bound and use Plancherel on the first smoothed test. [Zoom](Zoom.lean) and [Localized](Localized.lean) give a difference of expectations at most
   $C_{d,p} (D/L^p)H (R/r)^m r^{-p}$.
3. [Threshold](Threshold.lean) chooses $R=r^{(m+p)/(q+m)}$. Then $(R/r)^m r^{-p}=r^{-s}=R^{-q}$. The truncation and window losses have the same scale dependence. [Coupling](Coupling.lean) balances $C_{d,p}D/L^p=M/L^q$ and applies the compact simultaneous transport construction, followed by lifting and moment interpolation. Zero tail or Fourier bounds are handled separately.
4. The proof shares the Fourier pairing estimates with [CramerWold](../CramerWold), translation-invariant averaging with [WeakSlicing](../WeakSlicing), and the scale estimates, plan construction and tail interpolation with [MomentSlicing](../MomentSlicing). The original sliced theorem uses order one and an integral codimension. Here the observation order is real and the volume exponent can be a half-integer.

## Lower argument

[Slipantschuk, Herwig, Junge and Koltai, Theorems 3.4 and 3.6](https://arxiv.org/abs/2612.02649) obtain the sharp $2/3$ exponent for first transport on the circle from integer Fourier coefficients. Their lower construction perturbs the uniform density using the derivative of a Rudin–Shapiro polynomial. We use the same classical parallelogram identity in physical space. We need separation of two probability carriers and control at every real frequency, including arbitrarily close to zero, in every dimension.

* [Blocks](../../Core/Analysis/TransportDual/Fourier/Blocks.lean) and [Boxes](../../Core/Analysis/TransportDual/Fourier/Boxes.lean) join pairs of laws in adjacent boxes with a reserved gap $h$. Either pair may be reversed. The lower bound on distance between carriers survives every join.
* [Differences](../../Core/Analysis/TransportDual/Fourier/Differences.lean) starts with two point masses and repeatedly joins a pair to a translated reversal. With $k=\lceil p\rceil$, the signed characteristic function vanishes to order at least $k+1$ at zero, by a product of finite differences. The steps increase geometrically.
* [Flatten](../../Core/Analysis/TransportDual/Fourier/Flatten.lean) uses two pairs at once. For signed characteristic functions $A,B$ and a translation phase $z$, the next pair of differences is $(A+zB)/2,(A-zB)/2$. The sum of squared moduli halves pointwise. Repeat once per coordinate in each of $n$ rounds to gain $2^{-nd/2}$.
* [`mesh`](../../Core/Analysis/TransportDual/Fourier/Mesh.lean) chooses $2^{-n}\le r\le 2^{1-n}$ and $h=c_{d,k}r$. The two carriers fit inside the unit ball, with Fourier difference at most $4r^{d/2}\min(1,(r|\xi|)^{k+1})$. [Obstruction](../../Core/Analysis/TransportDual/Fourier/Obstruction.lean) sets $r=(D/4)^{1/(p+d/2)}$. [Sharpness](Sharpness.lean) pulls the carrier bounds back through each marginal of an arbitrary coupling.
