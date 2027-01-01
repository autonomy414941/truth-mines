# One coupling at the weak endpoint for sliced transport

The Results entry points in `TruthMines.Results.WeakSlicing` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Let $0<m<d$. Let $\mu,\nu$ be arbitrary Borel probability measures on the
closed Euclidean unit ball of $\mathbb R^d$, and put $p=m+1$. Write

$$ S = \mathbb E_P W_1(P_\#\mu,P_\#\nu) $$

for orthogonal projection onto a Haar-random $(d-m)$-plane. There is an
**absolute constant** $C$ such that some coupling $\gamma$ satisfies

$$ \boxed{\quad t^p \gamma\{(x,y): |x-y|\ge t\}\le C^p S
               \qquad\text{for every }t>0.\quad} $$

The coupling is fixed before $t$ is chosen. In even codimension the same
plan also satisfies $\int |x-y|^p\,d\gamma\le C^p S$.
The new case is **odd codimension**, including codimension one for
arbitrarily large $d$. No strong critical moment bound is asserted there.

## Scope and comparison

[Endpoint.lean](Endpoint.lean) proves this as `endpoint` in the namespace
`TruthMines.WeakSlicing`. Lean constructs a probability on the product
and verifies both marginal equalities. The tail uses the real mass of a
closed set. The definition of `sliced` is shared with
[EvenSlicing](../EvenSlicing/README.md). It uses the continuous dual
for projected $W_1$, evaluated after Haar rotation and projection onto
the orthogonal complement of any fixed $m$-plane. The usual interpretation
of the projected cost as an infimum uses compact Kantorovich duality.
The construction of the ambient plan is internal to the proof.

* [Carlier, Figalli, Mérigot and Wang, Theorem 3.1](https://arxiv.org/abs/2510.16465)
  prove $W_1\le C_{d,k} S^{1/(d-k+1)}$ for projections of rank $k$. The
  constant in their section 3 depends on $d,k$. Our tail estimate also
  controls the mean. Integration of $\min(1,C^p S/t^p)$ gives
  $W_1\le 2C S^{1/p}$, uniformly even when $m$ is fixed and $d$ increases.
* For **line projections in fixed dimension** the multiscale matching
  in [Zighem, Theorem 1.3 and section 3](https://arxiv.org/abs/2612.02888)
  already suggests this weak estimate with a dimension-dependent constant.
  Unmatched mass after smoothing at a given scale controls the tail beyond
  a constant times that scale. Remark 3.6 discusses mixed orders, including
  $q=r=1$. The strong critical inequality in odd codimension is outside
  the scope of our result.
* [Zhang, Theorem 1.2](https://hexagonmath.org/2611.01367v1) controls the
  full moment of order $1+d/2$ by the sliced distance of order two for
  lines. The latter can be much larger than $S$ for small transported
  masses. [Niles-Weed and Shkrob, Theorem 1.5](https://arxiv.org/abs/2608.13374)
  use additional hypotheses on the target and a complexity factor.
* The even case follows from the [earlier strong endpoint](../EvenSlicing/Endpoint.lean)
  and duality. It is included to give one statement over all codimensions.
  The proof below also supplies the plan construction in this case.

For context, integrating the tails gives the optimal comparison powers
for lines away from criticality. For $1\le q<p$ the $q$-moment of this
plan is at most $\frac p{p-q}(C S^{1/p})^q$. For $q>p$ it is at most
$\frac{q}{q-p}2^{q-p}C^p S$. At $q=p$ this integration incurs a logarithm
in general. A point mass at zero transported to the mixture of $1-a$ at
zero and $a$ at a unit vector has tail $a$ at $t=1$ and $S\le a$.
Thus the power one on $S$ in the displayed tail bound cannot be raised.
These observations about consequences and optimality are external to Lean.

## Odd codimension

### Inversion with one extra variable

Let $m=2n+1$, $j=n+1$, $V$ the discarded plane, and $e$ a unit vector in
$V^\perp$. Write $\omega_l$ for unit ball volume in dimension $l$.
For a test $f$ supported in the ball of radius four, let

$$ b_f(u,x)=\mathbb E_g\int_V f(x+g^{-1}(z+\sqrt u\,e))\,dz,\qquad u\ge0. $$

At fixed $g$ translate away the component of $gx$ in $V$. This leaves a
test on the retained projection of $gx$, with Lipschitz constant bounded
by $5^m\omega_m\,\mathrm{Lip}(f)$ uniformly in $u$. In particular, with
$\delta(f)=\int f\,d(\mu-\nu)$, we get
$|\delta(b_f(u,\cdot))|\le 5^m\omega_m\,\mathrm{Lip}(f) S$.

For $h=r^2/j$ write

$$ \omega_{m+1}j!h^j S_r f(x) =
\sum_{k=0}^j(-1)^k\binom jk\int_{\mathbb R} b_f(kh+a^2,x)\,da. $$

After rotation averaging the radial argument is $kh+a^2+|z|^2$.
Now $(a,z)$ occupies **even** dimension $m+1$. The
[radial difference identity](../EvenSlicing/Radial.lean) and positive
functional representation give a probability average $S_r$ supported
within distance $r$ of the input. All the $S_r$ commute.

Bounding each term separately would lose a power of $r$. Instead, for
continuous $F$ vanishing for sufficiently large positive arguments, use

$$ \left|\int_{\mathbb R} [F(a^2)-F(h+a^2)]\,da\right|
   \le 4\sqrt h\,\sup_{u\ge0}|F(u)|. $$

The substitution $a\mapsto\sqrt{h+a^2}$ on the positive half-line
gives this by bounding the omitted interval and the Jacobian error.
Use it on the first difference and bound the other $n$ differences by
$2^n$. The elementary volume and factorial estimates then give

$$ r^m |\delta(S_r f)| \le 64^{m+1}\mathrm{Lip}(f)\,S
       \quad (r=256^{-i}). $$

See [RadialLaw](RadialLaw.lean), [Smoothing](Smoothing.lean),
[Translated](Translated.lean), [Abel](Abel.lean),
[Recovery](Recovery.lean) and [OneScale](OneScale.lean).

### Simultaneous control of continuous costs

For $t>0$ the charge
$c_t(r)=\min(t r^m,r^{m+2}/t)$ dominates $t^p\mathbf 1_{r\ge t}$.
With $r_i=256^{-i}$ we have

$$ \sum_{i=0}^N \frac{c_t(r_i)}{r_i^p}
   =\sum_{i=0}^N \min(t/r_i,r_i/t)\le 4. $$

[Threshold](Threshold.lean) and the [shared geometric sum](../../Core/Analysis/GeometricBand.lean) proves this uniformly in $N,t$.
The class in [Profiles](Profiles.lean) includes all nonnegative finite
linear combinations of these charges. An admissible cost $c$ of budget
$B$ has $c(r)/r$ increasing and $c(r)/r^{m+2}$ decreasing, in the
nonstrict sense on $r>0$. It satisfies $c(r)\le B r^p$ and, for odd $m$,
$\sum_{i=0}^N c(r_i)/r_i^p\le B$.

Normalize any feasible continuous dual pair as $u,-v$ with $\min v=0$.
Use the [shared envelope construction](../EvenSlicing/Envelope.lean)
with penalty $c(4r)$ to get a midpoint $F$ and gap $D$, supported on
the ball of radius three. Let $H_i$ be one minus the clipping of
$D/c(256r_i)-1$ to $[0,1]$, with $H_{N+1}=0$. Then $H_0=1$.
Use $S_i$ for $S_{r_i}$ in the rest of the proof. Set

$$ a_i = S_i H_i - S_{i+2}H_{i+1},\qquad
   G_N=\sum_{i=0}^N S_{i+1}(F a_i). $$

The [partition](../EvenSlicing/Partition.lean) and
[approximation](../EvenSlicing/Approximation.lean) shared with the
even proof give $a_i\ge0$, $\sum_i S_{i+1}a_i=1$ and
$u-c(4r_{N+1})\le G_N\le v+c(4r_{N+1})$ on the unit ball.

Write $[F,S]H=F\,S H-S(FH)$. Commutation telescopes the new terms,

$$ G_N=S_1 S_0 F+
 \sum_{i=0}^N S_{i+1}\big([F,S_i]H_i-[F,S_{i+2}]H_{i+1}\big). $$

Each commutator averages increments
$(F(x)-F(x+z))H_k(x+z)$. Where its cutoff is nonzero, the gap bound
controls local variations of $F$. The cutoff has Lipschitz constant
at most $272^{m+2}/(256r_k)$. The product estimate bounds each
commutator's Lipschitz constant by
$A^{m+2} c(r_{i+1})/r_{i+1}$ for an absolute $A$.
The resulting tests vanish outside the radius-four ball.
The single-scale inequality now charges $c(r_{i+1})/r_{i+1}^p$
times a common factor. Summing costs at most $B$ times this factor.
The coarse term has the same bound. Letting $N\to\infty$ gives the
dual estimate. See [Commutator](Commutator.lean),
[Oscillation](Oscillation.lean), [Rate](Rate.lean),
[ScaleCharge](ScaleCharge.lean) and [Budget](Budget.lean).

### Passing to one probability

[TransportPlans](../../Core/Analysis/TransportPlans.lean) proves simultaneous
compact-space duality for a cone of moment constraints. For every
nonnegative combination, [Dual](Dual.lean) verifies that feasible pairs
have payoff at most the combined allowance. This consistency lets us
extend the functional on constants to a positive functional on all
continuous functions of a pair, with the marginal and moment constraints.
Riesz–Markov representation gives the coupling. Applying its moment bounds
to each $c_t$ proves the tail inequality for all $t$ at once.
