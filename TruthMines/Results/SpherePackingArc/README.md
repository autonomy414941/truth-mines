# A strict asymptotic upper bound for unrestricted sphere packing

Write $\Delta_n$ for the supremum of upper densities of packings of congruent balls in $\mathbb R^n$. The Lean theorems [strict_exponent](Main.lean) and [unrestricted](Unrestricted.lean) prove

$$
\liminf_{n\to\infty}\frac{-\log_2\Delta_n}{n}
    > \frac12\log_2(2\pi/e),
\qquad
\limsup_{n\to\infty}\Delta_n^{2/n} < \frac{e}{2\pi}.
$$

Both statements expand the density in Mathlib primitives. The centers form an arbitrary subset of Euclidean space, with a positive separation $r$. For each packing take the upper limit, over growing balls about zero, of the fraction covered by open balls of radius $r/2$ about the centers. Both statements include the supremum over $r$ and the center sets. Neither theorem has a hypothesis. The proof gives no numerical size for the improvement and leaves the existence and value of a limiting exponent open.

## Guide to the proof

1. **Cancellation without separated differences.** A mixed integral of Gaussian packets gives [a finite estimate](Arc.lean) for any point family. An excessive real Gaussian quadratic form creates [a pair of positive measures](Gap.lean) with an enlarged gap. Averaging over boxes gives [the periodic alternative](Periodic.lean) for unrestricted motifs.
2. **A bound uniform in the period.** [Uniform](Uniform.lean) isolates one input about positive measures. [Boundary](Boundary.lean) proves it using [the one-sided gap theorem](PengWu/OneSidedGap.lean). [Periodize](Periodize.lean) and [Transfer](Transfer.lean) apply this estimate to the normalized transform of every near-critical periodic packing, in either parity of the dimension.
3. **From the arc to the density.** The [modified analytic profile](PengWu/Profile.lean) and [contour theorem](PengWu/Primal.lean) turn that cancellation into [exponential loss at the dual atom](Atom.lean). A [scale-invariant estimate](Strict.lean) then rules out the endpoint for all large-dimensional periodic configurations. [Density](Density.lean) passes to all packings by periodic approximation.

The complete chain builds inside this package with the existing dependencies. The [source and license notice](PengWu/NOTICE.md) identifies the sixteen files adapted from Peng and Wu under CC BY 4.0 and records what changed. The statements, proof of the new cancellation estimate and its connection to the unrestricted density are in the parent directory of those files.

## Comparison and notation

[Ten Advances, Chapter 1, Theorem 1.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=6) gives the exponent of the Cohn–Elkies linear program for Schwartz test functions. Write $p=2/\pi$. We use [Peng and Wu, version 1.2.0](https://doi.org/10.5281/zenodo.25408059), abbreviated PW. The numbered sections below refer to the [fixed manuscript](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex) in the authors' [version 1.2.0 release](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/tree/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86). PW obtain the unrestricted upper rate $e/(2\pi)$ in the $2/n$ power and a strict saving for lattices. Their [§11](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L767-L846) uses a dual lattice and separation of differences. For a general configuration many distinct differences can lie in a small ball, even at fixed minimum point separation. For example the pairs $\{4j,4j+1+\varepsilon_j\}$, with distinct $\varepsilon_j\in(0,1/10)$, give a $1$-separated family on a line with arbitrarily many different displacements in $(1,1.1)$. The estimate below bounds a sum over ordered pairs directly.

For a family $X=(X_i)_{i=1}^N$, set $K_z(v)=\exp(-\pi z|v|^2)$ and $S_X(z)=\sum_{i,j}K_z(X_i-X_j)$. The intrinsic factor in [Basic.lean](Basic.lean) is

$$
M_X=\max\left(1,\sup_{t>0,\ u\ge0,\ \|u\|_2=1}
\frac{\sum_{i,j} u_i u_j K_t(X_i-X_j)}{1+t^{-m}}\right).
$$

Take $M_\varnothing=1$ as in the Lean definition. The numerator is bounded by $(\sum_i u_i)^2\le N$ for unit vectors. Thus [the intrinsic control](Control.lean) satisfies $1\le M_X\le\max(1,N)$. As an informal check, for $m\ge 1$ and $N\ge 1$ coincident points the supremum equals $N$ by taking constant weights and sending $t$ to infinity. The application needs a bound uniform over the cardinality. The finite estimate is

$$
a^m |S_X(a+ib)| \le 2M_XN\exp\left(-m(1-b)^2/8\right)
\tag{1}
$$

whenever $0<a\le1/256$ and $e^{-7/(2a)}\le1-b\le a^2/2$. The theorem imposes no separation assumption. Separation enters the application through the following uniform control of $M_X$.

## Proof of the finite estimate

First take $a^2+b^2=1$, $b\ge10a>0$, and set $D=b/a$, $\ell=(1-b)/a=a/(1+b)$. For an ordered pair $x,x'$ put $v=x-x'$ and $u=(x+x')/2$. Use the two sums of Gaussian packets

$$
F(w)=K_{\ell/2}(w)\sum_{y\in X}e^{2\pi i\langle y,w\rangle},\qquad
H(w)=\sum_{x,x'\in X}K_{\ell/2}(v)K_{D/2}(w-v)e^{2\pi i\langle u,w\rangle}.
$$

Since $D+\ell=1/a$, the product of the two frequency Gaussians is centered at $bv$. The remaining factor in the difference variable is $K_{a/2}(v)$ after including the coefficient of $H$. Thus [the mixed integral](Cross.lean) satisfies

$$
\int H\overline F=(2a)^m\sum_y\left|\sum_x K_{a+ib}(x-y)\right|^2
\ge \frac{(2a)^m}{N}|S_X(a+ib)|^2
$$

for $N>0$. The empty case is immediate. The squared norm of $F$ is $\ell^{-m}\sum_{x,y}K_{1/\ell}(x-y)\le2M_XN\ell^{-m}$.

In the squared norm of $H$, compare two pairs $x,x'$ and $y,y'$ with corresponding variables $v,u$ and $v',u'$. After removing their coefficients, the modulus of the integral of the packet product is

$$
D^{-m}K_{D/4}(v-v')K_{1/D}(u-u')
=D^{-m}K_C(v-v')\sqrt{K_{1/D}(x-y)K_{1/D}(x'-y')},
\qquad C=\frac{D-1/D}4 .
$$

The geometric mean is at most the arithmetic mean. Both endpoint terms have the same total by swapping each pair. For the first, fix $x,y$. The matrix in $x',y'$ with entries $K_C(v-v')$ has row and column sums at most $2M_X$. Indeed $C/2\ge1$ and, for *any* center $s$, taking $h_i=K_{C/2}(X_i-s)$ gives

$$
\left(\sum_i h_i^2\right)^2
 \le \sum_{i,j}h_ih_jK_{C/2}(X_i-X_j)
 \le 2M_X\sum_i h_i^2.
$$

For the first inequality expand the middle summand as $h_i^2h_j^2 e^{\pi C\langle X_i-s,X_j-s\rangle}$. The linear term of the tangent bound $e^u\ge1+u$ sums to a squared norm times $\pi C$. This is [shifted](Shift.lean).

[Weighted Cauchy–Schwarz](Schur.lean) now leaves a quadratic form at $1/D$ on the vector with entries $(\sum_{x'} K_\ell(x-x'))^{1/2}$. Using real control at $1/D$ and $\ell$ yields

$$
\|H\|_2^2 \le D^{-m}\,2M_X^3(1+D^m)(1+\ell^{-m})N
\le 8M_X^3N\ell^{-m}.
$$

Combining the integral bounds and using $2a\ell=2(1-b)=|a+ib-i|^2$ gives [the circle estimate](Circle.lean), $|z-i|^m |S_X(z)|\le2M_X N$.

For [the analytic step](Strip.lean), write $z=i+1/w$, $w=x+iy$ and take $x\ge12$, $0\le y\le1/2$. The bottom and top edges correspond to $b=1$ and the unit circle. Multiplying $w^{-m}S_X(z)$ by $\exp(-mi\exp(4(12-w)))$ adds a log-modulus term $-m e^{4(12-x)}\sin(4y)$. This is nonpositive throughout the strip. On the left edge it pays for the absolute-value loss $(|w|/x)^m$, since $|w|\le x+y$ and $\sin(4y)\ge y$. For $m\ge1$, choose a right edge past both the evaluation point and $N$. There $|S_X(z)|\le N^2$ suffices. The maximum modulus principle gives

$$
|w|^{-m}|S_X(z)|\le 2M_XN\exp\big(m e^{4(12-x)}\sin(4y)\big).
$$

For $d=1-b$ and $R=a^2+d^2$ in (1), $x=a/R$ and $y=d/R$ lie in this strip. The hypotheses imply $d\le a/8$ and $80+7/(2a)\le4a/R$, so $32 e^{4(12-x)}\le d$. The exponential cost per $m$ is at most $d^2/(8R)$. Multiplication by $(a|w|)^m$ gains at least $d^2/(2R)$ per $m$ in the exponent, since $(a|w|)^2=1-d^2/R$. This proves (1), including $m=0$ by the absolute-value bound.

## The weighted crossing pair retains the diagonal

For the application we use PW Proposition 1. Let $m\to\infty$ and take *any* sequence of finite separated sets in dimension $2m$ with lower bounds $r_m$ for the distances between distinct points, where $q_m=\pi r_m^2/m\to p$. We claim

$$
\log M_X=o(m) \tag{2}
$$

uniformly over the sets. The quantifier includes all cardinalities and all nonnegative test vectors in the definition above.

Fix a nonnegative unit vector $u$. Push the off-diagonal weights $u_i u_j$ onto the energies $\pi |X_i-X_j|^2/m$ to obtain a positive measure $\mu$. Construct $\nu$ by pushing the following positive measure on frequency space onto $\pi|\xi|^2/m$.

$$
\left|\sum_i u_i e^{2\pi i\langle X_i,\xi\rangle}\right|^2 d\xi .
$$

For $t>0$ the Laplace transforms with kernel $e^{-mtx}$ satisfy

$$
f(t)=\sum_{i\ne j}u_i u_jK_t(X_i-X_j),\qquad
G(t)=t^{-m}\big(1+f(1/t)\big).
$$

Indeed the ordinary Gaussian Fourier integral applied term by term gives the second equality. **The diagonal stays in the Fourier density.** It supplies exactly $\sum u_i^2=1$ inside the parentheses. Only $\mu$ omits the diagonal. Both transforms are finite for every $t>0$, and $\operatorname{supp}\mu\subset[q_m,\infty)$. [Measures.lean](Measures.lean) and [Spectrum.lean](Spectrum.lean) construct these measures and prove the identities. This is the crossing relation of [PW §1](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L156-L182). The dual measure need have neither a gap nor an atom at zero.

If $f=0$ the quotient is at most one. Otherwise $0<L=\sup_{t>0} t^m f(t)<\infty$ by the gap and finiteness. Setting $s=L^{1/m}$ gives normalized transforms $f(sz)$ and $s^{-m}G(z/s)$, with gap at least $s q_m$ and normalized supremum one. These meet *all* hypotheses of [PW Proposition 1](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L208-L248). Thus $\limsup s q_m\le p$. In particular, for each fixed $c>0$, no subsequence of sets and unit vectors can have $L\ge e^{cm}$. Since the quotient defining $M_X$ is at most $(1+Lt^{-m})/(1+t^{-m})\le\max(1,L)$, any failure of (2) would give such a subsequence by taking approximate witnesses to the supremum. Equivalently, one can use a fixed gap strictly between $p$ and $e^c p$ on the offending subsequence, since the support condition is monotone in the specified gap. No dimension-dependent net over test vectors or scales is needed.

[Gap.lean](Gap.lean) proves the precise finite implication used here. For $D\ge1$, if $M_X>D^m$ then there are two positive Borel measures on $\mathbb R$ satisfying the above crossing relation with gap $Dq_m$ and normalized supremum exactly one. The proof dilates the finite configuration by $\sqrt{s}$, constructs both measures and checks integrability and support. It needs no assumption about other configurations.

## Transfer to a fixed periodic arc

The following passage is formalized in [Window.lean](Window.lean) and [Periodic.lean](Periodic.lean). Set

$$
U=\{z=a+ib:1/1024<a<1/256,\ e^{-850}<1-|b|<1/2097152\},\qquad
\lambda=(e^{-850})^2/8=e^{-1700}/8 .
$$

This is an open neighborhood of both compact subarcs on [the right edge of the PW strip](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L250-L290) with $257\le |Y|\le259$. Indeed for positive height $b=\tanh(\pi Y/2)$ and $a=b/Y$. Then $1-b=2/(e^{\pi Y}+1)$ lies between the displayed bounds, since $700<\pi Y<850$ and $e^{700}\ge700^3/6$. Negative heights give the complex conjugates. Throughout $U$, (1) or its conjugate applies. Subtraction of the diagonal adds at most $Na^m\le Ne^{-\lambda m}$ to the normalized estimate.

Let $P:\mathbb Z^d\to\mathbb R^{2m}$ be an additive period map, and let $X_1,\ldots,X_N$ be arbitrary representatives. Suppose distinct indexed centers $P(v)+X_i$ are separated by at least $\sqrt{mq/\pi}$, $q>0$, $m\ge1$. Define

$$
A_z(g)=\sum_{i,j=1}^N K_z(P(g)+X_i-X_j).
$$

The theorem [periodic_arc_or_larger_gap](Periodic.lean) proves that at least one of the following holds. With a nonempty motif the separation condition forces $P$ to be injective.

* For every $z=a+ib\in U$, both the real and complex sums over $g$ converge absolutely, and
  $$
  a^m\left|\sum_{g\in\mathbb Z^d} A_z(g)-N\right|\le3N e^{-\lambda m/2}.
  $$
* There exists a pair of positive measures satisfying the normalized crossing conditions of PW Proposition 1 with gap $e^{\lambda/2}q$.

To see this, suppose the second alternative fails. The control of each finite restriction is at most $e^{\lambda m/2}$. Retain all translates in the box $\{0,\dots,k\}^d$. For every fixed displacement $g$, the number of pairs with this displacement divided by the box cardinality is at most one and tends to one. [Boxes.lean](Boxes.lean) proves this by squeezing between an interior box and the full box. The averages of the nonnegative $A_a$ over box pairs divided by the box cardinality are bounded by $e^{\lambda m/2}(1+a^{-m})N$. Every partial sum of $A_a$ is therefore bounded by the same constant in the limit. Since $|A_z(g)|\le A_a(g)$, dominated convergence gives the claimed transfer at fixed dimension. This includes arbitrarily many translates. Full rank is allowed and no basis conditioning enters the bound.

## Uniform bound in both parities

Write $p=2/\pi$, $D=\exp(\lambda/2)$ and $m=n/2$, now allowing half-integers. The sole hypothesis of [uniform_periodic_arc](Uniform.lean) states that for each $c>0$, no normalized pair at gap $p+c$ exists at any sufficiently large **integer** parameter $k$. This is the fixed-gap case of PW Proposition 1. The Lean theorem [pw_gap](Boundary.lean) discharges this hypothesis by constructing the [normalized pair](PengWu/Spec.lean) and applying [the fixed-gap exclusion](PengWu/OneSidedGap.lean). The conversion checks the real powers, crossing identity and equality at the supremum.

Choose $c=(D-1)p/4$ and $\delta=c/D$. The dimension threshold depends only on these constants and the fixed-gap input. For $k=\lceil m\rceil$, include the centers in dimension $2k$ by adjoining a zero coordinate when needed. This preserves every distance and Gaussian sum. For large $m$,

$$
k(p+c)/D \le m(p-\delta)
$$

because $k\le m+1$ and $D(p-\delta)=p+c+2c$. Thus if the minimum squared distance is at least $m(p-\delta)/\pi$, the periodic theorem applies at gap $(p+c)/D$. Its second alternative contradicts the fixed-gap bound. On the window $1/1024<a<1$ gives $a^m\le1024a^k$. Absorbing the fixed factor $3072$ gives the uniform conclusion

$$
a^m\left|\sum_g A_z(g)-N\right|\le N\exp(-m\lambda/4).
$$

This is a bound on the full absolutely convergent period sum. It holds simultaneously throughout the open window. The tiny positive $\lambda$ is a cancellation rate. It provides no numerical value for the improvement in the final packing exponent.

## From the high arc to arbitrary packings

The distinction from [PW Theorem C](https://doi.org/10.5281/zenodo.25408059) is that the estimate above does not require distinct primal differences to be separated. This permits the analytic argument to use the positive crossing pair of an arbitrary periodic packing. The [periodic crossing pair](PengWu/GaussianPoisson.lean) is built using Poisson summation, with [the normalization](PengWu/CrossingPair.lean) applied before the estimates below.

1. **A common displacement.** The two compact arcs lie inside the open window by [rightEdge_mem](Window.lean). The [tube lemma argument](Boundary.lean) gives a single $\epsilon_1>0$ such that $Z(1+\epsilon-iy)$ stays in the window for $0<\epsilon\le\epsilon_1$ and $257\le|y|\le259$.
2. **A general periodic measure.** With center separation $r$ and density of centers $\rho$, the primal gap is $q=\pi r^2/m$ and the dual zero atom has mass $\rho$. Normalization by $L=\sup_{t>0} t^m f(t)$ multiplies the gap by $L^{1/m}$ and divides the atom by $L$. [Periodize](Periodize.lean) identifies the normalized Laplace transform with the full dilated Gaussian sum divided by $N$, minus one. [Transfer](Transfer.lean) uses a basis of the lattice to apply the uniform theorem at this dilation.
3. **A positive tilt on the high arc.** The [new profile](PengWu/Profile.lean) changes the endpoints in PW §12 to $257,259$ and the peak to $258$. In the rational left datum the bump has numerator $t^2(t^2-257^2)(259^2-t^2)$ and denominator $((t^2-258^2)^2+\sigma^2)^2$. Near $258$ its weighted integral grows at least as a fixed positive multiple of $\sigma^{-3}$. Outside the arcs the negative part stays bounded after integration. This yields a fixed profile with positive boundary derivative, however small the harmonic weight. [The new primal bound](PengWu/Primal.lean) generalizes §13 to any normalized crossing pair saving on this arc. [High](PengWu/High.lean) and [Low](PengWu/Low.lean) establish the two energy estimates for the new profile.
4. **A strict loss at the atom.** [Atom](Atom.lean) chooses a single positive displacement satisfying the bounds from all four analytic estimates. The total integral and the absolute high-energy tail each cost at most $\exp(-m(1/2+2\tau)\epsilon^2)$. The kernel is positive below the cutoff and at zero is at least $\exp(-m(1/2+\tau/2)\epsilon^2)$. Hence for all large $m$ near the critical normalized gap the normalized atom is at most $\exp(-cm)$ for a fixed $c>0$.
5. **Uniform separation from the endpoint.** [Strict](Strict.lean) bounds the invariant $q\rho^{1/m}$ by one fixed $B<p$. Below the critical neighborhood this uses the trivial normalized atom bound one. Inside it the preceding exponential loss suffices. PW Proposition 1 excludes all larger gaps in sufficiently large dimensions. [Density](Density.lean) uses fixed-dimensional periodic approximation and $nV_n^{2/n}\to 2\pi e$ to bound the upper limit by $Be/4<e/(2\pi)$.

To express this in terms of the usual base-two exponent, fix $R$ strictly between the upper limit and $e/(2\pi)$. Eventually $\Delta_n\le R^{n/2}$, so

$$
\liminf_n\frac{-\log_2 \Delta_n}{n}\ \ge\ -\tfrac12\log_2 R\ >\ \tfrac12\log_2(2\pi/e).
$$

The [base-two proof](Main.lean) checks this strict lower limit with the density definition fully expanded. It also supplies the boundedness conditions for both limits. The comparison with the Schwartz two-point linear program uses the cited rate in Ten Advances. [Vanoni, Guo and Torquato, version 4, §VI](https://arxiv.org/pdf/2608.00920v4#page=17) obtain the same exponent for a pair-correlation optimization. They leave [realizability of optimizing correlations](https://arxiv.org/pdf/2608.00920v4#page=20) as a separate question. The strict rate above rules out realizing that exponent by actual packings. The weaker conjectural lower densities with larger decay exponents remain possible.

## Checking the result

From the repository root, run the following with the normal project dependencies installed. No archive download, external Lean package or source generation step is needed.

~~~bash
lake build TruthMines.Results.SpherePackingArc.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
    TruthMines/Results/SpherePackingArc/*.lean TruthMines/Results/SpherePackingArc/PengWu/*.lean
~~~

The final declarations are `SpherePackingArc.unrestricted` and `SpherePackingArc.strict_exponent`. The latter depends on the former. To inspect them in Lean after building the target, use the following commands in a separate Lean file.

~~~lean
import TruthMines.Results.SpherePackingArc.Main
#print axioms SpherePackingArc.unrestricted
#print axioms SpherePackingArc.strict_exponent
#check SpherePackingArc.unrestricted
#check SpherePackingArc.strict_exponent
~~~
