# The sharp positive-parameter region for reciprocal gamma Turánians

Let \(h=(h_k)_{k\ge0}\) be a nonzero nonnegative log-concave sequence whose positive support is an interval of integers. For \(u>0\) put
\[
 F_u(x)=\sum_{k\ge0}\frac{h_k x^k}{\Gamma(k+u)}.
\]
These functions are entire in \(x\). Indeed, on an infinite support the consecutive positive ratios of \(h\) are nonincreasing, so \(h_k\le C A^k\) for suitable \(C,A>0\). The gamma recurrence then gives absolute, locally uniform convergence, also locally uniformly in \(u>0\). Finite support gives polynomials.

**Theorem.** Fix \(a,\alpha,\beta>0\), put \(b=a+\alpha,\ c=a+\beta,\ d=a+\alpha+\beta\), and set
\[
 D_h(x)=F_b(x)F_c(x)-F_a(x)F_d(x).
\]
The following are equivalent.

1. \(d\ge1\).
2. Every admissible \(h\) has \([x^m]D_h\ge0\) for every \(m\ge0\).
3. Every admissible \(h\) has \(D_h(x)\ge0\) for every real \(x\ge0\).

In the first case the coefficient is strictly positive precisely when \(h_kh_{m-k}>0\) for some \(0\le k\le m\). In the case \(d<1\), take \(h_k=1\) for every \(k\). Then the coefficients of \(D_h\) have exactly one sign change (zeros omitted), from positive to negative, and \(D_h\) has exactly one positive real zero, which is simple.

Kalmykov and Karp proved the discrete-shift inequality in Theorem 2 and asked about arbitrary positive shifts in Conjecture 1. Liu refuted both the unrestricted function and coefficient assertions and proved their failure for the unit sequence throughout \(d<1\), with the asymptotics below. The contribution here is the matching sufficiency theorem, including \(a<1\le d\), and the sign-change result. The coefficient clause as originally printed also permits negative base parameters. Our classification concerns \(a>0\). [Kalmykov and Karp, p. 9](https://arxiv.org/pdf/1206.4814#page=9) · [Liu, manuscript and source](https://doi.org/10.5281/zenodo.22729164)

## An integral for all degrees

Take \(h_k=1\) and write \(D=D_h\). For \(1<z<2\) put
\[
 K_{u,v}(z)=\frac{1}{\Gamma(u-1)\Gamma(v-1)}
       \int_{z-1}^1 t^{u-2}(z-t)^{v-2}\,dt,\qquad L=K_{b,c}-K_{a,d}.
\]
The reciprocal gamma at zero is zero. The common representation is
\[
 m![x^m]D=\int_1^2(2-z)^m L(z)\,dz,\qquad
 D(x)=\int_1^2 e^{(2-z)x}L(z)\,dz. \tag{1}
\]
For \(u>1\) the beta integral gives \(F_u(x)=\int_0^1 e^{x(1-t)}t^{u-2}\,dt/\Gamma(u-1)\) term by term. For \(a>1\) multiply the two integrals in each product. On \(0<z=t+s<1\), integrating over the full section gives \(z^{u+v-3}/\Gamma(u+v-2)\). The two contributions cancel since \(a+d=b+c\). The triangle \(1<t+s<2\) gives (1).

For fixed positive shifts each coefficient identity continues holomorphically to \(\operatorname{Re}a>0\). The left side is a finite sum of products of reciprocal gammas. On the triangle, the section at \(t\downarrow0\) has length \(t\) and \(s\) stays bounded away from zero, so the integral at that corner is dominated by a constant times \(\int_0^{1/2}t^{\operatorname{Re}u-1}dt\). The corresponding estimate at \(s=0\) uses \(v\). These estimates are uniform on compact subsets of the half-plane, also proving \(L\in L^1(1,2)\) at every real parameter under consideration. Summing the coefficient identities gives the exponential identity by dominated convergence.

## Comparing central beta integrals

The substitution \(y=t/z\) gives the central interval \([1-1/z,1/z]\). Fold at \(1/2\). Apart from the common \(z^{u+v-3}\), the absolute density on the left half is
\[
 \frac{2[y(1-y)]^{(u+v)/2-2}}{|\Gamma(u-1)\Gamma(v-1)|}
 \cosh\!\left(\frac{|u-v|}{2}\log\frac{1-y}{y}\right).
\]
When both prefactors are nonzero, the ratio of the outer density (parameters \(a,d\)) to the inner density (parameters \(b,c\)) increases strictly with \(w=\log((1-y)/y)>0\). Indeed \(|a-d|>|b-c|\), and \(q\tanh(qw)\) is strictly increasing in \(q\ge0\). The integral ratio
\[
 R(z)=|K_{a,d}(z)|/|K_{b,c}(z)|
\]
is a weighted average of that density ratio over \(1-1/z\le y\le1/2\), with the common power of \(z\) cancelled. It is continuous on \(1<z<2\), since both integrands are continuous on compact subintervals of \(0<y<1\) and the denominator is positive. Increasing \(z\) removes the largest values of the ratio. Thus \(R\) strictly decreases.

Always \(\int_1^2L=D(0)>0\), by strict convexity of \(\log\Gamma\): \(b,c\) are strictly between \(a,d\) with the same sum. For \(d\ge1\) the possibilities are as follows.

* If \(a>1\), both kernels are positive and \(R(1+)=1\) by the full beta integral. Hence \(L>0\).
* If \(a=1\) or \(d=1\), the outer kernel vanishes while the inner kernel is positive. For \(d=1\) both inner gamma factors have arguments in \((-1,0)\).
* If \(a<1<d\), the outer kernel is negative. A nonnegative inner kernel gives \(L>0\), including when \(b=1\) or \(c=1\). If the inner kernel is negative, \(L=|K_{b,c}|(R-1)\). It can only change sign from positive to negative. If it changes at \(z_0\), then \(((2-z)^m-(2-z_0)^m)L(z)\ge0\). Adding back \((2-z_0)^m\int L>0\) proves strict positivity of the moment. With constant sign, strict positivity follows directly from \(\int L>0\).

This proves positivity in every degree for unit weights. For general \(h\), fix \(m\) and set \(w_k=h_kh_{m-k}\). These weights are symmetric and nondecreasing up to the middle: on positive support this follows by comparing the consecutive ratios at \(k+1\) and \(m-k\), and interval support allows only initial zeros on the increasing half. Write
\[
 w_k=\sum_{j=0}^{\lfloor m/2\rfloor}(w_j-w_{j-1})\,{\bf1}_{\{j\le k\le m-j\}},\qquad w_{-1}=0.
\]
In the Cauchy product the sum over each such interval is the unit-weight coefficient of degree \(m-2j\) with each of \(a,b,c,d\) increased by \(j\). Its upper endpoint \(d+j\ge1\) ensures strict positivity. This proves the coefficient statement, including its exact support, and summing gives the function inequality.

## Failure below the boundary

Let \(d<1\) and keep unit weights. Both kernels are positive. With \(s=z-1\downarrow0\), the unnormalized integral for \(K_{u,v}(1+s)\), for \(0<u,v<1\), is
\[
 \frac{s^{u-1}}{1-u}+\frac{s^{v-1}}{1-v}+O(1).
\]
Indeed on \(s\le t\le(1+s)/2\), the factor \((1+s-t)^{v-2}\) equals \(1+O(t)\) uniformly for small \(s\). Reflection gives the other endpoint. Since \(a<\min(b,c,d)\), the outer endpoint with exponent \(a-1\) dominates. The gamma recurrence gives
\[
 L(1+s)\sim C s^{a-1},\qquad C=\frac1{\Gamma(a)\Gamma(d-1)}<0. \tag{2}
\]
In the first integral of (1) the comparison integral is \(B(a,m+1)\). In the second, factoring out \(e^x\), it is \(\int_0^1 e^{-sx}s^{a-1}ds\sim\Gamma(a)x^{-a}\). In each comparison, on \(0<s<\eta\) the relative error in (2) can be made arbitrarily small; on \(\eta\le s\le1\) the integrable remainder has exponentially small contribution. Hence Liu's two asymptotics follow from the same triangle:
\[
 [x^m]D\sim\frac1{\Gamma(d-1)\Gamma(m+a+1)},\qquad
 D(x)\sim\frac{e^x x^{-a}}{\Gamma(d-1)} .
\]
This proves necessity for both universal inequalities.

Moreover \(L=K_{b,c}(1-R)\), so the strict decrease of \(R\), negativity near one, and \(\int L>0\) give a unique interior crossing \(z_0\), from negative to positive. Put \(t_0=2-z_0\). In (1), dividing the moment by \(t_0^m\) gives the weight \(((2-z)/t_0)^m\). As \(m\) increases, that weight increases on the negative part of \(L\) and decreases on the positive part. Thus the rescaled moments strictly decrease. They start positive and end negative by (2). Similarly \(e^{-t_0 x}D(x)=\int e^{(z_0-z)x}L(z)\,dz\) has strictly negative derivative at every real \(x\). It starts positive at zero and is negative for sufficiently large \(x\), proving uniqueness and simplicity of the positive zero.

## Sharp half-line for log-concavity

For every \(u_0\ge1\) and \(x\ge0\), \(u\mapsto F_u(x)\) is log-concave on \([u_0,\infty)\) for every admissible \(h\). Equal shifts give the midpoint inequality, and continuity gives log-concavity. For \(x>0\), every nontrivial midpoint inequality is strict, so log-concavity is strict. At \(x=0\) the function is \(h_0/\Gamma(u)\), including the identically zero case with the usual multiplicative convention.

For \(0<u_0<1\) take \(a=u_0\) and \(\alpha=\beta=(1-u_0)/4\). Then \(d=(1+u_0)/2<1\). Unit weights violate the midpoint inequality for every sufficiently large \(x\). This proves the half-line is sharp.

The [verification record](audit.md) describes the reproducible finite checks. Search records cover the [original problem](prior-work.md), [coefficient inequalities](prior-coefficients.md), [parameter boundary](prior-shift-region.md), and [sign changes](prior-sign-changes.md).
