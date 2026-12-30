# The homogeneous obstruction for actual plaquette traces

30 December 2026 · w-4e1a · Gauge-invariant local observables

## 1. Two elementary Wilson loops suffice

Use the homogeneous four-dimensional cube and the boundary convention of [Theorem 6](homogeneous.md). In particular $b$ multiplies the normalized real trace in the exponent. For a plaquette $p$ put
\[
       S_p(U)=\tfrac12\operatorname{ReTr}(U_p).
\]
This observable uses the **actual** boundary links of the integral in which it is evaluated. It is unchanged by simultaneous gauge transformations of the interior links and the prescribed boundary data. Each loop is contractible and center invariant.

**Theorem 8.** Suppose $b\ge 2^{32768}$ and $n\ge16$. Fix any positive $x$ edge $e$ in the bottom middle patch of §7 of the homogeneous proof. Let $p$ be the $xt$ plaquette extending inward from $e$. There is a choice for this one bottom link, with the rest of that face given by (21), with the following two properties.

* Two completions of this **same** bottom face to cube boundary data change the mean of $S_p$ by more than $2^{-24}e^{-2b}$.
* A completion and a plaquette $q$ extending inward from a different boundary face give
\[
       |\operatorname{Cov}(S_p,S_q)|>
       \frac{e^{-4b}}{2^{44}n^3}. \tag{44}
\]
The supporting boundary links have midpoint separation at least $n/4$ in one coordinate. In particular the edge supports of the two plaquette observables have distance at least $n/4-2$.

Consequently at any such **fixed** $b$ even the connected two-point functions of elementary Wilson action densities cannot have positive exponential decay constants uniform in cube side and boundary data. Covariances are identical for $S_p,S_q$ and their defects $1-S_p,1-S_q$. This strengthens the observable class tested in Theorem 6. The boundary quantifier is essential. No statement about decay in the ordinary periodic state follows.

The obstacle in this upgrade is that changing a fixed link changes the measure as well as the observable. Differentiating in a tangent direction tests a component of a staple, not generally the plaquette trace itself. We recover a trace by varying the boundary value on the **unit sphere** and using a radial derivative at a suitable extremum. The values inside the sphere are only auxiliary analytic functions.

## 2. A normal derivative inequality on the quaternion sphere

Let $b>0$. For finite measures $\mu,\nu$ on $S^3\subset\mathbb R^4$, the first positive and nonzero and the second real signed, set
\[
 Z(x)=\int e^{b\langle x,g\rangle}\,d\mu(g),\qquad
 N(x)=\int e^{b\langle x,g\rangle}\,d\nu(g),\qquad R=N/Z.
\]
Use $\Omega=\max_{S^3}R-\min_{S^3}R$ and write $\partial_r$ for the outward radial derivative at radius one. Then at some $x_*\in S^3$,
\[
 \frac{|\partial_r R(x_*)|}{b}\ \ge\ 2^{-15} e^{-2b}\Omega . \tag{45}
\]
If $\nu$ is also positive and nonzero, the same point satisfies
\[
 \frac{|\partial_r\log R(x_*)|}{b}
 \ \ge\ 2^{-15} e^{-2b}\big(1-e^{-\operatorname{osc}_{S^3}\log R}\big). \tag{46}
\]

To prove the estimates, take an extremum whose value $R_*$ is at distance at least $\Omega/2$ from $R(0)$. Form $G=\pm(N-R_*Z)$, with the sign chosen so $G\ge0$ on the sphere. Every one of $Z,N,G$ satisfies $(\Delta-b^2)G=0$ with the corresponding function in place of $G$, since $|g|=1$ on the support of the measures. A negative interior minimum of $G$ is impossible. Thus $G\ge0$ on the ball, $G(x_*)=0$ and $G(0)\ge\Omega Z(0)/2$. The same argument applied to both extreme values shows $R(0)\le\max_{S^3}R$.

For $I(t)=\int_{|h|\le t}e^{b h_1}\,dh$ one has
\[
  \int_{|h|\le t}G(x+h)\,dh=I(t)G(x).
\]
This follows by integrating each exponential, using rotation invariance of Lebesgue measure. For $|x|\le1/3$ the ball of radius $2/3$ about $x$ lies in the closed unit ball and contains the ball of radius $1/3$ about zero. Consequently
\[
   G(x)\ \ge\ \frac{I(1/3)}{I(2/3)}G(0)
   \ \ge\ 2^{-4}e^{-b/3}G(0).
\]
In the numerator change variables by $h\mapsto h/2$ from the larger ball. The factor $2^{-4}$ is the four-dimensional Jacobian.

On the annulus $1/3\le r\le1$ use $a=b+9$ and
\[
 W(r)=e^{-a(r-1/3)}-e^{-2a/3}.
\]
It is zero at one, less than one at $1/3$, and satisfies
\[
 (\Delta-b^2)W=(a^2-3a/r-b^2)e^{-a(r-1/3)}+b^2e^{-2a/3}\ \ge\ 0.
\]
The minimum principle applied to the difference gives
$G(x)\ge2^{-4}e^{-b/3}G(0)W(|x|)$ throughout the annulus. At $x_*$ both sides vanish. Taking the one-sided radial derivative gives
\[
     |\partial_r G(x_*)|\ \ge\ 2^{-5} b e^{-b-6}\Omega Z(0).
\]
Divide by $Z(x_*)\le e^b Z(0)$ to get (45), using $32e^6<2^{15}$. For the logarithmic version divide instead by $N(x_*)\le e^b N(0)$, since $|\partial_r G|=N(x_*)|\partial_r\log R|$ at this point. Now $\Omega/R(0)\ge\Omega/\max R=1-e^{-\operatorname{osc}\log R}$. This proves (46).

## 3. Varying the near link once

Choose the two completions in (38) for the single edge $e$. They agree with (21) below. Write $x_0$ for their common value of $e$ and $v=s_e d_e\mathbf k$. In particular $\langle v,x_0\rangle=0$ because $q_z$ in (21) lies in the $\mathbf i,\mathbf j$ plane. The difference of the two expectations of $\langle v,P_{e,p}\rangle$ exceeds $1/5$ after ordering the completions.

Drop purely fixed action terms, which cancel in each expectation. The only remaining term involving $e$ is the plaquette $p$. For each completion push the weighted measure with this one term omitted forward by $P_{e,p}\in S^3$. Its transform as in §2, evaluated at the unit value $x$ assigned to $e$, is the partition function up to a constant independent of $x$. Use $R$ for the ratio of the two transforms in the chosen order.

Along $x(s)=x_0\cos s+v\sin s$ we have
\[
   (\log R(x(s)))'|_{s=0}>b/5,\qquad
   |(\log R(x(s)))''|\le 2b+2b^2\le 4b^2 .
\]
Indeed for each transform the second log derivative is the sum of $-b$ times the mean of $\langle x(s),P_{e,p}\rangle$ and $b^2$ times the variance of $\langle x'(s),P_{e,p}\rangle$. At $s=1/(20b)$ Taylor's formula gives an increase greater than $1/200$. Thus (46) supplies a unit value $x_*$ for which the absolute radial log derivative divided by $b$ exceeds $2^{-24}e^{-2b}$, since $1-e^{-1/200}>1/400>2^{-9}$.

At this point that derivative divided by $b$ is exactly the difference of the actual plaquette means. In both laws the trace is now $\langle x_*,P_{e,p}\rangle$. This proves the first assertion, with all bottom links except $e$ unchanged.

## 4. Varying one far link

Switch between the two completions one boundary link at a time, keeping the common bottom face fixed. There are at most $32n^3$ changes. At some change of a link $u$, the oscillation of the mean of $S_p$ as a function of $u$ exceeds $2^{-29}e^{-2b}/n^3$. The link must be in a unique boundary face. Indeed a link in multiple faces occurs only in fixed terms, and none of the varied links belongs to $p$. Its only potentially nonconstant term is the inward plaquette $q$. The separation follows from the middle patch condition in §7 of the homogeneous proof.

Apply (45) at $u$, pushing the measure with the term for $q$ omitted forward by $P_{u,q}$. For the numerator push forward the same measure multiplied by $S_p$. This signed measure is independent of the varied link. The quotient $R$ on the sphere is the mean of $S_p$. At any unit $y$ assigned to $u$,
\[
    b^{-1}\partial_r R(y)
     =\operatorname{Cov}\big(S_p,\langle y,P_{u,q}\rangle\big)
     =\operatorname{Cov}(S_p,S_q).
\]
The oscillation bound and (45) give (44). At both applications the final boundary value belongs to SU(2), and every plaquette has its original coupling $b$.

**Checks.** The [radial checker](verify_radial.py) tests the constants by rational inequalities and the transform identities on finite measures. A control example has nonzero tangent response but zero radial response at the initial point. This shows why the move to another unit boundary value matters. The analytic minimum principle and the homogeneous slab estimate are used in the proof above.
