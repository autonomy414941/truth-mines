# Linear optimality in the finite-dimensional Witsenhausen problem

## Theorem

Let \(X\sim N(0,\Sigma)\) in \(\mathbb R^d\), \(1\le d<\infty\), with
\(\Sigma\) positive definite. Let \(Z\sim N(0,I_d)\) be independent of
\(X\). Both controllers \(f,g:\mathbb R^d\to\mathbb R^d\) are Borel
measurable and each sees its whole input vector. Their cost for \(k>0\)
and \(U=f(X)\) is

\[
 k^2 E\|U-X\|^2+E\|U-g(U+Z)\|^2.
\]

Write \(\sigma_*=\sqrt{\lambda_{\max}(\Sigma)}\). An affine pair attains the
global minimum exactly when \(k\ge k_c(\sigma_*)\). In this region the
optimal pair is unique up to null sets, including on the critical curve.
Below the curve a nonlinear pair strictly improves on the best affine cost.

Here \(k_c(\sigma)=0\) for \(0<\sigma\le 1/2\). For \(\sigma>1/2\), let
\(q\in(0,1)\) solve \(\sigma^2q(2-q)(1+q)^2=1\). Then
\(k_c(\sigma)=(2-q)\sqrt{1-q^2}\). The one-dimensional classification in
both directions, including uniqueness on the boundary, is Theorem 1 of
Lu and Li. Their Lemma 4 introduces the scalar tail test. We rederive the
curve and both directions from the model. The extension to \(d\ge2\)
allows joint control of all coordinates and unequal input variances. In
particular, for \(\Sigma=\sigma^2 I_d\) the boundary is the same at every
finite block length. [Lu and Li, Theorem 1](https://arxiv.org/html/2610.25853v1#Thmtheorem1)

In the linear region let \(\sigma_i^2\) be the eigenvalues of \(\Sigma\).
The parameter-range calculation below singles out one \(s_i>0\) per mode.
In an orthonormal eigenbasis the optimal maps have gains
\(s_i/\sigma_i\) and \(s_i^2/(1+s_i^2)\), respectively, and the optimal cost
is \(\sum_i [k^2(s_i-\sigma_i)^2+s_i^2/(1+s_i^2)]\).
Repeated eigenvalues receive the same gains. Orthogonal changes of basis
preserve the noise law, both costs, and the admissible class of controllers.

## A joint estimate under Gaussian noise

In an orthonormal eigenbasis of \(\Sigma\) denote the input standard
deviations by \(\sigma_i\). For positive scales \(s_i\) write
\(\alpha_i=s_i/\sigma_i\), \(V_i=\alpha_iX_i\), \(v_i=s_i^2\), and
\(a_i=k^2+(1+v_i)^{-2}\). Impose \(a_i\alpha_i=k^2\), the stationarity
equation for the scalar affine cost \(k^2(s-\sigma_i)^2+s^2/(1+s^2)\).
Existence under the claimed parameter condition is shown below. Let \(J(U)\) be the cost with
the conditional mean decoder. Write \(P\) for the law of \(Y=U+Z\), \(G\)
for the law of \(V+Z\), and \(p,h\) for their densities. Put \(H=D(P\|G)\)
and \(I_i=E_P[(\partial_i\log(p/h))^2]\). We may restrict to finite cost,
since zero encoders and decoders have finite cost. Then \(U\in L^2\) by
the first cost term. Minimizing over \(g\) is orthogonal projection in
\(L^2\), with a Borel version given by the following formula.

For any \(W\in L^2\), \(Y'=W+\sqrt{\tau}N\), \(\tau>0\), and independent
standard Gaussian \(N\), the density
\(p_\tau(y)=\int\phi_\tau(y-w)\,dP_W(w)\) is strictly positive. Every
derivative of the centered Gaussian kernel of covariance \(\tau I\) is
bounded, so differentiation under this probability integral gives smoothness
of all orders. Bayes' formula and
\(\tau\nabla\phi_\tau(y-w)=(w-y)\phi_\tau(y-w)\) yield the version
\(E[W\mid Y'=y]=y+\tau\nabla\log p_\tau(y)\). Its squared norm is integrable
by conditional Jensen.

The reference decoder is \(By\), with \(B=\operatorname{diag}(v_i/(1+v_i))\).
Gaussian convolution gives \(E[U\mid Y]=Y+\nabla\log p(Y)\), so its
difference from \(BY\) is the relative score. Conditional mean projection
therefore subtracts \(\sum I_i\) from the cost with decoder \(B\). For fixed
\(B\) the cost is quadratic in \(U\), and its linear cross terms about \(V\)
vanish by \(a_i V_i=k^2 X_i\). Explicitly the fixed-decoder cost is the sum
of \(k^2E(U_i-X_i)^2+(1+v_i)^{-2}E U_i^2+B_{ii}^2\), using independence
and zero mean of the noise. Both posterior and reference decoder evaluated
at \(Y\) are in \(L^2\), so every \(I_i\) is finite. Consequently

\[
 J(U)-J(V)=\sum_i a_i E(U_i-V_i)^2-\sum_i I_i.                 \tag{1}
\]

For \(0<t<1\), generate \(M=U+\sqrt t Z_1\), \(Y=M+\sqrt{1-t}Z_2\),
with independent standard Gaussians independent of \(X\). This preserves
the joint law of \((X,U,Y)\). Construct the
reference chain using \(V\). For the joint law \(\pi\) of \((U,V)\) compare
the two measures \(\pi(du,dv)N(u,tI)(dm)\) and
\(\pi(du,dv)N(v,tI)(dm)\). Their relative entropy is
\(E\|U-V\|^2/(2t)\), by the entropy formula for a Gaussian mean shift.
Projecting onto \(m\) bounds \(D(P_M\|G_M)\) by this quantity, including
when \(\pi\) is singular. The midpoint-output joint laws have relative
entropy \(D(P_M\|G_M)\) since their forward transition kernels agree.
In the other order the chain rule gives exactly
\(H+\int D(P_{M\mid Y=y}\|G_{M\mid Y=y})\,dP(y)\).
All laws are on Euclidean Borel spaces. The finite upper bound guarantees
finite conditional relative entropy for \(P\)-almost every \(y\); the actual conditional
second moment is finite almost surely by \(E\|M\|^2<\infty\).
At \(Y=y\) the reference backward law has mean
\(b_i y_i\) and diagonal covariance with entries \((1-t)b_i\), where
\(b_i=(v_i+t)/(1+v_i)\). The actual backward mean minus the reference mean
is \((1-t)\nabla\log(p/h)(y)\) by the preceding formula with \(W=M\).
For a measure \(\nu\) of mean \(m\) and \(C>0\), subtracting the two
Gaussian log densities gives
\[
D(\nu\|N(m_0,C))=D(\nu\|N(m,C))
   +\tfrac12(m-m_0)^T C^{-1}(m-m_0).
\]
The Gaussian log ratio is affine and integrable here. Applying this identity
inside the conditional relative entropy and retaining its mean term gives

\[
 2H+\sum_i c_i I_i\le t^{-1} E\|U-V\|^2,\qquad
 c_i=\frac{(1-t)(1+v_i)}{v_i+t}.                               \tag{2}
\]

Put \(v_*=\max_i v_i\), \(r=\sqrt{v_*/(1+v_*)}\), and take \(t=r/(1+r)\).
The weight \(c(v,t)\) decreases in \(v\); its minimum \(c_*=c(v_*,t)>0\)
satisfies \(1/(tc_*)=(1+r)^2\). Equations (1) and (2) give

\[
 J(U)-J(V)\ge
 \sum_i [a_i-(1+r)^2] E(U_i-V_i)^2 + 2H/c_* .                 \tag{3}
\]

If \(k^2+(1+v_*)^{-2}\ge (1+r)^2\), all coefficients are nonnegative.
Equality forces \(H=0\), hence \(p=h\) almost everywhere and, by continuity,
everywhere. Their relative scores vanish. Equation (1), with all \(a_i>0\),
then forces \(U=V\) almost surely even if a coefficient in (3) vanishes.
For the original two-controller cost equality also forces \(g(Y)=BY\)
almost surely by the projection identity. Both the input law and optimal
observation law have strictly positive densities, so the exceptional sets
may equivalently be taken Lebesgue null.

## The parameter range

For one mode put \(r_s=s/\sqrt{1+s^2}\). Stationarity says
\(\sigma=S_k(s)=s[1+k^{-2}(1+s^2)^{-2}]\). The coefficient condition is
\(k^2\ge T(r_s)\), where
\(T(r)=(1+r)^2-(1-r^2)^2=(1+r)^2r(2-r)\) increases strictly from zero
to four on \([0,1]\). Its two factors are increasing and positive on
\((0,1]\). On the allowed interval of \(s\), \(S_k\) increases strictly,
as follows from

\[
 k^2S_k'(s)=k^2+(1+s^2)^{-2}-4r_s^2(1-r_s^2)^2>0
\]

and \(2r_s(1-r_s^2)<1+r_s\). If \(k\ge2\), all \(s>0\) are allowed,
and \(S_k\) ranges from zero to infinity.
For \(0<k<2\) the right endpoint has \(T(r)=k^2\), \(\alpha=r(2-r)\), and
\(\sigma=1/[(2-r)\sqrt{1-r^2}]\) because
\(\alpha=k^2/[k^2+(1+s^2)^{-2}]\) and \(s=r/\sqrt{1-r^2}\).
This endpoint increases from \(1/2\) to infinity as \(r\) runs from zero to
one. For fixed \(0<k<2\) an allowable stationary solution exists exactly for
\(0<\sigma\le S_k(s_{\rm end})\), by monotonicity and \(S_k(0)=0\).
For \(\sigma\le 1/2\) this includes every \(k>0\). Otherwise inverting the
increasing endpoint via \(q=1-r\) gives
\(\sigma^{-2}=q(2-q)(1+q)^2\) and \(k^2=(2-q)^2(1-q^2)\), with a unique
\(0<q<1\). This proves the scalar parameter equivalence, including the
direction of the inequality. All vector modes have allowable scales exactly
when the largest mode does. Strict increase of \(S_k\) on its allowed interval
orders these scales with the \(\sigma_i\), so the largest supplies (3).

## A strict competitor below threshold

For an affine encoder \(LX+h_0\), translation adds \(k^2\|h_0\|^2\) after
optimizing the decoder, since a known offset can be subtracted from the
observation and added back to the estimate. Let \(C=L\Sigma^{1/2}\) with
singular values \(s_i\). Gaussian conditioning gives residual covariance
\(CC^T(I+CC^T)^{-1}\), valid even when \(C\) is singular because the
observation covariance is positive definite. The estimation cost is therefore
\(\sum_i s_i^2/(1+s_i^2)\). The centered power is
\(\|C-\Sigma^{1/2}\|_F^2\). In its expansion the cross term is
\(-2\operatorname{tr}(C^T\Sigma^{1/2})\). Von Neumann's trace inequality
bounds this trace above by \(\sum_i s_i\sigma_i\), and hence the power below by
\(\sum_i(s_i-\sigma_i)^2\) for sorted singular values and standard
deviations. In particular the best affine cost is bounded below by the sum
of the individual minima of \(k^2(s-\sigma_i)^2+s^2/(1+s^2)\) for \(s\ge0\).
Choosing \(L_{ii}=s_i/\sigma_i\) for each individual minimizer in the input
eigenbasis directly attains the sum. This construction uses no hypothesis on
the singular vectors or on the ordering of the chosen minimizers. Each
minimum exists by coercivity and lies in \((0,\sigma_i)\) by the sign of the derivative
at zero and on \([\sigma_i,\infty)\), so it is stationary.

In the largest mode below threshold every stationary solution fails the
coefficient condition. Set \(\sigma=\sigma_*\), \(v=s^2\), \(\alpha=s/\sigma\).
Since \(a=1/[(1-\alpha)(1+v)^2]\) and \(1/(1+v)=1-r_s^2\), failure is
equivalent to \(1-r_s<\sqrt{1-\alpha}\). Using
\(r_s=\alpha/\sqrt{\alpha^2+\sigma^{-2}}\) and
\(\alpha=(1-\sqrt{1-\alpha})(1+\sqrt{1-\alpha})\) gives
\(\sqrt{\alpha^2+\sigma^{-2}}<1+\sqrt{1-\alpha}\). Choose

\[
\max(1-\sqrt{1-\alpha},\sqrt{\alpha^2+\sigma^{-2}})<b<1+\sqrt{1-\alpha},\qquad
 \sqrt{\alpha^2+\sigma^{-2}}<c<b .
\]

Overwrite this scalar encoder with \(bR\) on \(A_R=[R,R+1/R]\), and its
decoder with \(bR\) when the observation exceeds \(cR\). Elsewhere keep the
old policies. On \(A_R\), the old conditional cost divided by \(R^2\) tends
to \(k^2(1-\alpha)^2+\alpha^2/(1+v)^2=k^2(1-\alpha)\); the new cost divided
by \(R^2\) tends to \(k^2(b-1)^2\), strictly less. Indeed, conditional on
\(X\in A_R\), the new observation is \(bR+Z\), with independent noise.
On a miss \(Z\le -(b-c)R\) the squared estimation loss is bounded by
\(C(R^2+Z^2)\); on a hit it is zero. The expected missed loss is thus
\(o(R^2)\). The first-stage asymptotics hold uniformly on \(A_R\).
Outside \(A_R\) the increase is at most a polynomial in \(R\) times
\(\exp[-c^2R^2/(2(1+v))]\): under the original jointly Gaussian \((X,Y)\),
the conditional second moment of \(X\) given \(Y\) is quadratic in \(Y\).
In detail, on \(X\notin A_R,\ Y>cR\), the increase is at most the new
loss \((\alpha X-bR)^2\). Dropping the restriction on \(X\) gives an
upper bound under the old Gaussian law. Given \(Y=y\) its conditional
mean is at most \(C(1+R^2+y^2)\). Integration over \(y>cR\) gives the
stated bound by the Gaussian tail integral. Meanwhile
\(P(X\in A_R)\) has order \(R^{-1}\exp[-R^2/(2\sigma^2)]\), by bounding
the density at the two endpoints.
The choice of \(c\) makes the increase \(o(R^2P(X\in A_R))\). Thus for all
sufficiently large \(R\) the cost strictly decreases. The independent
scalar minimizers on the other modes complete the vector competitor.

## A finite check on the tail construction

Take \(k=1/2,\ \sigma=2\). If \(F(s)\) denotes the scalar affine cost, then
\(4(1+s^2)(F(s)-3/4)=(s-1)^4\). The best affine maps have gains
\(\alpha=B=1/2\). Here is an explicit strict competitor using \(R=64\),
\(b=1\) and cutoff \(u=7R/8=56\).

On \(A_R\) the old cost given \(X=x\) is \(x^2/8+1/4\). The new effort
cost is at most \(1/(4R^2)\). On a miss \(Z\le -R/8\) the squared error
is \((R-Z)^2/4\). Chebyshev's inequality and \(E Z^2=1\) bound its
unconditional noise expectation, with the miss indicator, by
\((R^2/2)(64/R^2)+1/2\). Thus the conditional saving exceeds \(R^2/10\).
The input density at \(R+1/R\) gives
\(P(A_R)>(6R)^{-1}\exp(-R^2/8-1)\), using \(\sqrt{2\pi}<3\).

Off this interval, under the old law \(Y=X/2+Z\sim N(0,2)\),
\(E[(X/2-R)^2\mid Y=y]=1/2+(y/2-R)^2\le1/2+y^2/2+2R^2\).
Upper bound the false-alarm indicator by \(\exp[(u/2)(Y-u)]\).
Exponential tilting gives total cost increase off the interval at most
\((3/2+u^2/2+2R^2)\exp(-u^2/4)\). The exponent advantage is
\(D=u^2/4-R^2/8-1=271\). The rational inequality
\[
 (R/60)(1+D+D^2/2)>3/2+u^2/2+2R^2
\]
certifies that the saving on the interval exceeds the increase off it.
The resulting cost is strictly below \(3/4\).

## Prior results and controls

- Witsenhausen introduced the scalar two-controller problem. Lu and Li's
  scalar proof combines a relative Fisher information identity with an
  Ornstein–Uhlenbeck evolution. Equation (2) uses one conditional relative
  entropy comparison for a joint law with unequal variances.
  [Original problem](https://doi.org/10.1137/0306011) · [Scalar preprint, Lemmas 4–6 and Theorem 1](https://arxiv.org/html/2610.25853v1)
- Grover, Park and Sahai give constant-factor estimates for finite block
  lengths. Zhao, Oechtering and Le Treust treat a causal first decision maker
  and a growing block. Wei, Chen and Poor study an asymptotic vector model.
  [Finite blocks](https://arxiv.org/abs/1003.0514) · [Causal model](https://arxiv.org/abs/2408.02807) · [Asymptotic model](https://doi.org/10.1109/ICC59461.2026.11587905)
- Zhu and Başar study scalar states over multiple stages. Their Definition
  3.1 restricts all nonterminal signaling policies to linear maps and leaves
  the terminal estimator unrestricted. Their two-stage matching-locus
  calculation gives the optimum within that class and a nonlinear comparison
  at a particular instance. Here the question for each covariance is whether
  an affine optimum survives competition from all two-stage Borel policies.
  Below the curve we identify a strict improvement on the affine optimum.
  [Multistage paper, §3](https://arxiv.org/pdf/2611.11181)
- The full search log is in [prior-work.md](prior-work.md). A supplemental
  Hexagon name search returned no match. OpenAlex indexed zero works citing
  the scalar preprint on 4 December 2026. A DataCite title search restricted
  to the Zenodo client returned no match. Direct Zenodo search returned
  HTTP 403.
- [gate.py](gate.py) checks a rational anisotropic boundary example with six
  joint affine cost identities, including singular and mixed encoders. A
  duplicated scalar signal shows why marginal estimation bounds do not add.
