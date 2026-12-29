# Two finite null index comparisons

Use $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$, and the assumptions of [Arrival](Arrival.md). We work on the local isometry space $E$ so all statements about variations pertain to paths in that space. Projection is harmless for computing the curvature and the terminal second forms.

## 1. Expansion of an arrival level

At an Alexandrov point of the upper graph $r=b(y)$ of $u=s$, use $f=b(y)-r$, $n=\nabla f=e k$ with $k$ the minimizing tangent normalized by $-g(T,k)=1$. Write $\gamma:[0,L]\to E$ for the affinely parametrized minimizing segment with this initial $k$. Its endpoint lies on the cut $S$ at time $s$ of a marked cylinder. At $S$ let
$$
 \chi_S(X,Y)=g(\nabla_X k,Y)
$$
using the terminal null normal, extended locally as the corresponding normalized null normal to $S$. Its trace $\theta_S$ is bounded in absolute value by a uniform constant $C$, by stationarity and compactness. The normalized starting second form on the screen is $\nabla^2 f/e$.

Take orthonormal screen representatives $e_i$ at the start with zero $r$ component. Parallel translate them along the generator. At the terminal point each representative can be adjusted by a multiple of $k$ to lie in $TS$, since $TS$ maps isometrically onto the whole screen $k^\perp/\mathbb R k$. Interpolate these added multiples smoothly from zero. The resulting fields $V_i$ are orthogonal to $k$, satisfy $\nabla_k V_i\in\mathbb R k$, and end at an orthonormal basis of $TS$.

For each $i$ vary the curve with initial variation field $V_i$. Move the initial point with velocity $e_i$ along a smooth upper support of $b$ at that point, with Hessian larger by $\epsilon h$ for arbitrary $\epsilon>0$. The Alexandrov polynomial with the positive quadratic correction gives such a support on a sufficiently small neighborhood. Move the other endpoint within $S$. Smooth variations with these data exist by the exponential map with higher-order corrections at the ends extended to a neighborhood of each end in the parameter interval.

Denote the two endpoint accelerations in the variation parameter by $A_0,A_L$. Twice differentiating their defining relations gives
$$
 -g(k,A_0)=(\nabla^2 f(e_i,e_i)+\epsilon)/e,\qquad
 g(k,A_L)=-\chi_S(V_i(L),V_i(L)).
$$
The first variation of half the squared speed vanishes pointwise since $g(V_i,k)=0$. The second derivative of the integrated half squared speed is
$$
 g(k,A_L)-g(k,A_0)+
 \int_0^L\big(g(\nabla_k V_i,\nabla_k V_i)
                   -g(R(V_i,k)k,V_i)\big)\,d\lambda .
$$
Summing over $i$ gives
$$
 \frac{\theta_n+(\dim D-2)\epsilon}{e}-\theta_S
                         -\int_0^L\operatorname{Ric}(k,k)\,d\lambda . \tag{1}
$$

Here and below strict negativity for one such variation yields a timelike displacement with the prescribed endpoints of the variation. Indeed if $B(\lambda)$ is the pointwise second derivative of the half squared speed with negative average $\bar B$, add a displacement with zero first derivative and second derivative $Y$ where
$$
 g(k,Y)(\lambda)=\int_0^\lambda(\bar B-B(a))\,da .
$$
Use a parallel vector pairing to one with $k$ times this scalar, so that $Y$ vanishes at both ends. The pointwise second derivative becomes $B+(g(k,Y))'=\bar B$. The affine interval is compact and the original tangent is nonzero throughout. For small nonzero variation parameter the entire new path is timelike in the same orientation. Its starting point has $u\ge s$ by the upper support and its endpoint is on $S$. This is impossible, since a timelike arrival allows an earlier one.

It follows from (1), the null convergence condition and $\epsilon\downarrow0$ that $\theta_n/e\ge\theta_S\ge-C$, as required. This comparison allows the affine length to be very short or very long. It uses the same endpoint geometry as a null focusing comparison, but neither mark is assumed trapped. Compare [Chruściel–Galloway–Solis, Proposition 3.3](https://arxiv.org/abs/0808.3233).

## 2. Reverse normal flow

Consider the same minimizing segment in reverse, launched with past tangent $\ell=-k$ from $S$ to a fixed point. The initial second form for that tangent is $\chi_\ell=-\chi_S$. Let $J$ be the matrix of screen Jacobi fields from varying the launch point in $S$, with a parallel screen frame and initial basis orthonormal on $S$. Thus
$$
 J(0)=I,\qquad J'(0)=\chi_\ell,\qquad J''+\mathcal R_\ell J=0,\qquad
 \mathcal R_\ell X=[R(X,\ell)\ell].
$$
Here matrices of second forms use the screen metric to raise one index. The Jacobi fields stay orthogonal to $\ell$, since their initial values are tangent to $S$ and the variation differentiates null normals.

There is no focal point strictly inside the minimizing segment. To verify this, the quadratic form
$$
 \mathcal I(V)=\chi_\ell(V(0),V(0))+
    \int_0^L (|V'|^2-\langle\mathcal R_\ell V,V\rangle)\,d\lambda
$$
on screen fields ending at zero is nonnegative. Otherwise lift a negative smooth test to the actual tangent bundle with initial representative in $TS$ and final value zero. The added multiples of $\ell$ do not affect the integral. The variation argument of §1, now with free initial point on $S$ and fixed terminal point, gives a timelike path and contradicts minimality. Piecewise smooth tests are allowed by approximation in the norm controlling one square-integrable derivative, with endpoint conditions preserved. If $J(a)$ is singular for $0<a<L$, take a nonzero Jacobi field from this matrix vanishing at $a$ and extend by zero. Integration by parts gives index zero by the initial condition. Its pairing with a smooth test taking the value of the nonzero derivative at $a$ is nonzero by the derivative jump. Adding a small signed multiple produces a negative test, impossible.

Consequently $B=J'J^{-1}$ is defined up to the first focal point (possibly the terminal point) and is symmetric by the constant Wronskian $J^\top J'-(J')^\top J=0$. For $n=\dim D-2$,
$$
 (\log\det J)'=\operatorname{tr}B,\qquad
 (\operatorname{tr}B)'=-\operatorname{tr}(B^2)-\operatorname{Ric}(\ell,\ell)
                               \le-(\operatorname{tr}B)^2/n .
$$
Thus $(\det J)^{1/n}$ is concave with initial value $1$ and initial derivative $\operatorname{tr}\chi_\ell/n$. Including the terminal point by continuity, this gives the uniform estimate
$$
                         |\det J(a)|\le(1+C a)^n,\qquad 0\le a\le L. \tag{2}
$$
It is a bound for the transverse **volume**, even if individual Jacobi vectors have much larger norms. It does not count branches which have passed a focal point.

## 3. A check at infinity

In [the return argument](../TimelikeTubes/End.md#1-the-time-of-flight-argument), one can use §1 directly for the locally minimizing return from an end sphere, without any ambiguity about the orientation of the second normal in a time-of-flight theorem. Restrict both endpoints to their respective time cuts and vary them in the cuts as in §1. The initial normal is future inward and has negative expansion. The terminal normal is future outward and has positive expansion. The sum of second variations is strictly negative. The timelike deformation can be taken arbitrarily close and then shortened slightly with final endpoint on the cylinder. This contradicts local minimality.
