# Choosing the affine section

See [Zhou v2, Lemma 2.2](https://arxiv.org/abs/2611.11495v2) for the constant-trace gauge. We also track the projected stationary flow and the case of an affine symmetry only to infinite order.

Start with a smooth affine generator $U$ and Gaussian null coordinates on a collar of a compact connected cut $M$ in which
$$
  U=\partial_u,\qquad
  g=2\,du\,dr+r^2 F\,du^2+2r h_a\,du\,dx^a+\gamma_{ab}\,dx^a dx^b,\qquad
                 \partial_u g=O(r^\infty). \tag{1}
$$
Here $O(r^\infty)$ means smooth with all transverse derivatives vanishing on the horizon. In particular all tangential derivatives of these transverse derivatives vanish. The mixed coefficient convention means $g_{ua}=r h_a$. We use $h$ for the one-form denoted $X$ in [Preparation](../DegenerateCollar/Preparation.md). Initially we use the unscaled radial coordinate with $g(U,\partial_r)=1$.

For a degenerate Killing horizon, use Gaussian null coordinates equivariant under its Killing generator. The smooth stationary zero-mean case of interest also has (1) by [the affine construction](../DegenerateCollar/Preparation.md), see [Chruściel, Proposition 3.1 and Theorem 1.3](https://arxiv.org/abs/2612.43415). In that case write $T=\partial_u+S$ where $S$ is a Killing field of the section. Its action preserves all the Taylor coefficients. It can act periodically, densely in a torus or trivially. We will preserve stationarity of the cuts.

In this file $\gamma,h,F$ without an argument denote the restrictions at zero. Use the intrinsic horizon data (1) of [Indicial](Indicial.md), and write $B=\partial_r\gamma|_0/2$. We arrange
$$
                          \operatorname{tr}_\gamma B=\text{constant}. \tag{2}
$$
This condition fixes the cut up to translation along $U$.

## 1. Change of cut

On the horizon use the new origin $u=v(x)$ and the same generator $U$. The new tangents and past transverse null vector, with $e_a=\partial_a$, $N=\partial_r$, are
$$
 \widehat e_a=e_a+v_a U,\qquad
 \widehat N=N-Dv-\tfrac12|dv|^2U ,
$$
where $Dv$ is the section gradient, $v_a=\partial_a v$, and $D$ is the section connection. Apply this on all translates by $U$. In the stationary case take $Sv=0$, so these are also the stationary cuts. The cut metric and the one-form $h$ are unchanged, identifying cuts along generators. In fact $\nabla_{e_a}U=-h_a U/2$ and $\nabla_U U=0$. The value of $F$ is fixed by the horizon equations.

The new $B$ at zero is given exactly by
$$
                    \widehat B_{ab}=B_{ab}-D_aD_b v+h_{(a}D_{b)}v . \tag{3}
$$
Indeed $B_{ab}=-g(N,\nabla_{e_a}e_b)$ and $\nabla_{e_a}e_b={}^{\gamma}\Gamma^d_{ab}e_d-B_{ab}U$ there. Use $\nabla_U e_a=\nabla_{e_a}U$, the displayed formula for $\widehat N$, and evaluate the old coefficients at $u=v(x)$, where they agree with their original values by (1). This is the section interpretation of [Li–Lucietti, (16)](https://arxiv.org/abs/1509.03469) with their gauge parameter $-2v$.

The new stationary Gaussian null coordinates still give (1) by the same smooth jet construction applied to the affine stationary cuts. For a genuine Killing generator, use equivariance as before. More generally, if starting with just (1), translation in $u$ preserves the metric to all orders at zero. The new geodesic coordinates are determined to all orders by the initial position, initial tangent and Christoffel jets via differentiation of the geodesic ODE. These data agree to all orders under the old $u$ translations for translated cuts. This proves the same jet invariance in the new coordinates. All cuts used must be in the given development. In the stationary application $u$ ranges over the whole real line on the horizon. For a purely local Killing horizon one can work in the translated product germ about the cut, extending the independent coefficients constantly in $u$ and restricting the resulting fields back by translation.

## 2. Solving for the cut

For $L=-\Delta+h^\sharp\cdot D$ on functions the kernel consists of constants by the maximum principle. It has index zero on a compact boundaryless section, by compact perturbation of $-\Delta$ between Hölder spaces two derivatives apart. Its formal adjoint kills $\Gamma$, since
$$
                 \operatorname{div}(d\Gamma+\Gamma h)^\sharp=0 .
$$
Equivalently, $\int_M \Gamma Lf\,d\mu_\gamma=0$ by integration by parts. Thus solve
$$
 L v=\frac{\int_M\Gamma\operatorname{tr}B\,d\mu_\gamma}{\int_M\Gamma\,d\mu_\gamma}
                 -\operatorname{tr}B,\qquad \int_M v\,d\mu_\gamma=0 .
$$
Elliptic regularity gives smoothness and the normalization gives uniqueness. Equation (3) proves (2). If $T$ is present, $S$ preserves all the data, so $Sv=0$. No prior invariance of $B$ or $v$ under $K$ is assumed. The leading data $\gamma,h$ and $K^\flat=d\Gamma+\Gamma h$ are unchanged. Compare [Fontanella–Gutowski, §2](https://arxiv.org/abs/1610.09949) on fixing the trace and [Katona–Lucietti, §3](https://arxiv.org/abs/2309.04238) on the choice of section and higher coefficients.

## 3. Why fixing a cut matters

Even on the exact near-horizon geometry with nonzero $K$, the trace change in (3) need not be $K$ invariant. Choose a smooth $v$ with $Kv\ne0$ somewhere. Since $K$ preserves $\gamma,h$, $K L v=L K v$. If this vanished identically, $Kv$ would be constant by the kernel calculation, hence zero by compactness, a contradiction. Thus extending the section field as the same coordinate vector in an arbitrary gauge need not work even through first order. With independent circle generators $S$ and $K$ and closed $S$ orbits one can make this example $S$ invariant on a principal torus patch by using a nonconstant function on the transverse circle, with an invariant cutoff on the orbit space. The additional symmetry then requires a different lift from that cut.
