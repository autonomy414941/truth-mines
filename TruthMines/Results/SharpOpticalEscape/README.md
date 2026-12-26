# Sharp lapse acceleration from a single optical ray

For a static metric $h=G-\rho^2d\phi^2$ with two-dimensional spatial metric $G$, how large can $|\nabla_G\log\rho|$ be if a null ray initially tangent to a level of $\rho$ can propagate for a specified distance? Here distance means **spatial arclength along the ray**, with no minimizing hypothesis.

This package gives the exact supremum as a function of the integrated Gauss curvature of $G$. It suffices that $\operatorname{Ric}_h$ be nonnegative as a quadratic form along the ray. The supremum is never attained. At any positive curvature budget it can be approached even with positive definite Ricci there and strict slack in the budget.

## The theorem

Let the spatial track be a geodesic of the optical metric $G/\rho^2$ up to reparametrization, with $G$-arclength $s$ running from $0$ to $L>0$. Assume $\rho>0$ and $(\rho\circ\gamma)'(0)=0$. Define

$$
B=L\int_0^L K_G(\gamma(s))\,ds,\qquad M=L|\nabla_G\log\rho|_{\gamma(0)}.
$$

For $\pi/2\le t<\pi$ put

$$
D=t-\sin t\cos t,\qquad R=\sqrt{\sin^4 t+D^2},\qquad A=-\frac{t\cos t}{\sin^3 t}.
$$

Then

$$
\boxed{\quad B\le AR\quad\Longrightarrow\quad M<t+AD.\quad}
$$

Every nonnegative budget is $AR$ for some such $t$. The bound is optimal at every budget. In particular the sharp zero-curvature threshold is $\pi/2$.

`Claim.sharp_optical_escape` in `Statement.lean` uses the unit length normalization. For general length divide $G$ by $L^2$ and rescale arclength. Both $M$ and $B$ then take exactly the values displayed above. The formal statement uses smooth Fermi strips, so it needs no formal manifold or exponential map construction. In the usual geometric application one pulls back to a strip by exponentiating a unit spatial normal along the track. Self-intersections of the track do not matter locally along the parameter interval.

## Coordinates and hypotheses

Write $\ell=\log\rho$ and $G=dy^2+J(s,y)^2ds^2$. The center line has $J(s,0)=1$. Its optical geodesic equation is $\partial_y(Je^{-\ell})=0$, or $J_y=\ell_y$ on the line. This is the entire geodesic requirement in `Strip.Ray` besides arclength and the initial tangency. The package requires smooth functions in a neighborhood of the segment.

The spatial curvature is $K=-J_{yy}/J$. For $H=\rho^{-1}\mathrm{Hess}_G\rho$, the static Ricci tensor in an orthonormal frame has time entry $\operatorname{tr}H$, spatial block $K I-H$ and zero mixed entries. These formulas follow from $\Gamma^y_{ss}=-JJ_y$, $\Gamma^s_{sy}=J_y/J$, $\Gamma^s_{ss}=J_s/J$, $\Gamma^\phi_{i\phi}=\ell_i$ and $\Gamma^i_{\phi\phi}=\rho\nabla^i\rho$. On the center line $J_s=0$ and the entries of $H$ reduce to those in `Statement.lean`. The code tests all principal minors of the spatial block and the sign of the time entry directly. Its strict examples have positive definite Ricci on the segment, hence on some neighborhood by continuity.

## Proof

Put $b=\ell_s$ and $c=\ell_y$ on the track. Since the two eigenvalues of $H$ have nonnegative sum and are at most $K$, they lie in $[-K,K]$. The first column gives

$$
u=b'+b^2+c^2,\qquad v=c',\qquad u^2+v^2\le K^2.
$$

Take $L=1$ and change the sign of $c$ and $v$ together if needed so $c(0)=M$. Let $z=t(1-s)$, $p=\sin^2z$ and $q=z-\sin z\cos z$. The multiplier identity behind `Bound.lean` is

$$
(pb-qc)'=t^2+pu-qv-(b\sin z+t\cos z)^2-(c-t)^2\sin^2 z .
$$

The squared multiplier norm has derivative $4z\sin^2 z$ with respect to $z$, so $pu-qv\le RK$. At $s=1$ the left side is zero and the right-side majorant $t^2+RK$ is strictly positive. Integration and $b(0)=0$ give the strict supporting inequalities $DM<t^2+RB$. At $B=AR$ the right side is $D(t+AD)$.

For sharpness take $0<r<1$, $d=rt$, $a=rA\sin^2t$, $b_0=rAD$ and a small $\epsilon>0$. Choose the center-line data

$$
\ell(s,0)=\log\sin(t-ds)+a\epsilon e^{-s/\epsilon},
\qquad \ell_y(s,0)=d+b_0e^{-s/\epsilon}.
$$

The pulse imposes $b(0)=0$ and $M=r(t+AD)$. For fixed $r$ the sine stays positive up to $s=1$. The first column of $H$ is $(a,-b_0)e^{-s/\epsilon}/\epsilon$ plus an error bounded by $C_r e^{-s/\epsilon}$. Choose $K=(rAR/\epsilon+C_r)e^{-s/\epsilon}+2\epsilon$ and $H_{yy}=\epsilon-u$. Then $K I-H$ is positive definite and the time entry is $\epsilon$. The curvature integral is at most $rAR+(C_r+2)\epsilon$. The functions $J,\ell$ are realized by quadratic polynomials in the normal variable, with $J_y=c$, $J_{yy}=-K$ and $\ell_{yy}=H_{yy}-c^2$ on the track. Letting $r$ increase to one proves sharpness for positive budgets. At zero budget the unperturbed flat-ray data have $K=H=0$ on the track. `Realize.lean`, `Pulse.lean`, `Concentration.lean` and `Solution.lean` implement these constructions.

## Relation to stationary rigidity

[A. F. Radu, arXiv:2609.23872v3](https://arxiv.org/abs/2609.23872v3), §3, uses a compact-set nontrapping bound in Proposition 3.4 to control a normalized rotation and its derivatives. In the positive ergoregion of a circular stationary vacuum patch, $h=Xg-T^\flat\otimes T^\flat$ on the stationary quotient, $X=g(T,T)>0$ and $\rho^2=-\det\operatorname{Gram}(T,Z)$. The reduced Ricci form $(dX^2+d\psi^2)/(2X^2)$ has the sign used here. The acceleration $|\nabla_G\log\rho|$ controls the transverse derivative of the unit timelike rotation in (3.34). A single inward level-tangent continuation through a compact band of controlled $K$ now bounds that acceleration, even when other rays are trapped and the base has arbitrarily close incomplete sides. For example the multiplier at $t=\pi/2$ gives $M<\pi/2+\sqrt{1+4/\pi^2}\,B$.

This differs from estimates in terms of distance to the metric boundary under the static or stationary vacuum equations, such as [M. T. Anderson, arXiv:gr-qc/0001091](https://arxiv.org/abs/gr-qc/0001091), Theorem 0.2, and [M. Reiris Ithurralde, arXiv:1806.00818](https://arxiv.org/abs/1806.00818), Lemma 3.2.4. Here only a single ray is required, with a sharp integrated curvature cost.

The theorem controls the intrinsic acceleration. Uniform boost and ambient orbit bounds, existence of the ray in a particular domain, vacuum liftability of the examples, and continuation of Killing fields are separate issues. No global black hole uniqueness result is claimed.
