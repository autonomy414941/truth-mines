# Uniform timelikeness on a weak stationary vacuum end

**Theorem** (`timelike_translation`). In four dimensions, let the vacuum metric on a stationary end be smooth in coordinates with $T=\partial_t$ and

$$
g=-dt^2+dx^2+dy^2+(dz+b\,dt)^2+O_2(R^{-\alpha}),\qquad
R=\max(|x|,|y|,|z|),\quad b\ge 0,\quad \alpha>0.
$$

If $T$ is timelike everywhere sufficiently far out, then $b<1$. In particular $g(T,T)\le -(1-b^2)/2$ sufficiently far out. This works at and below the threshold $\alpha=1/2$. It requires no interior, boundary condition, ADM momentum or positive energy theorem.

## Scope and comparison

* Hirsch and Huang, [arXiv:2510.10306](https://arxiv.org/abs/2510.10306), Theorem 2, already prove uniform stationarity by a local argument near infinity. Their theorem applies to more general sources and dimensions. Their definition in Appendix A.2 uses weighted Hölder falloff with exponent greater than $(n-2)/2$, hence greater than $1/2$ in spatial dimension three. In §3, Lemma 3.1 uses the asymptotic expansion of Theorem A.7 and faster decay of the quadratic terms to beat the mass order. The result here addresses the **weak decay regime in four-dimensional vacuum**, where that expansion and flux estimate are unavailable from the stated data.
* Chruściel and Costa, [arXiv:0806.0016](https://arxiv.org/abs/0806.0016), §2.1 and footnote 4 in §2.2, allow an arbitrary positive decay exponent and discuss the customary uniformity assumption. They justify uniformity under the hypotheses of the positive energy theorem. The present result rules out the exceptional null translation before one improves the asymptotics using a stationary rest frame.
* Beig and Chruściel, [gr-qc/9510015](https://arxiv.org/abs/gr-qc/9510015), Proposition 2.2, give the asymptotic form of the lapse and shift. Their Theorems 1.1 and 3.4 concern ADM momentum under stronger decay, and Theorem 1.3 uses global hypotheses. See also Chruściel and Maerten, [gr-qc/0512042](https://arxiv.org/abs/gr-qc/0512042), Theorem 2.5. The argument below uses neither mass nor an expansion in integer powers of $1/R$.

[Statement.lean](Statement.lean) uses the existing Lorentzian vacuum and Killing equations on an exterior product chart. Its `WeakDecay` bounds the metric error and its first and second derivatives scaled by $r$ and $r^2$ outside $R\ge r/2$, with $r=\exp(t')$ and all sufficiently large $t'$. This is equivalent to the displayed decay for **some** positive exponent. One direction takes $r=R$ and the other absorbs constants by decreasing the exponent. No field equations are postulated at infinity.

To apply the result starting with vacuum initial data $h-\delta=O_2(R^{-\alpha})$, $K=O_1(R^{-1-\alpha})$, first use Proposition 2.2 above, decreasing $\alpha$ to lie in $(0,1)$. The fixed sign of the lapse excludes a leading boost term by evaluation on opposite rays. Timelikeness then excludes the leading rotation of the shift. The constant limiting translation is nonzero by the last assertion of that proposition. Normalize time so the limiting lapse is one, and rotate the spatial coordinates so the shift tends to $b\partial_z$. The stationary development has the required coordinate decay. The use of the initial data theorem and this change of coordinates are outside the Lean claim.

Flat spacetime in any of the displayed constant metrics with $0\le b<1$ satisfies all hypotheses. The private test in [Solution.lean](Solution.lean) checks this whole family in Lean. At $b=1$ the constant metric has a null time generator, so the strict sign assumption matters. Conversely the metric
$-\varphi^2dt^2+dx^2+dy^2+(dz+dt)^2$ with $\varphi=1+R_{\rm Eucl}^{-100}$ on the end has a strictly timelike generator with null limit but fails vacuum. This is the example in Chruściel and Wald, [gr-qc/9304009](https://arxiv.org/abs/gr-qc/9304009), remark before Theorem A.1.

## Proof

The only difficult case is $b=1$. Write $X=g_{00}<0$, $\omega$ for the closed twist one-form in the convention of [StationaryPrehorizonClosure](../StationaryPrehorizonClosure), and $H_i=\partial_i+\beta_i\partial_z$ with $\beta_i=-g_{0i}/g_{03}$ for $i=1,2$. The denominator tends to one. The horizontal equations from that package, written as two real rows in [Row.lean](Row.lean), give

$$
\omega(H)=M HX+cX,\qquad
M^2=-I,\qquad M\to \begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$

There is also a system for the transverse pair $(X_z,\omega_z)$, obtained by differentiating **before** pulling back, using twist closure. No division by $X$ is needed.

Lift all radial segments of the horizontal coordinate plane from a point high on the $z$-axis. [ODE.lean](ODE.lean) and [Cut.lean](Cut.lean) construct a single smooth graph $z=Z(x,y)$. Cutting the coefficients off inside a large ball gives a complete bounded ODE. The slope bound along every segment keeps the graph in the unmodified region.

Put $n=(\cos\theta,\sin\theta)$, $m=(-\sin\theta,\cos\theta)$, $r=\exp s$, and take $rn$ as planar point. The graph satisfies $Z_s=r\beta_n$. Its deviation in the other direction is $e=Z_\theta/r-\beta_m$. By using the Cartesian gradient to define $e$, one gets a smooth function of signed radius and angle, zero at the center. If $k=[H_1,H_2]^z$, then

$$
e_s=-e-rk+r(\partial_z\beta_n)e.
$$

In the rotating basis write $M=\left(\begin{smallmatrix}A&B\\C&-A\end{smallmatrix}\right)$ and put $U=rX_z$, $V=r\omega_z$. Let $W$ be minus the angular component of the pulled back twist. [Form.lean](Form.lean) gives zero mean for $W$ by commuting derivatives on the smooth disk. [Pair.lean](Pair.lean) gives

$$
\begin{aligned}
-W&=C X_s-A X_\theta+r c_m X+e(V+A U),\\
V_s-V&=A(U_s-U)+B U_\theta+L,\\
V_\theta&=C(U_s-U)-A U_\theta+N.
\end{aligned}
$$

For $0<q<\alpha$, $q\le1/2$, use the flux and side term

$$
F=-CX+8(V^2-2AUV-U^2)-2e^2,\qquad S=AX-16BUV.
$$

[Moving.lean](Moving.lean) and [Divergence.lean](Divergence.lean) compute $F_s+S_\theta+qF-W$ exactly. All derivatives of $U,V$ cancel because $A^2+BC=-1$.

Normalize by $d^2=-X+V^2+e^2>0$. Along any escaping family with $|r|\le2R$ take limiting values $(j,v,w)$ of $(\sqrt{-X},V,e)/d$ on the unit sphere, and a limiting angle. The one-dimensional estimate in [Glaeser.lean](Glaeser.lean) gives $r|\partial X|=o(\sqrt{-X})$ from the sign and two derivatives, so $U/d\to 0$. [Modes.lean](Modes.lean) and [Balance.lean](Balance.lean) give $rk/d\to v$, $L/d,N/d\to0$. The terms with coefficient derivatives are negligible even for unbounded $e$. Their vertical contributions use $|e|/d\le1$ and the unnormalized limits $\sqrt{-X},V\to0$. The normalized expression tends to

$$
qj^2+8(2+q)v^2+(4-2q)w^2+5wv>0.
$$

[Uniform.lean](Uniform.lean) makes this uniform in the angle and the full real error variable. Thus $e^{qs}\int F\,d\theta$ is nondecreasing. It is strictly positive on small circles because $C>0$, $X<0$, and $U,V,e$ vanish at the center. At the other end discard $-2e^2$ in an upper bound. [Tail.lean](Tail.lean) bounds the remaining weighted terms uniformly by a quantity tending to zero. This contradicts monotonicity by [Circle.lean](Circle.lean) and [Finish.lean](Finish.lean). [Solution.lean](Solution.lean) exports the resulting theorem.
