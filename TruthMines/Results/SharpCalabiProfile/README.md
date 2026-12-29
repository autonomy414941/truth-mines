# Sharp finite-interval bound in Calabi’s focusing criterion

Let $K\geq0$ be continuous on $(0,L)$, where $L$ may be infinite. Suppose there is a **positive** $C^2$ function $y$ on that interval with

$$
y'' + K y \leq 0 .
$$

Fix $0<a<b<L$, set $r=1/L$ with $r=0$ for the half-line, and write

$$
C=\operatorname{arcosh}\sqrt{\frac{b(1-ra)}{a(1-rb)}}.
$$

Then the exact supremum of $\int_a^b \sqrt{K(t)}\,dt$ is $C$. It is never attained. It is approached by smooth nonnegative potentials vanishing off $(a,b)$ with smooth positive solutions of the **equality** equation on the full domain.

There is also a stability estimate. Put

$$
p=\sqrt{b(b-a)(1-ra)},\quad P(t)=2bt-(1+r(b-a))t^2-ab,\quad m(t)=p/P(t).
$$

The formal theorem gives the stronger strict inequality

$$
\boxed{\quad \int_a^b \sqrt K\,dt+
\frac12\int_a^b\frac{(\sqrt K-m)^2}{m}\,dt<C.\quad}
$$

In particular every maximizing sequence has the same limiting square-root profile in the indicated weighted $L^2$ norm. The near-maximizers need no impulse curvature.

## Comparison with Calabi

For a minimizing ray from a point on a complete $n$-manifold take $K=\mathrm{Ric}(\dot\gamma,\dot\gamma)/(n-1)$. The positive root of the radial Jacobi volume density satisfies the supersolution inequality by the traced Riccati equation. Calabi’s finite-form compactness criterion uses the threshold

$$
\sqrt{\left(1+\tfrac12\log(b/a)\right)^2-1}.
$$

See E. Calabi, *On Ricci curvature and geodesics*, Duke Math. J. 34 (1967), 667–676, Theorems 1–2, as stated in [Bianchini–Mari–Rigoli, *Some generalizations of Calabi compactness theorem*](https://mc.sbm.org.br/wp-content/uploads/sites/9/sites/9/2021/12/40-5.pdf), Theorem 3, equation (1.18). Their later criteria include variable lower bounds and use other potential information.

The half-line bound here is **strictly smaller for every** $b/a>1$. Indeed for $s=\operatorname{arcosh}\sqrt{b/a}>0$ one has $1+\log\cosh s>\sqrt{1+s^2}$ by differentiating and using $\sinh s>s$. The large-ratio additive constant after $\tfrac12\log(b/a)$ is $\log 2$ in place of $1$.

Thus, on a complete manifold with nonnegative Ricci curvature, it suffices for compactness and finiteness of the fundamental group that along every unit geodesic from the origin there be some such interval with $\int_a^b\sqrt K\geq \operatorname{arcosh}\sqrt{b/a}$. Otherwise a noncompact universal cover would admit a minimizing ray from the lifted origin. The half-line examples below also realize sharpness for the compactness test on complete rotational surfaces. Their expansions are $1/t$ up to $a$ and zero beyond $b$. Normalize $y=t$ near zero. The polar metric $dt^2+y(t)^2d\theta^2$ closes smoothly at the origin and has a complete cylindrical end. All unit geodesics from that origin have the prescribed radial curvature.

## Proof and formal scope

Write $z=y'/y$, $v=P'/2$ and $h=1+r(b-a)$. A supporting affine tangent to a positive concave function must be positive throughout the interval. This gives $tz\leq1$ and $(1-rt)z\geq-r$. The identities

$$
hP=p^2-v^2,\quad P-tv=b(t-a),\quad (1-rt)v+rP=(1-ra)(b-t)
$$

give $P>0$ on $[a,b]$ and the correct two signs of $Pz-v$ at its ends. Direct differentiation yields

$$
2pP\left(m-\sqrt K-\frac{(\sqrt K-m)^2}{2m}-
\left(\frac{Pz-v}{2p}\right)'\right)
=(Pz-v)^2-P^2(z'+z^2+K)\geq0.
$$

The first square cannot vanish on the whole interval. If it did, $tz$ would equal one at the interior point $a$ of the **full** domain, yet have negative right derivative there. Integrate and evaluate the primitive $\tfrac12\log((p-v)/(p+v))$ of $m$ to get the bound.

For sharpness start with $z=1/t$, $v/P$, $-r/(1-rt)$ on the three successive intervals. Smooth the two transitions just inside the middle interval. For two expansions $f\geq g$ and an increasing smooth switch $u$ from zero to one, the expansion $z=(1-u)f+ug$ satisfies

$$
-z'-z^2=(1-u)(-f'-f^2)+u(-g'-g^2)+u'(f-g)+u(1-u)(f-g)^2.
$$

Every term is nonnegative. The middle expansion generates exactly $m^2$, while the two outer ones generate zero. Exponentiating a primitive constructs a positive solution. The unchanged middle subintervals alone contribute arbitrarily close to $C$.

The Lean claim in `Statement.lean` covers the full scalar theorem including the strict remainder, smooth sharpness and existence of exact positive solutions. `Window` and `Integral` treat the profile and its integral, `Comparison` and `Bound` give the comparison and strict estimate, and `Model`, `Transition` and `Sharpness` construct the witnesses. The geometric applications are explanations here.

## Application to zero-energy null rays

On a spacelike stationary reduction of a smooth four-dimensional vacuum metric write $X=g(T,T)>0$, let $\psi$ be the twist potential and use $h=Xg-T^\flat\otimes T^\flat$ on the quotient. On an affinely parametrized $h$-null geodesic,

$$
K=\mathrm{Ric}_h(\dot\gamma,\dot\gamma)=
\tfrac12\left((\log X)'^2+\psi'^2/X^2\right).
$$

If the scalar screen equation is disconjugate, a positive solution exists on the open interval. One can take solutions vanishing at successively earlier interior points, normalized to one at a fixed point. Positivity and concavity bound the initial slopes on each compact subinterval. A convergent subsequence gives a nonnegative solution, strictly positive by uniqueness. The bound controls the entire upper-half-plane length of $(\psi,X)$ on $[a,b]$ by $\sqrt2 C$.

For fixed $b$ this gives $X(a)\geq c_b a^{1/\sqrt2}$ near a finite left endpoint. The physical affine length of the $T$-orthogonal lift, proportional to $\int da/X(a)$, is finite. The power is sharp even in the local vacuum reduction. On $u>0$ take

$$
h=-2\,du\,dv+u\,dw^2,\qquad X=u^{1/\sqrt2},\qquad \psi=0.
$$

The sole Ricci component is $\mathrm{Ric}_{uu}=1/(4u^2)$, the map depends only on the null coordinate $u$, and the positive screen solution is $\sqrt u$. The orthogonal lift $g=h/X+X\,dt^2$ is Ricci flat. This computation imposes no asymptotic flatness or horizon conditions. The endpoint estimate alone gives no bound on auxiliary Riemannian speed and makes no assertion of spacetime uniqueness.
