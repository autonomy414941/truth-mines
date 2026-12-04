# An independent finite-parameter check in Cartesian coordinates

The residue in `independent.py` supplies the same signed integral $I(a)$ as the [main proof](README.md). The following bounds give another proof of the interior zero for $a=3/4$ at either $e=10^{-6}$ or $e=2^{-256}$. They also certify the opposite sign near the boundary at $a=1/4$ for each of these parameters.

Use unnormalized disk measure $dA$ and weight $W_0=(1-|u|)^2$. Let $d\nu=(W_0-W_e)dA$, $\kappa(t)=(1+t)/(1-t)^4$, and $k(t)=(6/\pi)\kappa(t)$. The original weighted kernel is $k(z\bar\zeta)$. Let $J$ restrict analytic functions in the original weighted space to $L^2(\nu)$. Point evaluation gives $\|J\|^2\le\tau:=\int k(|u|^2)d\nu$. For the evaluation vectors $k_z$, $\|J k_z\|^2\le\sigma:=\int k(|u|)^2d\nu$. With $T=J^*J$, the absolute resolvent remainder is at most $\tau\sigma/(1-\tau)$ whenever $\tau<1$. This follows by bounding $\|T k_z\|\le\sqrt{\tau\sigma}$ at each of the two points. The first variation extends continuously to $(1,-1)$ because $\nu$ is supported on $|u|\le a$, and the unperturbed kernel tends to zero there. Thus an upper bound on the first variation plus the absolute remainder bounds the limsup along the interior path. Subtracting the remainder bounds the liminf from below.

## Integration across the perturbed fiber

Write $u=x+iy$ in the first quadrant. Put $c=e(a-y)$, $s=y+c$, and $X=\sqrt{c^2+2cy}$. For $0<y<a$, the perturbation occupies $0\le x<X$. Its integral in $x$ is
$$
 D(y)=Xs-\tfrac23 X^3-y^2\operatorname{arsinh}(X/y).
$$
Indeed $d\nu/dA=(1-\sqrt{x^2+y^2})^2-(1-s)^2$ on this interval. With $z=X/y$, $D=y^2F(z)-2y^3z^3/3$, where $F(z)=z\sqrt{1+z^2}-\operatorname{arsinh}z$. Integration of $F'(z)=2z^2/\sqrt{1+z^2}$ gives $2z^3/3-z^5/5\le F(z)\le2z^3/3$.

Set $L(y)=(4\sqrt2/3)c^{3/2}(1-y)\sqrt y$. If $c\le y$, then $X^2\le3cy$,
$$
 D\le (3/2)^{3/2}L,\qquad
 |D-L|\le(14\sqrt3/5)c^{5/2}/\sqrt y.
$$
For the second bound put $v=c/y\le1$. The upper estimate for $F$ leaves $(2/3)y^2(1-y)(z^3-(2v)^{3/2})$, bounded by $\sqrt3\,y^2v^{5/2}$ since $(2+v)^{3/2}-2^{3/2}\le(3\sqrt3/2)v$. The lower estimate adds at most $y^2z^5/5\le(9\sqrt3/5)y^2v^{5/2}$. For $c>y$, one instead has $X\le\sqrt3 c$, $D\le2cX\le2\sqrt3 c^2$, and $L\le(4\sqrt2/3)c^2$.

## Sign and error

Divide the first variation and its remainder by the positive constant $36/\pi^2$. The real product $P(x,y)=\operatorname{Re}(\kappa(\bar u)\kappa(-u))$ is even in $x$ and $y$, and $|P(0,y)|\le1$. The axial main term $4\int_0^aP(0,y)L(y)\,dy$ equals $(16\sqrt2/3)e^{3/2}I(a)$. With $\beta=2\kappa\kappa''+2(\kappa')^2$, positivity of the Taylor coefficients of $\kappa$ gives $|\partial_x^2 P(x,y)|\le\beta(s)$ throughout the transverse section. The two errors in the scaled first variation therefore obey
$$
 E_1\le2\int_0^a\beta(s)X^2D\,dy,\qquad
 E_2\le4\int_0^a|D-L|\,dy.
$$
The scaled remainder is at most $(6/\pi)A B/(1-(6/\pi)A)$, where
$A=4\int_0^a\kappa(s^2)D\,dy$ and $B=4\int_0^a\kappa(s)^2D\,dy$.

The program substitutes the preceding estimates into these four integrals. On $c>y$ it bounds the integration length by $ea$, $s$ by $2ea$ and $c$ by $ea$. On $c\le y$ it integrates $1/\sqrt y$ up to $a$ for $E_2$. For the other three integrals it extends the nonnegative majorants to $[0,a]$ and uses 600 equal cells. Each summand uses the right endpoint for increasing factors and the left endpoint for decreasing factors, with upward dyadic rounding. Square roots are enclosed by integer square roots, and $3<\pi<22/7$ suffices. A negative upper enclosure at $a=3/4$ gives negative values at interior points sufficiently close to the boundary. The kernel is positive at the origin and is real and continuous along the joining path.
