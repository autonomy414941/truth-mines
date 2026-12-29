# Tests on extremal horizon data

Only the leading geometry and the line spanned by the physical projected stationary field are being tested. One cannot determine that line in general from the intrinsic section geometry alone.

## Myers–Perry

Use positive spins $a,b$ after orientation changes and $x=\sin^2\theta$. The extremal radius squared is $ab$. The angular velocities $a/(ab+a^2)$ and $b/(ab+b^2)$ are equal, so $S$ is proportional to $(1,1)$. See [arXiv:1310.5716, Appendix C](https://arxiv.org/abs/1310.5716). By [Kunduri–Lucietti, (208)–(211)](https://arxiv.org/abs/0806.2051), putting the cosmological scale parameter equal to zero and writing $L=a+b$, $\Sigma=ab+a^2(1-x)+b^2x$, we obtain
$$
 \Gamma=\Sigma/L^2,\qquad c=4/L^2,\qquad
 K=\frac{2\sqrt{ab}}{L^2}(1/a,1/b).
$$
With $v=(x,1-x)^{\mathsf t}$ the angular metric is
$$
 G=\frac{L^2}{\Sigma}
 \left[\operatorname{diag}(a^2x,b^2(1-x))+ab\,vv^{\mathsf t}\right].
$$
The meridional direction is orthogonal to this plane. For $0<x<1$ the dimensionless squared transverse ratio is
$$
 B=\frac{\det G\,(K^1-K^2)^2}{c\Gamma\,(1,1)G(1,1)^{\mathsf t}}
 =\frac{(a-b)^2 x(1-x)}{ab+(a-b)^2 x(1-x)} .
$$
Since $S$ never vanishes, continuity also gives the result at the axes, where $B=0$. Thus
$$
 1-B\ge\frac{4ab}{(a+b)^2}>0.
$$
This verifies the strict criterion for these physical data and any smooth horizon with the same normalized data and angular line. It is stable under sufficiently small changes of those data with both spins fixed and nonzero. The lower bound is not uniform as $b/a\to0$.

## Doubly spinning vacuum ring

Use [Figueras–Kunduri–Lucietti–Rangamani, (5.1)–(5.5), (5.8)](https://arxiv.org/abs/0803.2998) and [Kunduri–Lucietti–Reall, (52)–(56)](https://arxiv.org/abs/0705.4214). At $\cos\theta=0$ on the tensionless string description, choose $\sinh\beta=1$ and write $z=\ell\psi'$, $\phi'=\phi+\psi$. Then the angular metric, normalization and intrinsic vector are
$$
 G=4a^2(d\phi'+dz/(2a))^2+2\,dz^2,\quad
 \Gamma=1/(2\sqrt2),\quad c=1/(2\sqrt2\,a^2),\quad K=c\,\partial_{\phi'}.
$$
The projected stationary line in these coordinates is
$$
 (\Omega_\phi+\Omega_\psi,\ell\Omega_\psi)
 =\frac1{\sqrt2}(1/(2a),1).
$$
Writing $v=(1/(2a),1)$ gives $G(v,v)=6$, $\det G=8a^2$. Hence
$$
 B=\frac{c^2\det G}{6c\Gamma}=\frac43 .
$$
The sign of the full line has no effect. In particular, taking $\ell/a>4$ with rational $\ell/(2a)-1$ gives periodic rotation and violates the bound. The actual ring is symmetric. This is a counterexample to automatic subcriticality, and it leaves the geometric question outside that condition unresolved.
