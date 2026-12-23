# Surfaces of K3 type dominated by products of pentagonal curves

Put $q(t)=t(t-1)$, $g(t)=t^2-t+1$, $h(t)=(t+1)(2t-1)(t-2)$, so that $4g^3=h^2+27q^2$, and
$D_5(v)=v^5-5v^3+5v$, so that $D_5(z+z^{-1})=z^5+z^{-5}$.

## What is proved

Over any field in which $2$ and $3$ are invertible, for all $s,t$ with $q(s)q(t)\ne 0$:

1. **Normal form of a pencil of cubics** ([CubicPencil.lean](CubicPencil.lean)). The pencil

   $$q(t)\,\mu\,x(x-1)(x-s)=q(s)\,y(y-1)(y-t)$$

   is birational, by explicit rational maps in both directions (`OnPencil.model`,
   `OnModel.pencil`), to

   $$27\,q(s)q(t)\,(P^2-\mu^2-1)=\mu\,\bigl(4X^3-12\,g(s)g(t)\,X+2\,h(s)h(t)\bigr).$$

   The right-hand side is $\mu$ times a cubic independent of $\mu$, so
   $(\mu,X,P)\mapsto(\mu^{-1},X,P/\mu)$ preserves the model: the pencil carries an involution
   covering $\mu\mapsto\mu^{-1}$ (`hidden_involution`). For $s=t$ an involution covering
   $\mu\mapsto\mu^{-1}$ is visible (exchange $x$ and $y$); for general $s,t$ no projective
   transformation of the plane induces one.

2. **Domination** ([Domination.lean](Domination.lean)). Let
   $C_s:\ q(s)\,y^5=x(x-1)(x-s)$ and

   $$X_{s,t}:\quad 27\,q(s)q(t)\,Y^2=(v+2)\bigl(4X^3-12\,g(s)g(t)\,X+2\,h(s)h(t)+27\,q(s)q(t)\,D_5(v)\bigr).$$

   `curves_to_surface` is an explicit rational map $C_s\times C_t\dashrightarrow X_{s,t}$:
   with $z=y_2/y_1$ one has $\mu=z^5$, and $(v,X,Y)=(z+z^{-1},\,X,\,P(1+z)/z^3)$.
   `exists_curve_points` shows that over an algebraically closed field every regular point of
   $X_{s,t}$ is in the image, and `regular_surface_point` exhibits a regular point; so the map
   is dominant. It is the quotient of $C_s\times C_t$ by the diagonal action of $\mu_5$ followed
   by the quotient by the lift $z\mapsto z^{-1}$ of the involution of 1. That lift is defined on
   the quotient by $\mu_5$, where it generates a dihedral group of order ten with $\mu_5$; it is
   not given as an automorphism of $C_s\times C_t$.

## Relation to earlier work

The family of surfaces is not new. With $v=q^2-2$ one has $D_5(v)=D_{10}(q)$ and $v+2=q^2$, so
$X_{s,t}$ is the quotient of the surface $y^2=x^3-3x+b\,D_{10}(q)+c$ by $(q,y)\mapsto(-q,-y)$,
with $b^2=(J(s)J(t))^{-1}$ and $c^2=4(J(s)-1)(J(t)-1)/(J(s)J(t))$, $J=4g^3/(27q^2)$. These
surfaces and their quotients are the "sextic Dickson" family for $n=10$ and its twist in the
unrefereed online papers rStation 106 and 111 on the Hodge conjecture (November 2026), which
dominate them by products of the curves $v^6=x^{10}+t\,x^{-10}-(1+t)$, following rStation 65, and
state real multiplication by $\mathbb Q(\sqrt5)$ and the Hodge conjecture for all powers of every
member. What this package adds is a second dominating product, by the genus-four curves $C_s$,
and a machine-checked proof of the explicit maps. It makes no claim beyond the identities under
"What is proved".

## Context (not formalised)

The following statements explain why the family is of interest. They are not proved in Lean and
are not claimed by this package.

* $X_{s,t}$ is an elliptic K3 surface over the $v$-line with fibres of types $IV^*$ (at
  $\infty$), $I_0^*$ (at $v=-2$) and ten $I_1$. In the normalisation
  $y^2=(v+2)(x^3-3ax+D_5(v)+c)$ one has $a^3=J(s)J(t)$ and $c^2=4(J(s)-1)(J(t)-1)$ with
  $J=4g^3/(27q^2)$.
* The curves $C_s$ are the cyclic covers of the line of degree five with local monodromies
  $(1,1,1,2)$, the genus-four family of Moonen's table and of de Jong–Noot; their Jacobians have
  an action of $\mathbb Z[\zeta_5]$ of signature $((1,1),(2,0))$ and are parametrised by a
  Shimura curve.
* The transcendental lattice of $X_{s,t}$ carries real multiplication by $\mathbb Q(\sqrt5)$.
  A numerical check: for 27 primes $p\le 257$ inert in $\mathbb Q(\sqrt5)$ and several members
  of the family, the number of affine points of $y^2=(v+2)(x^3-3ax+D_5(v)+c)$ over
  $\mathbb F_p$ is divisible by $p$, as real multiplication predicts, while this fails at almost
  all of these primes when $D_5$ is replaced by a nearby quintic.
* A dominant rational map from a product of curves makes the motive of $X_{s,t}$ a direct
  summand of the motive of $C_s\times C_t$; this is the mechanism of Paranjape's theorem for
  double planes branched along six lines.
