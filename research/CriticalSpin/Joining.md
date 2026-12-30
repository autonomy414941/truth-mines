# Combining the local and end estimates

We use the product range (13) with the adjustment of
[Endpoint](Endpoint.md), and its $s_j,\tau,h,\epsilon_0$.
The lower limit (20) is in force. The following proof allows
a loss in the first rate used to enter the argument, then
raises that rate as in [Rates](Rates.md).

## 1. Sufficient bounds on the slope

In this file put
$$
           F_P(y)=2P-A_0y+b_0 y^2=y f_P(y).
$$
Fix a small $y_0>0$ with $2y_0<y_*e^{-h}$, to be decreased
as needed. Besides (26), require
$$
  F_P(y)-l^2/x^2\ge c(1+y^2)
                \qquad(y\ge y_0,\ |\tau|\ge h/4) .               \tag{28}
$$
Assume $0<l\le C x$. On $y\le 2y_0$ require the estimate from
(15) with $\sigma=3/2$ and a fixed positive lower bound
times $1+\chi^2/x^2$ there, including any eventual cap, and
the uniform relative derivative bounds for $l$ as in Rates.
We need just a sufficiently large rate floor and
$|l'|/l^2$ sufficiently small on the rest of the cylinder,
as checked below. The slope is eventually bounded for each
application to a mode before removal of the cap.

For support in $y\ge y_0$, away from $|\tau|<h/4$,
$\mathcal Q-l^2$ in form sense dominates
$$
                c'\left(\rho\|\nabla B\|_M^2+
                          x^2(1+y^2)\|B\|_M^2\right)              \tag{29}
$$
on each cut. Indeed use the angular estimate for $\mathcal Q$
alone as in [Angular §3](Angular.md), with any small fixed
loss in $A_0,b_0$. More explicitly its mass is at least
$$
          x^2(F_P(y)-\epsilon(y+y^2))-(1+\epsilon)\chi^2
$$
in addition to a positive multiple of the $\rho$ gradient
term. This follows from (10) and the proof there with the
commutator omitted, valid also when $y$ is large since
$\rho$ is small. Here $|\chi|=P/y\le D/y_0$ is bounded, so
(28) suffices.

Combine (27) and (29) with a smooth partition of squared sum
one in $\tau$, supported inside $|\tau|\le h/2$ and outside
$|\tau|<h/4$, respectively. The partition error in the real
part is bounded by $C\|B\|^2$, from differentiating the cutoffs
in $\|RB\|^2$. Thus for support in $y\ge y_0$,
$$
  \operatorname{Re}\langle\mathcal P_\Phi B,B\rangle
      \ge c'\big(\|RB\|^2+\sqrt v\|B\|^2+
            \|\rho\nabla B\|^2+
            \|x B\|_{y_0\le y\le2y_0}^2\big).                    \tag{30}
$$
Use $x^2(1+y^2)=v(1+y^2)/y\ge 2v$ in the outer piece,
and take $v_0$ large. Multiplying this estimate by an arbitrarily
large fixed constant and using Cauchy–Schwarz bounds any fixed
multiple of the right hand side by $\|\mathcal P_\Phi B\|^2$
after further increasing $v_0$. The squared norm error from
Cauchy–Schwarz is paid by $\sqrt v\|B\|^2$.

For support in $y\le2y_0$, (O6) and (15) bound, up to a
fixed constant, the integral of
$$
       l^2 |RB|^2+l\left((x^2+\chi^2)|B|^2+
                                            \rho|\nabla B|^2\right)
$$
by $\|\mathcal P_\Phi B\|^2$. Now combine these two estimates
with a fixed squared partition in $y$ with transition on
$[y_0,2y_0]$. Derivatives in $s$ of the cutoffs are bounded.
For a cutoff $\theta$,
$$
      [\mathcal P_\Phi,\theta]B
                 =-2\theta'RB-\theta'' B+2l\theta' B .
$$
After squaring the error on the overlap costs at most
$C\int_{y_0\le y\le 2y_0} (|RB|^2+x^2|B|^2)$.
It is absorbed by choosing the preceding fixed multiplier in
(30) sufficiently large and then increasing the rate floor and
$v_0$. In particular $\sum_\theta |R(\theta B)|^2\ge |RB|^2$.
This proves, for any required fixed constant $K_1$,
$$
   K_1\int \rho^2\left(
        |RB|^2+|\nabla B|^2+(1+\chi^2+l^2)|B|^2\right)
                                   \le\|\mathcal P_\Phi B\|^2 .   \tag{31}
$$
For the $\chi^2$ term on the high-$y$ piece use its boundedness,
and for the $l^2$ term there use $\rho^2 l^2\le C\rho$.
The small-$y$ piece also has the required arbitrarily large
coefficient by taking $s_r$ large. Constants in the cutoff
and relative derivative bounds on this piece are chosen
independently of the floor and $v_0$.

## 2. Radial constraints

We specify how to apply [One-sided, Forms (8)](../OneSided/Forms.md)
with zero band term. Estimate (31) is enough to absorb the
quantity $N_j^2$ in
[Dense, Projection (3)](../Dense/Projection.md) on the tail.
Use $B=e^{\Phi-s/2} b_j$ there, and
$Y-i\chi d^{-1}$ a bounded first-order angular operator. Choose
$K_1$ above the fixed cost of this substitution, the projected
radial estimate and the squared triangle inequality. The mass
in (31) also controls $\|e^{\Phi-2s} b_j\|^2$. For $w_j,f_j$
use the other two terms on the left of Projection (3).
With the lower cutoff at $s_2$ as in that proof, a valid
fixed-strip term in (O8) is
$$
      C(1+\sup_{[s_r,s_2]}l)e^{\Phi(s_2)} D_j .
$$
The length $s_2-s_r$ is bounded by a fixed constant determined
by the oscillation of $\log\Gamma$ and the cutoff widths.

In [Critical, Radial §§2–3](../Critical/Radial.md) the
transport estimate (2) uses the derivative of $l$ only to
absorb a multiple of $\int |l'||b|^2$ in $\|lb\|^2$ in the
weighted variable. Its uses with a fixed power of $l$ cost
a further fixed multiple of this ratio. Thus $\inf l$ large
and $\sup |l'|/l^2$ sufficiently small suffice. Commuting
the integral $I$ across a coefficient there differentiates
the coefficient, not the weight. The fixed-$r$ elliptic
estimate (5) there differentiates the weight at most twice,
costing $C l$ and $C(l^2+|l'|)$ relative to the weight.
Conjugation of $\mathcal P$ itself is used in (31) and
the fixed-strip cutoff above. No estimate on the third
derivative is needed on the part treated by (30), which
uses just the real form. This verifies the stated relaxation
of the relative bounds for the conversion. The constants
in these radial estimates and the substitutions are uniform
as $s_r$ increases on a fixed smooth collar. In particular the
coefficient bounds, angular charts, and length of the strip
are uniform there. The projected source is allowed the fixed
cost $e^{Ls}$ of Projection (2).

## 3. Entering the estimate

Choose $h$ in Endpoint also smaller than $1/100$. Let
$\zeta(\tau)$ be a smooth cutoff in $[0,1]$ supported in
$|\tau|<h$, identically one on $|\tau|\le h/2$.
Start with the common capped weight $\Phi_0,l_0$ of
[One-sided, First §1](../OneSided/First.md).
Set $\alpha=L e^{-s_r/2}$ with $L$ fixed sufficiently large
and $s_r$ to be chosen large. The cap position $B_0'$ ranges
from $s_2+1$ to infinity. In (13) only, replace the slope by
$$
      l=(1-\zeta)l_0+\zeta\sqrt{l_0},
      \qquad
      \Phi(s)=\Phi_0(s)-\int_{s_r}^s(l_0-l)(t)\,dt .               \tag{32}
$$
In particular $l\ge\sqrt L$. Near the critical radius $l_0\le
\alpha x$ gives (26) by smallness of $\alpha$. Away from
$|\tau|<h/4$ the polynomial $F_P$ is at least $c(1+y^2)$
by (21), since at $P_*$ it is $b_0(y-y_*)^2$. Thus (28)
holds by taking $v_0$ large and $\alpha$ small.
Near $y=0$ use exactly the small-$y$ estimate of Rates §2
with $P_0=P_*/2$. Use (15) there with small $\epsilon$ in
the angular estimate. These decisions can all be made
uniformly for sufficiently small $\alpha$.

For the derivative bound, $|\zeta'|\le C\sqrt{1-\zeta}$
by smooth nonnegativity of $1-\zeta$ and the bounded second
derivative. In the transition region where $\zeta\ge1/2$,
$$
       l\ge c((1-\zeta)l_0+\sqrt{l_0}),\qquad
       |l'|\le C(l+l_0\sqrt{1-\zeta}).
$$
Thus $|l'|/l^2\le C l_0^{-1/4}$ there, by splitting at
$1-\zeta=l_0^{-1/2}$. Elsewhere where $\zeta<1/2$ the
denominator is comparable to $l_0^2$ and the derivative is
$O(l_0)$. These facts ensure the required constants by a
large $L$ depending on the fixed cutoff and estimates.
All other characters retain the common weight.

The loss in the phase is at most $2h l_0(s)$, since $l_0$ is
nondecreasing. Also $\Phi_0\ge2 l_0$ because $l_0'/l_0\le1/2$.
Thus with $\kappa=9/10$,
$$
                       \kappa\Phi_0\le\Phi\le\Phi_0.               \tag{33}
$$
It matters here that in the nonlinear estimate the weights
are no longer the same for every character.

Let $X_B=\|e^{\kappa\Phi_0-2s}\mathcal U\|_{s\ge s_r}$,
where $B$ here indexes the cap. Sum the converted estimates
using (33). The fixed-strip contribution tends uniformly to
zero as $s_r\to\infty$ because the triple is flat, the common
upper weight and slope are bounded on the strip in terms of
$L$ and its length alone, and all constants in §2 are uniform.
The source in squared sum norm costs at most
$C e^{L_1 s}W(s)^{3/2}$ in the notation of Rates, with a fixed
exponent $L_1$. Since $e^{\kappa\Phi_0(s)}W(s)
\le X_B$, we get
$$
   X_B\le o(1)+C\|e^{L_1 s}W(s)^{3/2-1/\kappa}\|_{s\ge s_r}
                                      X_B^{1/\kappa}.             \tag{34}
$$
The coefficient tends to zero by flatness. For $B_0'=s_2+1$
the slope is bounded on the whole tail by a constant depending
only on $L$ and the fixed strip length, by the exponential
taper of the logarithmic derivative. Then $X_B\to0$ as
$s_r\to\infty$ by flatness. Fix $s_r$ so both coefficients
in (34) are below $1/4$ and this starting norm is below one.
For finite cap positions the norm is continuous by dominated
convergence on compact parameter intervals (each has a common
linear upper bound on the phase in $s$). It cannot reach one.
Fatou's lemma gives $X(\kappa\alpha)<\infty$ with this fixed
positive, possibly very small, $\kappa\alpha$.

## 4. Increasing the rate at the endpoint

Use Rates §§3–5, now with $\kappa\alpha\le a<A_*$ and
$\lambda=9a/5$. Increase the lower starting position as needed,
keeping the positive lower bound on $a$ already obtained.
The cases outside (13) and the case $\lambda>(101/100)C_P$
use the very same estimates there. For the remaining characters
in (13) define $\mu$ by (17) with the polynomial $F_P$
of this file only on $|\tau|\ge h/4$, where that polynomial
has a uniform positive lower bound times $1+y^2$. Use
$$
      l=(1-\zeta)x\mu(y)+\zeta\beta\sqrt x,\qquad
                     \Phi(s)=\int_{-\infty}^s l(t)\,dt,            \tag{35}
$$
omitting the first term where its multiplier is zero.
Choose $\beta>0$ sufficiently small that (26) holds on the
inner region, using $x=\sqrt{v/y}$ there. On the entire support
of $\zeta$, $\beta\sqrt x\le\lambda x$ and,
where $\mu$ is needed, $\beta\sqrt x\le x\mu(y)$ by large
$v_0$ and the positive rate floor. Formula (17) gives
$F_P-\mu^2\ge (1-(99/100)^2)F_P$ on its domain of definition.
This proves (28).

The small-$y$ estimate follows from (18) as before, using
$P\ge P_*/2$ and bounded derivatives near $y=0$. The derivative
condition of §2 follows as in (32) with $x$ in place of $l_0$
and fixed positive comparison factors, since $\mu$ and its
relative derivatives are bounded on its domain for the
parameters now in use. On each character take the eventual
cap of Rates §5 past the region $y\ge y_0$ and past the
transition to the small-$y$ estimate. This leaves (26), (28)
and the required estimates intact.

We still have (16) before capping. For its lower bound compare
(19) with $F_{P_*}(y)=b_0(y-y_*)^2$.
If $P\ge P_*$ then the estimate by
$\min(1,|y/y_*-1|)$ there is unchanged. If $P<P_*$ then for
$|\tau|\ge h/4$ the lower bound for
$\min(1,\sqrt{F_P(y)}/C_P)$ loses at most $C v^{-1/4}$ compared
with $\min(1,|y/y_*-1|)$. Indeed $F_P\ge F_{P_*}-2\gamma/\sqrt v$
and $C_P<C_{P_*}$. The integration on the support of $\zeta$
may be omitted entirely for a further normalized loss of at most
$h$ since $\int_{-\infty}^s x(t)\,dt=2x(s)$ and this interval
has length at most $2h$. The constant
$(99/101)(99/100)(13/20)$ exceeds $3/5+1/100$.
This proves (16) by increasing $v_0$ once more.
The upper bound follows from $l\le\lambda x$.

Now repeat the cap removal and sum in Rates §5 with (31)
and the conversion of §2. The fixed-strip cost is bounded at
each stage since $\lambda\le 2A_*$. We get $X(27a/25)<\infty$.
Finitely many steps and the cited vanishing argument prove the
theorem under (20), including the case of products equal to
$P_*$ along an infinite subsequence when the other products
satisfy (20) as well.
