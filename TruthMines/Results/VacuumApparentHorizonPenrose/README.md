# Vacuum failure of the future-only apparent-horizon area bound

[`Main.lean`](Main.lean) and the [polynomial tube certificate](../../../certificates/vacuum-apparent-horizon-penrose/README.md)
give a smooth, complete, two-ended asymptotically flat vacuum initial data set
on $\mathbb R^3\setminus\{0\}$. For the end at spatial infinity, the ADM
momentum vanishes and the ADM energy equals a positive ADM mass $m$. The
outermost future marginally outer trapped surface $S_H$ is smooth and satisfies

$$
H_g+\operatorname{tr}_{S_H}k=0,\qquad
\operatorname{tr}_{S_H}k>0,\qquad
|S_H|_g>\frac{21}{20}\,16\pi m^2.
$$

This is a **mixed proof**. In Lean the theorem
`exists_vacuum_counterexample_with_local_frontier` takes one explicit
argument, `VacuumIntervalCertificate`. It proves the quantitative statement
and identifies three relative frontiers. The original strict inequality
and its negation-of-universality corollary follow in the same module.
The numerical witness is independently verified outside the kernel. It
consists of two finite chains of polynomial segments, checked with both
Arb and integer interval arithmetic. The [certificate documentation](../../../certificates/vacuum-apparent-horizon-penrose/README.md)
details the nonformalized interval calculations. All propagation from local
boxes to statements about the true solution, both infinite ends, the exact
MOTS and the comparison against arbitrary competitors are proved in Lean.

## External question and scope

[Mars, §3, equation (23)](https://arxiv.org/pdf/0906.5566#page=13) discusses
the bound using the area of the boundary of the future outer trapped region
for a selected end. [Ben-Dov, equation (4) and §4](https://arxiv.org/pdf/gr-qc/0408066#page=3)
already disproved the general version by a spherically symmetric construction
with dust. The question here is whether imposing the **vacuum constraints
everywhere** suffices. The construction replaces the matter mechanism by
an angularly dependent second fundamental form on a radial three-metric.

[Karkowski, Koc and Swierczynski](https://arxiv.org/abs/gr-qc/9312003)
and [Karkowski and Malec, §VIII](https://arxiv.org/pdf/gr-qc/0412100#page=8)
reported successful numerical tests in the vacuum families they studied.
Those tests concern specific families. The latter paper's observation about
horizons bifurcating from outermost minimal surfaces is a more specific
question. [Carrasco and Mars](https://arxiv.org/abs/0911.0883) treated
a generalized apparent horizon using the absolute value of the tangential
trace. Its equation has a different sign condition here.

The minimum enclosing area in Mars (22) is a different quantity. Exterior exclusion of both MOTS and MITS is an additional hypothesis
discussed by [Cabrera Pacheco and Wolff, §3](https://arxiv.org/pdf/2310.13547#page=9).
Indeed $H_g-\operatorname{tr}_{S_H}k=-2\operatorname{tr}_{S_H}k<0$ on
the witness. The data have two ends, whereas [Xu, Assumption 2.10](https://arxiv.org/pdf/2512.04137v5#page=11)
imposes a single end. There is no claim about a one-ended realization,
existence of a separate MITS, a stability eigenvalue, spacetime evolution
or weak cosmic censorship.

## Data and radial system

Write $\rho$ for signed proper distance, $r$ for area radius, $p=r'$,
and $Y=(r,p,d,q,B)$. The five initial values at zero are
$(3/20,0,5,15,-1/2)$. Write $\tau$ for the smooth transition which is
zero on $(-\infty,0]$, one on $[1,\infty)$ and
$e^{-1/t}/(e^{-1/t}+e^{-1/(1-t)})$ in between. The four arguments in
`axSCtrl` are

$$
g_-=\tau((-20B-22)/7),\quad w_o=\tau((-20B-35)/9),\quad
t_i=\tau((-50\rho-7)/4),\quad w_i=\tau((20B-30)/9).
$$

Set
$$
S=g_-\left[-9B/5+w_o(36+115B)/25\right]+
 t_i\left[65+w_i(7-140B)\right]/50,
$$
$$
a_2=(S^2-4B^2-1)/4,\quad a_0=(-a_2-1/2)q+(B^2-S^2/2)d,\quad
J=2B^2q(q+d)-S^2(q+d)^2/2.
$$

The five equations are

$$
\begin{aligned}
r' &= p, \\
p' &= (1-p^2)/(2r)+rJ/4,\\
d' &= (d/r)((-2B^2+S^2/2-3/2)p+3B),\\
q' &= ((2a_0-q)p-Bd)/r,\\
B' &= ((2B^3-BS^2/2-3B/2)p-B^2-S^2/2-2S-1/2)/r .
\end{aligned}
$$

For the isotropic Euclidean radius $R=\|x\|$, use
$R(\rho)=C\exp\int_0^\rho r^{-1}$ with $C$ chosen by the exterior limit
$r/R\to1$. Let $n=x/R$, $e$ be the unit vector along the last coordinate
and $u=n\cdot e$. In Cartesian components the tensor fields are

$$
g=(r/R)^2 I,\qquad k=(r/R)^2\left[(K_0+K_1 u^2)I+
 (K_2+K_3u^2)n\otimes n+K_4e\otimes e+
 K_5u(n\otimes e+e\otimes n)\right],
$$
$$
K_0=(q-Sd)/2,\quad K_1=(1+S)d/2,\quad K_2=a_0-K_0,\quad
K_3=(a_2+2B+(S-1)/2)d,\quad K_4=Sd,\quad K_5=-(S+B)d .
$$

These expressions are regular at the axis. [`AxisymmetricLift.lean`](AxisymmetricLift.lean)
proves both vacuum constraints. [`AxisymmetricVacuumODE.lean`](AxisymmetricVacuumODE.lean)
first constructs a smooth global solution for a clamped field. The interval
comparison on $[-3,7/2]$ and a forward invariant region for each tail
show that the original equations hold everywhere. The inner tail uses
time $-\rho$ and reflected variables. [`AxisymmetricSurfaceAndAF.lean`](AxisymmetricSurfaceAndAF.lean)
and [`ConformalGeometry.lean`](ConformalGeometry.lean) yield path-metric
completeness, the two asymptotically flat charts, and the ADM sphere-flux
limits. The inner chart uses a Kelvin inversion.

### Why the mass comparison has a margin

The modified mass uses the **square of the averaged tangential trace**,
$(q+d/3)^2$. In the usual round-sphere Hawking mass the angular average
of the square would contribute an additional $r^3d^2/90$. The argument
uses the directly proved identity

$$
M=\frac r2\left(1-p^2+\frac{r^2}{4}(q+d/3)^2\right),\qquad
M'=\frac{(2B^2+S^2)d^2r^2p}{18}.
$$

At $\rho=0$ one has $2M=0.384375$. The sign of $M'$ alone does not
control the net change. At $7/2$ the verifier bounds $2M+10^{-4}/r$
by $0.38551$. The tail proof bounds $2m$ by that corrected value and
proves $m>0$. Thus $m-M(0)<0.0005675$. On the other side the corrected
value at $-3$ is below $0.4$, providing the inner tail entry. In the
horizon shell the separate certified lower bound $r\ge0.39655$ directly
controls the area. No subtraction of two estimated integrals is required.

## Solving the MOTS equation through the poles

Put $v=f'(u)$, $z=(1-u^2)v^2/r^2$ and $L f=((1-u^2)f')'$. All radial
coefficients in the following expressions are evaluated at $\rho$.
Write $a=a_0+a_2du^2$ and $c=(q+Sd+(d-Sd)u^2)/2$. The tangential trace
and the scalar equation use

$$
T=q+du^2+\frac{z(a-c)-2(1-u^2)uvBd/r}{1+z},\qquad
G(\rho,u,v)=(2+3z)pr+uvz+r^2(1+z)^{3/2}T.
$$

[`GraphEquation.lean`](GraphEquation.lean) shows that the sign of the
future expansion of the level function $\rho-f(u)$ is the sign of
$G(\rho,u,f'(u))-Lf(u)$. Thus $Lf=G(f,u,f')$ on the MOTS. This identity
also holds at $u=\pm1$.

A contraction on continuous functions on $[0,9/8]$ corrects the seed
$$
f_0(u)=10^{-9}(-408252279-1342443u^2+20443u^4-369u^6).
$$
For a correction $h$ let $\bar h=\int_0^1h$, and set
$$
Qh(u)=\frac{\bar h-\int_0^1h(1+(u-1)t)\,dt}{1+u},\qquad
Bh(u)=\int_{9/16}^u Qh.
$$
Extend $Qh$ oddly and $Bh$ evenly. Put $f=f_0-\bar h+Bh$ and
$v=f_0'+Qh$. The map is $h\mapsto G(f,u,v)-Lf_0+\bar h$.
Since $L(Bh)=h-\bar h$ on the nonnegative interval, a fixed point gives
the equation. [`PoleIntegral.lean`](PoleIntegral.lean) proves the uniform
operator bounds $1$ and $9/16$ for $Q$ and $B$.

Subtract the identity in the radial variable before estimating the update.
The certified bounds $|G_\rho-1|\le3/20$, $|G_v|\le17/100$ hold for
$-0.411\le\rho\le-0.407$, $|v|\le1/250$, $0\le u\le9/8$. The Lipschitz
constant is at most
$$
9/16+(3/20)(25/16)+17/100 < 97/100.
$$
The seed residual is at most $1/1500000$. These bounds preserve the
closed ball $\|h\|_\infty\le1/40000$ and give a fixed point there.
On the physical interval $[-1,1]$ the polynomial obeys
$-0.409575\le f_0\le-0.408252$. The displacement is at most
$25/(16\cdot40000)$, so $-0.40962\le f\le-0.4082$.

To obtain smoothness, first differentiate the flux $(1-u^2)v$.
[`PoleRegularity.lean`](PoleRegularity.lean) gains one derivative on
every weighted power $(1-u^2)v^j$ before requiring another derivative
of $v$ at a pole. All slope-dependent terms of the forcing are functions
of those weighted powers. With $g_0$ the improved forcing, near either
$c_0=\pm1$ one has
$$
 (u+c_0)v(u)=-\int_0^1g_0(c_0+(u-c_0)t)\,dt .
$$
[`PoleAverage.lean`](PoleAverage.lean) handles the value at the pole by
continuity. The denominator $u+c_0$ stays away from zero there. Induction
in [`GraphSolution.lean`](GraphSolution.lean) gives a smooth extension
to $(-9/8,9/8)$, with the equation at the endpoints included.

## Outermostness and area

[`MaximumPrinciple.lean`](MaximumPrinciple.lean) uses a second-order contact
comparison against a regular local defining function. A positive maximum of
a barrier is attained away from the puncture and cannot occur in the interior
or at a boundary point admitting a weak outer support. There are two barriers.

1. Round spheres have positive future expansion for $\rho\ge-0.4$ by
   the core lower bound and the exterior tail estimates. They confine
   every weak region to $\rho\le-0.4$.
2. On $[-0.411,-0.4]$ the trace is positive and $G_\rho>0$. If
   $\rho>f(u)$ there, a translate of the graph has positive expansion.
   [`OutermostMOTSFoliation.lean`](OutermostMOTSFoliation.lean) applies
   this barrier to exclude the remaining exterior. No sign hypothesis on
   all translates far inside the horizon is needed.

[`Defs.lean`](Defs.lean) uses global regular defining functions separating
the ends and takes a union of open interiors. This gives
`IsOutermostFutureMOTSP3` with all four of its original fields.
[`SelectedEnd.lean`](SelectedEnd.lean) also considers complements of
connected open exteriors containing the chosen end, with compact regular
locally defined $C^2$ weak outer boundary. There is no condition on
which side contains the other end. The graph and its exterior are path
connected by radial parametrization. The union of the closed sides is
exactly the graph's closed side (`selectedTrappedRegion g k = closedSide S_H`
and `localTrappedRegion g k = closedSide S_H`), whereas the global
defining-function union is the open strict interior
(`futureOuterTrappedRegionP3 g k = S_H.interiorRegion`). All three regions
have the exact same relative frontier $S_H$ in $\mathbb R^3\setminus\{0\}$.
Competitors need no rotational symmetry, convexity, connected boundary or
graph representation.

The area in [`Defs.lean`](Defs.lean) integrates the Riemannian surface Jacobian
against two-dimensional Euclidean Hausdorff measure, using [`SphereMeasure.lean`](SphereMeasure.lean)
for the unit-sphere measure $4\pi$ and radial projection bound.

For the graph, [`HorizonArea.lean`](HorizonArea.lean) includes the loss from
radial projection. With $a=-0.40962$, $b=-0.4082$, $r_*=0.39655$ and
$r\ge r_*$ on $[a,b]$,
$$
\frac{|S_H|_g}{4\pi}
 \ge r_*^2 \exp\left(-2\int_a^b\frac{d\rho}{r}\right)
 \ge r_*(r_*-2(b-a))
 =\frac{39655\cdot39371}{10^{10}}
 >\frac{21}{20}\left(\frac{38551}{100000}\right)^2
 >\frac{21}{20}(2m)^2.
$$

This bound uses only certified inequalities. No numerical quadrature of
the horizon area is needed.

## Verification

Run the repository's [scoped build and compiled audit](../../../CONTRIBUTING.md)
and the certificate checks. For a direct check of the main reduction and
the finite computation, use

```sh
lake build TruthMines.Results.VacuumApparentHorizonPenrose.Main
python3 -E -B -O tools/verify_certificates.py certificates/vacuum-apparent-horizon-penrose --tier all
```
