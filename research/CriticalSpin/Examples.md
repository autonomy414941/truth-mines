# A computable example and verification

## 1. Extremal Kerr string

Use the [mass-one example](../Critical/Example.md) with $z$
circle of period $2\pi$ as in [Dense, Tests](../Dense/Tests.md).
Here $z$ denotes the string coordinate, not the volume coordinate
of Cut. Take
$$
    S=\Lambda(-\partial_\varphi/2+\partial_z/\sqrt3),\qquad
       \Lambda>0,\qquad Z=\partial_\varphi,\qquad c=1/2 .
$$
The generator is the standard extremal Kerr generator.
The data are independent of $\Lambda$ and the real line of $S$
does not change. For $t=\cos\theta$ in this calculation, the
horizon section metric and $U=\Gamma/c$ are
$$
     \gamma=\frac{1+t^2}{1-t^2}\,dt^2+
                    \frac{4(1-t^2)}{1+t^2}\,d\varphi^2+dz^2,
                    \qquad U=1+t^2 .
$$
See [Kunduri–Lucietti–Reall (52)–(53)](https://arxiv.org/abs/0705.4214)
at zero boost. Thus $\eta=d\varphi+(\sqrt3/2)dz$,
$$
     V=\frac{t^2(3-t^2)}{2(1-t^2)},\qquad d_0^2=3/2 .
$$
At zero, $dt$ is unit and the first derivative of $V$ vanishes,
so its second derivative agrees with the arclength one.

For the first correction, use (1) and (2) of
[Critical, Example](../Critical/Example.md) at $\Lambda=1$,
which suffices since the line is unchanged. At the equator
$\partial_\rho R=1$ at the horizon in Boyer–Lindquist radius
since $\partial_r R=2/(1+t^2)$ and $\Gamma=(1+t^2)/2$.
The derivative of the determinant divided by $\rho^2$ there
is $-1/6$. The first factor of $q$ on the kernel is normalized
by $U|\eta|^2=1$ at zero, and $c\Gamma|S|^2=1/3$ at this
speed. Hence
$$
                 b_0=1/2,\qquad P_*=\tfrac38(9-4\sqrt2).
$$
The angular change from the cut does not affect the derivative
at the critical orbit by vanishing of the first angular derivative.
The constant first trace cut used throughout preserves the
axial and string symmetries.

For an integral character $(p,q)$, $n=p$ and
$m=\Lambda(-p+2q/\sqrt3)$. As $m\to0$ on nontrivial characters
one has $|p|\to\infty$ and, up to simultaneous reversal, both
integers are eventually positive. On the adverse sign,
$3p^2-4q^2>0$ is an integer congruent to zero or three modulo
four. It is at least three. Therefore
$$
          -mn=\frac{\Lambda p(3p^2-4q^2)}
                           {3(p+2q/\sqrt3)}>\Lambda/2 .
$$
Starting from $(1,0)$, the map
$(p,q)\mapsto(7p+8q,6p+7q)$ preserves $3p^2-4q^2=3$
and gives increasingly large positive integers with $m\to0$
and $-mn\to\Lambda/2$. Thus the lower limit is $\Lambda/2$
approached from above on these characters, and (T) holds exactly
for
$$
                   \Lambda\ge \tfrac34(9-4\sqrt2)
                                  =2.5073593128\ldots .
$$
The statement about this range concerns the sufficient test.
The reference metric is symmetric at **every** speed, including
below it. One can apply the theorem also to unknown smooth vacuum
collars with the stated data through first normalized transverse
order. The string has a compact end direction and for these
speeds the chosen stationary Killing field has a rotational
component at infinity. No asymptotically flat exterior example
of failure or of sharpness for rigidity is claimed.

## 2. Scope of the checks

* [Spin.lean](Spin.lean) verifies ten elementary algebraic
  implications. These include the exclusion of two double roots
  from the matrix equation, the positive polynomial margin,
  the two pieces of the integrated phase lower bound, the
  numerical margin after the extra cutoff, the endpoint
  inequality and string constants.
* [check.py](check.py) uses Python and SymPy with exact arithmetic.
  It checks the fourth-order equation for $U$, the two by two
  evolution on 32 jets, and the rotation identity on 36 jets
  satisfying the relevant pointwise cut equations. It computes
  the characteristic polynomial on the five-dimensional trace-free
  symmetric square, the string angular and Gram quantities,
  80 Pell pairs and the residue calculation, and the integrated
  phase and radial well identities. These are algebraic tests,
  not a verification of the PDE estimates or the geometric theorem.

For the geometric inputs compare
[Kunduri–Lucietti, §5.3](https://arxiv.org/abs/0806.2051)
on the near-horizon polynomials,
[Chruściel](https://arxiv.org/abs/2612.43415) for smooth
affine jets and [Zhou v2, §2](https://arxiv.org/abs/2611.11495v2)
for the limiting angular operator. The symmetric tensor action
is also related to the computation at a
[vertical null torus of the subextremal ring](../RingThreshold/README.md).
Here there is one leading angular oscillator and an additional
radial scale, with no assumption of a timelike stationary
linear combination on an open collar. The [earlier one-sided
result](../OneSided/README.md) requires an unspecified large
constant in the smooth case, or supplementary control on certain
characters. The explicit bound here gives no supplementary
control on the modes below (T), and no proof of unrestricted
continuation.
