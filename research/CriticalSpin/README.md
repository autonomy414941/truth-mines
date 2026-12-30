# An explicit threshold for smooth rigidity at critical rotation

## Smooth theorem

Use the setting and normalization of
[One-sided critical rotation](../OneSided/README.md).
Thus the five-dimensional vacuum horizon is smooth, nonexpanding
and rotating with zero mean surface gravity, a compact connected
orientable cut, stationary cuts, and non-gradient horizon one-form.
Work in the affine constant first trace gauge on the positive
transverse side. The projected stationary field $S$ is dense in a
two-torus on the section. The limiting form $q_*$ on
$\operatorname{Ann}(S)$ is nonnegative and has equality somewhere
on a nonzero covector. The first correction $q_1$ in $\rho=r/\Gamma$
is positive at every such equality. See [Critical](../Critical/README.md)
for the full definitions, using density in place of periodicity.

Let $Z=K/c,\ W=S/c,\ U=\Gamma/c$ on the cut, and on the
principal orbits write $\eta$ for the unique covector with
$\eta(Z)=1,\ \eta(W)=0$ and zero normal component to the orbits.
Let $t$ be arclength normal to these orbits. Then
$$
                     V(t)=U|\eta|^2-1
$$
has a **unique** zero $t_0$ on the quotient, and it is double.
Define the positive geometric constants
$$
 \begin{split}
   d_0&=\sqrt{U(t_0)V''(t_0)/2},\qquad b_0=q_1(\eta,\eta)|_{t_0},\\
   A_0&=(2\sqrt2-1)d_0,\qquad
   P_*=\frac{A_0^2}{8b_0},\qquad
   y_*=\frac{A_0}{2b_0},\qquad d_s=\sqrt{A_0/2}.
 \end{split}
$$
For each character let the infinitesimal actions of $W,Z$ be
$im,in$, and write $v=|n|$. **If**
$$
 \boxed{\displaystyle
    \liminf_{\substack{|m|\to0\\mn<0}}
             \sqrt v\,\big(-mn-P_*\big)>-\tfrac12 y_* d_s ,}       \tag{T}
$$
**then** the affine generator is Killing on a smaller positive
collar and the entire two-torus acts there by isometries,
commuting with the stationary flow. There are no frequency
conditions on the opposite sign and no extra regularity
assumptions on the unknown metric.

In particular a one-sided product bound $-mn\ge P_*$ for all
sufficiently small $|m|$ on this sign suffices, as does a
lower bound $P_*-o(v^{-1/2})$. A bare lower limit equal to
$P_*$ does not by itself specify the approach rate required in
(T). The coefficient can be computed using just the limiting
data and the first normalized transverse correction. For example
the [critical Kerr string](Examples.md) with the stated standard
circle period satisfies (T) at and above the explicit speed
$\tfrac34(9-4\sqrt2)$.

## Argument

* [Cut](Cut.md) derives a matrix equation on the orbit interval
  and the unique double zero. At it the vacuum cut equation fixes
  the squared angular rotation rate at $2d_0^2$.
* [Angular](Angular.md) keeps the full first-order action on
  symmetric tensors in the reduced equation. The lowest
  transverse oscillator contributes $d_0v$, the tensor action
  contributes $-2\sqrt2\,d_0v$, and the two other terms of the
  limiting angular energy are $v(b_0y+2P/y)$ for $P=-mn$,
  $y=\rho v$. This locates $P_*$.
* [Rates](Rates.md) first proves the theorem when the one-sided
  product lower limit strictly exceeds $P_*$. The radial
  slope can decrease near the critical level. Its integrated
  value retains more than three fifths of the original target,
  allowing successive increases against the quadratic source.
* [Endpoint](Endpoint.md) and [Joining](Joining.md) prove (T).
  They use a second, radial oscillator of energy $d_s\sqrt v$,
  a refined angular error of order one, and a continuity
  argument for the first rate with different weights on the
  different characters.
* [Examples and checks](Examples.md) gives a physical local
  example, the arithmetic, the limits of the tests and prior
  comparisons. The proofs are on paper. [Lean](Spin.lean)
  and [exact calculations](check.py) check parts of the argument.

Neither the leading nor the next threshold is asserted to
be necessary for symmetry. The matching localized tests below
them are tests of the estimates. This leaves smaller products,
nonpositive first correction, supercritical leading twist
and the global smooth continuation problem unresolved.
