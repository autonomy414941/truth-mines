# Comparison and finite checks

## 1. How much of the tail is tested

The common comparison $x=e^{s/2}$ is the inverse square
root of $\rho$. Bound (1) of [the theorem](README.md) allows
an arbitrarily small positive constant and any fixed finite
power of $\log(1/\rho)$ in the denominator of the exponent.
For example the scalar profile
$$
            f(s)=\exp(-2 x/s^3),\qquad s>1
$$
has the bound (1) with $a=3$ and $c_2=1$. Extended by
zero at $\rho=0$, it is smooth and flat, since every fixed
number of $\rho$ derivatives costs at most an exponential
in $s$ times a power of $s$. It does not have a bound
$C\exp(-c x)$ for any $c>0$. This illustrates the loss
removed by the argument. Smooth flatness on its own also
allows, for example, $\exp(-s^2)$ which fails (1) for
every fixed $a$. These profiles make no vacuum assertion.

In [One-sided (3)](../OneSided/README.md) the small products
required a test throughout the collar with exponent
$A\min(x\sqrt{P},v)$. Here the extra angular test uses only
$b_j$ at $dP\le y\le M$, and does not reach as far as
$y=P/v$ where $x\sqrt{P}=v$, for large $v$. Nor is it
needed anywhere if $0<P<c_1(\log v)^{-2\gamma_0}$.
The common hypothesis (1) is additional. These tests are
not asserted to be ordered. At a positive one-sided product
floor the unconditional results in
[Critical spin](../CriticalSpin/README.md) or
[Critical spectrum](../CriticalSpectrum/README.md) apply
in the cases specified there.

## 2. Why use the stationary frequency

The interval where the coefficient is frozen has endpoints
of sizes $\log v$ and $2\log v$ for a tested character.
For large powers the largest and smallest phases on different
characters at a single radius can differ by a factor greater
than two. Estimating the nonlinear source by the minimum
phase alone would then cost too much. The argument uses
$\log(1+1/|m|)$ because on the relevant interval this is
$\log v+O(1+\log\log v)$, while on a sum of characters
it is at worst $\log 2$ below the smaller log parameter.
This direction of the inequality is preserved by clipping
and reversed by the decreasing slope coefficient. The sum
of the two input phases has a fixed surplus by comparability.
The surplus can depend on the power.

## 3. Checks and scope

[Slow.lean](Slow.lean) checks eight algebraic steps including
both sign margins, the strict addition bound, the frozen
interval before convolution, and the constant rate increase.
[check.py](check.py) tests the sign and phase margins on
6144 rational cases using the worst allowed shift by one
in the log argument, and checks equality and both ends of
the clipping interval. All checks use exact arithmetic.

The nonlinear PDE and geometric implications remain paper
arguments. For the jet inputs and the stationary Ricci
projection see [Intrinsic jets](../IntrinsicJets/README.md)
and [Dense, Projection](../Dense/Projection.md), which use
[Chruściel](https://arxiv.org/abs/2612.43415) and
[Zhou v2](https://arxiv.org/abs/2611.11495v2).
No outside result providing (1) or (2) for every smooth
solution has been assumed.
