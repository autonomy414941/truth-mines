# A radial spectral test and almost every speed at critical rotation

## Geometric setting

Use the smooth stationary rotating five-dimensional vacuum
horizon, zero mean surface gravity, non-gradient horizon form,
compact cut and normalized affine gauge of
[One-sided critical rotation](../OneSided/README.md).
Keep the dense two-torus case there, with $q_*\ge0$ on
$\operatorname{Ann}(S)$, equality on some nonzero covector and
$q_1>0$ on the nonzero equality directions. The torus acts on
the **cut**. Isometry on an open collar is a conclusion.

Fix the normalized cut data through the first transverse
correction of the triples $(\gamma,h,F)$ and a dense line
with a specified nonzero vector $S_0$. Write
$$
   S=\Lambda S_0,\quad \Lambda>0,\quad
   W_0=S_0/c,\quad Z=K/c.
$$
For a nontrivial torus character write $i m_0,i n$ for the
infinitesimal actions of $W_0,Z$, and set
$$
   m=\Lambda m_0,\quad v=|n|,\quad P=-mn,\quad
   \rho=e^{-s},\quad x=e^{s/2},\quad y=v\rho .
$$
The line is assumed to have the following **positive one-sided
product floor** of arbitrary size
$$
      \liminf_{\substack{|m_0|\to0\\m_0 n<0}} (-m_0 n)>0.           \tag{1}
$$
In particular any badly approximable direction qualifies.
Approximations of arbitrarily high order from the opposite side
are also allowed. The dense line, the cut torus action, and the
normalization $c,\Gamma,K$ are fixed when varying $\Lambda$.

## Theorem

For every $\Lambda>0$ outside a set of Hausdorff dimension
**at most $1/2$**, every such smooth vacuum collar with these
data and stationary projection $\Lambda S_0$ has its affine
generator Killing, and the whole joint torus acts isometrically
on a smaller positive collar. This includes almost every
positive speed in Lebesgue measure. There is no assumed rate of
angular regularity or of flatness beyond smoothness. One cannot
generally change the speed in a given solution. The statement
is uniform over all unknown higher data for a given speed, with
the collar size allowed to depend on the actual solution.

Here is the individual sufficient condition. Use a compact
positive speed interval. Choose fixed $0<p<D$ with $p$ below
the one-sided lower bound throughout the interval and $D$
sufficiently large as in [One-sided](../OneSided/README.md).
Test only the characters $p\le P\le D$, $v$ sufficiently large.
On a fixed interval
$$
                    a\le y\le b
$$
with sufficiently small $a>0$ and large $b$, form the Dirichlet
operator $\mathcal P_j^0(\Lambda)$ in [Operator](Operator.md),
using the limiting and first transverse jets only. The condition is
$$
      \operatorname{dist}\big(0,\operatorname{spec}
                       \mathcal P_j^0(\Lambda)\big)
          \longrightarrow\infty \quad
                      (v\to\infty,\ p\le P\le D).                  \tag{2}
$$
If the range is eventually empty the condition holds. The
growth can be arbitrarily slow. A failure of symmetry forces
bounded distance to zero along infinitely many of these angular
characters.

## Proof

* [Operator](Operator.md) proves that the model approximates
  the full projected operator up to bounded spectral error at
  the energies needed here. It counts $O(\sqrt{v})$ possible
  eigenvalues and gives the exceptional-set estimate by an
  affine dependence on $\Lambda$ with positive variation at
  small energy.
* [Weights](Weights.md) constructs a weight that is essentially
  constant in slope over the spectral test interval. It is
  comparable there to a multiple of $\sqrt{v}$ in the exponent
  before capping. At both ends it depends only on $s$, up to a
  controlled transition. It retains a strict inequality for
  addition of the characters. A common change of scale for
  radius and angular frequency keeps both transitions outside
  the test interval even during capping.
* [Estimates](Estimates.md) uses the spectral gap and the
  weighted equation on the remaining regions. It gives a
  uniform bound with the projected Ricci error on the right.
* [Nonlinearity](Nonlinearity.md) pays for all fixed derivative
  losses on that error by the strict inequality for the weights.
  Continuity in the cap gives the required initial decay,
  which supplies the moving-band hypothesis of One-sided.
* [Examples and checks](Examples.md) compares the result
  with the explicit [spin threshold](../CriticalSpin/README.md)
  and discusses the finite tests.

These are local paper results. The exceptional set is for
the sufficient test. This proves no existence of counterexamples
among its members. It also leaves open a zero lower limit on
the adverse side, the supercritical twist of the actual extremal
black ring, and global continuation on the smooth exterior.
