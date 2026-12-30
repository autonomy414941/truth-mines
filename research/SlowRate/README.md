# Removing a logarithmic loss in decay at critical rotation

## A test with no lower bound on the products

Use the smooth dense critical hypotheses of
[One-sided](../OneSided/README.md) through (1), with equality
in the leading form, in the same affine gauge on the positive
collar. Thus the section torus has rank two, $S$ generates a
dense line on the cut, the leading angular form on its annihilator
is nonnegative, and the first correction is positive on all
nonzero equality covectors. In the notation there, on each
nontrivial character $j$ write
$$
 m=m_j,\quad n=n_j,\quad v=|n|,\quad P=-mn,\quad
 \rho=e^{-s},\quad x=e^{s/2},\quad y=v\rho .
$$
The frequencies are the real multiples of $i$ for the Lie
derivatives along $S/c,K/c$. Write $U_j=(b_j,w_j,f_j)$ for
the nontrivial characters of the metric triple $(\gamma,h,F)$.
Write $U$ for their sum, and use the fixed horizon volume
and $ds$ for norms. We use the smooth joint jets as in
[Dense](../Dense/README.md), so $U$ and every fixed derivative
are flat.

**Theorem.** Let $0<a<\gamma_0<\infty$, $c_1>0$ arbitrary.
For sufficiently large $D,M,A$ and small $d>0$ determined by
the limiting and first transverse data and $\gamma_0$, suppose

1. For some $c_2>0$ on a half cylinder,
   $$
                \| e^{c_2 x/s^a-2s}U\|_2<\infty .                 \tag{1}
   $$
2. For $v$ sufficiently large, test just the following
   characters and radii, taking the norm on the cut
   $$
   \begin{split}
      c_1(\log v)^{-2\gamma_0}\le P\le D,\quad dP\le y\le M
            \quad\Longrightarrow\quad
                    \|b_j(s)\|_2\le C e^{-A\sqrt{v}} .
   \end{split}                                                     \tag{2}
   $$

Then the affine generator and the entire section torus are
Killing on a smaller positive collar. No arithmetic hypothesis
is used, even on the very small negative products $mn$.
For those products (1) is the only decay test. On the moving
interval in (2) the lower endpoint in $y$ scales with $P$.
At small $P$ this avoids testing a fixed rate in $x$ out to
the end of that interval. The number $A$ is independent of
$c_2$ and $c_1$.

Any finite power $a$ of the logarithm is allowed, including
one and larger. Taking a larger $\gamma_0$ includes more
products in (2). No products tending to zero faster than
every negative logarithmic power need be tested there.
The cutoffs and required rate in (2) can depend on $\gamma_0$.

## Proof

* [Slopes](Slopes.md) keeps a common comparison phase
  $2c_t(s)x$ with $c_t(s)$ decreasing like
  $s^{-\gamma_0}$ at first. In each character we freeze the
  coefficient on the interval where a change of sign would
  spoil the estimate. The freezing depends on $|m|$ so the
  phases still satisfy a strict inequality under addition of
  characters. This handles arbitrary finite logarithmic powers.
* [Products and vanishing](Products.md) uses interpolation
  on the Ricci products. Continuity gives one positive rate
  in $x$. Increasing constant rates with the same moving
  test and applying [Dense, Improvement §3](../Dense/Improvement.md)
  gives exact invariance.
* [Examples and checks](Examples.md) compares these sufficient
  assumptions with earlier ones.

The argument is on paper. It does not establish (1) or (2)
for arbitrary smooth horizons. It addresses the local dense
critical case, leaving supercritical leading forms and the
global continuation of a symmetry as separate issues.
