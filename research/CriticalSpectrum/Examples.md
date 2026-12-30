# Speeds below the angular threshold and checks

## 1. String example

Use the extremal Kerr string data and period of
[Critical spin, Examples](../CriticalSpin/Examples.md), at
fixed affine normalization. In the notation here,
$$
  S_0=-\frac{1}{2}\partial_\varphi+\frac{1}{\sqrt{3}}\partial_z,\qquad
  m_0=-r+2t/\sqrt{3},\qquad n=r
$$
for integer character $(r,t)$. The positive-side product
limit on $m_0 n<0$ is $1/2$ by the calculation there. The
previous explicit criterion covers all speeds
$\Lambda\ge\frac{3}{4}(9-4\sqrt{2})$. The present argument
covers also **almost every** speed strictly between zero and
that number, for all smooth vacuum collars with the prescribed
first jets and horizon data. Throughout this new interval the
Pell sequence of that example has a negative angular test
at a fixed value of $y$ for all large members. Thus positivity
of the angular bottom on the spectral interval would fail.
We used the radial Dirichlet spectrum with both signs allowed.

This compares sufficient tests only. The known string itself
has both symmetries for every speed and has a compact end
direction. The exceptional set of the test could contain
symmetric examples. The speed parameter in this result holds
the normalized data fixed. A rescaling of the stationary
Killing field with an accompanying affine coordinate change
would generally change the normalized first jets, so this
result alone gives no freedom to select a good speed for an
arbitrary solution.

## 2. Checks

* [Spectrum.lean](Spectrum.lean) verifies nine elementary
  implications for the affine form, sign, shifted eigenvalue
  comparison, interval width, increment, strict margin, rate
  increase, interpolation exponents and continuity barrier.
* [check.py](check.py) uses exact symbolic or rational
  calculations. It verifies the square cancellation with
  noncommuting operators, the sign after phase removal, the
  local real pairing up to a total derivative on scalar tests,
  and the inverse and derivative identities of the step.
  It tests the order estimates in (10)–(12) on 8192 pairs
  with an increasing rational function of the square root
  whose ratio to the square root decreases. It includes
  a case where applying the cap only to the radius puts the
  wrong slope at $y=1$. It enumerates the string window
  $0<3r^2-4t^2\le48$, $1\le r<2^{17}$, $t\ge0$ by dyadic
  block. The analytic lattice count in Operator §4 applies
  to arbitrarily sized blocks.

These checks leave the PDE, min-max and geometric arguments
on paper. For the geometry compare the smooth affine jets of
[Chruściel](https://arxiv.org/abs/2612.43415) and the shared
indicial operator from [Zhou v2](https://arxiv.org/abs/2611.11495v2)
as used in [Intrinsic jets](../IntrinsicJets/README.md).
For the product and angular calculations compare
[One-sided](../OneSided/README.md) and
[Critical spin](../CriticalSpin/README.md).
The present test deals with a compact interval in $y$ for
adverse products bounded below. Neither the exceptional speeds
nor a sequence of products tending to zero are excluded by
any general horizon classification invoked here.
