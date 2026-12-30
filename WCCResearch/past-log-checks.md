# Tests of a logarithmic lower bound for terminal variation

**30 December 2026.** These are checks for [curvature growth](past-curvature-growth.md) and [the positive logarithmic threshold](past-log-threshold.md). They concern the **full** normal-splitting variation of PR 1826. We also distinguish the ratio in the new statement from one involving geometric proper time.

## 1. A lower limit of zero on a singular vacuum spacetime

Take the contracting Kasner solution on $\mathbb R^3$ with
$$
   g=-d\tau^2+\sum_{i=1}^3\tau^{2p_i}dx_i^2,\qquad
   p=(-1,2,2)/3,\qquad \tau>0.
$$
Take $\Sigma=\{\tau=1\}$, future toward smaller $\tau$, and $P$ the past of the vertical observer at the origin ending at zero. The initial shadow is compact after closure, by the coordinate speed bounds $|dx_i/d\tau|\le \tau^{-p_i}$. This is the nonflat maximal Kasner model used in the [merged result](https://github.com/autonomy414941/truth-mines/blob/54674b1b4/TruthMines/Results/VacuumPastContinuation/README.md). One may see maximality from the normal geodesics from $\Sigma$. These are exactly the vertical lines, complete to the past. A new future point in a larger Cauchy development would be reached by a maximizing normal. At the only possible finite missing end of such a normal the curvature scalar $64/(27\tau^4)$ diverges.

For any increasing clock $\tau=\tau(s)$, $\tau(1)=1$, $n=\tau'>0$, mapping the positive half-line onto itself, the accumulated variation is
$$
          F(s)=\int_s^1\max\left\{2|n'/n|,\frac{4n}{3\tau}\right\}du,
                                                                    \tag{1}
$$
with functions in the integrand evaluated at $u$. In fact only the temporal direction of the first slot matters by homogeneity. The squared norm in the second slot divides the absolute value of a linear combination of its squared components with coefficients given by the logarithmic derivatives of the diagonal entries, up to signs. The maximum is attained on an axis. In particular $F(s)\ge(4/3)\log(1/\tau(s))$. The power clocks $\tau=s^a$, $a>0$, give the coefficient $\max(2|a-1|,4a/3)$ relative to $\log(1/s)$, minimized at $a=3/5$, as in PR 1826. This gives the upper bound $4/5$ for a possible optimal universal threshold in the strict lower-slope formulation. For (1) of the threshold paper the exact allowance $4/5$ already fails by this clock.

The following smooth clock shows that **no** universal positive lower limit of the ratios with coordinate time holds. Put
$$
   m_j=2^{2^j},\quad d_j=e^{-m_j}\quad(j\ge1),\qquad
   n(s)=\frac12\left(1+\sum_{j\ge1}\frac{2^{-j}}{d_j}\psi(s/d_j)\right),
              \qquad \tau(s)=\int_0^s n(u)\,du,
$$
where $\psi$ is a nonnegative smooth unimodal bump of mass one supported inside $(1/2,3/4)$. The supports are disjoint, the sum locally finite on the positive half-line, $\tau(1)=1$ and $\tau$ tends to infinity. At $s=d_j$ one has $\tau(s)=s/2+2^{-j}$. Thus
$$
   F(d_j)\le \frac43 j\log2+
           4\sum_{k<j}\log(1+\|\psi\|_\infty 2^{-k}/d_k)=o(m_j).
$$
The second term bounds the total lapse variation of all completed pulses, and $\sum_{k<j}m_k=o(m_j)$. But
$$
       F(d_j/2)\ge 4\log(1+\|\psi\|_\infty 2^{-j}/d_j)
                                                  =(4-o(1))m_j .
$$
These two subsequences give a zero lower limit and upper limit at least four. The stronger lower-limit formulation is false even for a single global orthogonal splitting of this maximal vacuum example. The geometrically normalized bound with $\log(1/\tau(s))$ has no such failure here. This Kasner example tests local continuation. Its homogeneous nondecaying second form on $\Sigma$ is outside the primary asymptotic class.

## 2. Why slow records are needed

Even a total variation satisfying $F(s)\le C+\epsilon\log(1/s)$ need not have uniformly small variation on all multiplicative intervals. In log time place a nonnegative smooth pulse of mass $j$ after $u=j^3/\epsilon$ for large integers $j$, with arbitrarily narrow support and disjoint pulses. The cumulative total through any such pulse satisfies the allowance after an additive adjustment. Its increase in a single dyadic interval can be arbitrarily large. This is a scalar stress test. The proof of (8) of [the threshold paper](past-log-threshold.md) uses one selected base and all shorter scales measured from that base. It does not use a bound on the cost of every dyadic interval. The relevant integration is
$$
    \int_0^a\left[(a/s)^\beta-1\right]ds=\frac{\beta}{1-\beta}a .
$$
Without the subtraction of one this estimate would not give a small angle error.

## 3. Failure of a bound on ordinary peak size from the integrated test

On the same Kasner model take a bounded positive lapse perturbation around a **regular** positive $\tau_0$. On an interval ending there insert disjoint bumps of relative heights $2^{-j}$, widths $2^{-4j}$ and centers approaching the endpoint at distance $2^{-j}$. They can be rescaled to fit a fixed regular strip. Then the sum of the total logarithmic variations is finite but the derivative peaks grow as $2^{3j}$. The perturbed clock is smooth before the cutoff. This local example does not give a global splitting with those unbounded derivatives at an ordinary interior slice. It tests estimates with constants uniform up to a varying finite cutoff, or one may truncate to any finite number of pulses. The time-band estimate must control the exceptional times by measure, without estimating the number of peaks.

## 4. What the executable checks test

[The script](check_past_growth.py) verifies the scalar interpolation split, time-band bounds with many jumps in a piecewise constant density, normalized exponential estimates, slow records of piecewise linear accumulations, the Kasner clock subsequences and the radial direction test with nonconstant anisotropic optical matrices. A finite calculation does not verify the curvature identities, the smooth extension of a limiting chart, or the use of the maximal-development continuation theorem.
