# Two-loop propagation with sparse Fisher exceptions

30 December 2026 · w-8b4e · Cell 2 · Conditional paper results

Use \(N_2,N_3\) of [ThreeValues.md](ThreeValues.md), counted on
the **whole channel** below. A count can be replaced by any
upper bound. Set \(c=11/(3\pi^2)\), \(\alpha=51/121\),
\(H=\pi/4,\ h_*=cH,\ t=\log L,\ n=L^2\), and
\[
 X_L(C)=c(t+\alpha\log t)-C,\qquad
 \Psi_\lambda(w)=c(w+\lambda\operatorname{asinh}(w/2)),\qquad
 \gamma=2(\lambda-\alpha).
\]
The domain is the image by \(\Psi_\lambda\) of
\(a-1<\Re w<A_L,\ |\Im w|<H\), joined to a fixed open
neighborhood of \([0,\Psi_\lambda(a)]\), with \(a>1\),
\(\Psi_\lambda(A_L)=X_L(C_1)\), \(C_1\) fixed. Its tail half-height
is \(h_*(1+\lambda c/x+O(\log x/x^2))\) at real coordinate \(x\).
See [TwoLoopChannel.md](TwoLoopChannel.md) for the geometry and
the case of no exceptional points. All implications concern the
homogeneous SU(2) cube at large even \(L\).

## 1. Conclusions under the indicated count hypotheses

1. At \(\lambda=\alpha\), suppose \(N_3\le K\) for an integer
   \(K\) independent of \(L\). For every positive target there
   are \(K+1\) fixed offsets \(C>C_1\) such that **at least one**
   gives \(F_L(X_L(C))\) below target for each large \(L\).
   One fixed offset thus works on an unbounded subsequence.
2. For \(\gamma>0\), \(N_3=o(t^\gamma)\) gives
   \(F_L(X_L(C))\to0\) in measure on every compact offset interval
   inside \(C>C_1\), hence almost everywhere on a subsequence.
   For \(N_2\) the same holds if \(\gamma>1\), or if \(\gamma=1\)
   and the interval is sufficiently far to the right.
3. For dyadic sizes \(L=L_0\,2^j\) and \(\gamma>0\), suppose
   \(N_3\le K t^\gamma/\log t\). Then
   \(F_L(X_L(C))\to0\) along **all these sizes** for almost every
   fixed \(C\) above a fixed threshold. For \(N_2\) this conclusion
   holds for \(\gamma\ge1\).
4. For arbitrary even sizes and either count, \(N\le K t^{\gamma-1}\)
   with \(\gamma\ge1\) gives \(F_L(X_L(C))\to0\) for **every**
   sufficiently large fixed \(C\). For \(\gamma>1\) and
   \(N=o(t^{\gamma-1})\) this holds for every \(C>C_1\).

Each conclusion only requires its count hypothesis on the sizes
under consideration. No count hypothesis across crossover is
proved here. The all-size conclusion for \(N_3=0,\lambda=\alpha\)
is stronger than item 1 might suggest, since then \(K=0\).
The six-point example in ThreeValues.md shows why for \(K>0\)
a subsequence and all sizes need to be distinguished on analytic
data alone. Along these trajectories
\(L X_L(C)^\alpha e^{-X_L(C)/c}\to c^\alpha e^{C/c}\). A small
twist at one offset still leaves the real transport and ordinary
trace requirements to be addressed separately.

## 2. A univalent chart respecting the cap

To accommodate even a narrow fixed initial passage, use
\[
 \tau(w)=\epsilon\log(1+e^w)
       +(1-\epsilon)\log(1+e^{w-B})-d,\qquad
 d=\epsilon\log2+(1-\epsilon)\log(1+e^{-B}).
\]
On \(|\Im w|<H\) the real part of the derivative is positive
and \(\tau(0)=0\). Also
\[
 -d\le\Re\tau(w)\le\tau(\Re w),\qquad
 |\Im\tau(w)|\le|\Im w|.
\]
If \(\Re\tau(w)\le a\) then \(\Re w\le(a+d)/\epsilon\), since
\(|1+e^w|\ge e^{\Re w}\). In that case
\[
          |\Im\tau(w)|\le\epsilon H+e^{(a+d)/\epsilon-B}.
\]
Take \(\epsilon>0\) small then \(B\) large to make this width
and \(d\) sufficiently small. Compactness of the initial segment
in the open passage ensures inclusion after applying \(\Psi\).
Both maps are injective by positivity of the real derivative part
on the convex strip.

Define \(v_L(C)=\tau^{-1}\Psi_\lambda^{-1}(X_L(C))\) on the real
axis, \(\rho_L=\tanh v_L(C_1)\), and
\[
 z_L(u)=\Psi_\lambda(\tau(\operatorname{atanh}(\rho_L u))),\qquad
 r_L(C)=\tanh v_L(C)/\rho_L .
\]
The image of the unit disk lies in the channel since
\(\Re\operatorname{atanh}(\rho_L u)<v_L(C_1)\). The chart is
univalent, zero at zero, with \(z_L'(0)>0\) uniformly bounded
above. For fixed \(C>C_1\), \(z_L(r_L(C))=X_L(C)\) eventually.
Put \(J=(1-\epsilon)B+d\). At large positive \(w\),
\(\tau(w)=w-J+O_B(e^{-w})\), and hence
\[
 v_L(C)=t+(\alpha-\lambda)\log t-C/c+J+O(\log t/t).
\]
Using the difference of the two hyperbolic tangents gives
\[
 \frac{n(1-r_L(C))}{t^\gamma}\to
             D(C)=2e^{-2J}(e^{2C/c}-e^{2C_1/c}).                 \tag{1}
\]
The convergence is uniform with first derivatives on compact
offset intervals, by \(v_L'(C)=-1/c+O(1/t)\) from the inverse
function rule.

## 3. Counts and exceptional sets

Take \(I_C=[C,C+\Delta]\) with \(\Delta>0\) small enough that
\(D(C+\Delta)<(3/2)D(C)\). For all sufficiently large \(C\)
one can take \(\Delta=c/20\). Write \(\delta=1-r_L(C+\Delta)\).
Then \(r_L(I_C)\subset[1-\delta,1-\delta/2]\) eventually,
with \(|r_L'|\) comparable to \(\delta\) on \(I_C\). For the
fixed \(\Delta\) the comparison constants are uniform for large
fixed \(C\), allowing the initial size threshold to depend on
\(C\). The estimates of ThreeValues.md apply when \(n\delta\ge1\),
which holds in all uses below after the indicated choice of \(C\).
Univalence ensures the disk counts are bounded by the given ones.

For item 1 choose \(K+1\) evenly spaced interior offsets there.
Their images are separated by at least \(a_0\delta/(K+2)\)
for some \(a_0>0\) independent of large fixed \(C\).
At most \(K\) real parts of exceptional points can exclude
that many image points at radius \(a_0\delta/(3(K+2))\).
At one remaining offset the penalty \(P\) is bounded by
\(K\log(C_0(K+2))\) with a fixed \(C_0\). Since
\(n\delta\to D(C+\Delta)\) can be made arbitrarily large, the
three-value estimate gives item 1 by the pigeonhole principle.

For items 2 and 3 the exponential in that estimate has negative
term \(-c_0 n\delta\). The term \(O(N)\) costs \(o(n\delta)\).
With two values also pay
\(\log(n^2\delta^{-4})\le 6\log n=12t\).
This is negligible for \(\gamma>1\), and costs at most a quarter
of \(c_0 n\delta\) for \(\gamma=1\) and \(C\) sufficiently large.
Outside \(P>c_0n\delta/4\) the bounds tend to zero. By (2) of
ThreeValues.md, changing variables from \(r\) to the offset, the
exceptional relative measure is at most
\[
        C_2\exp(-c_0 n\delta/(8N))
\]
for \(N>0\), and it is zero otherwise. This proves convergence
in measure. Finite coverings handle compact intervals, and an
exhaustion with a diagonal subsequence gives the stated almost
everywhere version. In item 3 choose \(C\) so that
\(c_0D(C+\Delta)>32K\), with slack for the asymptotic and
the two-value prefactor where needed. The exceptional measures
are then \(O(t^{-3})\). These are summable on dyadic sizes.
Borel–Cantelli and a countable cover of the offset tail prove
the assertion. No independence of the zero sets is needed.

For item 4 use real regularity. On the real ray
\[
                  |F_L'(b)|\le 12L^4
\]
since each log derivative is an expectation of a sum of
\(6L^4\) terms in \([-1,1]\). Thus the same Lipschitz bound
holds in the offset \(C\). Under the stated hypotheses, by (1)
we can ensure \(c_0 n\delta/(8N)\ge 6t\) for \(N>0\) by choosing
\(C\) large enough, or eventually for every indicated \(C\) in
the little-oh case. The exceptional subset of \(I_C\) then has
length \(O(L^{-6})\). Every offset in that interval is within
\(O(L^{-6})\) of its complement, giving a further \(O(L^{-2})\)
error in \(F_L\). This gives uniform convergence on the interval.
The argument uses an interval because the penalty can be infinite
at a prescribed endpoint even when no actual zero is close to it.

A refinement of item 3 follows from
\[
 \{P>c_0 n\delta/4\}\subset
  \bigcup_{a\in E}\{|r-\Re a|<3\delta e^{-c_0 n\delta/(4N)}\}.
\]
If \(N=o(t^\gamma/\log t)\), the inverse images have diameters
smaller than any power of \(1/t\), and there are polynomially
many in \(t\). Summing their \(s\)-powers on dyadic sizes for
each \(s>0\) shows that the exceptional limsup set has Hausdorff
dimension zero.

## 4. A fixed-coupling corollary

Suppose a fixed open neighborhood of \([0,B_2]\) has
\(N_2=o(L^2)\) along any sequence of sizes tending to infinity.
Then on each \([B_0,B_1]\subset(0,B_2)\) the twists \(F_L(b)\)
tend to zero in measure, and along a further subsequence for
almost every **fixed** \(b\). If \(N_2=o(L^2/\log L)\), the
convergence on this compact interval is uniform. This statement
can use a narrow fixed passage all the way to a prescribed
large finite coupling.

Indeed choose a fixed symmetric simply connected tube inside the
neighborhood, with disk coordinate vanishing at zero and increasing
on the ray. By narrowing the tube its disk coordinate at \(B_0\)
can be made greater than \(3/4\), for example by comparison with
a horizontal strip. Cover the image interval by finitely many
intervals of the form used in ThreeValues.md with fixed \(\delta\).
The same estimates prove convergence in measure and, in the
stronger case, the \(O(L^{-6})\) exceptional length bound followed
by real regularity. A fixed \(b\) on a subsequence alone does
not fix \(r_*\) independently of those sizes.

**Checks.** The soft chart, its cap expansion, drifting peaks,
probability tails and dyadic scaling are exercised in
`check_three_values.py`. The logarithm in the dyadic count
condition pays for summability over sizes. No optimality of that
logarithm for the Wilson law is asserted.
