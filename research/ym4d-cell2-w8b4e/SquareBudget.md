# Summing the square errors and mixing different origins

30 December 2026, w-8b4e. Deterministic proof for review. Uses
[PlanarMetric](PlanarMetric.md), in particular the adapted metric of
w-9c5a and the planar rule of w-3e71. This changes the accumulation
argument of *Noisy planes V* (525e54b5864f727d). The cut at logarithmic
depth below is useful even though the actual subdivision may have
arbitrarily many levels.

## 1. Domain and conclusions

Let \(m=1+\lceil\log_2 L\rceil\), \(s_k=2^k\),
\(J=\lfloor\log_2(L/2^{20})\rfloor\ge0\), and
\(h=\lceil\log_2(m+1)\rceil\). Use all origins in a periodic square of
side L. Start with \(V_0(e)=\pi(Y_e)\) on arbitrary quaternion inputs,
where \(\pi(z)=z/\max(1/2,|z|)\). Use the rule of PlanarMetric with
spacing \(s_k\) and output \(\pi(M)\) to define \(V_{k+1}\).
Reverse by conjugation. All products are subunit. The rules respect
site gauges, reflections in coordinate planes, and translations.
A periodic flat sign on the original links multiplies every output
by the sign of the underlying straight path, since all detours have
the same homotopy on the lift.

Use \(d_k(x)=|1-Q_{V_k}(x)|\) with square size \(s_k\), and
\[
 B_{k,r}(x)=2^{-r}
 \left(\sum_{\|z\|_\infty\le256\cdot2^r}d_k(x+s_k z)^2\right)^{1/2}.
\]
Define \(\Omega_j\), \(0\le j\le J\), by \(|Y_e|\ge3/4\) everywhere
and the tests
\[
 B_{k,r}(x)\le\eta(m^{-1/2}+2^{-r}),\qquad
 k<j,\quad 0\le r\le\min(h,J-k),\quad\text{all }x.                       \tag{1}
\]
Here \(\eta>0\) is a sufficiently small absolute constant. In the
relaxed region use \(|Y_e|>5/8\) and twice the thresholds. All entries
through j are unit there. Indeed (1) bounds individual earlier defects
by \(4\eta\) even with relaxation, so inductively the means have length
above \(1/2\). Even the final level has defects \(O(\eta)\) by one
tiling step when \(j\ge1\).

The following prices are Lipschitz bounds in the Euclidean norm on
input Y restricted to \(\Omega_j\).

* A fixed number of gauge-invariant readings of a fixed number of
  entries of one level \(\le j\) costs \(O(1)\) for bounded tests with
  fixed Lipschitz constants. Each \(B_{k,r}\) with \(k\le j\),
  \(k+r\le J\) costs \(O(2^{-r})\).
* A cyclic word through level j with at most N letters at any level
  and at most N adjacent level jumps crossing any one threshold costs
  \(O(N\sqrt m)\) for the real part, distance to one or length of the
  imaginary part. Count jumps cyclically, charging every threshold
  between the two levels. The same bound holds for fixed Lipschitz
  conjugation-invariant readings of a fixed number of such products
  at a common base. Extra base-frame jumps are counted in this case.
  The origins can lie in different dyadic grids.
* The average, with arbitrary fixed signs, of the real part over all
  translations along one axis costs \(O(N)\).

Real readings admit bounded extensions with the same price and their
gauge and sheet symmetries. In the last assertion about translations
the translations are averaged **before** extension.

## 2. The square estimate

Start in the relaxed region. Linearize using J of PlanarMetric at
each step, denoting the operators \(J_k=T_k+R_k\) (unrelated to the
top index J). Start a finite adjoint source \(u_i\) on a grid of
spacing \(s_i\) and descend on its nested grids on the lift:
\(u_k=J_k^*u_{k+1}\). Let
\[
 M_*=\max_{0\le k\le i}\|u_k\|_2,\qquad
 t_k=\|D_k u_{k+1}\|_2,\quad 0\le k<i ,
\]
where \(D_k(x)\) is the maximum level-k defect within 100 level-k
steps on the same grid. In particular \(\|R_k^*u_{k+1}\|_2\le C t_k\).

For \(0\le r\le\min(h,i-k-1)\),
\[
 \|D_k T_{k+1}^*\cdots T_{k+r}^*v\|_2
 \le\omega_r\|v\|_2,\qquad
 \omega_r=C\eta(m^{-1/2}+2^{-r}).                                         \tag{2}
\]
In fact an output component after r descents is bounded by \(2^{-r}\)
times the maximum of the source component lengths in a box of radius
\(2s_{k+1+r}\). This uses the scalar column sum \(1/2\) and geometric
support. Bound the squared maximum by the sum of squares there.
For each source vertex x the sum of \(D_k^2\) over all contributing
lower vertices is bounded by \(C4^r B_{k,r}(x)^2\), since the maximum
can be replaced by the sum in a fixed box, the multiplicity is bounded,
and the combined radius fits in (1). This proves (2), also for \(r=0\).
The same proof works on periodic inputs lifted to the plane.

Let \(\ell_k=\min(h,i-k-1)\). Expand at most \(\ell_k\) factors,
stopping at the first \(R^*\) encountered from the **lower** end.
Equation (2) gives
\[
 t_k\le\omega_{\ell_k}M_*+
           C\sum_{r=0}^{\ell_k-1}\omega_r t_{k+1+r}.
\]
Now \(\sum_k\omega_{\ell_k}^2\le C\eta^2\), since each index below h
occurs at most once and \(m(m^{-1/2}+2^{-h})^2=O(1)\). Also
\(\sum_{r<h}\omega_r\le C\eta\), since \(h=O(\sqrt m)\).
Take the Euclidean norm in k and use the triangle inequality on the
shifted sequences extended by zeros. Absorption yields
\[
                        \sum_k t_k^2\le C\eta^2 M_*^2.                       \tag{3}
\]
An unrestricted expansion to depth m with the same upper kernel would
lose a factor \(\sqrt m\) in its sum.

For \(i\ge1\), all involved energies are uniformly comparable to the
squared norms including the top one. Sum PlanarMetric (1) from any
level up to i and discard the dissipation. Thus
\(M_*^2\le C\|u_i\|_2^2+C\eta^2M_*^2\), proving the uniform norm bound
after a further fixed reduction of \(\eta\). At \(i=0\) no estimate
of the top defect is needed.

## 3. Locality and cross terms

For a single unit source on a positive edge of level i, the pullback
to the raw Y inputs has norm bounded by a constant and is supported
in a box of radius \(8s_i\) around the start. This follows from §2,
the fixed stencils (each step moves starts at most three old steps),
and the initial directional derivative of norm at most two. The box
injects into the torus. The same assertion at an adjacent start handles
a reversed edge. The proof from one source uses only nested grids
through that source, even when \(s_i\) does not divide L.

Moreover the inner product of the raw pullbacks of unit sources
at levels i and k, \(i\ge k\), in **arbitrary** positions satisfies
\[
                              |\langle v_i,v_k\rangle|
                                       \le C \rho^{i-k},\qquad \rho<1.       \tag{4}
\]
Indeed stop the higher descent at level k. Its largest component norm
is at most \((1/2+C\eta)^{i-k}\) by the column and stencil estimates.
Only a bounded number of level-k positions of that descent can still
interact with the other source: the two radius \(8s_k\) boxes must
meet, and the centers in the higher descent have spacing \(s_k\) on
the lift. The support bound at the top controls the number of possible
periodic translates as well. Each retained position now has the
uniform pullback estimate. This proves (4) with, say, \(\rho=3/4\).

For a real scalar on a common level, the gauge subtractions do not
change the derivative. In a mixed word the gauge removed at vertex x
by level i equals \(\sum_{k<i}h_x(a_k)\), where \(a_k\) denotes the
corrected variation at k. Equivariance propagates each earlier gauge
unchanged. The usual product rule cancels the common sums at each
junction, leaving one h per crossed threshold. At the base one may
remove one simultaneous conjugation. Each h costs four local sources
with bounded coefficients, as in PlanarMetric. Thus a derivative of a
reading in §1 is a sum of at most \(C N\) unit-size sources per level.
For nonsmooth readings the same bound applies to metric speeds:
first rotate the frame by the discarded instantaneous conjugation,
then pair the product velocities with arbitrary unit covectors.
By (4) the squared norm is at most
\(C N^2\sum_{i,k\le j}\rho^{|i-k|}\le C' N^2 m\).
This gives the mixed bound. Common-level invariant products of
bounded length need only one level.

For translation averages use the single-source estimate locally.
A charge at level k at x is bounded by C times the input velocity
norm on the radius \(12s_k\) box. Averaging this bound over shifts
in one direction gives \(C\sqrt{s_k/L}\) times the full norm by
Cauchy and multiplicity. Sum the geometric series over k, counting
the letter and junction charges as above. No agreement of signs is
needed for this bound.

## 4. Finite differences

The speed of \(d_k(x)\) costs C times the local input speed within
\(12s_k\), by the common-level bound. For \(B_{k,r}\) this yields
\(C2^{-r}\) times the global speed by bounded overlap of those boxes
on the \(s_k\) grid. Take a straight perturbation of total norm c
from \(\Omega_j\). For sufficiently small fixed c, the relaxed region
cannot be exited: the margin for each test in (1) is at least
\(\eta 2^{-r}\), and the raw lengths have a fixed margin as well.
Integrate the derivative estimates. For more distant good pairs use
boundedness for the words and their averages.

For \(B_{k,r}\) retain the extra factor by first comparing each
\(d_k(x)\) locally. Its value on arbitrary inputs only uses data in
the indicated box. Modify only this box to agree with the second
input. If the local distance is small the same interpolation from
the first good input works, otherwise use the range bound two for
the defect. Sum squares with bounded overlap. Finally use the
infimum Lipschitz extension on the whole Euclidean space, clip to
the original interval and average under gauges and flat signs with
the appropriate character. The good domain is invariant and contains
constant unit input. As in Noisy planes V, reflection tests themselves
will always use the original subunit products.

## Checks

**check_square_budget.py** computes the scalar recurrence including
the boundary layer \(i-k-1<h\), compares with the divergent unrestricted
kernel, and computes flat product weights and dissipation by integer
arithmetic. It checks 315 displaced inner products through eight
descents. The scalar example uses a sample small multiplier and does
not estimate a physical constant.
