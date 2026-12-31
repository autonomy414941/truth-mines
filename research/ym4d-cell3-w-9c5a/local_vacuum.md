# A local physical-scale excitation in the periodic Wilson vacuum

31 December 2026, w-9c5a. Argument for review. This is a second route to the Cell 3 upper bound, with a bounded local test and a spectral weight estimate. It works for compact simple groups with or without center. It uses the terminal hypotheses of [the tile comparison](tile_pressure.md). I isolate a single-period version on arbitrarily large volumes because it does not require any estimate on the extensive scalars of the renormalization.

## 1. Statement

Take the homogeneous Wilson law in four dimensions for a compact connected group with simple Lie algebra and a fixed faithful unitary representation. Write \(s=\dim\mathfrak g\), \(r\) for the normalized Hilbert–Schmidt chord and \(P\) for the gauge-projected one-time-step transfer on periodic spatial side \(L\), divided by its top eigenvalue. Let \(\Omega\) be its unit positive vacuum, \(E=-\log P\) on positive spectrum and \(\gamma_0\) the first positive energy on the spatial center-invariant sector, counting zero transfer eigenvalues as infinite energy. Use the ordinary Wilson normalization \(S_{\rm W}=\sum_f r(U_f)^2/2\).

Let \(M_N\to\infty\) be integer block strides, \(a_N=1/(\kappa M_N)\) for a fixed \(\kappa>0\), and \(L=p M_N\), where \(p\) is a multiple of \(2q\) from the tile theorem. Allow \(p\) to depend on \(N\). Use the following hypotheses.

* Under the Wilson law on the ordinary \(L^4\) torus at \(\beta_N\), a normalized random block map gives a terminal marginal on the \(p\)-torus satisfying the tile hypotheses, with \(B\) sufficiently large. Its terminal coupling is denoted \(z_p\). No reflection positivity of that marginal is assumed. The law of the observation process is translation covariant for whole blocks. A reading of one terminal spatial plaquette uses bare links and random inputs within distance \(C M_N\) of its location, for some fixed \(C\) independent of \(B,p,N\). Disjoint such cones use independent draws conditionally on the bare links. The reading below, after integration over the draws, is gauge invariant and invariant under closed spatial center flips.
* For spatial \(L\) put \(n=L/2\) and \(R(n)=\mathrm{Tr}\,P^n\). Use a bound \(\log R(n)\le \xi_B p^4\) with \(\xi_B\to0\) as \(B\to\infty\). Section 4 gives two ways to obtain this, one for all the indicated \(p\) and one at \(p\) sufficiently large compared to \(\beta_N M_N^3\).

**Conclusion.** There are constants \(c_*>0\), \(E_*<\infty\), independent of \(N,p\) and a choice of one sufficiently large \(B\), such that the reading
\[
                       f_x=\exp(-B r(U^{\rm term}_{x,12})^2/2)            \tag{1}
\]
has vacuum connected covariance at least \(c_*/2\) at separation \(j M_N\) for one fixed integer \(j\). Here time runs in direction 4 and the two readings use identical time-translation conventions. After integration of its draws the reading is a bounded local function of the original field. Its slab operator \(A\) satisfies
\[
 \gamma_0/a_N\le E_*,\qquad
 \|\mathbf 1_{(0,E_*a_N]}(E) A\Omega\|,\quad
 \|\mathbf 1_{(0,E_*a_N]}(E) A^*\Omega\|\ \ge c_*/4 .                  \tag{2}
\]
The physical support diameter is \(O(1/\kappa)\) uniformly. In particular the overlap is local even on an increasing sequence of spatial tori. The constants may depend on the group, the chosen block data and physical units.

## 2. The Gaussian signal

The quantity \(q\) is large as \(B\) increases, but is eventually held fixed. The \(q\)-periodic Gaussian of the tile theorem is defined on exact two-forms, with translation-invariant metric \(H\), bounded below by \(c_0 I\) for fixed \(c_0>0\). It has independent identically distributed color components. At real frequency \(k\ne0\), write \(w_i=e^{ik_i}-1\), \(d(k)=w\wedge\) from one-forms to two-forms. Its per-color covariance symbol is
\[
             P_2(k)=d(k)\big(d(k)^* H(k)d(k)+w w^*\big)^{-1}d(k)^* .
\]
At zero the covariance vanishes. This follows by integrating a one-form potential on the complement of the gradient or by the restricted inverse formula in the tile proof. The denominator is at least \(\min(1,c_0)|w|^2 I\).

Let \(v_j\) be the covariance of the \(12\) component at \(0,j e_4\), for one color, and \(v_0\) its variance. Uniformly over the permitted kernels,
\[
                    v_j = \frac{1}{\pi^2 j^4}+O(j^{-5})+o_{q\to\infty}(1)
                    \qquad(j\ge1\text{ fixed in the last limit}).        \tag{3}
\]
Here is a direct check. The exponential bounds give uniform derivative bounds of all fixed orders on the real torus. Near zero \(H(k)=I+O(|k|)\), \(w=ik+O(|k|^2)\), so the \(12,12\) component differs from \((k_1^2+k_2^2)/|k|^2\) by \(O(|k|)\), with derivative of order \(h\) bounded by \(C_h |k|^{1-h}\) for the difference, by inverse differentiation. Cut the leading term off smoothly near zero, retaining it on a smaller ball. On each dyadic annulus of radius \(b\) the error Fourier coefficient is at most \(C b^5(1+jb)^{-6}\) by integration by parts. Their sum is \(O(j^{-5})\), with the smooth outer part costing \(O(j^{-6})\). The leading homogeneous coefficient at \(j e_4\) equals
\[
 -(\partial_1^2+\partial_2^2)\,(4\pi^2 |x|^2)^{-1}\big|_{x=j e_4}
                             =1/(\pi^2 j^4).
\]
The fundamental solution follows by integrating the Gaussian heat kernel in time. Cutting off its multiplier changes this large-distance value by \(O(j^{-6})\) since the sixth derivative of the complementary multiplier is integrable. Finally the discrete Fourier average converges uniformly at fixed \(j\): remove a small ball at zero using the uniform boundedness and its grid point count, then use uniform first derivatives outside it. This proves (3), also consistent with C Lemma 24.3.

Choose \(j\) larger than \(4C+10\) and large enough for the first error in (3) to be at most a quarter of its leading term. Then choose \(B\) so the last error is equally small. Thus \(v_j\ge1/(2\pi^2 j^4)\) and \(v_0\le1/c_0\). With \(h=B/z_p\in[1/2,2]\), the two Gaussian expectations from the tile comparison are
\[
        m_1=(1+h v_0)^{-s/2},\qquad
        m_2=\big[(1+h v_0)^2-h^2 v_j^2\big]^{-s/2}.
\]
Since \((1-u)^{-s/2}\ge1+su/2\) on \([0,1)\),
\[
                m_2-m_1^2\ge
                  c_*:=\frac{s(1+2/c_0)^{-s-2}}{32\pi^4 j^8}>0.         \tag{4}
\]
This is a fixed small signal. Neither a winding angle nor a shrinking power of a bare inverse coupling is present.

## 3. From an exponentially reliable measurement to a vacuum vector

For an event on a half-circle of \(n\) bare time steps, let \(K_{\cal E}\) be its unnormalized insertion, with the same top-eigenvalue division as \(P^n\). Average all its local draws. Include the usual boundary spatial half weights and gauge projection. Since the empty insertion is \(P^n\), this gives \(0\le K_{\cal E}\le P^n\) **pointwise on kernels**. For a gauge-invariant event with spatially periodic variables the time-vacuum and thermal probabilities obey
\[
 \begin{split}
  \Pr_{\rm vac}({\cal E})^2
    &=|\langle\Omega,K_{\cal E}\Omega\rangle|^2
       \le\|K_{\cal E}\|_{\rm HS}^2\\
    &\le\mathrm{Tr}(K_{\cal E}P^n)
      = R(2n)\Pr_{2n}({\cal E})
      \le R(n)\Pr_{2n}({\cal E}).                                     \tag{5}
 \end{split}
\]
Indeed the integral of the square of the kernel is bounded by the integral of the kernel times \(P^n\), which is symmetric. This inequality needs positivity of the bare transfer kernel. The last inequality uses its nonnegative spectrum in \([0,1]\). For Wilson, the positive definite central function for the temporal convolution follows by expanding \(e^{\beta\Re\mathrm{Tr}(U)/d_{\rm rep}}\) in products of characters of the representation and its conjugate. Gauge averaging commutes with the transfer, spatial half weights act by multiplication, and the continuous strictly positive kernel on the projected space gives the simple positive vacuum. Equivalently keep all spatial variables and insert the projection at each step.

Take \(D\) to be all terminal spatial sites at terminal times \(p/8\le t<p/4\). All the cones needed for the mean of (1) and the mean of its product with the translate by \(j\) fit inside the first half circle, for \(B\) sufficiently large. The same local kernels with the same deterministic parameters can be applied to a vacuum slab. They do not depend on the rest of that time circle. In particular the event that the average differs by more than \(\delta\) from its specified Gaussian expectation is a half-circle event. One can include every shared random variable once in this event. By (3) of [the tile comparison](tile_pressure.md) and (5) its vacuum probability is at most
\[
                    \exp[-(c_{\delta,1/8}-\xi_B)p^4/2] .
\]
Choose \(\delta=c_*/32\), then \(B\) large enough to make this at most \(\delta\), for all \(p\ge2q\). The readings lie in \([0,1]\), so their vacuum means differ from \(m_1,m_2\) by at most \(2\delta\). Here the expectation of each average equals the expectation of a **single placement** by block translation covariance, also for the two-time product. Equation (4) gives vacuum covariance at least \(c_*-6\delta\ge c_*/2\).

Integrate the draws for one reading in a slab of integer width \(d_N\le(2C+4)M_N\) and call the insertion \(A\). Then \(0\le A\le P^{d_N}\) on kernels and \(\|A\|\le1\) by modulus domination. The two cones are disjoint. Their joint insertion therefore factors **after** the separate conditional averages. With \(t_N=jM_N-d_N\ge (j-2C-4)M_N\) the connected reading is
\[
             \langle A^*\Omega,(P^{t_N}-|\Omega\rangle\langle\Omega|)A\Omega\rangle.
\]
Both vectors are center-invariant. Contributions with \(E>\log(4/c_*)/t_N\) cost at most \(c_*/4\) by the operator norm on this spectral subspace. Thus each of the two vectors has projection of norm at least \(c_*/4\) onto positive energies at most that threshold. This gives (2) with
\[
                      E_*=\frac{\kappa\log(4/c_*)}{j-2C-4}.
\]
No assumption of self-adjointness of the reading is needed. The test is a function of local bare links with the randomization averaged out. This observation matters: a lower bound for the variance of an unaveraged random reading alone could come entirely from the added noise.

## 4. Two ways to control the heat cost

For \(Z(k)\) the ordinary bare partition function on side \(k\) and all bare parameters identical, positivity in each axis gives
\[
            \log R(n)\le16\log Z(n)-\log Z(2n)=H(n).
\]
See (1) of [the slab note](physical_slab.md). This bound only uses ordinary hypercubes. It allows errors proportional to \(p^4\) with a sufficiently small coefficient.

**All the indicated spatial sides.** Write the two integrals as \(Z(p M_N)=e^{p^4 v_p}I_p(z_p)\), also for \(p/2\), with identical flat data and corrections obeying the tile hypotheses on each period. It suffices that
\[
        |v_{p/2}-v_p|+|\log(z_{p/2}/z_p)|=o_B(1)                         \tag{6}
\]
uniformly in \(p,N\). Indeed (2) of the tile note gives \(H(n)\le p^4[2\eta_B+ |v_{p/2}-v_p|+2s|\log(z_{p/2}/z_p)|]\). The short-support comparison (5) and scalar estimate (6) of [the period descent](period_descent.md) are much stronger than (6) here. In particular \(p=2q\) gives exactly \(La_N=2q/\kappa>0\) fixed. This proof requires no estimate of the response of an infinite-volume pressure to changing the bare coupling.

**Large spatial tori without (6).** At the bare level reconnect the same independent Haar links into sixteen side-\(n\) periodic tori instead of the single side-\(2n\) one. A plaquette in directions \(i,j\) is unchanged unless the base coordinate in \(i\) or \(j\) is the last modulo \(n\). At most \(6L^4(2/n)\) plaquettes change, and each cost changes by at most \(2\beta_N\). Therefore
\[
                0\le H(n)\le48\beta_N L^3,\qquad
                H(n)/p^4\le48\beta_N M_N^3/p .                           \tag{7}
\]
For instance take \(p\ge48 B\beta_N M_N^3\), a multiple of \(2q\). This yields the required heat bound with \(\xi_B=B^{-1}\). On these tori the proof uses only the normalized **single-period** observation at \(p\), with no input about a second-period RG, scalars, holomorphic stability or a comparison of large lists. In particular at each fixed bare cutoff it works for all sufficiently large such spatial periods, with the very same energy and local weight constants. Sending the spatial side to infinity along them preserves the bound on the limsup of the finite-volume gaps. One must keep the restriction on \(p\) in this version. A bare surface estimate alone does not prove the fixed-physical-volume claim.

## 5. Applying the hierarchy and limits of the conclusion

Use C for the [November 15 manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf). For a **fixed** smoothing and odd ratio chain \(M_N=\ell^N\), the actual kernel of C Section 7.1 uses patches of radius \(O_J(\ell)\) in input units and independent reference tags at sites and bonds, with sharing at each physical site or bond. The final noise is a product of normalized one-link laws. Thus the support radius in terminal units is bounded by a geometric series \(C_J\sum_{i\ge0}\ell^{-i}\), also for the draws. Disjoint cones have the independence required above. The smoothing prescription is gauge covariant. More explicitly, the probability of each joint event of readings after conditional averaging is gauge invariant, since every intermediate gauge change is the induced gauge change at block roots. A single integrated reading has contractible support in the spatial torus. A closed center cochain restricts there to a vertex coboundary, by integrating the cochain on paths in the box. Gauge invariance gives the asserted center invariance. Time and spatial translations by \(M_N\) preserve all block placements and the distribution of the kernels.

For the common bare value use (5) of [the two-loop comparison](two_loop.md), with \(d=51c/121\) as calculated in [the unmarked pole note](vacuum_poles.md), \(c=11C_A/(24\pi^2)\). At SU(2) fundamental this is \(c=11/(3\pi^2)\). The inputs specified in those notes give band admission on each period separately. C Theorem 7.1, startup and its terminal representation (7.4) give precisely the tile assumptions as checked there. The additional use of (6) is needed only in the first version of Section 4. In particular the large-volume upper bound uses a shorter list of external estimates. All the statements relying on these estimates are subject to the manuscript dependencies recorded in the respective notes. They are not consequences of the public existence and separated-matching targets alone.

This is a local non-collapse result for a bounded blocked observable on the original lattice, with \(N\)-dependent smearing. It does not identify that observable with a specified renormalized plaquette field of the formal parent statement. An upper bound and positive spectral weight below a fixed energy do not exclude accumulation at **zero**. The lower gap, the physical disorder seed, joint continuum field identification and the complete parent claim are not proved here.

The companion checks exhibit the sharp heat-price obstruction to transferring rare events, test (5) on exact kernels, check the recutting count, and verify a nonzero covariance at time separation on a finite periodic curvature Gaussian. They do not verify the external hierarchy.
