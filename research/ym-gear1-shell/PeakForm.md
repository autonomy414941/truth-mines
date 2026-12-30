# The square-root test LXXX. Automatic coercivity at the full action budget, including the chord amplitude

Consider stationary SU(2) Wilson links on the full \(\mathbb Z^4\), with \(s_p=1-\Re P_p\) (half trace), \(S=\sum s_p\le12\pi^2/11\). We give a scalar lower bound on the combined remainder of the one-shell question with **no further amplitude assumption**. We also give bounds for arbitrary test functions, applicable to solving for a weight before any comparison to the Wilson equation. The estimates include equality in the action cap.

## 1. Two amplitudes on each lattice

Take x either a vertex or a four-cube center. Use the 24 incident squares, writing
\[
 H_x=U_x^2=\tfrac14\sum_{p\sim x}|1-P_p|^2
         =\tfrac12\sum_{p\sim x}s_p,\qquad
 u_x^2=\tfrac14\sum_{p\sim x}|\Im P_p|^2 .
\]
E counts squared nearest-neighbor differences once on the chosen lattice. Let \(c=4/\sqrt6,\ R=\sum u^2\). Then

| x | upper bound on \(U/\sqrt6\) | upper bound on \(u/\sqrt6\) | lower bound on \(E(\sqrt u)/(cR)\) for nonflat fields |
|---|---:|---:|---:|
| vertex | .588 | .562 | 1.05745 |
| four-cube | .596 | .569 | 1.05459 |

In particular at a nonflat stationary field,
\[
      \boxed{\qquad \mathfrak D_\eta> .05459\,(2cR)
                           \qquad\text{on the four-cube lattice.}\qquad}       \tag{1}
\]
Here use any admissible weight in §10 of the one-shell question, e.g. a constant or the weight below. Indeed \(KG=0\) there, so \(\mathfrak D_\eta=2E(\sqrt u)-2cR\). No separate bound on the signed facet transfer is implicit in this identity. A sufficient condition for flatness would now be the *opposing* inequality \(\mathfrak D_\eta\le .05459\,(2cR)\) obtained independently via the non-Abelian terms.

For every \(f\in\dot H^1\), on either lattice, we have
\[
 \boxed{\quad
    c\sum U |f|^2\le .993 E(f),\qquad
    c\sum u |f|^2\le .958 E(f),\qquad
    c\sum u(1+.048\,u/(\sqrt6\cdot .569)) |f|^2\le .999 E(f).
       \quad}                                                                 \tag{2}
\]
At vertices the first constant can be .990, and in the last multiplier use .052 and .562 respectively. All bounds also hold for covariant tests with orthogonal transports using the pointwise norm and the reverse triangle inequality. In (2) one can polarize between two different test fields by weighted Cauchy–Schwarz.

## 2. Marking a whole star before using stationarity

Use LXXIX, hence \(s_p<.50,\ D_e=\sum_{p\supset e}s_p<1.50,\ C_p=\sum_{e\subset\partial p}D_e<5.24\). Mark any x. Start from its 24 faces. Five times adjoin all faces sharing a link or elementary three-cube with a present face. Use LXXVIII §2 with this seed and five shells, retaining diagonal depth three, weighted cell depth two, six-step depth three, mixed columns at the seed and straight stationarity. Average by all 384 signed permutations about x. There is no maximum row. For each central face include \(5.24-C_p\ge0\), its products with actions or complements to .50 on the surrounding stars and with \(1.50-D_e\) at its four links, and the scalar moment matrix. The fixed auxiliary square at the origin in this mask is also an ordinary square with these bounds. The total action in the patch is at most 10.76685.

The resulting lower bounds on \(-2H_x\), computed by integer sums of Gram squares and boxed residuals as in LXX, are respectively
\[
    -10366852869541669/2500000000000000,\qquad
    -1064759951492717/250000000000000 .
\]
They imply the U column in §1. On either lattice
\[
 u_x^2=H_x-\tfrac14\sum_{p\sim x}s_p^2\le H_x-H_x^2/24,\qquad
 \sum u^2(1+u^2/24)\le\sum H=2S .                                             \tag{3}
\]
Use monotonicity through the certified H bounds to obtain the u column. Also \(R>0\) for a nonflat field by the plaquette bound. This argument controls RMS amplitudes directly even if an individual sine exceeds the indicated cap.

## 3. Scalar estimates

For the last column of the table use XXIX §§2–4 at \(m=.562,.569\). Use the angular Fourier estimate of XXXIX §§2–3, so replace \(2m/3\) there by \(.84(2m/3)\) and **add** .0128 to the final charge. Indeed for \(g=u^{3/2}\) the extra term divided by R and multiplied by c is at most
\(c\cdot .010126\,\sqrt R/6<.0128\). Use the comparison function of the .45 row in both runs. The upper bounds on \(cR/E(\sqrt u)\), including this fee, are
\[
   3873447710281/4096000000000,\qquad 15535811547509/16384000000000 .
\]
If energy is infinite the lower bound holds trivially. Otherwise an \(\ell^4\) function of finite energy belongs to the energy completion by annular cutoffs and Hölder.

For general tests use XLI with the following modifications. Write \(X=U\) or u and \(z=X/(\sqrt6 m)\). In each row \(V=cX(1+\lambda z)\), \(\sum X^2(1+\rho z^2)\le24\pi^2/11\) by (3). The target is \(\sum V |f|^2\le a E(f)\).

| X | m | a | \(\rho\) | \(\lambda\) | \(\epsilon\) | last coefficient | cost exceeds |
|---|---:|---:|---:|---:|---:|---:|---:|
| U | .596 | .993 | 0 | 0 | .0128 | 9 | 1.10281 |
| U | .588 | .990 | 0 | 0 | .0128 | 8.9 | 1.10490 |
| u | .569 | .958 | .080 | 0 | .0128 | 8.9 | 1.09279 |
| u | .569 | .999 | .080 | .048 | .0136 | 9.6 | 1.09218 |
| u | .562 | .999 | .078 | .052 | .0136 | 9.6 | 1.09217 |

As in XLI the angular cost is bounded by \(.010126\|V\|_2/6<\epsilon\). In the comparison to the continuum use \(d=.14\) and
\[
 P(z)=(a-\epsilon)(1-\lambda z)-4mdz,\qquad
 \frac V{a-\epsilon-dV}\le\frac{cX}{P(z)} .
\]
This follows from \(1/(1+\lambda z)\ge1-\lambda z,\ P(1)>0\). Thus take \(k=c/P(1),\ j=P(1)/P(z)\) in XLI §3. The same \(h,D\) work for all five rows. The pieces of A in peakform.py use XLI §4's convention with the last piece starting at 1.70. The integer checks prove XLI (5) over both v ranges including the last piece. The cost column bounds \(\int_0^2 A/k^2\) from below. In each row this exceeds \(12/11\), which excludes the Riccati crossing and proves (2). No floating-point inequality at a sampled radius is used.

## 4. Positive weights and the scope of the result

With V and a from any applicable row take \(a<\alpha\le1\). On every finite box there is a unique \(\Phi=1\) outside satisfying
\[
                 {\cal L}\Phi=(V/\alpha)\Phi
\]
inside. Coercivity and the negative-part argument of XLI give \(\Phi\ge1\), and the sum of the eight neighbor values is at most \(8\Phi\) at every interior site. The full lattice solution with \(\Phi-1\in\dot H^1\) follows by XLI §5, since XX gives exterior fourth-order decay and the northern bound makes U comparable to u. Thus \(\eta=\Phi^{-2}\) is admissible, with every neighboring ratio between \(1/64\) and 64. It works at zero curvature. The equation is available even for the chord potential. The nonlinear potential of XLI involving \(8\gamma\) is larger in general and is **not** covered by this argument. Nor does the lower bound (1) supply its own upper bound.

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `PeakForm.md` run

    python3 -E -B -O -W error seat.py

Append `tail` for just these two witnesses and scalar checks starting from LXXIX. Run peakform.py alone for the scalar part. The two new dual files are peakV.xz and peakC.xz.
