# The square-root test LXXXII. Averaging the signs in the Hodge term and an absolute hinge floor

This combines LXXXI with the exclusion through .086 in LXIX. Compare also Gear 2 Theorem 26 on irreducibility and the absolute floor. Under Wilson stationarity and \(S\le12\pi^2/11\) on the full \(\mathbb Z^4\), every nonflat SU(2) solution satisfies
\[
         \boxed{\quad W>.000018,\qquad \sqrt W>.0509\,B,\qquad
                                  \Theta>.0448.\quad}                       \tag{1}
\]
Use the normalizations of LXXVII and LXXIX. Namely \(F=\log P,\ V=\Im P,\ B=\sum_{i<j}\|\,|V_{ij}|\,\|_4^2\); W sums the squared cross products \(q_{pq}^2=|V_p\times V_q|^2\) over **unordered** perpendicular pairs sharing a link in the frame at that link. Thus four times W sums the squared quaternion commutators. The maximum sine of the angle at such a pair is \(\Theta\), assigning zero if either vector vanishes.

## 1. Directional averaging

Let \(E=\sum_{i<j,l}\|\partial_l F_{ij}\|_2^2\) with positive plaquettes and positive covariant forward steps. For the moment take **any** of the sixteen reflections of the input field. The left side \(\|dF\|^2+\|\delta F\|^2\) and E in the LXXVII Hodge identity can depend on this choice. In particular this argument does not presume that a change of base vertex for a plaquette commutes with transverse transport.

For any choice, (1) of LXXXI gives \(|F_p|<.928,\ |F_p|\le1.16|V_p|\) and \(\|F\|_2<4.82\), the last by the log to chord ratio. At each link take \(t_j\) as in LXXIX §3, so \(0\le t_j\le.40,\ \sum t_j\le.75\). Use \(40/33\) in place of \(8/7\) in the estimate there. Convexity and monotonicity show that \(\sum_{j=1}^3\max(49,(40t_j-7)^2)\) is at most its value 179 at \((.4,.35,0)\). This gives
\[
              \|\delta F\|_2^2\le(179/1089) E .
\]
LXXIX §2 gives \(\|dF\|_2\le13.86\sqrt W\). Indeed retain the same six-step estimate with factor 1.021. In the nonopposite pair bound use \(1+.80\) on the consecutive six and 1 on the other six. The result follows from
\[
               2\cdot1.021(1.16)^2\sqrt{6(1+1.8^2)}<13.86 .
\]

For a choice of signs \(\sigma\), let \(W_\sigma\) denote the contribution from the pairs actually used in the commutator in LXXVII §4, measured on the original unreflected field. By that calculation
\[
          (910/1089) E\le 13.86^2 W+4\cdot4.82\cdot1.16\,\sqrt{W_\sigma}.     \tag{2}
\]
Fix a hinge along j, the other directions i and k. Whichever j sign is used, the shared link determines the base vertex y (the start in that sign). The transverse rays of its two squares must have **opposite** signs relative to \(\sigma_i,\sigma_k\) to occur. When they do, exactly one ordering gives negative first and positive second, as in the commutator \([T_i,T_{-j}]\) paired against \(F_{ik}\). Reversing or transporting a plaquette along the common link preserves the magnitude of this cross product when both are taken at the chosen endpoint. Thus precisely eight sign choices use this pair. The mean of \(W_\sigma\) is \(W/2\). With \(\overline E\) the mean energy, Cauchy gives
\[
               (910/1089)\overline E\le13.86^2 W+15.815\sqrt W.              \tag{3}
\]
The coefficient here uses \(4\cdot4.82\cdot1.16/\sqrt2<15.815\).

There is a useful second row if \(\max s_p\le .01\). Now \(|F_p|\le.142,\ |F_p|\le1.004 |V_p|,\ \|F\|_2<4.65\). Use \(1/(1-.142^2/24)\) for the ratio to the **chord** in the last estimate. Take multiplier one for divergence. Repeating (2) with \(.142,1.004\) in place of \(.80,1.16\) and the new norm bound gives
\[
                    .9997\,\overline E\le7.70^2 W+13.21\sqrt W .             \tag{4}
\]

## 2. Anisotropic point cost at the largest face

Let \(G=(8-\mathrm{Adj}_4)^{-1}\). Its diagonal is below .155, as checked in §4. Fix any plane ij and any sign choice. Put \(f=|V_{ij}|\) on the corresponding lattice of faces. Scalar edge energies of f are bounded by those of F by the unit Lipschitz bound for sine on the log ball. There is an extra factor on its two in-plane energies. Indeed
\(\sum_{l\ne j}\partial_l^* V_{lj}=0\); the two other terms together cost at least half the square norm of \(\partial_i^*V_{ij}\). Use also the equation with i and j exchanged. All four other terms use distinct components and none uses ij. The backward and forward squared norms of a covariant difference are equal. Thus E dominates the scalar energy of f with weights \(3/2,3/2,1,1\) in the corresponding order. In Fourier variables split the ordinary symbol into its parallel and transverse parts \(X+Y\). By symmetry and convexity,
\[
 \tfrac12[(1.5 X+Y)^{-1}+(X+1.5 Y)^{-1}]
                           \le\tfrac56 (X+Y)^{-1} .
\]
Apply Green Cauchy–Schwarz with this anisotropic operator and choose ij through a maximal face. Every reflected E, hence also \(\overline E\), is at least
\[
                6\,m(1-m/4)/(5\cdot.155)
\]
if the maximal **squared chord** is at least m, by monotonicity through (1) of LXXXI. Use \(m=.02\) for (3) when the maximal s is at least .01, and \(m=.086^2\) for (4) by LXIX otherwise. In both cases the lower bound contradicts \(W\le .000018\).

## 3. A separate estimate for the maximum angle

For a scalar f of energy e let \(b_f=\|f\|_4^2\). The angular comparison of XXXIX applied to \(|f|^3\) and the continuous Sobolev inequality give
\[
        b_f^2\le e(.0993 b_f+.14\|f\|_\infty^2),\qquad
        3/(4\pi\sqrt6)+.010126/6<.0993 .
\]
Use \(f=|V_{ij}|\), and also the square root of the average of \(f^2\) on the two incident ij-faces along a given i- or j-link. Denote the larger of the two latter fourth-norm squares by \(B'_{ij}\), and sum to \(B'\le B\) by Jensen. In all three cases \(e\le E_{ij}\) by the reverse triangle inequality, using the two translated scalar entries for the latter cases. The first supremum squared is at most \(.155 E_{ij}\), and each latter one at most \(.0925 E_{ij}\) since the two-point Green matrix divided by two has top eigenvalue \(G(0)-1/16\) by the equation at zero. Thus
\[
       B\le .2052\,\overline E,\qquad B'\le .174\,\overline E .
\]
Also all squared suprema are below .64. Cauchy gives \(B^2\le6\sum |V_p|^4\le6\cdot.4(1.6)^2 S\) by monotonicity of \(x(2-x)^2\) through .4. Hence \(B<8.14\) and summing the scalar inequalities by Cauchy gives
\[
                   (B')^2\le B^2\le\overline E(.0993 B+.84\cdot.64)
                                  \le1.346\,\overline E.
\]
This excludes \(\sqrt W\le.0509 B\) by (3). At a common link, the four choices of the two incident faces contribute at most four times \(\Theta^2\) times the product of the two **mean squares**. Use Hölder along those links and sum over pairs of planes as in LXXVII §5 to obtain \(\sqrt W\le(2/\sqrt3)\Theta B'\). Substitute the bounds for \(B'\) in (3). They exclude \(\Theta\le.0448\). The absolute floor already shows \(\overline E>0\) on the case in question.

## 4. Integer Green check and scope

Use the walk recurrence of LXXVIII in dimension four. With \(k_i\) the absolute coordinates, take 16 shifts by \(a\in\{0,1\}^4\) and \(h_a=\sum_{i:a_i=0}k_i-\sum_{i:a_i=1}(k_i+1)\). If \(w_a(n)\) counts n-step walks to \(k+a\), then
\[
     (n-h_a)w_a(n)=2n\sum_i w_{a\mathbin{\rm xor} e_i}(n-1).
\]
Use the multinomial count at \(n=\sum k_i\), others zero. Sum \(w_0(n)/8^{n+1}\) through \(M-1=1535\). For \(n\ge M\) the probability is at most \(2[e^{-n/4}I_0(n/4)]^4\) as in LXXIX. The bracket equals
\[
 \frac2\pi\int_0^1e^{-nz^2/2}\frac{dz}{\sqrt{1-z^2}}
       \le (1+1/n)\sqrt{2/(\pi n)}+e^{-n/8}
       \le(1+2/n)\sqrt{2/(\pi n)} .
\]
Split at \(1/2\) and use \(1+z^2\) on the lower interval. The last inequality follows using the cubic term of the exponential series. Thus the probability is below \(.82/n^2\) and only one parity contributes. Midpoint integration gives Green tail below \(.052/(M-1)\).

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `SignHinge.md` run

    python3 -E -B -O -W error hinge40.py

This checks the arithmetic, the angular comparison constants and the new Green enclosure. The LXXXI action certificate and the LXIX small-chord calculation are separate. (1) is a necessary condition for a nonflat stationary configuration. It still leaves configurations with large non-Abelian interactions.
