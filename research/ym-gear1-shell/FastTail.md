# The square-root test XXIII. Ruling out an infinite-order tail by Fourier division and continuation through one layer

This treats the fast branch left by XXII. It uses the *single gauge with the quantitative radius* of XX. The conclusion holds without a charge, hemisphere or action cap.

**Theorem.** On \(\mathbb Z^4\) a finite-action stationary SU(2) Wilson field satisfies precisely one of the following.

1. Every plaquette is central. The negative plaquettes form a finite closed dual surface modulo two. If nonempty, the action is at least 12.
2. The curvature has a nonzero leading homogeneous term of a finite integer order \(m\ge4\), as in XXII (1). In particular its maximum on spherical annuli \(R\le|x|\le2R\) is comparable to \(R^{-m}\) as \(R\to\infty\).

Thus below \(12\pi^2/11\) every hypothetical nonflat stationary continuation has a genuine exterior multipole. This does not prove nonexistence of the second class at that action. Central plaquettes in the first class cannot simply be replaced by identities in a statement with no action cap.

## 1. The source doubles the decay up to a spatial factor

It suffices to treat decay of every polynomial order. In the gauge of XX let \(f=\operatorname{Im}P\) on positive faces, \(S=L f\), with L the ordinary positive lattice Laplacian. Both arrays are rapidly decreasing. Write \(r=1+|x|_2\). At all sufficiently large r we have
\[
       |S(x)|\le C r
        \sup_{|y|\ge .90r}|f(y)|\ \sup_{|z|\ge .38r}|f(z)| .                  \tag{1}
\]
Indeed \(L f=d\delta f+\delta d f\), so apply XX (2) on a bounded stencil, the link bound XX (3) with factor .40, and comparability of sine to chord in the exterior. Only a finite set of x is lost. All of the link dependence has now been isolated in a decay estimate with \(.90\cdot .38>1/3\).

The rest of the proof until §5 is a scalar division argument for rapidly decreasing arrays satisfying (1). A polynomial loss in derivative order will be harmless. An unrestricted exponential loss would not be harmless.

## 2. A local division estimate at the quadratic zero

All Fourier derivatives use the full ordered tensor with Hilbert-Schmidt norm and spatial \(L^2\). For a smooth compactly supported function h in \(\mathbb R^4\) and \(g(z)=|z|^2h(z)\),
\[
          \|\nabla^j h\|_2\le \|h\|_2+\|g\|_2+\|\nabla^{j+3}g\|_2
                  \qquad(j\ge0).                                               \tag{2}
\]
For completeness take the Euclidean Fourier transform v of h. With \(s=j+1/2\),
\(\||x|^s v\|_2\le\||x|^{s+2}\Delta v\|_2\).
In polar coordinates put \(t=\log|x|\), \(w=e^{(s+2)t}v\). The right norm becomes that of
\((\partial_t-s-2)(\partial_t-s)w+\Delta_{S^3}w\)
in \(dt\,d\omega\). At spherical degree l this factors as
\((\partial_t-s-2-l)(\partial_t-s+l)\). Its Fourier modulus is at least
\((s+2+l)|s-l|>1\). The weighted transforms are justified by smoothness at zero and rapid decay at infinity. Split at \(|x|=1\) and use Plancherel to get (2). The half integer avoids a resonant loss at every order.

We spell out the transfer to periodic variables because a loss of the form \(C^j\) with a large fixed C on the top input would invalidate the next step. Put
\[
       F_j=\frac{\||x|^j f(x)\|_{\ell^2}}{j!},\qquad
       S_j=\frac{\||x|^j S(x)\|_{\ell^2}}{j!},
\]
using the zeroth moment at the origin in the ordinary way. These are precisely the normalized derivative norms of the torus transforms. Write
\(\lambda(k)=4\sum_i\sin^2(k_i/2)\), so \(\lambda\widehat f=\widehat S\).

For some fixed constants \(C_0,C_1\) and all sufficiently small \(\zeta>0\), \(n\ge1\), the following bound holds:
\[
 F_n\le C_0^n C_1+
     C_1(n+3)^3\,\zeta^{-n-3}\exp(C_1(n+3)\zeta)
                    \sum_{j=24}^{n+3}(1.03\zeta)^j S_j .                      \tag{3}
\]
Constants may depend on the two arrays through finitely many norms, not on n or \(\zeta\). The particular split at 24 is for convenience.

Here are details of the derivative estimates.
* Near zero use \(z_i=2\sin(k_i/2)\). Then \(\lambda=|z|^2\). Choose a fixed ball so small that each change of variables and its inverse have first derivative operator norm at most 1.005 on the required neighborhoods. Their higher derivatives have Hilbert-Schmidt norms bounded by \(C^l l!\) at orders \(l\ge2\) by analyticity, and volume factors are bounded. Fix two nested inner balls in the z variables. Use a cutoff \(\chi_n\) equal to one on the smaller ball and supported in the larger, with \(\|\nabla^l\chi_n\|_\infty\le[C(n+3)]^l\) for \(l\le n+3\). Convolve the indicator of an intermediate ball with \(n+3\) copies of a fixed compact smooth probability density scaled to a sufficiently small constant over \(n+3\), assigning each difference to a separate copy.
* For composition by either map, an upper series for the normalized \(L^2\) derivative norms of the output through order N is, coefficient by coefficient through N,
\[
      C\sum_{j=0}^N H_j P(t)^j,\qquad
      P(t)=1.005\,t+\sum_{l\ge2}C^l t^l ,
\]
where \(H_j\) are the input norms divided by \(j!\) on the corresponding range. This is the repeated chain rule summed over partitions of the labeled derivative slots. For each singleton use the operator norm on that slot, not the Hilbert-Schmidt norm of the full first derivative. Larger blocks cost at most their Hilbert-Schmidt norm by tensor contraction. The factorials account for unordered blocks and permutations within blocks. Integration costs just the fixed change-of-variables constant. Multiplication by \(\chi_n\) adds the majorant factor \(\exp(C(n+3)t)\) through the required order by Leibniz.
* Apply (2) to \(h=\chi_n\widehat f(k(z))\), \(g=\chi_n\widehat S(k(z))\). After division by \(j!\), the last term in (2) costs \((j+3)!/j!\) times the normalized order \(j+3\) of g. The two zeroth norms in (2) are uniformly bounded. Compose h back with z on the smaller ball. In the positive majorant for order n evaluate at \(t=\zeta\) and multiply by \(\zeta^{-n}\). For the g term sum the normalized orders up to \(n+3\) at \(P(\zeta)\), paying at most \((n+3)^3 P(\zeta)^{-3}\) for the shift. The argument for the original \(\widehat S\) is \(P(P(\zeta))\le1.03\zeta\) for all sufficiently small \(\zeta\). The factor due to the cutoff is \(\le\exp(C'(n+3)\zeta)\). This gives the second term in (3) for input orders at least 24. All lower input orders and the bounded zeroth norms are estimated instead with a **fixed** small radius of evaluation. They cost \(C_1 C_0^n\). This split is legitimate since all chain-rule majorants and (2) are additive in the input norm bounds.
* Off the inner neighborhood divide by \(\lambda\) directly. The reciprocal has uniformly bounded normalized derivatives \(C^{l+1}\) there. The product majorant is at most \(C/(1-Ct)\) times the input series. Split the same way. This proves (3).

## 3. Convergence of a moment series

We claim \(F_n\le D B^{\max(n-12,0)}\) for fixed D and large enough B. Take D at least 1 covering the orders up to 24. For \(24\le m\le n+3,\ n>24\), put \(k=\lceil(m+4)/2\rceil<n\). On the exterior (1) gives
\[
                |S(x)|\le C\,3^k (k!F_k)^2 r^{1-2k}.
\]
The weighted \(\ell^2\) norm at order m costs a constant, since \(m+1-2k\le-3\) in dimension four. The finite core costs \(C C_*^m/m!\) after normalization. Moreover
\[
   2k-24\le m-19,\qquad
          3^k\frac{(k!)^2}{m!}\le C(1+m)^6(\sqrt3/2)^m .
\]
The latter follows from \({2k\choose k}\ge4^k/(2k+1)\). Thus, assuming the claim through \(n-1\),
\[
                      S_m\le C_D (.9)^m B^{m-19}.                             \tag{4}
\]
This includes the finite core with an enlarged constant independent of B for \(B\ge1\).

In (3) take \(\zeta=1.03/B\), so \(1.03\zeta\le1.07/B\). By (4) the sum is at most \(C_D' B^{-19}\), using \(.9\cdot1.07<1\). For large B the exponential in (3) is at most \(1.01^{n+3}\). Hence the second term is bounded by
\[
             C_D''(n+3)^3(1.01/1.03)^n B^{n-16}.
\]
This is at most half the target for all \(n>24\) on increasing B once. The term \(C_1 C_0^n\) fits the other half by the same choice of a sufficiently large B. This closes the induction. Therefore \(e^{a|x|}f\in\ell^2\) for all sufficiently small \(a>0\), by the exponential series and triangle inequality. The critical numerical gain was \(\sqrt3/2<1\).

## 4. Analytic continuation to arbitrary exponential rates

Suppose \(|f(x)|\le C_a e^{-a|x|}\). By (1), \(\widehat S\) is periodic holomorphic on the tube \(|\operatorname{Im}k|_2<1.28a\). On the smaller tube of radius a it is \(\lambda\widehat f\). We show the quotient continues throughout the larger tube.

Every zero of \(\lambda\) there connects within the zero set to the real origin modulo periods, without increasing any absolute imaginary coordinate. Indeed scale each \(\sin(k_j/2)\) by a common factor \(t\in[0,1]\), lifting continuously starting from the specified k at \(t=1\). For each coordinate the lift exists along the segment by local inversion, with square-root continuation at either branch value \(1,-1\). Equivalently solve the quadratic for \(e^{ik_j/2}\), whose roots never vanish, and take a continuous logarithm. To see the bound, sine maps the lines \(|\operatorname{Im}(k_j/2)|=b\) to the ellipse with semiaxes \(\cosh b,\sinh b\). The ellipses are nested with the real focal segment at zero. Scaling toward zero cannot increase the ellipse parameter, on any branch. The sum of the squared sines remains zero throughout. The only singular zeros of this hypersurface are the real origins modulo periods, since \(\nabla\lambda=0\) requires every \(k_j\in\pi\mathbb Z\) and the sum can then vanish only for even multiples. For a nontrivial starting zero the path before reaching \(t=0\) is regular.

The restriction of \(\widehat S\) vanishes on an open neighborhood of the end of each such path in the regular hypersurface. By the identity theorem it vanishes on the whole regular path. Holomorphic division at regular zeros is now immediate by a local coordinate. Near the singular origin the original quotient was already holomorphic. The extensions agree and are periodic. Shifting Fourier inversion in the direction of x by imaginary length \(1.2a\), using compactness modulo periods, proves decay at rate \(1.2a\). Iteration gives **every exponential rate**.

## 5. An exact one-layer argument

For every integer n let \(M_n\) be the supremum of sine norms of all positive plaquettes based in the slice \(x_0=n\), including faces going forward in direction 0. At each spatial link of this slice only one of the six incident faces comes from \(n-1\). The equation determines its imaginary part in the link frame, giving an upper bound \(5M_n\). For a spatial plaquette at \(n-1\), the intervening three-cube has four mixed faces of this type and the corresponding spatial face at n. By the closed product of the six transported faces, its sine norm is at most \(21 M_n\). Here \(|\operatorname{Im}(pq)|\le|\operatorname{Im}p|+|\operatorname{Im}q|\) follows by writing the product as its real-real part plus an error and using unit norms. Thus
\[
                                M_{n-1}\le21 M_n .
\]
This also explains why a single exponential rate would not automatically suffice. Iterate from arbitrarily large n with rate above \(\log21\). Every sine is zero, proving centrality even at core links. With only exterior stationarity this argument gives centrality outside a finite box by applying it to the eight ends.

The negative faces are finite by finite action. At central values the cube equation makes the dual squares a closed mod-two surface. From any selected dual square, each of its four edges requires a different neighbor. Five squares alone are impossible since each would have to share an edge with all the others, whereas neighbors attached to opposite edges of the selected square cannot share an edge in the unit cubical lattice. Thus there are at least six negative faces, each of action two. Flipping a single central link attains this cost. This proves the theorem.

The script checks the numerical margins, a finite range of the induction arithmetic, normalized chain coefficients and the local dual-square enumeration. The division and continuation arguments are analytic.
