# The square-root test XXXI. Both signs of the cosine and mixed quartic term, with a strict fifth-order saving

In the local reduction XXVIII, the sign of the mixed quartic differs from its sign in the unweighted identity. We prove a common upper for **both** signs. The first estimate even allows negative real parts. The argument works for the site stars of XXVII and gives the unconditional version on cube corners as well.

## 1. Three color vectors

Let \(a,b,c\) be the three physical sine vectors of a triangle, \(g_i,g_j,g_k\) their lengths, \(h_i,h_j,h_k\) the corresponding real parts. Write \(D=\det(a,b,c)\), \(L_i=\sigma_i b\times c\) and cyclically. Set \(P=g_i g_j g_k,\ s^2=(g_i^2+g_j^2+g_k^2)/3\). Then
\[
   \boxed{\qquad
    \left|-\sum_{\rm cyc}h_k D\ \pm\sum_{\rm cyc} L_i\cdot L_j\right|
       \le 3 P(1-s^2/4).\qquad}                                                 \tag{1}
\]
The \(1/4\) is sharp for unrestricted data. Take the three lengths one and three coplanar unit vectors at mutual angles \(120^\circ\) with the signs all positive.

More generally when \(h_i,h_j,h_k\ge0,\ g_i,g_j,g_k\le m\), we can replace \(h_k\) in the absolute value by \(h_k-\lambda\) and replace \(1-s^2/4\) on the right by \(1-\lambda-\delta s^2\) for the following rows.

| m | \(\lambda\) | \(\delta\) |
|---:|---:|---:|
| .605 | 0 | .291 |
| .605 | .4 | .035 |
| .3195 | 0 | .3118 |
| .3195 | .2 | .250 |
| .3195 | .3 | .203 |
| .3195 | .4 | .139 |
| .3195 | .45 | .0965 |
| .3195 | .5 | .044 |
| .3195 | .53 | .007 |
| .0685 | .6 | .049 |

The rows with \(\lambda=0\) do not need the real-part sign assumption.

If \(P=0\) both sides vanish. Otherwise let G be the Gram of the three unit directions, and \(d=|D|/P\). Let \(r\in[0,1/2]\) be given by
\(d=(1+r)\sqrt{1-2r}\). Denote the three off-diagonal entries of the adjugate of G by \(z_i\), indexed by their complementary index. Up to the signs the three mixed terms in (1) are \(P g_k z_k\).

**Adjugate bound.** One has
\[
              \tfrac13\sum z_i^2\le r^2(1+r)^2 .
\]
Indeed put \(M=\sum_{i<j}G_{ij}^2\). By AM–GM,
\(1-3r^2-2r^3=d^2\ge1-M-2(M/3)^{3/2}\), whence \(M\ge3r^2\). For \(H=\operatorname{adj}G\), \(\operatorname{tr}H=3-M\) and the second elementary symmetric polynomial of its eigenvalues is \(d^2\operatorname{tr}G=3d^2\). Thus
\[
 2\sum z_i^2=\operatorname{tr}(H^2)-\sum H_{ii}^2
      \le\tfrac23(\operatorname{tr}H)^2-6d^2\le6r^2(1+r)^2.
\]
This is sharp for three unit directions with all three correlations \(-r\).

Cauchy on the mixed terms and Jensen on the cosines now reduce all the claims to
\[
 (1+r)\big[(\sqrt{1-s^2}-\lambda)\sqrt{1-2r}+s r\big]
                         \le 1-\lambda-\delta s^2.                            \tag{2}
\]
Here \(h_k-\lambda\ge0\) for the positive \(\lambda\) rows. The proof of (2) below uses rational functions \(s=2y/(1+y^2),\ r=(1-q^2)/2\), clearing \((1+y^2)^2\). The chosen rational Y satisfies \(m\le2Y/(1+Y^2)\) with \(0\le Y\le1\). To include the zero of order two at \(y=0,q=1\), take \(y=Yu,\ q=1-v\) and split the unit square by \((u,v)=(x,xz),(xz,x)\). Remove \(x^2\), which is checked to divide. At \(m=1\) first split at \(y=1/2\) and do this separately from each extremal corner. Subdivision into rectangles with nonnegative tensor Bernstein coefficients proves nonnegativity, including all boundary values.

## 2. Passing to a site or a four-cube

Let \(\mathcal C_\pm\) be four times the signed expression inside (1), summed over the four coordinate triples and averaged over the sixteen corners. Let \(u^2\) be the corresponding mean squared sine norm. For every lattice field
\[
                    |\mathcal C_\pm|\le
                   \tfrac8{\sqrt6}u^3(1-u^2/24) .                              \tag{3}
\]
This estimate uses neither a global field equation nor a bound on ratios of adjacent amplitudes.

For the proof write \(T_{\rm abs}\) for the corner mean of the sum of the four products P. At a **vertex**, the length of \(V_{ij}\) is a function of the two independent signs i,j. For three such functions the triangle expectation is at most the product of the three square-mean norms, by the trace inequality for three Hilbert–Schmidt matrices, using probability measure on each index. The sum over the four triangles of these products is at most \(4(u/\sqrt6)^3\). To see this, denote by x the vector of three plane norms incident to a chosen axis, and by y the three remaining norms. The three products involving the axis sum to at most \(|x|^2|y|/\sqrt3\) by Cauchy and \(\sum_{i<j}x_i^2 x_j^2\le |x|^4/3\). The other product is at most \(|y|^3/(3\sqrt3)\). Maximize in \(|y|\) with \(|x|^2+|y|^2=u^2\). For **cube** weights the same bound on \(T_{\rm abs}\) uses the different incidence argument of IV.

Now \(s^2\ge P^{2/3}\), and \(P\mapsto (1-\lambda)P-\delta P^{5/3}\) is increasing and concave on \([0,m^3]\) in all rows. Apply Jensen over the 4 triangles and 16 corners. For \(\lambda=0,\delta=1/4\) this gives (3). At positive \(\lambda\), keep the signed triangle sum separately. In particular on a **stationary site star** with \(\chi\) as in XXVII, every applicable row gives
\[
       |\mathcal C_\pm|\le\tfrac8{\sqrt6} u^3
            \left[1-\lambda+\lambda\sqrt{(125+37\chi^2)/162}
                                       -\delta u^2/6\right] .                 \tag{4}
\]
This is a direct credit on the local signed load in (2) of XXVIII. The transverse product term, the wedge square and the derivative terms of that identity are separate. No sign is imposed on those errors here.

## 3. Certificate
