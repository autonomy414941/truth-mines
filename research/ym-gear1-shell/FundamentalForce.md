# The square-root test XLIV. Sharp RMS internal force with a positive fundamental commutator square on every four-cube

This removes the maximum-to-RMS loss in XXXVII on a four-cube. No equality between facet energies is required. A second difference in the fundamental representation can be kept on the left, with a deduction only for differences of chord lengths. Its three components have zero sum by Jacobi. The distinction between this difference and an adjoint derivative matters in the remaining neighbor estimate.

## 1. Result

On a unit four-cube C write \(\ell_p=|1-P_p|,\ y_p=\ell_p^2/2\) for each of its 24 plaquettes. Use
\[
  u^2=\tfrac14\sum_p|\operatorname{Im}P_p|^2,\qquad
  t=u/\sqrt6,\qquad p(t)=\sqrt{(1-\sqrt{1-t^2})/2},\qquad
  \gamma(t)=p(t)/(1-p(t)).
\]
Let \(K_C\) be the sum over the 32 edges of the squared lengths of the **internal** forces in XXXVII. At a vertex of a three-dimensional facet \(\Gamma\) let \(U_{ijk}\) denote the product along the three inward edges in order i,j,k, changing vertices at each step. For cyclic i,j,k on its axes define a quaternion
\[
 B_i=U_{ijk}-U_{ikj}-U_{jki}+U_{kji},\qquad
                  \sum_i B_i=0.
\]
Equivalently this is the path coefficient of a double commutator of fundamental link shifts. Put
\[
 {\cal O}_\Gamma=\mathbf E_{x\in\Gamma}\sum_i |B_i|^2,\qquad
 {\cal V}_\Gamma=\sum_i(\ell_{i,+}-\ell_{i,-})^2
\]
where the lengths are of the two opposite squares normal to i in the facet. By the reverse triangle inequality \({\cal V}_\Gamma\le{\cal O}_\Gamma\).

For a chord cap \(0<L\le.426\) put
\[
 a=\frac{4L(3+2L)}{2-L^2},\quad \beta=\frac{5aL}{16},\quad
 q_L=\frac{4L^2(4+a)+12L\beta}{8}.
\]
Then \(0<q_L<1\), and if all chords in C are at most L,
\[
 \boxed{\quad
 K_C\ \ge\ (16-32\gamma(t))u^2+
             \sum_{\Gamma\subset C}({\cal O}_\Gamma-q_L{\cal V}_\Gamma) .\quad} \tag{1}
\]
The sum is over its eight facets. Lower bounds for \(1-q_L\) are

| L | .3195 | .324 | .344 | .36 | .40 | .42 | .426 |
|---|---:|---:|---:|---:|---:|---:|---:|
| retained | .553 | .536 | .454 | .381 | .167 | .042 | .002 |

In particular the second column applies at **sine** .3195 with nonnegative real parts. The simultaneous extremizers of XXXVII §5 give equality at every allowed t. In the notation of XLIII, with \((Z)_C=\tfrac12\sum_\Gamma Z_\Gamma\), the equivalent form is
\[
 (2r_\Gamma-O_\Gamma)_C+({\cal O}_\Gamma-q_L{\cal V}_\Gamma)_C
                          \le T_C=16\gamma(t)u^2.                               \tag{2}
\]
Here ordinary \(O_\Gamma=\sum\|g_i\|^2\) uses the adjoint sine derivatives of XXXVII. Indeed \(2r_\Gamma-O_\Gamma=24c_\Gamma\) and the half sum is \(8u^2-K_C/2\). The two O's in (2) are generally different even on the extremizers.

## 2. A matrix and a hexagon

Use either the four-cube or one of its three-cubes, of dimension d. Split its vertices into even and odd parity. Let A have even rows and odd columns, with entry \(\epsilon_i(x)U_i(x)\) on each edge from x in the inward i direction and zero otherwise. Here \(\epsilon_i(x)=\prod_{j<i}\sigma_j(x)\) in the inward signs. Fixed coordinates may be included in that product. Set
\[
       W=AA^*-dI,\quad M=WA,\quad t_j=\operatorname{Re}\operatorname{tr}W^j.
\]
Use quaternion trace before taking real part, so \(t_2\) counts one squared norm per ordered pair. The real trace is cyclic. W has zero diagonal, and for vertices at distance two its entry is the signed difference of the two path transports, of length \(\ell_p\). This follows from opposite signs around each square. Thus \(t_2=2\sum_p \ell_p^2=4\sum_p y_p\).

For an edge e in direction i, multiply the entry of M on the right by the inverse of the signed link. The result is \(\sum_{j\ne i}(1-P_{ji})\) at its even endpoint. This follows by cancelling the retraced edges in the distance-two formula. The squared norm summed over those entries is
\[
                 N=K+\sum_e s_e^2,\qquad s_e=\sum_{p\ni e} y_p .
\]
The squared norm of all entries of M is \(d t_2+t_3\).

We claim on a three-cube that
\[
                         N=2t_2+t_3/2+{\cal O}_\Gamma .                        \tag{3}
\]
For each of the four pairs of opposite vertices start at the even vertex. List the six paths in the cyclic order
\(012,102,120,210,201,021\), calling the products \(U_b\), \(b\in\mathbb Z/6\). Set \(\Delta_b=U_b-U_{b+1}\). Let \(w_1,w_2,w_3\) be the squared Fourier norms of the first and second harmonics and the alternating mode of U, with probability normalization, summing over real quaternion coordinates. Use a sum over the four pairs below. Directly,
\[
 \begin{aligned}
 t_2&=\tfrac12\sum_{\rm pairs}\sum_b|\Delta_b|^2
             =3\sum_{\rm pairs}(w_1+3w_2+4w_3),\\
 N&=\tfrac12\sum_{\rm pairs}\sum_b|\Delta_b-\Delta_{b+1}|^2
             =3\sum_{\rm pairs}(w_1+9w_2+16w_3),\\
 3t_2+t_3-N&=\sum_{\rm pairs}\left|\sum_b(-1)^b U_b\right|^2
             =36\sum_{\rm pairs} w_3,\\
 {\cal O}_\Gamma&=\tfrac14\sum_{\rm pairs}\sum_{b=0}^2|\Delta_b+\Delta_{b+3}|^2
             =9\sum_{\rm pairs} w_2 .
 \end{aligned}
\]
The first line uses all six faces in each hexagon. For the second, the two neighboring paths of \(U_{b+1}\) replace the two consecutive two-step segments by the corresponding alternatives. In the frame of the middle edge the resulting difference is the sum of its two subtracted staples, with the common orientation reversed if necessary. Each edge occurs as a middle edge twice. The third line uses the only entries of M left over, the opposite pairs, where the six signs alternate. In the fourth line the three sums are the \(B_i\) up to signs, with equal squared norms at the two opposite endpoints by path reversal. The Fourier multipliers of the first difference squared are \(1,3,4\) on the indicated modes. Adding the translate by three retains only the second of them. These formulas prove (3).

On summing over the eight facets, the \(t_2\)'s count each face twice, the \(t_3\)'s count each triangle once because each triangle of distance-two pairs varies in exactly three axes. The sum of the N's is \(N_C+2t_{2,C}\). Indeed at each edge the three two-staple squares equal the full square plus the sum of the individual squares, and each plaquette is counted at four edges. Dropping the C subscripts on traces gives the exact identity
\[
     K_C=2t_2+t_3/2+\sum_\Gamma {\cal O}_\Gamma-\sum_e s_e^2 .                   \tag{4}
\]
On the family of XXXVII, \(p=p(t)\), \(t_2=192p^2\), and \(K_C=384p^2(1+p)(1-3p)\). The Jacobi squares vanish there by (1) once the inequality is proved.

## 3. Two variance terms

Set \(\lambda^2=\frac1{24}\sum \ell_p^2,\ \bar y=\lambda^2/2\), and split the centered sum \(V_y=\sum_p(y_p-\bar y)^2=V_A+V_B\) into the contribution of the means of the six orientations and the variation within each. In particular if \(a_{ij}\) is the RMS chord on the four faces with coordinates i,j fixed,
\[
       V_A=\sum_{i<j}(a_{ij}^2-\lambda^2)^2.
\]
We have
\[
           \sum_e s_e^2-4\sum_p y_p^2\le 192\bar y^2+4V_B .                    \tag{5}
\]
For the incidence matrix from faces to edges, its Gram minus \(4I\) joins two different faces when their fixed pairs share one axis with matching bit. On the constant vector the eigenvalue is eight. On orientation means it is twice the adjacency of the line graph of \(K_4\). This adjacency is the all-ones matrix minus identity minus the involution exchanging complementary pairs, hence is nonpositive on centered vectors. On functions odd in just one fixed bit i it is twice the adjacency of the three-element complete graph on pairs through i, with top eigenvalue four. On functions odd in two bits it vanishes. This proves (5).

Expand the chords themselves in their two bits
\[
        \ell_{ij}^{s,t}=h_{ij}+s b_{ij}+t b_{ji}+st d_{ij},\qquad
        B=\sum_{i\ne j} b_{ij}^2,\quad D=\sum_{i<j}d_{ij}^2 .
\]
Then
\[
            V_B\le4 L^2(B+D),\qquad
                \sum_\Gamma{\cal V}_\Gamma=8B+16D .                             \tag{6}
\]
For the first, the function \(\ell\mapsto\ell^2/2\) is L-Lipschitz, so it multiplies variances by at most \(L^2\). The second counts all four edges of the two-bit square for each of the six orientations.

## 4. Cubic trace with a sharp orientation deficit

Let T be the average, on 16 corners, of the sum of the four triangle products of incident chord lengths. Every even distance-two triangle has a unique common odd neighbor. Its three edge magnitudes are the three chords there. The odd version gives the same \(t_3\) by cyclicity and the equal matrix sizes. Counting both versions and six orders of a triangle gives
\[
                        -t_3/2\le24 T .
\]
By IV §2, \(T\le4\lambda^3\). We prove the additional inequality for \(\lambda>0\)
\[
         T\le4\lambda^3-\frac{2}{15\lambda}V_A+\frac L2 B .                     \tag{7}
\]
For a fixed i the contribution to T is \(h_1 h_2 h_3+\sum h_1 b_2 b_3\), where indices now label the three pairs through i, \(b_j\) using the i-bit. This follows by averaging first on the other three bits and then on i. Replacing \(h_1 h_2 h_3\) by \(a_1a_2a_3\) increases the product by at least \(\sum b_1^2 h_2 h_3/(2L)\) since \(a_1^2-h_1^2\ge b_1^2\). The cross terms cost at most \(\sum b_1^2(h_2+h_3)/2\). Use \(h_2+h_3-h_2h_3/L\le L\), then sum in i. It remains to prove
\[
  \frac{\sum_i\prod_{j\ne i}a_{ij}}{4\lambda^3}
             \le1-\frac65\frac{\sum_{i<j}(a_{ij}^2-\lambda^2)^2}{(6\lambda^2)^2}.
                                                                                \tag{8}
\]
The factor \(6/5\) cannot be increased, by keeping just one nonzero entry.

Group the six entries into three complementary pairs \((u_i,v_i)\), setting
\[
 s_i=\frac{u_i^2+v_i^2}{6\lambda^2},\quad
 X_i=\frac{(u_i-v_i)^2}{2(u_i^2+v_i^2)},\quad
 \delta_i=4 X_i(1-X_i),\quad S=\sum(s_i-1/3)^2,\quad B_0=\sqrt{27s_1s_2s_3}.
\]
Use limits at zero. The s sum to one, \(0\le X_i\le1/2\). By the even or odd parity product formula the left of (8) is bounded by
\[
 B_0 F,\quad F=\prod \sqrt{1-X_i}+\prod\sqrt{X_i},
\]
and the fraction on its right is \((S+\sum s_i^2\delta_i)/2\). We need two estimates for F. First \(F\le\sqrt{1-X_i}\le1-\delta_i/8\) for each i, by Cauchy on the other two factors. Second
\[
 F\le (1-\bar X)^{3/2}+\bar X^{3/2}
    \le 1-\tfrac76\bar X(1-\bar X)\le1-\tfrac7{72}\sum\delta_i.
\]
Here \(\bar X\) is the mean. Use AM–GM, then square and check
\(2/3-2v+49 v^2/36\ge0\) on \(0\le v=\sqrt{\bar X(1-\bar X)}\le1/2\), then use concavity. Taking one third of the first bound at the largest \(\delta_i\) and two thirds of the second gives
\[
     F\le1-\tfrac1{24}\max_i\delta_i-\tfrac7{108}\sum\delta_i .
\]
On each region of ordered \(\delta_i\) this is affine, with vertices having n ones for \(0\le n\le3\). Thus the upper factors for n positive are \(193/216,179/216,165/216\) respectively, independent of the selected slots. For \(n=0\) use \(B_0\le(1-\tfrac32 S)^{3/4}\le1-\tfrac98 S\) by AM–GM on the three pair products.

For \(\delta_i=1\) on I and zero elsewhere, the required right hand side is
\[
                \tfrac35\left(4\sum_{i<j}s_i s_j+\sum_{i\notin I}s_i^2\right).
\]
For n equal to 1,2,3 its ratio to \(B_0\) is at least \(2/\sqrt5,5/6,4/5\) respectively, all sufficient. For n equal to 3 use \((\sum s_i s_j)^2\ge3s_1s_2s_3\), summing the three pairs. For n equal to 1 use z for the selected variable, \(s=1-z,\ P\) the product of the other two. The numerator in parentheses is \(2P+4sz+s^2\). Divided by \(\sqrt P\) it is smallest at \(P=s^2/4\). The ratio is then \((3+5z)/(5\sqrt{3z})\ge2/\sqrt5\). For n equal to 2 use z for the unselected variable. It suffices that
\[
          4P+4sz+z^2\ge (25\sqrt3/6)\sqrt{Pz}.
\]
For \(z\le1/5\), AM–GM gives \(8\sqrt{1-3z/4}\) as a sufficient lower coefficient. For \(z\ge1/5\), \(s^2\le4sz+z^2\), and the minimum ratio again occurs at \(P=s^2/4\). The verifier checks \(48(1+2z-2z^2)^2-625z(1-z)^2>0\) on this interval by degree-four Bernstein coefficients. This proves (8) and (7).

## 5. Conversion to the sine RMS

Let \(l=2p(t)\). Since
\[
 u^2=6\lambda^2(1-\lambda^2/4)-V_y/4=6l^2(1-l^2/4)
\]
we have \(l\le\lambda\le L\). The derivative ratio for \(96x^3(1+x/2)\) relative to \(24x^2(1-x^2/4)\) is \(4x(3+2x)/(2-x^2)\le a\). Hence
\[
       96\lambda^3(1+\lambda/2)\le 32\gamma(t)u^2+a V_y .
\]
Moreover \(2t_2=16u^2+4\sum y_p^2\). Combine (4),(5) with the weighted average of (7) at weight \(\beta\) and \(T\le4\lambda^3\) at weight \(1-\beta\). The gain \(24\beta\,2V_A/(15\lambda)\) covers \(a V_A\). The remaining loss is at most
\[
          (4+a)V_B+12 L\beta B\le q_L\sum_\Gamma{\cal V}_\Gamma
\]
by (6). This proves (1), including at zero by inspection. The table follows by rational arithmetic and monotonicity of the prices.

Run staggerforce.py with sharpforce.py from XXXVII, standard Python. It checks the matrix, path and incidence identities at both small and large links on ten rational fields and three equality fields. The scalar cases and table are exact interval or rational checks. No conclusion from (2) replaces the need to compare the adjoint and fundamental kinetic terms in XLIII.
