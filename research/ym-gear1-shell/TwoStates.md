# The square-root test XCII. A ten percent global remainder from six shells, diagonal translations and two radial variables

Take Wilson stationary SU(2) links on the full unit lattice with
\(S=\sum_p s_p\le12\pi^2/11,\ s_p=1-\Re P_p\) (half trace). Use the notation of LXXX, with x a vertex or a four-cube center,
\[
 H_x=\tfrac12\sum_{p\sim x}s_p,\quad u_x^2=\tfrac14\sum_{p\sim x}|\Im P_p|^2,
 \quad f_x=\sqrt{u_x},\quad R=\sum f^4,\quad c=4/\sqrt6.
\]
Each sum over p at x has 24 terms. E is the unweighted nearest-neighbor Dirichlet sum, once per edge. At a nonflat stationary field one would have

| x | H below | \(u/\sqrt6\) below | \(E(f)/(cR)\) above |
|---|---:|---:|---:|
| vertex | 1.475946 | .48049 | 1.12857 |
| four-cube | 2.004448 | .55334 | 1.10364 |

Consequently the **combined** quantity in the one-shell question §10 on four-cubes satisfies
\[
                   \mathfrak D_\eta>.10364\,(2cR).                         \tag{1}
\]
Use any admissible weight there, for example a constant. The force term vanishes by the equations. In particular a bound in the opposite direction with coefficient .10364, obtained independently from the signed and kinetic terms, would suffice. This paper does not prove that upper bound. The price of .05459 in LXXX has almost doubled.

## 1. The local inputs

Use XCI with \(s<.28,\ D_e=\sum_{p\supset e}s_p<1.02\), and \(C_p=\sum_{e\subset\partial p} D_e<3.94\). Use the same tests for an arbitrary square and maximal link as there, with five shells. The first allows .30 and the second uses its resulting upper 3.60. Then use LXXX §2 on each of the two lattices, now with six shells and \((.28,1.02,3.60)\). We obtain the integer lower bounds

| objective | conditions in addition to the ordinary tests | bound |
|---|---|---:|
| \(-C_p\) | \(D\le1.02,\ s\le .30\) | \(-17999991878725873/(5\cdot10^{15})\) |
| link patch action | \(.96\le D_e\le1.02,\ C\le3.60,\ s\le.28\) | \(10785951314673523/10^{15}\) |
| \(-2H\) at a vertex | six layers | \(-3689864470478503/1250000000000000\) |
| \(-2H\) on a four-cube | six layers | \(-1603558174995331/400000000000000\) |

In particular \(C<3.60,\ D<.96\) since \(S<10.76685\). The last two rows need only the first of these improvements. Use \(u^2=H-\tfrac14\sum s_p^2\le H-H^2/24\) for the second column of numerical caps. Since a nontrivial square has positive sine norm by XCI, then \(R>0\).

## 2. A convolution bound on the lattice

For a nonnegative g on \(\mathbb Z^d\), with normalized Fourier measure, we will use
\[
 \|\widehat g\|_4^4=\|g*g\|_2^2\le
            \frac4{3\sqrt3}\|g\|_{4/3}^4+\frac13\sum g^4 .                   \tag{2}
\]
Here the coefficient is one-dimensional, independent of d. We give details since applying the Euclidean Young constant directly to a lattice convolution would give a false inequality.

Take finite support and four level sets of sizes \(a,b,c',d'\), all positive. Order the lattice lexicographically. For sets of sizes a and b the decreasingly sorted convolution is majorized by the sorted convolution of integer intervals of these sizes. Indeed any k output values hit at most k positions in each increasing chain of the product grid, since the sums increase strictly there. Peel the first row and then the last column without its first position, and repeat in the remaining grid. The chain lengths are \(a+b-1,a+b-3,\ldots,|a-b|+1\). In the interval case the chain sums are nested centered intervals, attaining the sum of the lengths clipped at k by the k central values. This proves the majorization. Rearrange both convolutions in the inner product in decreasing order, and apply this comparison to each by summation by parts.

Let \(C_{ab}\) be the convolution of indicators of centered **real** intervals of lengths a and b. It is a trapezoid with slopes of magnitude one off the flat regions. The sorted list just obtained consists of its samples on the integers for even \(a+b\) and on the half-integers for odd \(a+b\). For equal parity in the two convolutions, the dot product is the step-one trapezoidal sum of \(C_{ab}C_{c'd'}\). For opposite parity it is the step-half trapezoidal sum. Indeed the two nearest half-grid samples around an integer have average equal to the interpolated value there. Pairing either left or right gives the same sorted dot product by reflection and the equal opposite samples. The same identity holds evaluated from the other grid, so averaging gives the asserted quadrature.

On each mesh interval of length h where two functions are affine the trapezoidal error on the product is \(h^2/6\) times the integral of the product of their derivatives. Here the integral over the line is at most \(2\min(a,b,c',d')\) by the lengths of the sloping parts. Integrate the resulting upper over all four level parameters. The minimum integrates to \(\sum g^4\) by nesting. The continuum term is \(\|G*G\|_2^2\) with G given by the centered interval level sets. Sharp Young on the real line (Beckner or Brascamp–Lieb, exponents \(4/3,4/3,2\)) gives the first term of (2) by equimeasurability. Truncation proves (2) in general.

## 3. Two positive translations in the Fourier correction

Put \(g=f^3\), and let J extend by constants over unit cells. Use XXXIX §2 with the full quadratic-spline multiplier there. In its notation, for \(l_i=2-2\cos\theta_i,\ l=\sum l_i\), set
\[
 a_i=1-l_i/6,\quad b_i=1-l_i/4+l_i^2/120,\quad
 h=\sum_i l_i a_i\prod_{j\ne i}b_j,\quad
 W=1-6/l+6\prod_i a_i^2/h.
\]
It gives \(W\ge0\) off the origin, and
\[
 \langle g,{\cal G}g\rangle
   \le\langle Jg,(-\Delta)^{-1}Jg\rangle+
                    \tfrac16\int(1-W)|\widehat g|^2
\]
for the lattice Green kernel \({\cal G}\). Define
\[
 P=.18\prod_i\cos\theta_i+.08\prod_i\cos(2\theta_i).
\]
Both terms have nonnegative pairing with \(|\widehat g|^2\), since each is a positive combination of translations and g is nonnegative. Hence the last integral before division by six is at most
\[
                .70\sum g^2+.023356\|\widehat g\|_4^2 .                       \tag{3}
\]
This is Cauchy with \(\|(.30+P-W)_+\|_2<.023356\).

Here is the check of the last norm. Write \(x_i=l_i/4\). The inequality \(l\partial_{\theta_i}^2 W\le34/15\) off the origin is a polynomial comparison after multiplying by \(l^2 h^3\). The code uses \(x_i'^2=x_i(1-x_i)\), \(x_i''=(1-2x_i)/2\), rescaling h and \(\prod a_i^2\) by \(3^8\cdot3\cdot15^3\). The resulting degrees in each x are at most ten. Interpolate on the integer grid 0 through 10, then pass to tensor Bernstein coefficients on the unit box, omitting only common positive factors and the positive binomial divisors. All 14641 comparisons pass, with 73 equalities. Only one axis needs checking by symmetry.

On \([0,\pi]^4\) use the uniform grid with n=80 intervals per axis. On a cell with positive lower symbol \(l_*\), tensor linear interpolation of \(.30+P-W\) underestimates it by at most
\[
         \frac{10}{2n^2}\left(.18+4\cdot.08+\frac{34}{15l_*}\right).
\]
Indeed one univariate interpolation costs at most mesh squared times the lower second-derivative deficit divided by eight. Telescope and use \(\pi^2<10\). Jensen for the squared positive part then reduces integration to the average over the 16 vertices with that error added before taking the positive part. At a vertex indexed by integers j use the lower symbol at coordinate indices \((j_i-1)_+\), covering every cell touching that vertex. When this lower symbol vanishes, use 2.56 as the upper price before squaring. This works for the cell at the origin by the direct pointwise bound .56 on that cell. It works for the other cells touching such a vertex since the interpolation error there is less than two, using \(4\sin^2(\pi/(2n))>9/n^2\) for \(n\ge8\). No individual interpolated price is clipped from above on any other vertex.

Use symmetry under permutations and the tensor trapezoid weights. Cosines on the grid are evaluated to two units of \(10^{-9}\) by the polynomial through degree 30, reducing angles to \([0,\pi]\) first. In the two products the errors add, because each cosine and its approximation have absolute value at most one. Use upper and lower intervals in the expression for W and retain its nonnegativity. The integer result for the squared norm upper is
\[
        \frac{175883443700211358343521}{327680000000000000000000000}
                             < .023356^2 .
\]

## 4. The action constraint also pays for the discrete correction in (2)

Take m equal to .48049 or .55334 and \(L=\sqrt6\,m\). Use \(\mu=u^2/R\) as a probability, \(z=u/L\), \(d=\mathbf E_\mu z^2\), \(A_0=24\pi^2/11\). Since \(u^2\le H-H^2/24\), we have \(H\ge 2u^2/(1+\sqrt{1-u^2/6})\). The reciprocal factor as a function of \(u^2\) is convex, so
\[
    R\le A_0(1+\sqrt{1-m^2 d})/2\le A_0(1-m^2d/4).
\]
Here and below this also applies to all finite truncations by using just the H values retained. When \(R<1\), ordinary discrete Young gives \(\|\widehat g\|_4^4/R^2\le R<.77 A_0\). For \(R\ge1\), applying (2) gives
\[
 \frac{\|\widehat g\|_4^4}{R^2}
 \le .77 R + L^4 d/(3R) \le .77 R + \tfrac13 L^4 d
 \le .77 A_0 ,
\]
since \(g^4=u^6\le L^4 u^2 z^2\), and \(48m^2\le .77 A_0\). Thus the last term of (3), multiplied by \(c/(6R)\), costs less than .0259.

## 5. A radial comparison with one more state

Use XXIX §2. Rearrange Jf radially in decreasing order, with enclosed volume v and profile F. Write \(p=R^{-1}\int_0^v F^4\), \(z=F^2/L\), \(A(p)=\int_0^p z^{-1/2}\), \(H_0(p)=\int_0^p z^{-2}\). The same d is now \(\int_0^1 z^2\). Put
\[
 I=\int_0^1 AA'/\sqrt{H_0},\qquad
 q(s)=\sqrt{(1+\sqrt{1-m^2s})/2},\qquad b_*=-q'(1/2).
\]
By energy duality, (3), §4 and the continuous rearrangement there,
\[
 \frac{cR}{E(f)}
 \le .0259 + \sqrt{8/11}\,q(d)I+k\int_0^1 z,\qquad
         I\le\sqrt3/2,\qquad k=7m/15 .
\]
Use the tangent to the concave q at \(1/2\). With \(a=\sqrt{8/11}(q(1/2)-b_*/2)\), \(B=\sqrt{6/11}\,b_*\), the price apart from .0259 is at most
\[
                  B+\int_0^1 (a AA'/\sqrt{H_0}+kz-Bz^2).                     \tag{4}
\]
The code rounds a and B upwards, permissible since \(1-d\ge0\).

Define \(w=(A^4/H_0)^{1/3},\ r=A'w/A,\ y=(w/A)^2,\ t=\sqrt{w/p}\).
As in XXIX, \(w\le p,\ r\ge1\). Also \(z=y/r^2,\ y\le t^4\) by \(A\ge p\). In addition to the earlier relation for w use
\[
   AA'/\sqrt{H_0}=r\sqrt w,\qquad
   (w y^j)'=\tfrac13 y^j[(4+2j)r-(1+2j)r^4].
\]
Add the total derivative of \(w\sum_{j=0}^2 b_j(p)y^j\) to the integrand. Use continuous piecewise affine functions on nodes \(p_i=i(96-i)/48^2\), with nonnegative terminal entries. The initial term vanishes as \(w\le p\). At finite support all differentiations and integrations can be done piecewise.

For \(x=1/r,\ y=t^4 v_0\), the unpriced expression times \(3x^4\) becomes
\[
  3a\sqrt p\,t x^3+3k yx^6-3B y^2 x^8+
  \sum_{j=0}^2 y^j [((4+2j)x^3-(1+2j)) b_j(p)+3 p t^2 x^4 b_j'(p)].
\]
Replace \(\sqrt p\) by its upper tangent at each interval midpoint. At each endpoint the verifier subtracts this polynomial from \(3x^4\) times the proposed price. It checks nonnegativity over the whole unit box in \((x,t,v_0)\) with tensor Bernstein degrees \((8,10,2)\) and binary subdivisions. The tangent expression is affine in p at each fixed triple, so integrate the endpoint prices by trapezoids. Including B yields at most .860170886 and .880190162, respectively. Add .0259 and invert for the table. As in XXIX, truncation by smooth lattice cutoffs in \([0,1]\) gives the result at finite energy using the fourth-power tail. Larger E, including infinite E, needs no lower-bound argument.

## 6. Verification

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `TwoStates.md` run

    python3 -E -B -O -W error azimuth.py

Use tail to start at XCI or scalar for just the grid and radial calculations. The local witnesses in row order are star360, star096, rms6V and rms6C with extension .xz. The two interval checks use 8952 and 10136 Bernstein boxes including parents. No floating-point search output is trusted as a sign decision. The prior Fourier spline inequality and radial rearrangement, as well as the continuous sharp inequalities cited above, are paper inputs.
