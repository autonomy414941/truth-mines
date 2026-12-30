# The square-root test LXII. A mixed cubic and quartic inequality with a cap, and a two-parameter obstacle certificate

In the scalar step of LIX, the fourth moment was replaced by the peak times the third. Here we keep both moments in the **continuum** inequality. The optimal radial competitor has an actual ball at the cap. We can rule out entire ranges of its two free parameters by enclosing short initial segments of the profiles, without asserting uniqueness of a mixed-power ground state or integrating a numerical solution out to infinity. A separate rational computation tests the near-sharpness. These are not yet bounds on the two moments of the original lattice data.

## 1. Bounds

For \(0\le u\le M\), \(M>0\), \(u\ne0\) in \(H^1(\mathbb R^4)\), put
\[
     K(c)=\sup\frac{\int (u^3+c u^4/M)}
                        {\|u\|_2\int |\nabla u|^2}.
\]
This is independent of M. The following inequalities use unnormalized Euclidean measure.

| c | lower bound | upper bound | parameter boxes including parents |
|---:|---:|---:|---:|
| .10 | .078310 | .078600 | 7847 |
| .16 | .080970 | .081200 | 8363 |
| .22 | .083710 | .083900 | 8463 |
| .26 | .085570 | .085800 | 7775 |
| .30 | .087450 | .087700 | 7445 |
| .35 | .089820 | .090100 | 7069 |

The upper bounds may be linearly interpolated, including the row \(K(0)\le G=.074184\) of Lane–Emden III, by convexity. For example, at \(c=.22\) replacing the fourth power by the cubic would give .09050448 instead of .0839. The proof uses that separate bound G and the sharp continuous Sobolev inequality
\[
           \int u^4\le S \left(\int|\nabla u|^2\right)^2,\qquad
                          S=3/(32\pi^2)
\]
in four dimensions (Aubin–Talenti normalization).

For clarity on the application, let H and I be the site squared chord and its edge cost of LVII, \(J=\sum H^{3/2}\). At chord .069 and defect at most \(12\pi^2/11\), a nonflat stationary configuration would have \(J/I>.38952\). With \(M=\sqrt6(.069)\), it would suffice to find a continuum interpolation \(0\le u\le M,\ \int u^2\le24\pi^2/11\) with
\[
 J-.3894 I\le\int (u^3+.22 u^4/M)-.3894\int|\nabla u|^2.                       \tag{1}
\]
Indeed \(.0839\sqrt{24\pi^2/11}<.38934\). The analogous implication uses an arbitrary positive cap no larger than .069. LIX transfers the pure cubic with a fourth moment of the **initial** data as cost. The fourth moment on the right of (1) belongs to the **final** data. This difference matters and (1) is not assumed in the table.

## 2. Obstacle reduction

Set \(M=1\). For one row with upper bound C suppose the supremum \(K>C>G\). Take a nonnegative decreasing radial maximizing sequence by rearrangement, and normalize its squared mass \(N=\int u^2\) to one by spatial dilation. Write \(E=\int|\nabla u|^2,\ J=\int u^3,\ Q=\int u^4,\ F=J+cQ\) just in this proof. The cap bounds F, so E is bounded above. The inequalities \(F\le GE+c S E^2\) keep E away from zero. Take a weak limit with local compactness in \(L^3\). The cubic tails tend uniformly to zero by radial monotonicity and the mass bound, and the cap gives strong \(L^4\) convergence as well. The limit has nonzero numerator, with neither denominator factor increased, so it is a maximizer. Its essential supremum must be one, by increasing its amplitude. We can optimize among signed functions with absolute values in the numerator, so zero is not an obstacle.

For such a maximizer set \(L=F/E,\ m=F/(2N)\). First variation in the free region gives \(L\Delta u-m u+3u^2/2+2cu^3=0\), and the left side is a nonnegative distribution at the upper obstacle, by testing downward variations. Now replace \(u(x)\) by \(u(\sqrt L x)\) and use the new integrals. Then
\[
 E=F,\quad N=1/K^2,\quad 2mN=F,\qquad
   u''+3u'/r=m u-3u^2/2-2cu^3\quad(r>R),                                   \tag{2}
\]
where \(u=1\) up to radius R. Indeed the radial representative is continuous away from the origin, the free equation gives smoothness there and the radial flux has one-sided limits. If \(R>0\) the outside derivative there is zero, since it is nonpositive and a negative jump is forbidden by the distributional inequality. If \(R=0\), bounded right side and regularity of the bounded solution force \(r^3u'\to0\) at the origin, by integration of the equation. The free part is positive at every finite radius by ODE uniqueness. Testing by u, justified by cutoff and \(H^1\), gives
\[
    (3/2+2c-m)\,2\pi^2 R^4/4=cQ/2.                                           \tag{3}
\]
In particular \(R>0\), as \(0<m\le(1+c)/2\). This argument does not require a separate smooth-fit hypothesis.

Here are initial bounds. With \(\Omega=2\pi^2,\ A=R^2,\ n=N/\Omega\),
\[
 \frac{1}{\Omega G^2(1+c)^2}\le n\le\frac1{\Omega C^2},\quad
 \frac{C(C-G)}{2c S}\le m\le\frac{1+c}{2},\quad
 \frac{4m^2 n}{(1+c)^2}\le Q/\Omega\le n .                                     \tag{4}
\]
Indeed \(K\le(1+c)G\), \(1-G/K\le cQ/E\le cS E=2cmS/K^2\). Use \(J\le\sqrt{NQ}\) for the last lower bound. Insert (4) into (3) to bracket A. All boxes have \(0<A\le2\).

## 3. Finite segment tests and arithmetic

Use \(t=r/R,\ y(t)=u(Rt), v=y'\), starting at \(y(1)=1,v(1)=0\). Then
\[
   v'=A f(y)-3v/t,\qquad f(y)=m y-3y^2/2-2cy^3 .
\]
Necessarily \(0\le y\le1,\ -3\le v\le0\). For the latter, \(v^2+A(y^3+c y^4-m y^2)\) is nonincreasing. Let \(N_t,J_t,Q_t\) be the integrals through t with weight \(t^3\,dt\), each starting at \(1/4\) at \(t=1\). Set
\[
     M_* = n/A^2,\qquad Q_*=(3/2+2c-m)/(2c),\qquad s=y(t)+c y(t)^2 .
\]
The totals are \(M_*,2m M_*-c Q_*,Q_*\). Reject any violation, with intervals, of
\[
 \begin{gathered}
 (1+c)Q_*\le 2m M_*,\qquad (2m)^2 M_*\le (1+c)^2 Q_*,\\
 N_t\le M_*,\qquad 0\le Q_*-Q_t\le y(t)^2(M_*-N_t),\\
 0\le 2m M_*-J_t-cQ_t\le s(M_*-N_t).
 \end{gathered}                                                               \tag{5}
\]
These are elementary by monotonicity, (2)–(4). If \(2m>s\) then also \(2m N_t\le J_t+c Q_t\). One may stop any segment early to bisect. Every parent rectangle is the union of its two children including all boundaries.

The checker uses intervals with endpoints in units of \(2^{-43}\), enclosing products and divisions outwards, and \(\pi\in[3.141592,3.141593]\). For a step \(h=1/16\), use Taylor coefficients scaled by \(h^k\), and generate \(f_k\) by convolution. From \(t v'=At f-3v\) the recurrence at a center t is
\[
    y_{k+1}=h v_k/(k+1),\qquad
    v_{k+1}=\frac{h}{k+1}\left[A f_k+
                        (Ah f_{k-1}-(k+3)v_k)/t\right]
\]
with \(f_{-1}=0\). For an integral use coefficient k of \(t^3 y^j\) times \(h/(k+1)\). Add degrees through ten and the degree-eleven Lagrange remainder enclosed by the very same recurrence on the entire step with the a priori y,v,A,m bounds. This uses only values on a hypothetical monotone solution. The checker cannot silently pass on an unresolved leaf. Floating point is used for diagnostics only. Use GCC or Clang with signed 128-bit integers and arithmetic right shifts, and keep assertions enabled.

For the lower bounds, capshape.py proposes a continuous compactly supported radial piecewise linear function with mesh \(1/32\), values in units of \(10^{-9}\). On each interval expand \((k+x)^3(a+(b-a)x)^j\) and integrate on \(0\le x\le1\), likewise the squared slope. The common denominator 840 covers all eight denominators. The proposal precision and even the particular equation it approximately solves are immaterial. The proof is the rational evaluation of the quotient, with an upper bound to pi from Machin's identity.

Run in the directory containing these files.

```sh
python3 capshape.py
g++ -O3 -std=c++17 capode.cpp -o capode
./capode 100 78600
./capode 160 81200
./capode 220 83900
./capode 260 85800
./capode 300 87700
./capode 350 90100
```

These estimates concern an auxiliary scalar problem on four-dimensional Euclidean space. No statistical observable or infinite-volume contraction is inferred.
