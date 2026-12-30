# The square-root test LXXV. All twelve links of a cube and the whole two-dimensional plane

For any stationary SU(2) Wilson field on all of \(\mathbb Z^4\), \(s_p=1-\tfrac12\operatorname{Tr}P_p,\ D_e=\sum_{p\ni e}s_p,\ C_p=\sum_{e\subset\partial p}D_e\), geometric squares counted once, we prove
\[
  \boxed{S=\sum s_p\le 12\pi^2/11\quad\Longrightarrow\quad
            s_p<.65,\quad D_e<2,\quad C_p<6.518 .}                              \tag{1}
\]
This brings the chord cap below \(\sqrt{1.3}\). In particular every staple sum has length greater than four and is positively aligned with the link.

Let I be a link set such that each of its links lies in at most **two** squares containing two or more links in I. For an arbitrary V agreeing with U off I with square-summable link differences,
\[
               S(V)-S(U)\ge\frac1{200}\sum_e |V_e-U_e|^2.                        \tag{2}
\]
Thus the pinned field is a strict minimizer and its link Hessian on I is bounded below by .01. Examples include the whole edge set of an elementary three-cube, and **all tangent links of a full coordinate two-plane**, without any periodic identification. For the latter, a square leaving the plane touches at most one tangent link, and there are two internal squares per link. In a cube two of its links in the same square determine a face of the cube. There is no size condition on the change or action condition on V.

## 1. Integer certificates

Start with LXXIV. All the programs still take the objective patch at depth four and the 30-path tests at diagonal depth three. Their weighted cell Grams use depth two. The column r denotes the depth for the shifted paths and six-link residuals of LXXIV §3, thus \(r=3\) uses also the cells meeting \(P_2\). The rows are logically in this order, with the sum row independent of the others.

|data|center and interval|other cap|r|certified result|
|---|---|---:|---:|---|
|planeSum|arbitrary square, \(\sum_{P_4}s\le10.76685\)|.75 and 2.35|2|\(C_o\le6.517679345\)|
|plane070|face [.70,.75]|2.35|2|patch action \(\ge10.97697725\)|
|plane065|face [.65,.70]|2.35|3|patch action \(\ge10.78944635\)|
|plane220|link [2.20,2.35]|.70|2|patch action \(\ge11.45128399\)|
|plane200|link [2,2.20]|.65|2|patch action \(\ge11.17674388\)|

For clarity the two face rows only use \(C_p\le6.95\) from **LXXIV**, not even the first row here. For each p in the first shell including the center, let \(W_p\) list the six incident faces for each of its four links, retaining all four copies of p. Thus \(C_p=\sum_{q\in W_p}s_q\). Use \(\Delta_p=6.95-C_p\ge0\) times \(s_q\) and times \(h-s_q\), where h is the upper end of the face interval and q ranges over \(W_p\) and the center o. Use also \(\Delta_p(2.35-D_f)\ge0\) on each f in p. Include the scalar Gram on these faces together with one. This step couples a cluster cap to an individual neighbor's action **before** averaging. It would not follow by constraining just the mean of \(C_p\). All remaining rows are exactly of the types in LXXIV. This proves (1).

## 2. Spend the four link budgets jointly

For each square containing at least two links of I, give each leg i, changed or unchanged, the coefficient
\[
                  K_i=3-D_i/2-.005 .
\]
Here \(D_i\) is its link sum in U. Use the finite-change tridiagonal form (3) of LXXIII. It is affine in the four prices. Increasing a price increases the form by that increment times \(|w_i-w_{i-1}|^2\). Moreover (1) gives
\[
        K_i\ge a=1.995,\qquad \sum_{i=1}^4(K_i-a)\ge 4-6.518/2=.741.
\]
Thus K dominates a convex combination of the four vectors with price a everywhere and an extra .741 at one leg. Indeed take the weights proportional to \(K_i-a\). At each of the four extreme vectors, in \(x=1-\operatorname{Re}P_p\), the first three leading minors have positive constant and nonnegative coefficients. The last has nonpositive nonconstant coefficients and is at least its value at \(x=.65\), namely
\[
                              11957529/500000000 >0 .
\]
The recurrence of LXXIII gives polynomials of degree at most four. The verifier recovers each one from five rational evaluations. This proves the quadratic comparison for K.

Every changed link pays at most \(2K_i=6-D_i-.01\). The single-link terms at stationarity give \(6-D_i\) in units of half the squared change. Subtract the costs of the interactions, as in LXXIII, to obtain (2). This works on any finite subset of I, then on I by convergence of differences of the plaquette products in \(\ell^2\) under truncation. Each such difference is bounded by the sum of the four link differences and every link belongs to six squares.

## 3. Scope and replay

Run `python3 -E -B -O -W error planepin.py` in `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `PlanePin.md` for the whole chain. Append `tail` for the five new integer witnesses and the price check, `algebra` for the price check alone. The verifier is solver-independent, using the adverse residual of LXX. No floating point inequalities are assumed.

Although the plane is infinite it is pinned by the rest of the field. Overlapping planes do not inherit (2) by addition. This result still leaves a non-Abelian stationary window and gives no quantum gap by itself.
