# The square-root test LXXVI. Scalar columns on the nearest diagonals and a plane with an attached three-dimensional half-space

On the full lattice \(\mathbb Z^4\) let U solve the Wilson equations on all links, with group SU(2). Write Re for half trace, \(s_p=1-\Re P_p\), \(D_e=\sum_{p\ni e}s_p\) and \(C_p=\sum_{e\in\partial p}D_e\). Count each geometric cell once. We prove
\[
   \boxed{\displaystyle\sum_p s_p\le12\pi^2/11
             \quad\Longrightarrow\quad s_p<.55,\quad D_e<1.70,\quad C_p<5.53.}   \tag{1}
\]
In particular the chord is below \(\sqrt{1.1}\). This continues to use the stationarity equations on the surrounding links. No isolated cube inequality is needed.

Choose coordinates \((i,j,k,l)\) and let I be the following subset of the links.

* On \(k=l=0\) take all i- and j-links.
* On \(l=0,\ k\ge1\) take all i-links.

Then for any V agreeing with U off I and at square-summable link distance,
\[
             S(V)-S(U)\ge\tfrac1{40}\sum_e|V_e-U_e|^2 .                        \tag{2}
\]
In the half-space a link can have four interacting squares. At the common boundary an i-link can have three, including two with all four legs free. We have no smallness assumption on the simultaneous change from U.

## 1. Lift a scalar on each shortest transport

Use LXXV and the following extra rows. Take p in the center and first face shell. For each diagonal use the two shortest transports \(\gamma_r\), \(r=0,1\), and the full 30-path list of LXX. Add the scalar columns
\[
         s_q\gamma_r\quad(q\text{ on either link of }\gamma_r).
\]
These are 11 additional quaternion columns per shortest path. All products here are taken before averaging over the stabilizer of the center. Their dots with any path T on the list are \(s_q\Re(\gamma_r\overline T)\), available by LXXIV since the circuit has length at most six. Their mutual dots are exactly
\[
             s_qs_t(1-{\bf1}_{r\ne r'}s_p).
\]
Thus the mixed entries only need scalar moments through degree three, weighted neighbor imaginary dots, and weighted hexagons. The scalar multiplying the dot undergoes the same change of frame and lattice symmetry as the circuit.

For a link e of \(\gamma_r\) let \(T_{e,t}\) be that transport after replacing the step by the three-edge detour on \(t\ni e\), with reversals cancelled. Enforce
\[
              6\gamma_r-\sum_{t\ni e}T_{e,t}=\sum_{t\ni e}s_t\gamma_r           \tag{3}
\]
against **every** original path and **every** extra column. This is the full real and imaginary staple identity on e multiplied by the prefix and suffix. Use also the Gram matrix with the last staple in each six-element list deleted, a principal submatrix. In addition at each endpoint of a link of the center or first face shell, on all four axes, use (3) against all 19 paths on the straight displacement of LXXIV §3. There r labels just the one shortest path. These linear equations use the same weighted circuits, without adjoining columns for the straight displacement.

## 2. Integer bounds

Use depth four throughout, diagonal depth three and weighted cell depth two. The new rows are used in lower055 only. Each sum row uses \(\sum_{P_4}s\le10.76685\) and the arbitrary-center program of LXXIV. The r column gives depth for the other path tests and six-step residuals of LXXIV §3.

|data|center|given upper bounds|r|certified result|
|---|---|---|---:|---|
|lower600|any face|\(s\le.65,\ D\le2\)|3|\(C\le5.999936152\)|
|lower060|max face [.60,.65]|\(D\le2,\ C\le6.52\)|3|action \(\ge10.76875322\)|
|lower185|max link [1.85,2]|\(s\le.60\)|2|action \(\ge11.02652974\)|
|lower055|max face [.55,.60]|\(D\le1.85,\ C\le6\)|3|action \(\ge10.86640511\)|
|lower170|max link [1.70,1.85]|\(s\le.55\)|2|action \(\ge10.84835992\)|
|lower553|any face|\(s\le.55,\ D\le1.75\)|3|\(C\le5.52212794\)|

The first given bounds follow from LXXV, which also supplies \(C<6.518\). The two max-face rows use LXXV's local products with the indicated C caps. The action rows bound the sum on the objective patch, while (1) concerns the full sum. All needed maxima of positive summable arrays are attained. This proves (1).

## 3. A half-space attached to the plane

Use the finite-change identity of LXXIII. In units of half squared link change the available price is \(6-D_e\) by stationarity. A square with just two changed links can always be paid with prices \(q,1/q\), by bounding its mixed term by the product of the two chord changes. For i-links in adjacent k-levels give the lower level \(q=31/50\) and the upper \(1/q\). For pairs of i-links at equal positive level give each one. A positive-level link pays at most \(2+q+1/q<4.25\).

On each internal square of the plane give the two i-legs prices \((6-D_e-.05-q)/2\) and the two j-legs prices \((6-D_e-.05)/2\). For these prices to be valid we need the tridiagonal form of LXXIII (3) to be positive semidefinite. In cyclic order starting with i, the prices dominate
\[
              (.5(4.25-q),\,2.125,\, .5(4.25-q),\,2.125).
\]
Their total excess over that vector is at least \((4\cdot1.70-5.53)/2=.635\). It suffices by monotonicity and affinity to put this entire excess on just one of the legs, trying each of the four, as in LXXV. The leading minors of orders one through three have positive constant and nonnegative coefficients in \(x=s_p\). The fourth has nonpositive nonconstant coefficients and minimum on \([0,.55]\) at least \(2258837/8000000\). This verifies the required form. Each in-plane link again retains at least .05. Outside these cases a square meets at most one free link, by the displayed description of I. This proves (2), first on finite changes, then in the square-summable limit by the product telescope as in LXXV.

## 4. Replay

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `Lower.md` run

    python3 -E -B -O -W error lower.py
    python3 -E -B -O -W error pivotaudit.py

Append `tail` to the first for just the six new rows and price check, or `algebra` for just the prices. The integer verifier uses the adverse box residual of LXX, independently of any solver. The second script separately checks 2,120 exact residuals including nonzero forces and 18,432 mixed Gram entries on noncommuting links, then exercises the constraints on a noncentral stationary fixture with the caps enlarged to contain it. This still leaves intermediate amplitudes in the classical stationary problem, and (2) is pinned.
