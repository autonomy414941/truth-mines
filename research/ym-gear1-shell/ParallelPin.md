# The square-root test LXXVIII. All parallel links at once and a subcritical transverse Green load

Work on the full \(\mathbb Z^4\) with stationary SU(2) Wilson links and \(\sum_p s_p\le 12\pi^2/11\), where \(s_p=1-\Re P_p\) and Re is half trace. We use LXXVII, including the neighbor stationarity estimates \(s_p<.50,\ D_e=\sum_{p\ni e}s_p<1.60\). No stability is assumed.

Fix a direction i. At height t index all positive i-links by \(y\in\mathbb Z^3\). Write \(D_t(y)\) for their link sums, \(L=6-\mathrm{Adj}_3\) and G for the transient Green kernel \(L^{-1}\). Then
\[
 \boxed{\qquad \sup_{i,t,x}\sum_y G(x-y)D_t(y)
 \le {49610981120971045247\over50000000000000000000}
 < K=.99222 .\qquad}                                                       \tag{1}
\]
Consequently U is **strictly minimizing if all links except those parallel to i are fixed**, with arbitrary finite changes, or changes tending to zero at spatial infinity on each layer. In the latter assertion it suffices that the competitor has finite action. There is a lower bound by .00778 times a full covariant gradient energy. Also, the solution is determined by its boundary values at infinity even for the linear equation with its multipliers held fixed.

## 1. A transient table with a rigorous tail

Put \(W_n(x)\) equal to the number of n-step 3D nearest-neighbor walks from zero to x, so \(G=\sum W_n/6^{n+1}\). For sorted absolute coordinates k one has
\(W_n=n![t^n]\prod I_{k_j}(2t)\), by the exponential generating series of walks. Take all eight shifts \(k_j\mapsto k_j+e_j\), \(e\in\{0,1\}^3\), giving counts \(c_e(n)\). The two derivative formulas for modified Bessel functions give
\[
 (n-\textstyle\sum h_j)c_e(n)=2n\sum_j c_{e\oplus e_j^{\rm unit}}(n-1),\qquad
 h_j=\begin{cases}k_j&e_j=0\\-k_j-1&e_j=1.\end{cases}
\]
Initialize at \(n=|k|_1\) with the multinomial for zero shift and zero elsewhere. All later divisions are exact.

For \(n\ge4096\), Fourier inversion and symmetry under translation by all pi give
\[
 W_n(x)/6^n \le 2[e^{-n/3} I_0(n/3)]^3
 \le 2(3/(2\pi n))^{3/2}(1+4/n).
\]
Indeed on the nonnegative half use \(H^n\le e^{-n(1-H)}\) for \(H=\sum\cos\xi_j/3\). For \(a=n/3\),
\[
 e^{-a}I_0(a)=\tfrac2\pi\int_0^1 e^{-2as^2}(1-s^2)^{-1/2}ds
 \le (1+1/(4a))/\sqrt{2\pi a}+e^{-a/2}\le (1+1/n)/\sqrt{2\pi a}.
\]
Use \(1+s^2\) on \([0,1/2]\) and the fourth term of the exponential series to bound the last error. Only one parity contributes. Use the midpoint bound for the decreasing convex majorant, integrating from 4097, to enclose the Green tail \(n\ge4098\) by
\(.11(1/64+4/(3\cdot64^3))\).
This proves the 23 strict upper bounds in the table of axialslice.py, in units \(10^{-4}\), at radii zero through six. In particular the maxima on shells five and six are bounded by 262 and 227. The same tail shows G vanishes at infinity, so the latter bound propagates to the exterior by the maximum principle.

## 2. An arbitrary marked link and the shell budget

Use the link patch \(P_4\) of LXXI centered on the link at x. Start with the six incident faces, then four times adjoin every face sharing a link or elementary 3-cube with a current face. Work with the link stabilizer, **without assuming a maximum at the center**. An i-face crossing height t contributes to the load with coefficient \(G(y-x)+G(z-x)\) on its two parallel legs. The patch contains all such pairs with at least one endpoint at distance at most four, checked also by enumeration. Both endpoints of an omitted pair are at distance at least five, and one is at distance at least six by parity. Its coefficient therefore costs at most 489 in table units. Take \(c_p\) on the patch equal to the sum of the two table entries for those i-faces, zero for all other faces. With \(B=10.76685\) we obtain
\[
             10000 (GD_t)(x) \le 489 B-\sum_{P_4}(489-c_p)s_p.                 \tag{2}
\]
The patch consists of 2550 faces, 510 of them in this layer.

Use LXXVI's four-shell inequalities with diagonal depth three, weighted cell depth two, six-step tests to depth three and mixed scalar columns on the six central faces. Use stationarity for the straight shifts as well. At each link bound \(1.60-D_e\) below by zero, also multiplying by incident actions or their complements to .50. Take the ordinary pair bounds for actions in \([0,.50]\), and include \(\sum_{P_4}s_p\le B\). No maximum rows or C caps are needed. The LXX integer witness replay, including the adverse residual on every boxed variable, bounds the final sum in (2) below by
\[
                    -23286032870971045247/5000000000000000 .
\]
Substitution gives (1). The search solver stopped with a numerical warning. Its stopping test, primal point and floating-point objective play no role in the bound.

## 3. Exact pinned energy and a boundary comparison

Fix t. On the quaternion variables at the sites let \(T_{yz}\) be transport from z to y by the two fixed links in the bottom and top slices. It is real orthogonal and \(T_{zy}=T_{yz}^{-1}\). Put
\(L_T=6-\sum_{z\sim y}T_{yz}\), with the sum acting on neighboring values. The layer action is
\[
 {\cal E}(V)=\tfrac12\sum_{\{y,z\}}|V_y-T_{yz}V_z|^2.
\]
Stationarity is \(L_T U=D_t U\). For \(w=V-U\) of finite support, expanding and using \(2U_y\cdot w_y=-|w_y|^2\) gives the identity
\[
 2({\cal E}(V)-{\cal E}(U))
 =\sum_{\{y,z\}}|w_y-T_{yz}w_z|^2-\sum_y D_t(y)|w_y|^2.                     \tag{3}
\]
For finite domains take zero exterior data. The positive Dirichlet Green matrix is dominated entrywise by G. Its product with the diagonal D has maximum row sum at most K, hence spectral radius at most K. By conjugating with \(L^{1/2}\) on this domain we get \(D\le K L\) in form order. Apply to \(|w|\), using the reverse triangle inequality. This proves (3) is at least \((1-K)\sum |w_y-T_{yz}w_z|^2\).

For finite-energy changes tending to zero at infinity use \(w^{(a)}=(1-a/|w|)_+w\), zero at zero, as \(a\downarrow0\). These have finite support. Both the projection onto the closed ball and the residual are nonexpansive and equivariant under every T. Dominated convergence gives convergence of covariant gradients in square norm. Apply this to the linear cross term using \(L_T U=D_t U\) and to the form inequality before using the unit constraint on the limit. This proves the claim on one layer and hence on all by summing (each i-face occurs exactly once). Equality requires parallel w and thus w zero by decay.

More generally for bounded quaternion w satisfying \((L_T-D_t)w=f\),
\[
 (1-K)\|w\|_\infty\le\limsup_{|y|\to\infty}|w_y|+\|G|f|\|_\infty.              \tag{4}
\]
Indeed \(L|w|\le D_t|w|+|f|\), and Dirichlet comparison on expanding boxes suffices. In particular if H is the covariantly harmonic extension of U's exterior values into any finite box, \(|U-H|\le K\) there, so \(U_y\cdot H_y\ge1-K\). This holds for every box size.

## 4. Replay and limitation

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `ParallelPin.md` run

    python3 -E -B -O -W error parallelpin.py

Append `tail` for just (1) given LXXVII. The three-dimensional Green test is for changes in a single orientation. Mixed terms between different orientations are absent from (3), so this does not prove stability under arbitrary changes, flatness, or a quantum gap.
