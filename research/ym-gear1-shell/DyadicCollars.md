# The signed replica estimate XVI. Nested collars and exact division of the zero count on a dyadic sequence

There is no coprimality gain for the original pairs \(n,2n\). Instead the following tests use iteration, with one option allowing a linear number of zeros **with multiplicity** in each fixed outer collar. They again imply the ordinary Wilson trigger on the whole interval. The tests are conditional. In particular I have no estimate of the required counts for the target in the crossover.

## 1. Three tests

Use XV with fixed \(B>0,\ d(z)=\operatorname{dist}(z,[0,B])\) and a single dyadic sequence \(n=n_*2^k\). Let \(M_n(S)\) count zeros of \(Z_n\) in S with multiplicities, \(N_n(t)=M_n\{d\le t\}\). For each \(0<r\le1/500\) put
\[
 E(r)=\{r/8\le d\le3r/2\},\qquad
 Q_n(r)=\#\{\text{distinct poles of }P'_n-P'_{2n}\text{ in }E(r)\}.
\]
It suffices that **one** of the following holds. Constants and thresholds may depend on the fixed collar.

* (A) For every \(r=r_0\,2^{-i},\ i\ge0\), starting from some \(0<r_0\le1/500\),
  \(M_n(E(r))=O(n)\) and \(Q_n(r)=o(n)\).
  In particular a sublinear count **with multiplicity** on each of these collars suffices. No interior estimate is required.
* (B) At one fixed r, \(N_n(5r/4)=O(n)\) and \(Q_n(r)=o(n)\).
* (C) At one fixed r,
  \(\liminf N_n(r)/n^D=0\) and \(Q_n(r)=o(n/\log\log n)\).

Then for some \(h,c>0\), for all sufficiently large n in the sequence,
\[
     Z_n\ne0\text{ on }d\le h,\qquad
     \sup_{0\le b\le B} D_{2n}(b) \le e^{-c n}.                               \tag{1}
\]
By III in four dimensions and XV §4 in five, this supplies a common positive log transfer gap in thermodynamic vacuum limits. The same tests apply in both controls. Thus the 4D U(1) obstruction at 8 rules out each of these alternatives for \(B\ge8\). In particular on every dyadic sequence at least one **fixed positive distance** collar in (A) has a positive limsup of \(M_n(E(r))/n\).

## 2. Common estimate

Write \(F_n=P'_n-P'_{2n}\), let \(\mathcal P_n\) be its poles in \(E(r)\), and \(R=B+2r\). By the proof in XV,
\[
 \sup_{r/4\le d(z)\le5r/4}
 \left|F_n(z)\prod_{\zeta\in\mathcal P_n}\frac{z-\zeta}{2R}\right|
                     \le \exp(-2\gamma n)                                     \tag{2}
\]
for all large n, where one may take \(J=\lceil64(B/r+6)\rceil,\ \gamma=2^{-J}\). Indeed take steps \(r/64\) from zero along the left spoke and then along the level curve, of total length \(\le B+(1+\pi)5r/4\). The radius \(r/16\) discs have a further \(r/16\) buffer for all outside poles. The spoke with this double buffer is inside the elementary zero-free disc of XV, since \(11r/8<1/342\). Replace \(16R/r\) in the prefactor by \(32R/r\). The initial gain \(4^{-(4n-1)}\) gives (2) after absorbing this logarithmic prefactor.

On \(d=s\) it costs at most
\[
        L_n(s)=\sum_{\zeta\in\mathcal P_n}\log\frac{2R}{|s-d(\zeta)|}             \tag{3}
\]
in the exponent to remove all factors. If \(L_n(s)\le\gamma n\) and the contour avoids all zeros, the argument principle gives
\[
                              N_{2n}(s)=2^D N_n(s).                             \tag{4}
\]
Indeed the normalized difference is exponentially small, uniformly over such contours, whereas its lattice spacing is at least \((2n)^{-D}\). The same sufficiently large n works for all contours, even ones chosen in arbitrarily short radial intervals. The average cost per pole on length w is at most \(1+\log(4R/w)\).

## 3. Uniform iteration on nested annuli

For (A), fix r and work inside \(E(r)\). Write
\[
  l_j=r(1/2-2^{-j}/4),\quad u_j=r(1+2^{-j}/4),\quad
  S_j=\{l_j\le d\le u_j\},\quad \lambda=2^{1-D}.
\]
For **all** dyadic n beyond one threshold, \(M_n(S_0)\le C n\) and \(Q_n(r)\le\epsilon n\), where \(\epsilon>0\) can be taken arbitrarily small after fixing C. We prove inductively with the **same threshold**
\[
                         M_n(S_j)\le C n\lambda^j .                            \tag{5}
\]
Assume this through j. Choose \(s_-\) in the middle third of \([l_j,l_{j+1}]\) and \(s_+\) in the middle third of \([u_{j+1},u_j]\). For either choice the average cost (3) is at most
\[
 n\left\{\epsilon(1+\log(96R/r))+
                   (\log2)\sum_{i\ge0}\min(\epsilon,3C\lambda^i)\right\}.         \tag{6}
\]
In fact poles outside \(S_0\) are at radial distance at least \(r/24\). For poles in \(S_i\setminus S_{i+1},\ i<j\), it is at least \(r\,2^{-i}/48\). For poles in \(S_j\) use the average on length \(r\,2^{-j}/24\). Beyond the common base cost this charges at most \(\log 2\) once for each successive \(S_i,\ 0\le i<j\), containing a pole. There are at most \(\min(\epsilon n,M_n(S_i)+M_{2n}(S_i))\) such poles at i. This proves (6).

The bracket tends to zero by dominated convergence. Take it below \(\gamma\). Choose both contours avoiding all zeros with costs below \(\gamma n\). Subtract (4) at the two contours. The annulus between them contains \(S_{j+1}\) and is contained in \(S_j\), so
\[
 M_n(S_{j+1})\le 2^{-D} M_{2n}(S_j)\le C n\lambda^{j+1}.
\]
This proves (5). Sending j to infinity forces zero-free closed collars \(r/2\le d\le r\) for every sufficiently large n. Equation (4) at a good contour now holds at every radius in that closed collar.

For each fixed \(r_i=r_0\,2^{-i}\), \(N_n(r_i)/n^D\) therefore eventually has a constant value \(v_i\) on the dyadic sequence. For two adjacent fixed radii the values agree by the empty intervening collar. By the strip estimate XV (3), \(0\le v_i\le 4A r_i/\pi\). Hence **every** value is zero. This argument uses no simultaneous uniform threshold as \(i\to\infty\). For (B) apply the same induction to \(S_j=\{d\le u_j\}\), needing only the outer contour. Then \(N_n(r)=0\) directly.

## 4. One collar with a subextensive count in the interior

For (C) start at any sufficiently large n. Write \(n_j=2^j n\) and choose increasing radii
\[
 t_j=r\left(1-\frac1{2(j+1)}\right).
\]
At step j on \([t_j,t_{j+1}]\) the average cost per pole is at most
\(1+\log(8R/r)+2\log(j+2)\).
Uniformly over j this is \(O_r(1+\log\log n_j)\), with B fixed. Thus choose one good contour at each step with (4), giving
\[
        \frac{N_n(r/2)}{n^D}\le
                   \frac{N_{n_j}(t_j)}{n_j^D}\le\frac{N_{n_j}(r)}{n_j^D}.
\]
The liminf on the right vanishes. Equivalently, the per-step pole hypothesis here can be replaced by existence of positive widths \(w_j\) with sum at most \(r/2\) and \(Q_{n_j}(r)(1+\log(4R/w_j))<\gamma n_j\) at each step starting from each sufficiently large n.

Finally in all cases the two partition functions are zero-free on one common fixed smaller tube. Apply (2) there with a still smaller r and no factors, then the maximum principle, integration from zero and \(D_{2n}\le 2^{D-1}n^D(P_n-P_{2n})\). This proves (1).

The exact checks below cover the nested distances, costs, count ratios and one conservative budget for a single r with \(M_n(E(r))\le n\). They do not evaluate the Wilson zero counts.
