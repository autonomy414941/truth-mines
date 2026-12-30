# The square-root test LXVI. An unconditional stationary exclusion through chord .082 using paired Jensen losses

On the full lattice \(\mathbb Z^4\) with SU(2) Wilson links at zero force we prove
\[
  \boxed{\quad S_{\rm def}=\sum_p (1-\operatorname{Re}P_p)\le12\pi^2/11,
        \qquad \sup_p |1-P_p|\le .082
          \quad\Longrightarrow\quad P_p=1\ \text{for all }p.\quad}             \tag{1}
\]
Here Re denotes half trace. The cap is on the chord and implies positive real part. There is no topological or small chirality assumption. This extends LXIV, where the cutoff was .071. The argument does not exclude the remaining range up to the .3195 sine threshold. It does not apply on tori and it gives no Gibbs gap on its own.

The new input on the gauge side is LXV, with a cubic cancellation on each actual shared edge. This note improves the scalar estimate. After inserting a midpoint, two successive half-edges have the same difference. Keep them together through **all** the averaging steps. A convexity computation recovers the loss on each such pair. A separate spectral computation gives a further correction involving an adjustable tangent. The certificate finally uses two levels of direction-specific coefficients and then a uniform row for all smaller spacings.

## 1. The numerical separation

Use the mean of the sum of squared chords over the 16 signs at each site as H, as in LXV. Set \(m=.082,\ M=\sqrt6\,m,\ \mu=3/8,\ T=\mu/.18918\). Then
\[
      H\le M^2,\quad \sum H\le24\pi^2/11,\quad
      J=\sum H^{3/2},\quad Q=\sum H^2,\quad
      I=\sum_{\{x,y\}}\frac{(H_x-H_y)^2}{2(H_x+H_y)} .
\]
Each nearest-neighbor edge occurs once and \(0/0=0\). For a nonflat stationary field LXV gives \(J>.398194 I\). We prove for all scalar data satisfying the two bounds on H that
\[
                    J\le MT I,\qquad MT<.39816 .                              \tag{2}
\]
For the limiting continuum estimate run capode.cpp from LXII with arguments 263 and 85790. This proves
\[
 \int_{\mathbb R^4} (u^3+.263u^4)\le .08579\|u\|_2\int|\nabla u|^2
       \qquad(0\le u\le1,\ u\in H^1).
\]
The interval proof passes with 10439 parameter boxes including parents, 1735697 steps, maximum depth 30. We have \(.08579\sqrt{24\pi^2/11}<MT\).

For the rest of the proof replace H by \(H/M^2\), retaining the names of the functionals. The target becomes \(J\le TI\).

## 2. Paired losses for one directional refinement

Work first on one line. Set \(p_k(i)=2^{-k}\binom{k}{i}\), extended by zero. The refined line
\[
             Y_j=2\sum_i p_8(j-2i)H_i
\]
is obtained by inserting midpoints and then averaging adjacent entries six times, up to translation. Use primes for unweighted sums on Y. Write \(\phi_r(A,B)=(A^r+B^r)/2-((A+B)/2)^r\). Then
\[
      \psi=\phi_{3/2}-\tfrac18\phi_2
\]
is jointly convex on the unit square. Indeed put \(a=\sqrt A,\ b=\sqrt B,\ c=\sqrt{(A+B)/2}\). For a,b positive and unequal the Hessian of \(\phi_{3/2}\) is \((3/8)(\operatorname{diag}(1/a,1/b)-\mathbf 1\mathbf 1^t/(2c))\). For \(v=(1,-1)\) we have
\[
       v^t(\nabla^2\phi_{3/2})^{-1} v
          =\tfrac83(a+b+(a-b)^2/(2c-a-b))=\tfrac83(2a+2b+2c)\le16 .
\]
The removed Hessian is \(vv^t/16\), so the claim follows by continuity.

Fix a coarse edge \((A,B)\) and denote its midpoint by W. Let \(L=(A,W), R=(W,B)\) and
\[
 G=\tfrac12(\psi(L)+\psi(R))-\psi((L+R)/2).
\]
Since L and R have the same difference, the quadratic contribution is zero in G. After k of the six averaging steps, each new pair of adjacent values is a convex average of pairs of the midpoint sequence, with weights \(p_k\). Group these weights first according to the original coarse edge. For that edge the two successive weights are \(p,q\), which may include zero. Bounding \(\psi\) by convexity across the groups leaves \((p+q)\psi((p L+q R)/(p+q))\) within this group.

For clarity, sum over all translates. Weights \((p,q)\) and \((q,p)\) then have equal multiplicity. With \(z=(p-q)/(p+q)\), the symmetric mean of the two grouped \(\phi_{3/2}\)'s is
\[
   W^{3/2}\sum_{j\ge1}\binom{3/2}{2j}(s/2)^{2j}
       \sum_{h=0}^{j-1}\binom{2j}{2h} z^{2h},
        \qquad s=(B-A)/(B+A).                                                 \tag{3}
\]
This follows by expanding the endpoint and midpoint powers around W. The series converges absolutely also at \(|s|=|z|=1\). The edge with \(W=0\) gives zero. All the displayed coefficients are nonnegative. Since \(1-z^{2h}\ge1-z^2\) for \(h\ge1\), the total saving per group against Jensen applied to the half-edges separately, after that symmetrization, is at least \(4pqG/(p+q)\). The quadratic part again has no effect. For a fixed coarse edge the sum of these factors at step k is
\[
   \sum_{j=0}^{k-1}\frac{4p_k(j)p_k(j+1)}{p_k(j)+p_k(j+1)}
       =\frac{2k}{k+1}
\]
by the binomial ratios. The loss in the next averaging step uses \(k=0,\ldots,5\), giving a total coefficient \(\gamma=71/10\).

Set
\[
  {\cal A}=\frac{\phi_{3/2}(A,B)+6[\phi_{3/2}(L)+\phi_{3/2}(R)]-\gamma G}{2\mu}.
\]
The loss of a power sum on inserting midpoints with half cell length is half the sum of its \(\phi\) over the original edges. Each subsequent loss is half the sum of \(\phi\) on the current edges. Applying the preceding calculation to their indicated linear combination gives
\[
    J-J'/2\le \mu\sum {\cal A}
       -\tfrac18\left[\tfrac12\sum (B-A)^2-(Q-Q'/2)\right].                    \tag{4}
\]
Here the uncorrected bound for the quadratic loss is \(1/8+6/16=1/2\) times the coarse sum of squared differences.

## 3. Spectral tangent and the transfer rows

Let \(D=4\sin^2(\xi/2)\in[0,4]\) be the symbol of the positive line Laplacian. In the Fourier integral for \(Q'/2\) the multiplier on the coarse density squared transform is \(\cos^{16}(\xi/4)+\sin^{16}(\xi/4)\). Indeed the two preimages under frequency doubling have precisely these squared binomial multipliers. Therefore the bracket in (4) has symbol
\[
         T_0(D)=20(D/16)^2-16(D/16)^3+2(D/16)^4 .
\]
This polynomial is convex on \([0,4]\) by differentiation. Fix a row with data \(l,o,r,B_0\) in the table below. With \(d=T_0'(r)\), put
\[
  a=(o+1/8)/\mu,\quad \widehat o=o-3ad/4,\quad
  W_0=a(rd-T_0(r))/l .
\]
By (4) and tangency,
\[
 \frac{J-J'/2+o(Q-Q'/2)}{\mu}
   \le\sum({\cal A}+\tfrac43\widehat o\,(B-A)^2)+lW_0 Q.                        \tag{5}
\]
On the first eight rows take \(\lambda=l\). On the last row take \(0<\lambda\le l\) and note \(W_0=0\).

| row | l | o | r | \(B_0\) | upper bound on coefficient after use |
|---:|---:|---:|---:|---:|---:|
|1|.18918|.036633|.3066|.489834|.03590083|
|2|.18918|.078732|.3197|.571903|.07804804|
|3|.18918|.129209|.3355|.681804|.12857767|
|4|.18918|.191311|.3548|.833902|.19073765|
|5|.047295|.203785|.0897|.691753|.20321115|
|6|.047295|.216712|.0907|.716554|.21613730|
|7|.047295|.230118|.0917|.742829|.22954300|
|8|.047295|.244031|.0928|.770581|.24345572|
|9|.01182375|.263|0|.802149|.26242453 in the limit|

The certificate below proves
\[
  \lambda\sum({\cal A}+\tfrac43\widehat o\,(B-A)^2)
           \le I-2I'+B_0\lambda^2 Q.                                        \tag{6}
\]
Start at \(c_0=0\) and in each row set \(c_1=c_0+\mu\lambda(B_0+W_0)\), the starting value for the next row. The bounds in the table give \(c_1\le o\). Since \(Q-Q'/2\ge0\), (5) and (6) imply
\[
    \frac{\lambda}{\mu}[J+c_0 Q-(J'+c_1 Q')/2]\le I-2 I'.                     \tag{7}
\]
This is exactly the directional transfer of LXIV §2. At each level refine all four directions successively at \(\lambda=\mu h^2/T\), with h the spacing in the direction being refined. Starting with the third level the sum of all remaining \(\lambda\)'s is \(16l/3\) for the last row. The energies in the other directions cannot increase by convexity of the edge cost. With cell volumes and inverse squared spacings, (7) says \(J+cQ-TI\) cannot decrease.

For finitely supported initial data its limit superior is at most
\(\int(u^3+.263u^4)-T\int|\nabla u|^2\) by the centered spline convergence and lower semicontinuity argument of LXIV §2. The hypotheses there hold unchanged since the mask is identical. Here \(u^2\) is the limiting density with mass \(\sum H\le 24\pi^2/(11M^2)\) in rescaled variables, and \(0\le u\le1\). The upper bound is nonpositive by §1. Pass to summable data by truncation, using that the edge cost is dominated by half the endpoint sum. This proves (2).

## 4. Exact verification of (6)

We give the changes to the certificate of LXIV §§3–4. Keep its conditional moments of the fine dual field \(R_j=2(Y_{j+1}-Y_j)/(Y_{j+1}+Y_j)\) on nine signs, denoting the first four by \(X_0,y,z,w\). Put
\[
 d_0=X_0+z,\quad a_+=d_0+2y,\quad a_-=d_0-2y,\quad
 f=a_+[(y+w)/2+z+c a_+^2],\quad g=a_-[(y+w)/2-z+c a_-^2],
 \quad c=.06 .
\]
The right edge has \(G_0=a_+\), \(F=f\), equal to the next site's \(a_-,g\). This F includes the factor \(G_0\), so the residual square in LXIV (6) has argument \(s-G_0+F\). The site term there is
\[
 {\cal D}=7y^2+37z^2+84w^2+2yw+c(a_+^3-a_-^3)
                 +a_+f+a_-g-(f^2+g^2)/2.
\]
Thus \(I-2I'\ge\sum H_i{\cal D}_i+\sum W(s-G_0+F)^2\) by the same orthogonality proof.

The columns after \(l,o,r,B_0,c\) in paircascade.py are four five-entry blocks \(C_0,D_0,C_1,D_1\) and two positive numbers \(q_0,q_1\). Put
\[
 L(u,G_0,F)=\sum_{i=0}^4[(C_{0i}+u C_{1i})G_0^{i+1}
        +(D_{0i}+u D_{1i})G_0^i F]+[q_0+(q_1-q_0)u]F^2 .
\]
The signs of **both** \(G_0,F\) reverse on exchanging endpoints. The two inequalities checked are
\[
\begin{split}
 {\cal A}+\tfrac43\widehat o\,(B-A)^2
 &\le A^{3/2}L(\sqrt A,G_0,F)+B^{3/2}L(\sqrt B,-G_0,-F)
                          +W(s-G_0+F)^2/l ,\\
 0&\le {\cal D}-x[L(u,a_+,f)+L(u,-a_-,-g)]+B_0 x^2,\qquad x=\lambda u .
\end{split}                                                                  \tag{8}
\]
Multiplying the first by \(\lambda\le l\) and collecting the L terms at a site with \(u=\sqrt H\), the second proves (6).

For the edge use \(0\le A\le B=u^2,\ \sqrt A=u X/Y\), with
\[
 X=1-2t-t^2,\quad Y=1+2t-t^2,\quad S=1+t^2,\quad
 0\le t\le\sqrt2-1,\quad s=4t(1-t^2)/S^2 .
\]
After dividing by \(u^3\) we have
\[
 \frac{2\mu{\cal A}}{u^3}=(S/Y)^3\left[
   (7/2-\gamma/4)(X^3+Y^3)/S^3+5-3\gamma/2+
       (\gamma-6)((1+s/2)^{3/2}+(1-s/2)^{3/2})\right].
\]
For the positive last coefficient, retain even degrees through eight and majorize the remaining sum by \(4/3\) times the degree-ten term, since the next even term is at most one fourth of its predecessor. Write the two L terms divided by \(u^3\) as \(U+R F+D F^2\). With \(e=luY^2/S^2,\ p=s-G_0\), their minimum including the residual square is
\[
                  U+\frac{Dp^2-Rp-eR^2/4}{1+eD}.
\]
Multiplying the difference by \(Y^4 S^{17}(S^2Y^2+luY^4 D)\) clears the denominators. Check both signs of \(G_0\) with \(|G_0|\le 2,\ 0\le u\le1\). Enlarge the t interval for the polynomial to \([0,.414214]\), and factor out the square of the larger of \(t/.414214,|G_0|/2\) as in LXIV.

For the site at fixed x, dependence on u is affine. In the final row check \(u=x/l\) and \(u=1\); elsewhere \(u=x/l\) suffices. Eliminate the two real variables \(z,w\) by the positive definite quadratic part as in LXIV, where its bound now uses \(\max(q_0,q_1)\). The even polynomial in \(d_0\) is tested for \(|d_0|+2|y|\le2\) by the same three charts per sign of y. The program checks every exponent after factoring out the square in each chart. It performs integer Bernstein subdivision as in LIX, with a different subdivision order in one chart. All 96 charts pass on 5306 terminal boxes.

Run python3 paircascade.py beside bernscore.py. Also run edgecredit.py of LXV and compile capode.cpp of LXII by g++ -O3 -std=c++17, running the executable with the two arguments 263 85790. No search for coefficients enters these verifications.
