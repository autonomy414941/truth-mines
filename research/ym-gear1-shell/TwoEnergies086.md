# The square-root test LXIX. An unconditional stationary exclusion through chord .086 using two energies

On the full unit lattice \(\mathbb Z^4\) take SU(2) links solving the Wilson equations at every link. Write Re for half trace. Then
\[
 \boxed{\quad S_{\rm def}=\sum_p(1-\operatorname{Re}P_p)\le12\pi^2/11,\qquad
          \sup_p |1-P_p|\le .086
           \quad\Longrightarrow\quad P_p=1\ \text{for all }p.\quad}              \tag{1}
\]
This extends the .082 result of LXVI. There is no chirality or topology assumption. The two new ingredients are a weighted edge energy used **once** in each direction and a constraint coming from the actual shared faces which persists through refinement. The proof uses the site and neighbor equations. It does not use independent absorption on elementary cubes. This leaves larger chords open, it does not apply on tori and it gives no thermal gap by itself.

## 1. What stationarity would require

Let \(m=.086,\ M=\sqrt6\,m,\ C=8/\sqrt6\). Use
\[
 H_x=U_x^2=\tfrac14\sum_{p\ni x}|1-P_p|^2,\qquad
 0\le H_x\le M^2,\qquad \sum H_x=2S_{\rm def}.
\]
With \(J=\sum H^{3/2},\ Q=\sum H^2,\ R=\sum H^{5/2}\), write
\[
 I=\sum_{\{x,y\}}\frac{(H_x-H_y)^2}{2(H_x+H_y)},\qquad
 I_U=\sum_{\{x,y\}}\frac{(H_x-H_y)^2}{2(U_x+U_y)}.
\]
All lattice edges are unoriented and counted once, with \(0/0=0\). The argument of LXV §§2–4 gives \(D\ge I/.7409\) for the total Jacobi and in-plane energy D. Use \(q=3/4,\ \rho=.998,\ e=.095,\ (a_0,a_1)=10^{-10}(1704317963,2420848558)\) in that argument, and use m here for the cross product and the real-part estimate. The replacement Gram matrices and the price comparison are in edge86.py.

Take \(c=.257\) in LXVIII. Its proof, retaining the unspent part of the \(\sqrt H(H-E)\) term in LXVII (1), gives
\[
 I/.7409+2.244 c I_U\le C J+[\tfrac23+cC(1+.604m)]Q-(3.3-2c)R/24 .              \tag{2}
\]
Indeed \(H-E\ge H^2/24\), and the cost in the last paragraph of LXVIII §4 is at most \(2c\sum U(H-E)\).

Set \(t=.0015,\ z=.34,\ A_0=1+tz^2,\ \mu=3/8,\ V=\mu/.19122\). Use the tangent \(R\ge 2zM Q-z^2 M^2 J\) and the comparisons
\[
 \begin{split}
 (3.3-2c)M^2&\ge24 C t,\qquad
          1/.7409> C A_0 M V,\qquad 2.244c\ge C A_0 V\cdot .09,\\
 M[(2/3)/C+c(1+.604m)]-2zt&< .0991 A_0 .
 \end{split}
\]
In particular first replace the coefficient of \(-R\) by \(Ct/M^2\), before using the tangent. Any nonflat configuration would have \(I>0\) by summability, so (2) requires
\[
                J+.0991 Q/M> MV (I+.09 I_U/M).                                 \tag{3}
\]

## 2. The scalar inequality

Now replace H by \(H/M^2\), keeping the letters for the functionals. We prove the reverse weak inequality
\[
                   J+.0991 Q\le V(I+.09 I_U).                                  \tag{4}
\]
On the initial mesh \(0\le H\le1\) and \(|H_x-H_y|\le 3/4\) because six of the 24 incident plaquettes are identical at the two ends, leaving at most 18 unshared at either end. Work with finite support first. Truncation to sufficiently large boxes preserves this edge constraint since the values at boundary sites tend uniformly to zero. Both costs are bounded by the sum of the two endpoints on this domain, so limits by dominated convergence suffice.

Use the line refinement of LXVI §2 with the same notation and eight-fold binomial mask. Within a mesh level the steps on all other axes are convex averages of translated data. They preserve the bound on differences in the axis to be refined. After one refinement along an axis, two neighboring rows in that axis have weights
\[
  (1,28,70,28,1)/128,\qquad(8,56,56,8,0)/128
\]
up to shifts, reversals and interchange. The positive part of their difference has mass \(35/128\). Thus the new bound is \(35/128\). Also the midpoint stage halves the largest difference, and six subsequent averages do not increase it. Accordingly we can use \(35/256\) at all levels from the third on.

On each line replace LXVI (6) by
\[
 \lambda\sum({\cal A}+\tfrac43\widehat o\,(B-A)^2)
      \le I+v I_U-2 I'+B_0\lambda^2 Q .                                       \tag{5}
\]
Here \(\lambda=\mu h^2/V\) for spacing h in that direction, v is .09 on the first level and zero subsequently. In this line formula the functionals use only the line and its edges. The spectral tangent and the relation \(\widehat o=o-3(o+1/8)T_0'(r)/(4\mu)\) are unchanged. Start now at \(c_0=.0991\) and again take \(c_1=c_0+\mu\lambda(B_0+W_0)\) with \(W_0=(o+1/8)(rT_0'(r)-T_0(r))/(\mu l)\), using the new coefficient for the next direction. Each row has \(c_1\le o\), including all uses of the tail row with \(0<\lambda\le l\).

| row | l | o | r | \(B_0\) | upper bound after use |
|---:|---:|---:|---:|---:|---:|
|1|.19122|.128929|.339|.379967|.12854934|
|2|.19122|.162455|.3496|.430588|.16207491|
|3|.19122|.201073|.3617|.493736|.20069219|
|4|.19122|.246224|.376|.574615|.24584308|
|5|.047805|.260858|.0952|.801210|.26047688|
|6|.047805|.276068|.0964|.832335|.27568642|
|7|.047805|.291890|.0976|.865419|.29150791|
|8|.047805|.308363|.0989|.900584|.30798045|
|9|.01195125|.331|0|.962|.33097465 in the limit|

It follows from LXVI (5) as there that
\[
       \frac{\lambda}{\mu}\big[J+c_0Q-(J'+c_1Q')/2\big]\le I+v I_U-2I' .
\]
On the first level carry the additional energy .09 times \(I_U\) only in directions yet to be refined. It cannot increase under averaging in the other directions, since the square of a difference divided by a positive concave function of the endpoints is jointly convex. After the first four steps there is no additional energy. With cell volumes and inverse squared spacings the resulting functional is nondecreasing, exactly as in LXVI §3. The limit superior is bounded by
\[
       \int_{\mathbb R^4}(u^3+.332u^4)-V\int_{\mathbb R^4}|\nabla u|^2
\]
using the spline argument in LXIV §2. Here \(0\le u\le1,\ \int u^2\le24\pi^2/(11 M^2)\). Run capode.cpp of LXII at 332 89010. Its continuum coefficient is at most .089010, and \(.089010\sqrt{24\pi^2/11}<MV\). This proves (4) and contradicts (3).

## 3. Exact checks

To verify (5) subtract
\[
             \frac{v(B-A)^2}{2l(\sqrt A+\sqrt B)}
\]
on the left of the first inequality in LXVI (8). This is used only at \(\lambda=l\) when v is nonzero. With \(B=u^2,\ \sqrt A=uX/Y\) as there, the subtracted term divided by \(u^3\) is \(v(Y-X)^2(Y+X)/(2lY^3)\). After clearing denominators, do the same two substitutions for each sign as in LXVI §4. The additional polynomial constraint in each chart is
\[
               (Y^2-X^2)u^2-\mathrm{cap}\,Y^2\le0,
      \qquad\mathrm{cap}=3/4,\ 35/128,\ 35/256
\]
in the three groups of rows, respectively. The exact subdivision accepts a box if the target polynomial has all nonnegative Bernstein coefficients or the constraint polynomial has all strictly positive coefficients. Both tests use the same subbox. The site test in LXVI (8) is unchanged, with new coefficients in cascade86.py and both endpoint checks for the last row. The scalar comparison and row sums are checked using rationals.

Run python3 edge86.py, then python3 cascade86.py beside bernscore.py. The latter passes 96 charts on 6293 terminal boxes. Compile capode.cpp with g++ -O3 -std=c++17 and run with the above two arguments. Its interval calculation passes 12135 boxes including parents, 2048658 steps and maximum depth 32. The weighted identities used in (2) have their own checks in LXVII and LXVIII.
