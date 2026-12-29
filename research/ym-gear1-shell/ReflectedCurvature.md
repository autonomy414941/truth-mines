# The square-root test XXXVIII. A sharp reflected curvature price and a positive square at the full four-cube cap

XXXVII bounded the internal force. We can retain a full, nonnegative first-difference square **at the same constant**. Replacing the uniform wedge projection of IV by a reflected one has an explicit cost for nonconstant weights. The curvature estimate is unconditional on the cap. The comparison of the remaining kinetic and weight terms is a separate issue.

## 1. Price on an elementary three-cube

Use \(f_i,g_i,F,b,v,s,w,c,r,O,d,m\) of XXXVII and its assumptions. All norms and inner products include the eight-vertex mean. Let \(P_i=(1+S_i)/2,\ N_i=1-P_i,\ B=\|b\|^2,\ n=\sum_i\|N_i b\|^2,\ {\cal R}=2r-B\). In particular \(P_i g_i=g_i\). Here a nonnegative p may be chosen separately for each three-cube, subject to
\[
               s(1+d/(2v))\le 2p\sqrt{1-p^2},\quad 0\le p\le1/2,\quad
       \gamma=p/(1-p),\quad \lambda=1/[2(1+p)] .
\]
One can always take the global half-chord cap of XXXVII. At \(v=0\) any such p in the specified interval works, with zero on both sides below. Define
\[
 J_i=g_i-\lambda P_i b,\qquad e=b-4pF,\quad
 {\cal N}(e)=\|e\|^2+\sum_i\|N_i e\|^2.
\]
Then
\[
 \boxed{\begin{split}
 {\cal Y}_\lambda
    &={\cal R}+(1-2\lambda+3\lambda^2)B-\lambda^2 n\\
    &=24c+\sum_i\|J_i\|^2\\
    &=\frac{2r+8p^2w}{(1+p)^2}-\lambda^2{\cal N}(e)
       \ \le\ 8\gamma v-\lambda^2{\cal N}(e).
 \end{split}}                                                                 \tag{1}
\]
All the equalities in (1) are algebraic and hold also without the cap constraint. The last inequality is sharp for every \(0<p\le1/3\) simultaneously on the eight facets of a four-cube. In particular at small p the price starts with \(3B/4-n/4\) in addition to the commutator. On a first reflection harmonic with \(n=B\), this part at \(\lambda=1/2\) is \(B/2\), compared with the old \(2B/3\). We do not assume \(n=B\) for a Wilson field.

For the second line, expand using \(2r=24c+O,\ \sum\langle g_i,P_i b\rangle=B,\ \sum\|P_i b\|^2=3B-n\). For the third, \(N_i F=N_i f_i=f_i-g_i/2\) gives
\[
 \sum\langle N_i F,N_i b\rangle=r-B/2,\qquad
 \sum\|N_i F\|^2=v-O/4=w-r/2 .
\]
Consequently
\[
 {\cal N}(e)= n+(1+4p)B-(16p+8p^2)r+32p^2w .
\]
For the final estimate apply (6)–(8) of XXXVII, which use just the stated lower bound on \(2p\sqrt{1-p^2}\) after the d estimate. We have
\[
 c\le \gamma v/3,\quad w\le w_0=v(1+2\gamma),\quad
 r\le\sqrt{w_0/3}\,[2v(1+\gamma)+d]\le 4p w_0 .
\]
Insert these bounds to get \(8\gamma v\). On the family in XXXVII §5 one has \(24c=8\gamma v\), so both squares in (1) vanish. This proves sharpness without solving any normal equations. Thus a central cube can make its transverse cost **zero** after this subtraction, while the neighboring force constraints are still active.

The full deficit can be recorded exactly. With \(J=(J_i)\),
\[
  8\gamma v-24c
       =\|J\|^2+\lambda^2{\cal N}(e)
          +\frac{2(4p w_0-r)+8p^2(w_0-w)}{(1+p)^2}.
\]
Also
\[
 (1+p)J_i=g_i-2p(F-f_i)-P_i e/2,\qquad
 \sum_i J_i=\lambda(\sum_i N_i-1)e .                                          \tag{2}
\]
Use \(P_i F=F-f_i+g_i/2\) for the first identity, then sum. In particular \(\|\sum_i J_i\|^2\le\lambda^2{\cal N}(e)\) by \((t-1)^2\le 1+t\) on the spectrum \(0\le t\le3\) of \(\sum_i N_i\). All these facts use the shifted and the unshifted face together.

## 2. Exact weighted identity

Use IV's corner integral (site sum and mean over 16 signs, equally four-cube sum and mean over 16 vertices). On a three-cube we used the exterior scalar F of §1, whereas the letter \(F_i\) in this section denotes a sign flip. Set
\[
 V_{ij}=\sigma_i\sigma_j\operatorname{Im}P_{ij},\quad
 G_i=\sigma_i(S_i-F_i)V,\quad {\cal H}G=(WG,KG)
    =(\sum_i dx_i\wedge G_i,\sum_i\iota_i G_i),\quad
 P_0=1-{\cal H}^*{\cal H}/3 .
\]
For \(i,j,k\) cyclic on an increasing triple, \(g_i=G_{i,jk}\) and \(b=(WG)_{ijk}\). Assemble a jet Z with entries \(Z_{i,jk}=\lambda P_i b\) there, including two-form antisymmetry. Its in-plane entries are zero. Thus \(J=G-Z\) agrees with §1 in the transverse slots, and \(KJ=KG\). All three-cube choices of p are constant on their eight corners. If \(h\) is a three-cube number write \(h_C=\frac12\sum_{\Gamma\subset C}h_\Gamma\). The factor accounts for the 16- versus eight-vertex means. Parameters on the two copies of a shared three-cube can even differ if specified by incidence.

Take positive four-cube weights \(\eta\) bounded above and bounded away from zero. Put
\[
     A_i=\sigma_i(\eta-F_i\eta)V,\qquad
     {\cal L}_\eta=-2\int A\cdot G-\tfrac32\int |A|^2/\eta .
\]
This is exactly the facet expression (2) in IV with both the transverse correction and the directed second moments left in. Then off shell
\[
\boxed{\begin{split}
 \sum_C\eta_C({\cal Y}_\lambda)_C+\tfrac23\int\eta |KG|^2
    ={}& {\cal L}_\eta+\int\eta|P_0(J+3 A/(2\eta))|^2\\
       &+\tfrac13\int\eta|WJ|^2+3\int P_0 A\cdot Z .
\end{split}}                                                                 \tag{3}
\]
Indeed IV before completion gives
\(\sum_C\eta_C{\cal R}_C=\int\eta(|G|^2-|{\cal H}G|^2)+ A\cdot G-{\cal H}A\cdot{\cal H}G\),
using \(2r-B=\sum_i\langle f_i,(1-S_i)b\rangle\). By (1), adding the difference from \({\cal R}\) to \({\cal Y}_\lambda\) replaces \(|G|^2-|{\cal H}G|^2\) by \(|J|^2-|KG|^2\) in this integral. Expand the right of (3) using \(|{\cal H}A|^2=|A|^2,\ KZ=0\) to verify the identity. This also proves it at finite action on the full lattice. All jets and weight products used here are square summable under the stated bounds. Singular limits can be taken on the combinations controlled by the identity.

There is an immediate cap estimate with common p,
\[
       ({\cal Y}_\lambda)_C+
              \lambda^2({\cal N}(e))_C\ \le\ 16\gamma u_C^2,                    \tag{4}
\]
since \(\sum_{\Gamma\subset C} v_\Gamma=4u_C^2\). Alternatively use (1) separately with the smallest allowed p on each facet. For instance (3) on the full stationary lattice gives
\[
 {\cal L}_\eta+\int\eta |P_0(J+3 A/(2\eta))|^2+
      \tfrac13\int\eta|WJ|^2+3\int P_0 A\cdot Z
       +\sum_C\eta_C(\lambda^2{\cal N}(e))_C
       \ \le\ \sum_C\eta_C (8\gamma v)_C .                                   \tag{5}
\]
This form has the full wedge defect, including the part beyond the reference in XXXII. However the scalar upper on the right is a **facet** moment. In particular (4) is a quadratic upper with a global coefficient. It cannot be used as a pointwise cubic upper with \(p\) replaced by a function of \(u_C\) alone. Likewise the signed last integral from (3) vanishes at constant weight but is still present for reciprocal weights. The estimate to compare (5) to the square-root energy at small action is open.

Run refprice.py with NumPy and biform.py from Half mesh III. It verifies (1)–(3) as identities on 30 off-shell periodic fields with independently varying p per three-cube incidence, also outside the small-field regime. For the sharp examples use sharpforce.py of XXXVII.
