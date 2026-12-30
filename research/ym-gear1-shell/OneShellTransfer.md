# The square-root test XL. Exact transfer of the signed pairing and a positive-part criterion with one-shell weights

This removes the signed weight pairing of XXXVIII from the outstanding derivative estimate by choosing weights in a specified interval. The transfer uses only the two sides of a shared facet. A sign-averaged commutator bound alone would not justify this. We use the full Wilson plaquettes without assuming a small wedge error, and allow a separately optimized parameter for each three-cube.

## 1. An adaptive choice even below the nominal cap

Use XXXVII–XXXIX. Each four-cube C has its 16-corner probability mean \(\langle\cdot\rangle_C\). For quantities on oriented three-dimensional facets use the eight-vertex mean and the convention \((a)_C=\frac12\sum_{\Gamma\subset C}a_\Gamma\). At a three-cube retain lowercase \(b,F,g_i,f_i,r,w\) from XXXVII. The letter F without index here is \(\sum f_i\). A sign flip is denoted by \(F_i\). For \(p\in[0,1/2]\), write
\[
       \lambda=\frac{1}{2(1+p)},\qquad
       H_\Gamma(p)=\frac{2r+8p^2w}{(1+p)^2}.
\]
Recall \(H_\Gamma(p)={\cal Y}_\lambda+\lambda^2{\cal N}(b-4pF)\), an identity independent of the cap. In fact
\[
    b=2(1-\sum_i N_i)F,\qquad
    \widehat p=\begin{cases}(r)_+/(4w)&w>0,\\0&w=0\end{cases}
\]
minimizes H in this interval. Indeed \(N_i F=N_i f_i=f_i-g_i/2\) gives the first equality and \(r\le2w\). The derivative of H is \(4(4pw-r)/(1+p)^3\). At a positive minimum parameter the vector \(b-4\widehat pF\) is orthogonal to F. The estimate of XXXVIII applies to this minimum by comparison with the allowed choice in XXXIX §4, even when the minimum itself lies below the sufficient lower bound for p there.

Use either of these choices in each occurrence. Assume nonnegative real parts, sine cap .3195, and let
\[
 H_C=(H_\Gamma)_C,\quad T_C=16\gamma(u_C/\sqrt6)u_C^2,\quad
       \gamma(t)=p(t)/(1-p(t)),\quad p(t)=\sqrt{(1-\sqrt{1-t^2})/2}.
\]
Here T is a target and does not denote a determinant. By XXXIX §4,
\[
                         H_C\le 2.49\,T_C .                                   \tag{1}
\]
Indeed \(v_\Gamma\le2u_C^2\) and \(2(1.027)(1.209104)<2.49\). Use the actual H, possibly negative, in the construction below.

## 2. The charge of one shared facet

Use the jet notation \(V,G,A,Z,J=G-Z,P_0\) of XXXVIII §2, in particular \(A_i=\sigma_i(\eta-F_i\eta)V\). At a corner of C and direction i let \(D(i)\) be the cube across the incident facet perpendicular to i. On each cyclic triple \(i,j,k\) put
\[
 a=V_{jk},\quad a'=V_{ki},\quad c=V_{ij},\quad
 D_{ij}=2\sigma_i\sigma_j\,a\cdot(1-{\rm Ad}(P_{ij})^{-1})a' .
\]
Here \(P_{ij}\) is the plaquette along the two signed directions and the prime is only a name for the second incident face. Use the same \(D_{ij}\) in either order of the pair of axes. For each of the eight neighbors D of C define
\[
 Q_{CD}=\left\langle
    \sum_{\text{triples, cyclic } i,j,k}
      \frac{\lambda_\Gamma}{2}
           ({\bf1}_{D(i)=D}+{\bf1}_{D(j)=D})D_{ij}
                          \right\rangle_C .                                   \tag{2}
\]
The facet \(\Gamma\) here has axes i,j,k and contains the corner. Every Q uses only C. No equality of \(Q_{CD},Q_{DC}\) is assumed. The two facts needed are
\[
 \boxed{\quad 3\langle P_0 A\cdot Z\rangle_C
       =\sum_{D\sim C}(\eta_C-\eta_D)Q_{CD},\qquad
       \sum_D|Q_{CD}|\le (4/\sqrt6)u_C^3\le T_C/2.\quad}                        \tag{3}
\]

For the identity let \(A_i^o=-\delta_i f_i\) on the transverse triple with \(\delta_i=\eta_C-\eta_{D(i)}\). The sign \(\sigma_i\) has been included. For \(j\ne i\) in this triple the reflected link \(S_j\) fixes \(A_i^o\), since it fixes both \(f_i\) and the scalar \(\delta_i\). Now \(Z_i=\lambda P_i b\), with \(P_i=(1+S_i)/2\). Integrating at fixed \(\Gamma\) gives
\[
  \sum_i\langle A_i^o,3Z_i-\sum_j Z_j\rangle
       =2\lambda\sum_i\langle \delta_i f_i,N_i b\rangle .
\]
This is the desired pairing, as \(K Z=0\). By the two-path commutator formula of XXVIII, the j contribution to \(2 f_i\cdot N_i b\) is the reflection in j of \(D_{ij}/2\). The weight \(\delta_i\) survives this reflection unchanged. Equivalently, label the three cyclic components by \(V_i=V_{jk}\), \(V_j=V_{ki}\), \(V_k=V_{ij}\). Then
\(N_i b=-\frac12\sum_{\ell\ne i}\sigma_\ell[S_i,S_\ell]V_\ell\)
since \(S_i V_\ell=V_\ell\) for \(\ell\ne i\). The two terms use opposite orders of the pair of axes in the commutator. This proves (2)–(3).

For the bound, the norm of the adjoint rotation minus identity is \(2|c|\), hence \(|D_{ij}|\le4|a||a'||c|\). Each pair is charged with total coefficient \(\lambda_\Gamma\le1/2\). Apply the incidence cubic of IV (3) to the 24 face magnitudes. It gives \(6(2/(3\sqrt6))u_C^3\) as claimed. Finally \(2\gamma(t)\ge t\).

## 3. A whole interval of permissible weights

Define \(Q_C^\pm=\sum_D(\pm Q_{CD})_+\) and
\[
 B_C=H_C-\sum_D Q_{CD},\qquad M_C=\max_{D=C\ {\rm or}\ D\sim C}u_D .
\]
Use the scalar
\[
 \rho_C=\begin{cases}
   \min(1,(T_C-Q_C^+)/B_C)& B_C>0,\\
   1 & B_C\le0 .
 \end{cases}
\]
In particular \(\rho_C=1\) if the cube is zero. Then
\[
 \rho_C\ge 1/4,\qquad
 h_C(\epsilon)=\min\left(\frac1{M_C+\epsilon},
                         \frac{\rho_C}{u_C+\epsilon}\right).
\]
Indeed for nonzero C let \(a=Q_C^+/T_C\le1/2\). The denominator in the ratio is at most \(T_C(2.99-2a)\) by (1),(3). Thus the ratio is at least \((1-a)/(2.99-2a)>1/4\).

For **every** choice \(0\le\eta_C\le h_C(\epsilon)\), independently on all cubes, one has
\[
       B_C\eta_C+\sum_D Q_{CD}\eta_D
                \le \frac{T_C}{u_C+\epsilon}.                                \tag{4}
\]
The neighbors have \(\eta_D\le1/(u_C+\epsilon)\). The positive outgoing terms cost at most \(Q_C^+/(u_C+\epsilon)\), and the own term is at most \((T_C-Q_C^+)/(u_C+\epsilon)\). This proves the assertion, even if some weights vanish. For example one can impose a bounded ratio on adjacent positive weights by replacing h with \(\inf_D a^{\mathrm{dist}(C,D)} h_D\) at any \(a>1\). This option is unnecessary for the next result.

## 4. A kinetic version with no weight differences

Let \(K\) denote contraction and W wedge as in XXXVIII. At the corner used above define the real scalar for direction i
\[
 \psi_i=\sigma_i V\cdot (3P_0 J-2G)_i,\quad
 \operatorname{div}\psi(C)=\left\langle\sum_i(\psi_i-F_i\psi_i)\right\rangle_C.
\]
The sign flip acts on the whole scalar including \(\sigma_i\). Define
\[
 X_C=
   \langle |J|^2-|KG|^2\rangle_C+
   (\lambda^2{\cal N}(e))_C+\operatorname{div}\psi(C),\qquad e=b-4p F .
\]
Exactly, with no field equation,
\[
              X_C=B_C+\sum_{D\sim C}Q_{DC}.                                   \tag{5}
\]
Indeed expand XXXVIII (3) and add the reserve from (1) there. The squared A terms cancel. The linear term apart from the transferred one is \(A\cdot(3P_0 J-2G)\), which gives the displayed divergence by sign change. Use \(KJ=KG\) to combine the two force squares and apply (3) above. Varying the finitely many weights gives (5) coefficient by coefficient, first on a torus, hence locally on the whole lattice.

Define \(h_C=h_C(0)\) when \(M_C>0\) using \(1/0=+\infty\) in the second entry if needed, and set \(h_C=0\) when \(M_C=0\), where \(X_C=0\). Taking \(\eta_C=h_C(\epsilon){\bf1}_{X_C>0}\) and summing (4) gives by (5) and monotone convergence
\[
                   \sum_C h_C(X_C)_+
              \le \sum_{C:u_C>0}16\gamma(u_C/\sqrt6)u_C .                     \tag{6}
\]
For fixed \(\epsilon>0\) all sums are absolutely convergent at finite action. For example the local jets have square-summable entries, and the charge bound in (3) is summable. There is no need to assign separate singular limits to the completed squares.

By XXXIX, on the full stationary lattice a solution with \(R=\sum_Cu_C^2>0,\ S_{\rm def}\le12\pi^2/11\) would therefore require
\[
 \boxed{\quad
  2 E(\sqrt u)-
       \sum_C h_C\left[
         \langle |J|^2\rangle_C+(\lambda^2{\cal N}(e))_C+
                                  \operatorname{div}\psi(C)\right]_+
                     > 2(4/\sqrt6)(.01645)R .\quad}                           \tag{7}
\]
Here all neighboring link equations must hold to remove the force. The right sign of an exclusion proof is an **upper** bound by the opposite weak inequality. Equation (7) charges the actual wedge defect, removes the signed weight pairing, and puts the divergence inside a positive part. It does not establish the upper bound. The total divergence cancels without weights, but dropping it inside this expression is unjustified. In particular (5) cannot substitute for a new use of stationarity. In terms of plaquette data the expression uses the central cube and the adjacent cubes, since \(G\) on a shared side occurs in the contraction using that side's faces and the other terms in \(P_0\) there are internal or use the force. One can use (5) directly for its locality off shell.

Run fluxshift.py with biform.py and NumPy. The test checks (2) against the reflected expression for each of the eight sides independently, then the full divergence against (5) and the transferred bound on the small fields. It includes arbitrary parameters outside the cap for the identities. No sampling claim about global solutions is used.
