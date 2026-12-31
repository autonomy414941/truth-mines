# Smith factors under a change of all the roots

The following local matrix theorem supplies the exact thresholds. It allows distinct displaced roots and more general polynomials. It also identifies which elementary divisor absorbs the value at the trivial character. We give a self-contained proof.

Fix a prime \(p\) and put
\[
 \phi_0=T,\quad \phi_j=\Phi_{p^j}(1+T),\quad
 e_0=1,\quad e_j=p^{j-1}(p-1)\quad(j>0).
\]
Here \(\Phi\) denotes the cyclotomic polynomial. For a finite set \(B\) of nonnegative indices put \(R_B=\mathbf Z_p[T]/\prod_{b\in B}\phi_b\), \(d_B=\sum_{b\in B}e_b\). The empty ring in these formulas is the zero module. Use
\[
   Q(T)=T^m+\sum_{i<m} a_i T^i,\qquad m\ge1,\qquad E=v_p(Q(0))
\]
over \(\mathbf Z_p\), with \(v_p(0)=+\infty\). Suppose for every \(i<m\)
\[
                  e_* v_p(a_i)>m-i,\qquad
        e_*=\min\{e_b:b\in B,\ b>0\},                               \tag{1}
\]
if \(B\) has a positive index. In particular this includes any product of linear factors with roots in \(p\mathbf Z_p\) for odd \(p\).

**Smith theorem.** Write \(B_+=B\setminus\{0\}\) and \(k=|B_+|\). Up to independent integral invertible row and column operations the matrix of multiplication by \(Q\) on \(R_B\) is
\[
 \begin{cases}
     T^m\text{ on }R_{B_+} & 0\notin B,\\
     (T^{m-1}\text{ on }R_{B_+})\ \oplus\ (p^{k+E}) & 0\in B,
 \end{cases}                                                       \tag{2}
\]
where the last entry is zero if \(E=\infty\). In particular the Smith data on nontrivial characters are unchanged by all perturbations satisfying (1), even when their roots have collisions. This is an equivalence over the discrete valuation ring, with no assertion that the multipliers generate the same group-ring ideal.

## Length recurrence

Use lengths over \(\mathbf Z_p\) and put \(L_B(D)=\ell(R_B/(p^D,Q))\). The values are zero for \(D=0\) or \(B=\varnothing\), and \(L_{\{0\}}(D)=\min(E,D)\). For \(h=\max B>0,\ B'=B\setminus\{h\},\ d'=d_{B'}\) we claim
\[
 L_B(D)=\min\{D d_B,\ m+L_{B'}(D-1)\}
       =\min\{m,D e_h+d'\}+L_{B'}(D-1)\qquad(D\ge1).                \tag{3}
\]

Here are estimates used in the proof. If \(j=\max C>0\) and \(d''=d_{C\setminus\{j\}}\), then
\[
               T^{a e_j+d''}\in p^a R_C\qquad (a\ge1).              \tag{4}
\]
For \(a=1\) this follows by reducing the defining polynomial modulo \(p\). For \(a>1\), write \(T^{e_j}=\phi_j-pU\). The second term after multiplication by \(T^{(a-1)e_j+d''}\) works by induction on \(a\). For the first term one can work in the lower ring and then multiply by \(\phi_j\). If the next largest index is \(l>0\), we have \((a-1)e_j+d''\ge a e_l+d''-e_l\), proving the assertion by induction on the number of factors. The empty ring and the quotient by \(T\) give the other cases. The same bound holds for \(T^s Q\) in place of a pure power of degree \(s+m\), for \(C\subseteq B\) with a positive index. Indeed losing \(m-i\) in degree is compensated by \(v_p(a_i)e_j\ge m-i\) in (4), and a coefficient of valuation at least \(a\) already suffices.

For \(D=1\) both formulas in (3) say \(L_B(1)=\min(m,d_B)\), immediate by reduction modulo \(p\). For \(D\ge2,\ C=B'\), if \(j=\max B'>0\) then
\[
                    D e_h\ge (D+1)e_j+d''.                         \tag{5}
\]
Indeed \(e_h\ge2e_j\) and \(d''\le p^{j-1}\le e_j\).

The exact sequence before and after reduction modulo \(p^D\) is
\[
   0\longrightarrow R_{B'}\xrightarrow{\phi_h}R_B
            \longrightarrow O_h=\mathbf Z_p[\zeta_{p^h}]\longrightarrow0 .
\]
It is exact after reduction since \(O_h\) is free over \(\mathbf Z_p\). On \(O_h\) the element \(T\) is a uniformizer and \(Q\) has uniformizer valuation \(m\) by (1). Apply multiplication by \(Q\) to the reduced sequence. The upper cokernel length is the sum of the lower cokernel length and \(\min(m,D e_h)\) minus the length of the connecting image from the kernel on \(O_h/p^D\). We compute that image explicitly. In the lower ring \(\phi_h=p\), since all lower factors divide \((1+T)^{p^{h-1}}-1\).

* Suppose \(m\le D e_h\). A generator of the kernel lifts to \(u=T^{D e_h-m}\) times a unit with \(Qu\equiv p^D\bmod\phi_h\). The connecting element is the class of \((Qu-p^D)/\phi_h\) in the lower cokernel, evaluated as \((Qu-p^D)/p\) in the lower ring. When \(B'\) has a positive index, (4)–(5) give \(Qu\in p^{D+1}R_{B'}\). For \(B'=\{0\}\), the product is zero if \(D e_h>m\), and if \(D e_h=m\), (1) gives \(E>D\). Thus the connecting image is always the ideal of \(p^{D-1}\) in the lower cokernel. After factoring it out the remaining length is \(L_{B'}(D-1)\).
* Suppose \(m>D e_h\). The generator is one. Lift \(Q/p^D\) on \(O_h\) to \(u=T^{m-D e_h}\) times a unit. The connecting class is \((Q-p^D u)/p\) in the lower ring modulo \((p^D,Q)\). Here \(Q\in p^{D+1}R_{B'}\) by (4)–(5), or by (1) at the trivial character. The image has length \((d'-(m-D e_h))_+\), by multiplication by \(T^{m-D e_h}\) modulo \(p\) in the lower ring. The total length is \(D d_B-(D e_h+d'-m)_+\), and \(L_{B'}(D-1)=(D-1)d'\).

These two computations give (3). For \(0\notin B\), iteration of (3) has no dependence on any lower coefficient. For \(0\in B\), compare the recurrence with the one on \(R_{B_+}\) for \(T^{m-1}\), allowing degree zero with length zero. At each positive step the first minimum in the additive formula for (3) is larger by one, since both of its arguments increase by one. The remaining base contribution is \(\min(E,(D-k)_+)\), giving difference \(\min(D,k+E)\) in total. The sequence of lengths for all \(D\) determines every elementary divisor, including zero entries by successive differences and units by the matrix size. This proves (2) at every prime.

The strict condition in (1) cannot simply be replaced by a weak inequality even when every positive cyclotomic component has the predicted valuation. For \(p=3,\ B=\{0,1\}\), take \(Q=T^4+3T^2+9\). At a primitive third root minus one the valuation in uniformizer units is four, since \(T^2/3\equiv-1\bmod T\) there. But modulo \((1+T)^3-1\) we have \(Q=9(T^2+T+1)\). Thus \(L_B(2)=6\) while (3) would give five.

## The exact norm calculation

For \(Q\) as in (1), let \(A_h=R_{\{0,\ldots,h\}}\), \(S_h=R_{\{1,\ldots,h\}}\) and
\[
                 N_h=\frac{(1+T)^{p^h}-1}{T}.
\]
Write \(C_D\) for the least \(c\ge0\) with \(p^c N_h\in(p^D,Q)\) in \(A_h\). The quotient map \(A_h\to S_h\) has kernel generated over \(\mathbf Z_p\) by \(N_h\) since \(TN_h=0\). The difference of the two lengths in (3) is exactly \(C_D\). The lower ranks in the two recurrences differ by one. At step \(j\) the difference of the minima is therefore one exactly when \(m\ge (D-j)e_{h-j}+p^{h-j-1}\). This gives
\[
 \boxed{\displaystyle C_D=\min(E,(D-h)_+)+
    \sum_{j=0}^{\min(h,D)-1}
      {\bf1}\{m\ge p^{h-j-1}((D-j)(p-1)+1)\}.}                      \tag{6}
\]
This computation concerns an element in the full order. Knowing only its values at the characters would not determine its order in the quotient.


## The extra case at two

For \(p=2\) and roots in \(2\mathbf Z_2\), the strict hypothesis can fail at \(\phi_1=T+2\). The following extension covers this case. In fact it suffices that \(v_2(a_i)\ge m-i\) for \(i<m\). At each step \(h\ge2\) formula (3) still holds. The estimates require only the weak coefficient bounds, and \(Q\) has valuation exactly \(m\) at the top root as \(e_h\ge2\). The remaining length computation takes place on \(S_1\) and \(A_1\).

For \(Q(0)Q(-2)\ne0\) put \(C=v_2(Q(-2))\), \(c=\min\{E,C,v_2((Q(0)-Q(-2))/2)\}\). The two lengths on \(S_1,A_1\) at precision \(d\) are
\[
             \min(d,C),\qquad \min(d,c)+\min(d,E+C-c).
\]
Indeed the matrix on \(A_1\) in \(1,T\) is lower triangular with diagonal entries \(Q(0),Q(-2)\) and lower entry \((Q(0)-Q(-2))/2\). For \(h\ge1\) the formula for \(C_D\) thus uses the summands of (6) only through \(h-j\ge2\), followed by the difference of these two lengths at \(d=(D-h+1)_+\), subtracting the smaller-ring length from the larger-ring length. This calculation concerns integral orders. No assumption on real-place cohomology at two is used.
