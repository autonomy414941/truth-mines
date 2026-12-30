# One faithful character and the finite Iwasawa correction

Continue with the action, fields, \(C_b\), \(S_h\) and \(\mathcal O_i\) of [the character comparison](characters.md). We give the degree for **one** character of conductor layer \(h\), then also treat the regular and all-character tests for a second motive, where the Iwasawa complex has a finite top submodule. Again use all \(n\ge2\) simultaneously.

Use labels A and B for the trace-zero lattices of
\[
  f_{\rm A}(X)=X^5-X-1,\qquad
  f_{\rm B}(X)=X^5+X^4+4X^3+2X^2-2X+1
\]
at 3. Their splitting groups are \(S_5\), with the same rational and residual representation type. Write \(\beta=0\) for A and \(\beta=1\) for B. As before \(a\ge1\), \(q=3^h\), \(e_i=\varphi(3^i)\). Use
\[
 J_b(t)=\#\{j\ge0:bj+v_3(j!)\le t\},\qquad b=h+1 .
\]
Allow negative arguments, with \(J_b(t)=C_b(t)=0\) there.

## The three degrees

All the following numbers are exponents of three. The minimum degrees divide all admissible degrees for their respective tests and are unique up to conjugacy of the attaining fields.

For the **faithful character** with \(h>0\), put \(e=e_h\),
\[
 w_j=(h+\tfrac12)j+v_3(j!),\qquad
 L_h(m)=\sum_{j\ge0}(m-ew_j)_+,\qquad
 J'_h(m)=\#\{j\ge0:ew_j\le m\}.
\]
Then the answer is
\[
         16 L_h(ea)+4\beta\big(J'_h(ea)-1\big).                       \tag{16}
\]
For \(h=0\) use the regular answer below. In particular, for fixed \(h>0\) the leading term is \(8 e_h a^2/(h+1)\) with error \(O_h(a\log(a+1))\). There is only one rank-four representation over \(\mathcal O_h\) in this test.

For the **regular** and **all-character** conditions respectively, at every \(h\ge0\), the answers are
\[
 \begin{split}
  &16q C_b(a)+4\beta\big(J_b(a)-1\big),\\
  &16\sum_{i=0}^{h} e_i C_b(a-h+i)
         +4\beta\left(\sum_{i=0}^{h}J_b(a-h+i)-1\right).
 \end{split}                                                        \tag{17}
\]
For B at a minimum all-character field and at its normal closure, every character lattice again has both elementary divisors \(3^a\). At even weights the regular exponents are (13). At odd weights, for **each** \(i<h\) with \(a-h+i\ge0\), increase one of the \(2e_i\) copies of \(a-h+i\) by one. Leave the other exponents unchanged. In particular the minimum regular exponent is still \((a-h)_+\).

## The integral dual at group-ring specializations

Here are details of the integral input, since it can affect each count. Use the two-term model and notation of [the exact degree theorem](../IwasawaRegulatorIndex/degree.md) for \(T=T_{\rm A}\) or \(T_{\rm B}\), with \(S\) containing the ramified primes. The full joint translation image holds on
\(N=G_{F(\mu_{3^\infty})}\), with \(F\) the relevant splitting field. In each branch let \(U=Y/Y_{\rm tor}\) inside the dual of the universal degree-one module. By [the finite term calculation](../IwasawaRegulatorIndex/finite-term.md) and [(7) there](../IwasawaRegulatorIndex/asymptotic.md), a choice of basis gives
\[
 U=\Lambda\oplus\Lambda\quad\text{except for B in odd parity, where }
                 U=\Lambda\oplus\mathfrak m,\quad
              \Lambda=\mathbf Z_3[[X]],\quad\mathfrak m=(3,X).         \tag{18}
\]
No rational rank jumps occur in the tests. Indeed the scalar top groups over the 3-integers have finite Iwasawa module, and at any extra prime the evaluation of the local relation has the form
\((Nv)^{n-1}\eta-1\ne0\) with \(\eta\) a root of unity and \(n\ge2\). This also follows from rational Shapiro and the ranks at all real cyclotomic layers.

Take \(A=S_h\) or \(\mathcal O_i\), and specialize \(1+X\) to \(u\gamma\) or \(u\zeta_i\), \(u=4^{n-\epsilon}\). These are surjections from \(\Lambda\) onto \(A\). Call the specialization \(x\) and the rank-two rational cohomology lattice \(Z_x\), the actual integral kernel in the two-term model over \(A\). The model works by the same finite-length dévissage. The lattice \(Z_x\) is saturated as a \(\mathbf Z_3\)-submodule of the specialized degree-one free module. Both choices of \(A\) have a unimodular pairing \((v,w)\mapsto l(vw)\) over \(\mathbf Z_3\). Use the coefficient of the identity in the group ring, or the coefficient of the highest basis power for the monic cyclotomic polynomial. In the latter case the matrix is unit antitriangular. Thus
\(\operatorname{Hom}_A(Z_x,A)\) is its full \(\mathbf Z_3\)-dual by composition with \(l\). In particular the free quotient over \(\mathbf Z_3\) of \(Y\otimes_\Lambda A\) surjects onto this dual by restriction, and is isomorphic to it by the rational rank over each field component.

The same free quotient maps onto the evaluation image \(U(x)\subset A^2\). This has the same rank since \(3\Lambda^2\subseteq U\). Thus it identifies canonically with \(U(x)\), compatibly with evaluation of **all** universal rows. In particular a coordinate \(\mathfrak m\) is tested in its own evaluated ideal,
\[
  \mathfrak m_{S}=(3,\gamma-1),\qquad
  \mathfrak m_i=\pi_i\mathcal O_i,\qquad
  \pi_i=\zeta_i-1\ (i>0),\quad\pi_0=3.
\]
The criterion of divisibility for all classes is evaluation in \(3^a U(x)\). To see this, test the pairings with all \(z\in Z_x\), using the unimodular pairing and the fact that all \(A\)-multiples of \(z\) are included. This argument uses the integral dual over the group ring even where the degree-one module is nonfree.

The kernel of these conditions in \(Y\) is the inverse image of the corresponding simultaneous kernel in \(U\). It is open and a \(\Lambda\)-submodule. The proof of [(6) in the degree theorem](../IwasawaRegulatorIndex/degree.md) now applies verbatim to the universal cocycle. On \(N\) all the coefficient actions are trivial, and the tested cochains over \(A\) pair with the specialized rows. On the zero-translation subgroup they can be divided pointwise. The minimum exponent is four times the total of the \(\mathbf Z_3\)-lengths of the row quotients in (18), summed over both parities. Conjugacy holds by the same filtration by residual modules. Normal closure retains the same image on the intersection with \(N\).

## The faithful orbit as one polynomial calculation

For \(h>0\) write \(\zeta=\zeta_h\), \(x(u)=\zeta u-1\), \(u\in1+3\mathbf Z_3\). All such \(x\) are uniformizers, and the weights are dense in this set. Put \(u_t=1+3t\) for \(t\ge0\) and
\[
  F_t(X)=u_t^e \Phi_{3^h}\big((1+X)/u_t\big),\qquad
                 P_j(X)=\prod_{0\le t<j} F_t(X).
\]
Each \(F_t\) is monic of degree \(e\) over \(\mathbf Z_3\). For \(u\ne u_t\), valuation normalized at three gives
\[
            v_3(F_t(x(u)))=h+v_3(u-u_t)-\tfrac12 .
\]
Indeed the numerator of the cyclotomic quotient has the first two terms in this valuation, while the denominator has valuation \(1/2\) from the primitive cube root. For \(u=u_t\) the value is zero. The least valuation of \(P_j(x(u))\) is consequently \(w_j\), attained at \(u_j\), by the binomial polynomial on \((u-1)/3\).

Use the monic polynomial basis \(P_j(X)X^s\) for \(j\ge0,\ 0\le s<e\) in increasing degree. In each block of \(e\) terms the valuations of the nonzero coefficients times \(x(u)^s\) are distinct modulo one. Thus on testing divisibility by \(\pi_h^m\), this block alone has exactly
\[
             \sum_{s=0}^{e-1}\max\{0,\lceil(m-ew_j-s)/e\rceil\}
                            =(m-ew_j)_+
\]
digits of length to account for. Evaluation first at \(u_0\), then \(u_1\), and so on proves necessity block by block. Earlier blocks already vanish modulo the precision everywhere, and later blocks vanish at the point being tested. Sufficiency follows from the minimum-valuation formula. Power series reduce to polynomials since \(x(u)^m\) vanishes at this precision. This proves \(L_h(m)\).

The \(\Lambda\) coordinate uses \(m=ea\). The \(\mathfrak m\) coordinate uses \(m=ea+1\), with one digit subtracted since the kernel already lies in \(\mathfrak m\) by reduction at \(u_0\). The difference is \(J'_h(ea)-1\). This proves (16). Legendre's formula gives the stated leading term.

## The exceptional coordinate at regular and simultaneous character precision

Use the expansion with \(Y=(1+X)^q-1\) and the diagonal scalings \(D_u\) in [the Fourier argument](characters.md). In regular coordinates \(D_u\) preserves \(\mathfrak m_S\), since \(u\equiv1\bmod3\) and the ideal is the kernel of the sum of coefficients modulo three. Thus the exceptional coordinate is tested against \(3^a\mathfrak m_S\) in the vector of functions \(f_t(y)\) on \(3^b\mathbf Z_3\). One of the \(q\) directions is tested one digit deeper. Its extra cost over the regular \(\Lambda\) coordinate is \(J_b(a)-1\), allowing for the codimension-one source \(\mathfrak m\). The subtraction is justified since the kernel already lies in \(\mathfrak m\) by evaluation at \(u=1\) followed by augmentation. This proves the first line of (17).

For all characters, \(D_u\) preserves \(\prod_i\mathfrak m_i\) and its inverse does also. In split Fourier coordinates these are the rational vectors with **strictly positive** valuations in every component, and all the matrix entries are integral. Now use the lattice
\[
                    K'_a=S_h\cap3^a\prod_i\mathfrak m_i .
\]
For \(a=0\) it equals \(\mathfrak m_S\) by reduction of every \(\zeta_i\) to 1. For \(a\ge0\) use the monic integral basis in the proof of (15), in blocks indexed by \(i\). Put \(d_i=(a-h+i)_+\). After writing a vector of \(K_a\) with coefficients \(3^{d_i}v_{i,t}\) in that basis, the extra conditions for \(K'_a\) are
\[
            \sum_{t=0}^{e_i-1}v_{i,t}\equiv0\bmod3
                            \qquad(i\ge h-a).
\]
Indeed divide the \(j\)-th character value by \(3^a\) and reduce modulo \(\pi_j\). This gives the sum of these block sums for \(i\ge\max(j,h-a)\). Successive differences isolate exactly the stated conditions. Make the block sum one integral coordinate in each block, independently of \(a\). The exponents of \(K'_a\subset S_h\) are then \(d_i\) repeated \(e_i\) times, with an increase by one in that coordinate for each \(i\ge h-a\).

The single extra length from this row is therefore
\(\sum_i J_b(a-h+i)-1\). Again subtract one for the initial \(\mathfrak m\), since the conditions imply membership in it. The other rows give the count in (12). This proves (17).

Finally, evaluation of the simultaneous kernel at a fixed twist fills \(K'_a\) for the exceptional row by the constant-vector argument after (15). The polynomials produced belong to \(\mathfrak m\) by evaluating at \(u=1\). At each separate character the image fills \(3^a\mathfrak m_i\), already by \(3^a\mathfrak m\). For the regular restriction at that field the exponents of this row are those of \(K'_a\subseteq K'_0\) by the unimodular duality above. In detail, pairing a vector with this sublattice always in \(3^s S_h\) is equivalent to pairing there after applying \(l\), by stability of the sublattice under \(S_h\). On \(N\) this test is necessary, and on the zero-translation subgroup it is sufficient by division of cochains. In the same integral basis \(K'_0\) has just the one extra digit in block \(h\). This cancels the increase there for \(K'_a\), giving exactly the exponents claimed after (17).

[Independent finite checks](checks/characters.py)
