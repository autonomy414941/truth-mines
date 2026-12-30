# The square-root test LVII. The actual site amplitude, no derivative remainder and a nearly sharp local coefficient on seventeen modes

In LVI the difference of the site energy contained an in-plane subtraction. We now remove it completely, and remove the cosine correction too. This costs a change in the local Kato constant. We pin the auxiliary optimal constant of the new inequality between .0984392287273 and .09843924 by an exact rational witness and integer sums of squares. These are bounds on a local polynomial, not sharpness claims on global Yang–Mills saddles.

## 1. Direct scalar implication

On stationary 4D SU(2) Wilson links with plaquette chord cap \(m<\sqrt2\), set
\[
 H_x=U_x^2=\mathbf E_\sigma\sum_{i<j}|1-P_{ij}|^2,\qquad
 \mathcal I(H)=\sum_{x,i}\frac{(H_{x+e_i}-H_x)^2}{2(H_x+H_{x+e_i})},
\]
with \(0/0=0\). Use the 16 inward signs as in LVI and let \(D_x\) be its site sum of the squared in-plane and fundamental Jacobi derivatives. Then
\[
 \boxed{\quad \mathcal I(H)\le K_m\sum_xD_x,\qquad
 K_m=\left(\sqrt{\frac23(1+.09843924+m/2+m^2/8)}
                           +\frac{m^2}{2-m^2}\right)^2 .\quad}                   \tag{1}
\]
All edges here are of length one. One can also multiply by arbitrary positive site weights and use the denominator \(2(H_x/\eta_x+H_{x+e_i}/\eta_{x+e_i})\) and the right side \(K_m\sum\eta_x D_x\).

For any nonflat finite-action stationary field on \(\mathbb Z^4\) at the target action, this implies
\[
   \sum H_x\le 24\pi^2/11,\quad H_x\le 6m^2,\qquad
       \frac{\sum H_x^{3/2}}{\mathcal I(H)}
                     \ge \frac{\sqrt6}{8(1+m/2)K_m}.                          \tag{2}
\]
Indeed the total charge equals the unshifted site price by XLIX at weight one, giving
\(\sum D_x\le (8/\sqrt6)(1+m/2)\sum H_x^{3/2}\).
A zero denominator would make the summable H constant. At .07 the right side of (2) is greater than .38909 and at .10 it is greater than .3761. A strict upper estimate for the indicated **scalar** quotient would now suffice without reconstructing any orientations, charge, or shifts of the original plaquettes. The continuum cubic constant alone cannot be substituted for this lattice quotient.

## 2. Removing the in-plane energy from the current

Use \(g_{ji},M_{ji},X_{ji},G_{ji},W,A_{xi}^s,f_{xi},Y_{xi}\) of LVI. In particular \(G_{ji}=2g_{ji}\) and \(X_{ji}=g_{ji}+\sigma_i M_{ji}\). Put
\[
   J_{xi}^s=A_{xi}^s-f_{xi}/2 .
\]
First we prove at every site
\[
       \frac12\sum_{i,s}|J_{xi}^s|^2
                  \le \frac23(1+\epsilon+m/2+m^2/8) H_x D_x,
                  \qquad\epsilon=.09843924.                                    \tag{3}
\]

Here are the details of the sole polynomial estimate needed in this step. Use real scalar values of the six signed sines
\[
 V_{ij}(\sigma_i,\sigma_j)=\sigma_i\sigma_j\operatorname{Im}P_{ij}
        =c_{ij}+\sigma_i u_{ij}-\sigma_j u_{ji}+\sigma_i\sigma_j f_{ij}.
\]
Here \(c,f\) are antisymmetric and \(\sum_{i\ne j}u_{ij}=\sum_{i\ne j}f_{ij}=0\) for every j. The latter conditions follow from the force in sign j as
\[
             M_{ji}=c_{ij}-\sigma_j u_{ji},\qquad
             g_{ji}=u_{ij}+\sigma_j f_{ij}.
\]
The symbol \(f_{ij}\) in this display and below is a signed coefficient, distinct from the site energy \(f_{xi}\). These are \(6+8+3=17\) free variables. For each fixed j and its sign in the following sum abbreviate \(M_i=M_{ji},\ g_i=g_{ji}\). Set \(v_i(s)=b_i+s d_i,\ V_i^2=b_i^2+d_i^2,\ J_i^*=d_i M_i+b_i g_i\). The auxiliary variable t is real. We claim
\[
\begin{split}
 0\le P_\epsilon:={}&
 \sum_j\mathbf E_{\sigma_j}
 \left[\sum_{i\ne j}
   \left(6t^2g_i^2-6t d_i M_i g_i+V_i^2(M_i^2+g_i^2)\right)
             -\sum_{i<l,\ i,l\ne j}J_i^* J_l^*\right]\\
    &+\epsilon\left(\sum_i V_i^2\right)
       \mathbf E_\sigma\sum_{i<j} V_{ij}(\sigma_i,\sigma_j)^2.                   \tag{4}
\end{split}
\]
The test in §4 verifies this in integers for all arguments. Summing color coordinates gives the vector form, with all products interpreted as inner products.

To deduce (3) let \(t=1\). Test twice the pairing \(\frac12\sum_{i,s}v_i(s)J_{xi}^s\) and subtract \(D_x\). The in-plane contribution is exactly
\[
           4\sum_j\mathbf E_{\sigma_j}\sum_{i\ne j}(d_i M_i\cdot g_i-|g_i|^2).
\]
In particular the even coefficient of the in-plane pairing is gone. Bound the remaining triple contribution by the squared norm of the projection of the triple slots \(v_i(\sigma_i)W_l\) onto zero sums. As in LVI, its diagonal part is \(\frac23\sum_i V_i^2\mathbf E\sum_{j<l,\ i\notin\{j,l\}}\ell_{jl}^2\). By the Jacobi trace its off-diagonal part is
\[
 \frac23\left[
 \sum_j\mathbf E_{\sigma_j}\sum_{i<l,\ i,l\ne j}J_i^*\cdot J_l^*
            - \mathbf E_\sigma\sum_{\rm triples,cyc}v_i v_j(S_k\tau-y_i y_j)
                  \right] .
\]
The last sum costs at most \((m/2+m^2/8)H_x\sum_i V_i^2\) inside the bracket by LVI §3. Apply (4) to the other term and the in-plane contribution. Together with the transverse diagonal this yields at most \(\frac23(1+\epsilon)H_x\sum_i V_i^2\), since \(\mathbf E(M_i^2+g_i^2)\) is the corresponding squared sine mean. Taking the supremum over v in this quadratic inequality proves (3).

## 3. Exact chord differences

For each in-plane slot orient the two incident faces by the two signs in i. Write \(c_+,c_-\) for their real parts, and \(\omega_{ji}=2/(c_++c_-)\). Use the currents
\[
  T_{xi}^s=J_{xi}^s+s\sum_{j\ne i}\mathbf E_{\sigma_j}
                    (\omega_{ji}-1) M_{ji}\cdot G_{ji}.
\]
The endpoint law now reads
\[
                        T_{xi}^s-T_{yi}^{-s}=H_y-H_x,\qquad y=x+s e_i.           \tag{5}
\]
In fact the first subtraction in J replaced \(B_{xi}\) of LVI by \(H_x-Y_{xi}\). In each in-plane slot \(M_{ji}\cdot G_{ji}\) is half the difference of the squared sines at signs plus and minus. Multiplication by \(\omega_{ji}\) makes this half the difference of the squared chords. The common incident squared chord on the shared face cancels between the two ends, leaving the required change of their means. The transverse term was already in chords.

By Cauchy, the squared norm of the added current with the same sign average is at most
\[
         \left(\frac{m^2}{2-m^2}\right)^2
                       H_x\sum_i f_{xi}\le
         \left(\frac{m^2}{2-m^2}\right)^2 H_xD_x .
\]
Indeed \(1\le\omega_{ji}\le1/(1-m^2/2)\) and the sum of mean squared M in each direction is at most \(H_x\). Thus \(\frac12\sum |T_{xi}^s|^2\le K_m H_x D_x\). Apply two-term Cauchy to (5), charging the terms respectively to \(H_x/\eta_x,H_y/\eta_y\). Summation proves (1), including the weighted version. A vanishing H has zero currents.

## 4. Exact verification and a near extremizer

The code siteflowcert.py verifies the identity of a sum of positive quadratic forms with
\[
                          (2\cdot10^{12})\left(\sum_i V_i^2\right)P_\epsilon .
\]
The extra factor is significant. Without it, the simpler searches on bilinear monomials gave a larger estimate. At \(\sum V_i^2=0\) the result is immediate. The certificate uses indices 0 through 3 for the four axes. Its seventeen coordinates are the six independent c, two successive differences of basis vectors per column of u, and the three f values above the diagonal on the first three directions, completing by the column sums. The nine test coordinates are \(t,b_0,\ldots,b_3,d_0,\ldots,d_3\). Each Gram argument is a product of two test coordinates and one field coordinate. The blocks are indexed by the parity under the four axis sign changes. For example the parity of \(u_{ij}\) is that of axis j alone.

There are two independent checks. The program expands the target directly by (4). Separately it expands a list of integer Gram entries and all their axis permutations. It then corrects each remaining monomial residual in one symmetric position. The largest absolute coefficient correction requested before symmetric splitting is 1104 at the scale shown. The program recomputes the entire identity after the corrections. All sixteen blocks, maximum size 100, are proved positive definite. In each Schur step the upper triangle of a lower bound is updated with downward integer rounding and a diagonal subtraction of the block size. The gap to the exact Schur complement is symmetric diagonally dominant with nonnegative diagonal. Induction from the last pivot therefore proves positivity. The initial positive power-of-two scaling is immaterial. The search used a numerical semidefinite program with permutation symmetry. No optimization, floating point comparison or external solver is needed to verify the certificate.

For the lower witness fix a column j and on the three other axes in order put
\[
 c_{ij}=(1,1,0),\quad u_{ij}=(a,a,-2a),\quad
 (d_i)=(1,1,0),\qquad (b_i)=(b,b,B).
\]
Complete c by antisymmetry and set all unspecified entries to zero. Use \(t=1/(6a)\). Then (4) requires
\[
 \epsilon\ge
 \frac{2a(b-2B)-2a^2-a^2(b+2B)^2-2b^2}
      {(2+2b^2+B^2)(2+6a^2)}>.0984392287273
\]
at \(a=-.306689,\ b=-.19280444,\ B=1.03337637\). Thus the gap in the auxiliary constant is below \(1.13\cdot10^{-8}\). The example concerns the scalar inequality (4) alone.

Run siteflowcert.py with standard Python. Run siteamp.py beside sharpforce.py and jacobiedge.py for a separate check of (5) on 96 unit edges, including a nonzero cosine correction.
