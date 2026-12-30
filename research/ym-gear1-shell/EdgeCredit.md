# The square-root test LXV. A shared-edge cubic cancellation below the local seventeen-mode obstruction

In the notation of LVII, the unrestricted local polynomial needs a coefficient larger than .09843922, even in one color. We obtain **.093 including the three-color cross product at chord cap .082** in the summed test. There are two changes. The input to the test is now the actual edge difference divided by the sum of endpoint energies, so both ends must see the plaquettes on the edge. Also an odd cubic in that input times a common quadratic function of the incident plaquettes cancels when the two endpoint inequalities are added. This respects the obstruction of LVII, also checked in RT-468. The resulting test is unweighted.

## 1. Claim

Use 4D SU(2) Wilson links on the full lattice of finite action or on a torus, at zero force. Average the six squared plaquette chords over the 16 sign choices at x, calling the result \(H_x\). Each of the 24 incident plaquettes thereby has weight \(1/4\). Let \(D_x\) denote the site energy of squared in-plane and fundamental Jacobi differences of LVI (1). Count undirected edges once. At cap \(m=.082\), i.e. \(|1-P|\le m\) on every plaquette,
\[
 I=\sum_{\{x,y\}}\frac{(H_y-H_x)^2}{2(H_y+H_x)}
        \le K\sum_x D_x,\qquad K<.738651 .                                    \tag{1}
\]
As usual zero over zero gives zero. Consequently on the full lattice a nonflat stationary solution under this cap requires
\[
                 J=\sum_x H_x^{3/2}>.398194\, I .                              \tag{2}
\]
Indeed \(\sum D_x=\sum C_0(x)\le (8/\sqrt6)(1+m/2)J\) by the exact balance at constant weight in XLIX. Nonzero summable H has \(I>0\). The significance of (2) is that an upper estimate of the opposite sign is possible under the action budget.

## 2. What is shared

Fix x. In a plane ij write the signed imaginary part
\[
 V_{ij}(s,r)=sr\,\operatorname{Im}P_{ij}
   =c_{ij}+s u_{ij}-r u_{ji}+sr f_{ij}=M_{ji}(r)+s g_{ji}(r).
\]
Here c and f are skew. The column sums of u and f vanish by the link equations. As in LVII these are 17 free scalar modes per color. Denote by \(E=\sum_{i<j}\mathbf E|V_{ij}|^2\) the mean squared sine sum. On the edge to \(y=x+s e_i\) put
\[
 h_i(s)=\frac{H_y-H_x}{H_y+H_x},\qquad q=3/4,\quad v_i(s)=h_i(s)/q=b_i+s d_i .
\]
The direction signs are independent and fair. Define
\[
 F_{is}=\sum_{j\ne i}|c_{ij}+s u_{ij}|^2,\quad
 W_{is}=\sum_{j\ne i}|-u_{ji}+s f_{ij}|^2,\quad
 L_{is}=F_{is}+W_{is}.
\]
The two color vectors in each summand are the mean of V over r and its signed mean. At the other end of the same edge, after reversing s, all six corresponding vectors are related by the **same** adjoint transport. The inverse of the plaquette changes the sign of the imaginary part and the change of s cancels this sign. Thus F and W are separately shared. The neighbor has \(H_y\ge L_{is}/2\), since those six faces have weight \(1/4\) and the squared sine is at most the squared chord. Also \(E\ge (1-m^2/4)H_x\). In particular
\[
  (1+h_i(s))E-\rho(1-h_i(s))L_{is}/2\ge0,\qquad
                \rho=.998,\qquad |h_i(s)|\le1.                                 \tag{3}
\]
With \((a_0,a_1)=10^{-10}(1699815939,2453234709)\) the following site polynomial has zero sum:
\[
             Z_x=\sum_i\mathbf E_s\, v_i(s)^3(a_0 F_{is}+a_1 W_{is}) .
                                                                                \tag{4}
\]
Indeed \(v_i(s)\) takes the opposite value at y. Absolute convergence follows from the uniform bound on v and summability of H.

## 3. Local inequality with the cubic term

Take \(P_e\) of LXIII §2 at \(t=1\), explicitly
\[
\begin{split}
 P_e={}&e E \sum_i(b_i^2+d_i^2)\\
 &+\sum_j\mathbf E_r\bigg\{\sum_{i\ne j}
 \left[6|g_{ji}|^2-6d_i M_{ji}\cdot g_{ji}
       +(b_i^2+d_i^2)(|M_{ji}|^2+|g_{ji}|^2)\right]
      -\sum_{i<k,\ i,k\ne j} z_{ji}\cdot z_{jk}\bigg\},\\
 &\hspace{30mm} z_{ji}=d_i M_{ji}+b_i g_{ji}.
\end{split}
\]
Our new estimate is
\[
        P_{.093}+Z_x\ge
        m\sum_k\sum_{i<j,\ i,j\ne k}\mathbf E
              |v_i v_j|\, |V_{ik}\times V_{jk}| .                             \tag{5}
\]
The exact positive quadratic forms in edgecredit.py give the following proof. For the cross product use the ordered 26-vector construction of LXIII (4), with the new matrices S and skew L from payload and with \(t=1\). The checker verifies the skew coefficient identity on free monomials and the positivity of the real representation of \(S+iL\). As there, the sum \(\mathcal D\) of the three S forms dominates twice the absolute cross product times \(|v_i v_j|\), choosing the two color components after a common rotation. Sum over ordered \((i,j,k,l)\) and signs of the first three directions with coefficient \(m/32\), calling this majorant R. The divisor accounts for order two, sign average eight and the factor two. The rotation does not affect R.

For the next identity square norms of arrays of color vectors in a matrix metric are summed over colors. In extra_data the next lines after the two cubic coefficients are positive symmetric matrices A of order 3 and C of order 6 in row-major order, with denominator \(10^{10}\) throughout. Define
\[
 \begin{split}
 a_{is}&=(b_i,s d_i,\sum_{k\ne i} b_k),\\
 T_{isjr}&=(g_{ji}, b_i g_{ji}, d_i M_{ji},s d_i g_{ji},
                            s b_i M_{ji},(\sum_{k\ne i}b_k)g_{ji}) .
 \end{split}
\]
The integer identity proves that the following polynomial is a sum of squares:
\[
 \begin{split}
 P_{.093}+Z_x-R
 &-\sum_i\mathbf E_s (1-h_i)
       [(1+h_i)E-\rho(1-h_i)L_{is}/2]\,|a_{is}|_A^2\\
 &-\sum_i\sum_{j\ne i}\mathbf E_{s,r}
                  (1-h_i^2)|T_{isjr}|_C^2 .                                   \tag{6}
 \end{split}
\]
Thus (3) proves (5). In (6) use \(h_i=qv_i\) as a polynomial, without yet imposing its definition as an energy ratio. Homogenize the whole expression in \(1,b,d\) to degree four by replacing the constant coordinate by t. In particular the first two terms become \(t^2 P_{.093}(t)+t Z_x\), and R becomes \(t^2 R(t)\). The checker verifies this homogeneous scalar identity on 17 independent variables and one color at a time. There are 16 parity blocks as in LVII, now including products of t with each linear test coordinate and the six constant field modes, and \(t^2\) with the nonconstant field modes. The identity is re-expanded after the rational residual correction and all blocks are proved positive by integer Schur bounds. The largest block has size 103. In (3) it is the **sum** of the colors that is used. Positivity of the bracket on each separate color is unnecessary.

## 4. Returning to the endpoint currents

Use the corrected currents \(T_{xi}^s\) of LVII (5), distinct from the six-entry arrays above. The derivation by the zero-sum projection of the triple terms in LVII §2, with (5) and the opposite-triangle bound of LXIII §2, gives for the currents before the cosine correction
\[
 2\sum_i\mathbf E_s v_i J_{xi}^s-D_x
   \le a H_x\sum_i(b_i^2+d_i^2)+(2/3) Z_x,
 \qquad a=\tfrac23(1+.093+7m^2/8).
\]
In detail the diagonal transverse terms leave the in-plane squared sines available in P; the projected mixed terms contribute the \(z_{ji}\) products. The opposite trace costs at most the cross term in (5) and \(7m^2 H_x\sum_i(b_i^2+d_i^2)/8\) inside the \(2/3\) factor. Equation (5) leaves exactly the indicated sign for Z. Replacing the sine sum by H in the term with coefficient .093 is allowed. The root mean square correction of LVII §3 is bounded by \(\delta\sqrt{H_x D_x}\) in the eight-entry norm \((\sum_i\mathbf E_s|\cdot|^2)^{1/2}\), where \(\delta=m^2/(2-m^2)\).

Now \(\sum_x H_x\sum_i(b_i^2+d_i^2)=I/q^2\) and
\(\sum_{x,i}\mathbf E_s v_i T_{xi}^s=I/q\) by the exact difference law. Sum the inequality and use (4) and Cauchy for the correction. Writing \(D=\sum D_x\) gives
\[
      (2q-a)I\le q^2 D+2q\delta\sqrt{ID},\qquad
      K=\frac{q^2}{(\sqrt{2q-a+\delta^2}-\delta)^2}.
\]
This implies (1) including \(D=0\).

Run python3 edgecredit.py. All the polynomial and price comparisons in this step are integer or rational. For a separate transport check run creditfixture.py beside sharpforce.py. It checks (4) on 388 edges of rational off-shell fields, including 324 under the cap, and the refinement symbol used in the next note. Those fixtures only test the identities. They are not samples of stationary fields.
