# Simultaneous blowups, inverse intersections and normal Chern numbers

We give matrix inequalities on the nef region of a blowup. Both are sharp for every dimension in their ranges. We work on smooth connected projective varieties over an algebraically closed field in arbitrary characteristic. Cohomology means geometric rational etale cohomology at an invertible prime, with twists suppressed.

We use just two results of *primitive-intersections-w-4c91.md*.

* In odd dimension \(2m+1\), for a **fixed** very ample H the rational numbers among
\[
              (-1)^m\int H^{m+1}M^{-1}H^{m+1}
\]
are locally bounded **above** at every real ample point as M ranges over rational ample classes (Section 2.2, the Waring bound). Here \(M^{-1}\) is the inverse from degree \(2m+2\) to degree \(2m\).
* In even dimension \(2r\), a rational middle cycle y killed in cohomology by a rational ample class satisfies \((-1)^r\int y^2\ge0\) (Theorem A).

The odd-dimensional theorem needs only the first input. The even-dimensional theorem uses the second one in addition. Neither input uses a Tate conjecture.

## 1. Results

Let L be a rational ample class on V. Blow up pairwise disjoint smooth connected centers \(i_b:Z_b\to V\), with inclusions \(j_b:E_b\to\widetilde V\), bundle projections \(p_b:E_b\to Z_b\), normal bundles \(N_b=N_{Z_b/V}\), \(l_b=i_b^*L,\ z_b=[Z_b]\). Use positive real parameters \(c_b\) with
\[
                    M=\pi^*L-\sum_b E_b/c_b
\]
nef. In formulas on each exceptional divisor write \(\xi=c_1(\mathcal O_E(1))\) in the convention of lines in N. All parameters are finite.

**Theorem 1 (odd dimension).** Take \(\dim V=2m+1,\ \dim Z_b=m\), with \(m\ge1\). Suppose just that the entries of
\[
                 B_{ab}=(-1)^m\int_V z_a L^{-1}z_b
\]
are rational. Define
\[
 Q_b(c)=\int_{Z_b}\sum_{j=0}^{m}(-1)^j c^{m+1-j} l_b^{m-j}c_j(N_b).
\]
Then
\[
                  \operatorname{diag}\big(Q_b(c_b)\big)-B\succeq0.       \tag{1}
\]
For ample M the matrix is positive definite, even for real parameters. The entries \(Q_b\) themselves need not be positive. Rationality holds for example if all the inverse images are rational algebraic. We do not need this stronger property.

**Theorem 2 (even dimension).** Take \(\dim V=2r,\ \dim Z_b=r-1\), with \(r\ge1\). Put
\[
 K_b(c)=\int_{Z_b}\sum_{j=0}^{r-1}(-1)^j(r-j)c^{r+1-j} l_b^{r-1-j}c_j(N_b).
\]
For a rational middle cycle y and rational vector s satisfying
\[
                       L\,{\rm cl}(y)=\sum_b s_b\,{\rm cl}(z_b)
\]
one has
\[
                      (-1)^r\int_V y^2+\sum_b s_b^2K_b(c_b)\ge0.          \tag{2}
\]
This is strict for ample M and nonzero s. For \(y=0\) it bounds the number of negative diagonal entries by the rational rank of the cycle classes of the centers. For that last assertion use the intersection of the kernel with the negative coordinate subspace. No rationality of an inverse is assumed for (2).

## 2. Monotonicity

For a rank e vector bundle G write \(G\langle A\rangle\) for the formal shift by A of every Chern root. The relevant tautological class is the hyperplane on the bundle of one-dimensional quotients of G, shifted by A from the base. Direct differentiation gives
\[
 Q_b'(c)=\int_{Z_b} c_m(N_b^\vee\langle c l_b\rangle),\qquad
 K_b'(c)=2c\int_{Z_b} c_{r-1}(N_b^\vee\langle c l_b\rangle).              \tag{3}
\]
Indeed the coefficient in the shifted Chern class at \(c_j(N_b^\vee)\) is respectively \(m+1-j\) and \(\binom{r+1-j}2\), times the corresponding power of \(c l_b\). The tautological class for each bundle on the right at \(c=c_b\) is \(c_b M|_{E_b}\), hence nef, and ample if M is ample.

Here is a short proof of the needed Chern positivity, using only the first input above. For G of rank e on a smooth projective e-fold W put \(T=\xi+A\) on its bundle of quotients, with pullbacks implicit. For rational A and ample T the degree \(d(A)=\int_W c_e(G\langle A\rangle)\) is nonzero. Indeed
\[
 U=\sum_{j=0}^{e-1}(-1)^j c_j(G\langle A\rangle)T^{e-1-j}
\]
has pushforward 1 and \(TU=(-1)^{e-1}c_e(G\langle A\rangle)\). Apply hard Lefschetz on the projective bundle. For any fixed very ample \(H=b\xi+D\) on that bundle, division gives \(H^e=TR+z\) where \(z=(D-bA)^e\) and R is polynomial in A. Thus
\[
 (-1)^{e-1}\int H^e T^{-1}H^e
              =(-1)^{e-1}\int (TR^2+2Rz)+(\deg z)^2/d(A).
\]
At a boundary of positivity of d **inside** the ample twist region, choose H with \(\deg z\ne0\) there by adding a sufficiently large ample pullback. Approach from \(d>0\) by rational twists. The displayed rational number violates the upper bound above (for \(e=1\) use degree directly). As d is positive at large positive twists, the ample twist region is convex and d continuous, this proves strict positivity throughout it. Approximation gives nonnegativity at a nef twist.

For G of rank e on an f-fold, \(f<e\), pull back to its base times \(\mathbf P^{e-f}\) and add the hyperplane there to the twist. The shifted tautological class is ample if it was ample and nef if it was nef. The top Chern integral then equals the integral of the f-th shifted Chern class on the original base by expansion. This proves the asserted positivity and strictness for (3). In particular each function increases strictly as its parameter increases in the ample region.

We will also use that if M is nef, scaling all its exceptional coefficients by \(0<t<1\) gives an ample class. Indeed a sufficiently small positive scaling is ample by relative ampleness and the usual box argument. Choose a small common coefficient giving ampleness on each partial blowup. On the full blowup the vertices of the box from zero to that common coefficient are nef pullbacks from the partial blowups, with the all-positive vertex ample. A vector of sufficiently small strictly positive coefficients is a convex combination with positive weight on that vertex. Interpolate to the prescribed nef class.

## 3. An orthogonal decomposition without exceptional denominators

Write \(\epsilon=(-1)^m\). Initially take rational parameters in Theorem 1 with M ample. In \(H^{2m}\) on the blowup take the base and each of the lower exceptional subspaces
\[
         U_b=\sum_{j=1}^{m-1} j_{b*}(\xi^{j-1}p_b^*H^{2m-2j}(Z_b)).
\]
They are mutually orthogonal for \((v,w)\mapsto\int vMw\) by the projection formula. On the base the form is that of L. Each lower block is nonsingular for every \(c_b\ne0\). To see this, suppress b, write \(a=1/c\), and write the input as \(j_*\sum_{s=1}^{m-1}\xi^{s-1} y_s\), omitting pullbacks. Multiplication by M gives, in the exceptional positions \(s=2,\ldots,m\), the outputs
\[
                         l y_s+a y_{s-1},\qquad y_m=0.
\]
These determine all the inputs by back substitution. Position 1 pairs to zero against the lower block, while the stated positions pair perfectly against it by the projective bundle formula (antitriangular, with negatives of Poincare pairings on the antidiagonal). The inverse on algebraic evaluations of this block therefore uses only powers of c, Chern classes, products and degrees.

To represent the missing positions take
\[
 T_b=j_{b*}\sum_{s=1}^m \xi^{s-1}y_s,\qquad
 y_m=c,\qquad y_{s-1}=c_{m+1-s}(N)y_m-c l y_s
                                  \quad(s=m,\ldots,2).
\]
The excess formula and \(M|_E=l+a\xi\) give
\[
             MT_b=\pi^*z_b-\epsilon a_b Q_b(c_b)\,j_{b*}p_b^*[{\rm pt}],
             \qquad a_b=1/c_b .                                         \tag{4}
\]
Indeed the top power \(a y_m\xi^m\) gives the excess expansion of \(\pi^*z_b\) minus the terms involving positive Chern classes. All coefficients in positions 2 through m cancel by recursion. The remaining degree on Z is \(\int_Z(l y_1-a c_m(N)y_m)=-\epsilon a Q_b(c)\).

Consequently
\[
                     F_b=T_b-\pi^*L^{-1}z_b
\]
are orthogonal to the base and all lower blocks. As \(j^*j_*=-\xi\), the pairing of \(T_b\) with \(j_{b*}p_b^*[{\rm pt}]\) is \(-c_b\). **Thus the Gram matrix on the F block is**
\[
                       \epsilon\big(\operatorname{diag}(Q_b(c_b))-B\big).
                                                                          \tag{5}
\]
This calculation uses no division by \(Q_b\). Completeness follows from the blowup decomposition, since each last position is a scalar multiple of the generator \(y_m=1\). It follows in particular that (5) is nonsingular for rational ample data.

For the sign argument take any fixed very ample integral divisor
\[
                       D=u\pi^*L-\sum v_b E_b,\qquad w=D^{m+1}.
\]
Write \(A=\operatorname{diag}(Q_b(c_b))-B\) and \(\lambda_b=\int w F_b\). By the orthogonal decomposition,
\[
            \epsilon\int w M^{-1}w=R_D(c)+\lambda^{\mathsf t}A^{-1}\lambda .       \tag{6}
\]
All entries here are rational at rational ample parameters and the indicated functions R and \(\lambda\) are regular near every positive finite parameter tuple. Indeed the lower blocks have this property by the recursion above. The base functional is given by
\(\pi_*w=u^{m+1}L^{m+1}-\sum v_b^{m+1}z_b\), so inversion on the base needs only the specified numbers B, the degrees against \(L^m\) and the volume of L. Pairing against \(F_b\) uses the same numbers. Thus (6) is an identity of rational scalar evaluations at rational points. At real points we use its right side as a rational function, without any assertion about real etale cohomology.

## 4. Excluding a first singularity

Along the ray scaling the exceptional coefficients by t, the matrix starts positive definite for small positive t by the leading coefficients of \(Q_b(c_b/t)\). Suppose that it becomes singular while M is ample. First take the ray given by rational positive \(c_b\), allowing t real. Let \(t_0\) be the first singularity. A rational one contradicts hard Lefschetz as above.

At that real tuple the vectors \(\lambda\) from very ample tests span the whole real coordinate space. Indeed a linear functional vanishing on these vectors vanishes on the vector polynomial in \(u,v_b\), since rational ample choices can be scaled to very ample integral ones and the polynomial is homogeneous. In the coefficient of \(u^m v_i\), the only contribution is in component i and is
\[
                   (m+1)(c_i/t_0)\int_{Z_i}l_i^m\ne0
\]
by \(j^*j_*=-\xi\). Fix D for which \(\lambda(t_0)\) projects nontrivially to the kernel of \(A(t_0)\). As rational \(t\uparrow t_0\) the last term of (6) tends to positive infinity. Indeed for a fixed vector x in that kernel with \(x^{\mathsf t}\lambda(t_0)\ne0\), it is at least \((x^{\mathsf t}\lambda(t))^2/(x^{\mathsf t}A(t)x)\) by Cauchy–Schwarz. This contradicts the first input at an ample point on the fixed blowup. We conclude positive definiteness along rational rays inside the ample cone.

Approximation gives positive semidefiniteness at all real ample and then nef tuples. Inside the ample region decrease all c slightly. By (3) the original matrix differs from the resulting positive semidefinite matrix by a positive definite diagonal. This proves Theorem 1.

## 5. The even correction

Take rational ample parameters as above. For each center, again suppressing b, add to \(\pi^*y\) the class
\[
         -s c\, j_*\sum_{i=0}^{r-1}\xi^{r-1-i}p^*[c(N)/(1+c l)]_i,        \tag{7}
\]
where \(c(N)\) is the total Chern class and brackets denote a homogeneous component. Multiplication by M gives \(-s\pi^*z_b\) by excess intersection. In detail, after multiplication inside the pushforward by \(\xi+c l\) the terms telescope to \(\sum_{i=0}^r \xi^{r-i}c_i(N)\), since the missing constant term has degree r on the \((r-1)\)-fold. Also \(i_b^*y=0\) by dimension. Thus the corrected middle cycle is primitive in cohomology. Different centers and the base are orthogonal for ordinary middle intersection. Using \(p_*\xi^{r+j}=[c(N)^{-1}]_j\) and \(j^*j_*=-\xi\), the signed square of (7) is
\[
       (-1)^{r+1}s^2 c^2\int_Z [c(N)/(1+c l)^2]_{r-1}=s^2 K(c).
\]
The second input proves (2), first for rational ample parameters, then by approximation also for real nef ones. As in Section 4, (3) gives the strict assertion.

## 6. Sharpness and a defect test

* Take \(V=\mathbf P^{2m+1}\) with hyperplane L and two disjoint complementary linear m-planes. Write \(d_b=(c_b-1)^{m+1}\). Here \(N_b=\mathcal O(1)^{m+1}\), \(Q_b=d_b+\epsilon\) and \(B_{ab}=\epsilon\) for all a,b. The matrix in (1) has diagonal \(d_b\) and off-diagonal \(-\epsilon\). For \(c_b\ge1\), its determinant condition is exactly \(1/c_1+1/c_2\le1\). This is the full nef region, by testing a line joining the planes and taking convex combinations of \(\pi^*L,\pi^*L-E_1,\pi^*L-E_2\), which are globally generated.
* In dimension four \(K(c)=c^2(2c\,L\cdot Z-\deg N)\). Two disjoint cohomologous curves of the same genus, of degree D with common normal degree e, have simultaneous Seshadri constant at most \(2D/e\) if \(e>0\). In (2) take \(y=0,\ s=(1,-1)\). The bound is attained by two skew lines in \(\mathbf P^3\) placed over different points in \(\mathbf P^1\), with \(L=\mathcal O(1,1)\). More generally in \(\mathbf P^{2r-1}\times\mathbf P^1\) take complementary \((r-1)\)-planes over \([1:0]\) and \([0:1]\), \(r\ge2\). Their simultaneous ideal twisted by L is generated by \(u x_i\) for the first r coordinates and \(v x_i\) for the remaining r, in adapted coordinates and with base coordinates \([u:v]\). So \(c_1=c_2=1\) gives nefness. Here \(N=\mathcal O(1)^r\oplus\mathcal O\) and \(K=r c^2(c-1)^{r-1}\), giving equality at this boundary.
* In the notation of *lefschetz-defect-w-4c91.md*, Section 1C, take several disjoint smooth i-folds with \([Z_b]=\lambda_b w+\mu_b H^{2n-i}\) on \(X^2\), if given, and a smooth complete intersection Y through all of them of the specified multidegree. Such disjoint representatives may also be obtained by independent general degeneracy loci, since a common point imposes codimension \(2(2n-i)>2n\). Use \(L=h\) on Y. To avoid conflicting indices write q for the common multiple in the cutting divisors and \(k=2d-1\) for their number. Polarizing formula (5) of that note gives
\[
      q^k B=(-1)^i D\mu\mu^{\mathsf t}+
                       \frac{\delta_i(X)}{\binom{2d}d}\lambda\lambda^{\mathsf t}.
\]
In particular the required rationality is automatic. For any vector t with \(\lambda^{\mathsf t}t\ne0\),
\[
  \delta_i(X)\ \le\
  \binom{2d}d\,
 \frac{q^k\sum_b Q_b(c_b)t_b^2-(-1)^i D(\mu^{\mathsf t}t)^2}
      {(\lambda^{\mathsf t}t)^2} .                                      \tag{8}
\]
Here the polynomials use the normal bundles **in Y**. This includes odd i and does not require positivity of the individual \(Q_b\). A value less than one certifies the Lefschetz inverse. We have no general construction giving this last inequality. In particular (8) is not a proof of the vanishing of every defect.
