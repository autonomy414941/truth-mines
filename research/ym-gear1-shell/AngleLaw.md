# The square-root test LXXVII. Below chord one and a quantitative obstruction to local commutativity

Consider SU(2) Wilson links on the full \(\mathbb Z^4\), stationary at **all** links. Use the normalization and definitions of LXXVI, in particular \(s_p=1-\Re P_p\) with Re half trace, \(D_e=\sum_{p\ni e}s_p\). We obtain
\[
 \boxed{\displaystyle S=\sum_p s_p\le12\pi^2/11
            \quad\Longrightarrow\quad D_e<1.60,\qquad s_p<.4982 .}               \tag{1}
\]
Thus the principal angles are below \(\pi/3-.0018\), and every chord is less than one. This is a strict margin at the six-face winding threshold.

For each unordered pair of perpendicular plaquettes sharing a link take their imaginary vectors \(v_p,v_q\) in the frame at either end of the link. The absolute cross product does not depend on the end or orientations. Let
\[
       \Theta=\sup_{p,q}\frac{|v_p\times v_q|}{|v_p||v_q|},
                      \qquad 0/0=0 .
\]
Under the hypotheses of (1),
\[
                      \boxed{\quad\Theta\le 1/50\ \Longrightarrow\ U
                                            \text{ is flat}.\quad}             \tag{2}
\]
One need not impose a globally chosen Abelian direction, compare opposite planes at a site, or even test pairs in the same plane. Faces may vanish. This narrows the remaining problem to genuine non-Abelian interactions. It does not exclude all such interactions.

## 1. Two integer witnesses and varying the lower endpoint

Start with \(s<.55,\ D<1.70,\ C_p=\sum_{e\subset\partial p}D_e<5.53\) from LXXVI. For a maximum link E with \(1.60\le D_E\le1.70\) use the four-shell program with diagonal depth three, weighted cell and residual depths two. Add LXXVI (3) and its scalar columns at the center set of six faces on E, and use upper bound 1.70 in the weighted localizers. Also use the following products before stabilizer averaging. For each central p form \(W_p\) by listing all six faces of each of the four link stars, with multiplicity, and \(Z_p=5.53-C_p\). For all q in \(W_p\) or on E take
\[
 Z_ps_q,\quad Z_p(.55-s_q),\quad Z_p(D_E-D_e),\quad
 Z_p(D_E-1.60),\quad Z_p(1.70-D_E)
\]
nonnegative, with e any of the four links. Include the scalar Gram of one, \(D_E\) and the individual actions in those lists. The layer160 lower bound on patch action is \(10.7810860384\), which proves the first conclusion.

Now take LXXVI's lower055 program at the maximum face o, changing the face interval to \([.50,.55]\), the D cap to 1.60 and the C cap to 5.53. The layer050 lower bound is
\[
                   27063190465153949/2500000000000000 .
\]
In fact let \(.49\le s_o<.50\), \(\varepsilon=.50-s_o\). For the original integer witness we can still use this lower bound minus
\[
               (809630230309566873/25000000000000000)\,\varepsilon .            \tag{3}
\]
Here are all deficit terms. Before row normalization, \(100s_o-50\) costs \(100\varepsilon\). The row \((100s_o-50)(55-100s_o)\) costs at most \(600\varepsilon\). The rows multiplying \(100s_o-50\) by \(s_p\) or \(s_o-s_p\) cost at most \(50\varepsilon\) each. Divide by the integer gcd actually used for each row and take the maximum price on duplicates. The only affected matrix is the center Gram with multiplier \(100s_o-50\) on \(1,D_1,\ldots,D_4\). On a vector x charge \(\varepsilon(10|x_0|+16\sum_{j=1}^4|x_j|)^2\). These are the only uses of the lower endpoint in this program. Weight the row deficits and the matrix vectors as in the actual certificate. This gives (3). The bound still exceeds 10.76685 at \(\varepsilon=.0018\). Together with LXXVI and attainment of any positive maximum this proves (1). The angle claim follows from the unit Lipschitz constant of cosine.

## 2. What the logarithm costs on one cube

Use the covariant forward differences \(\partial_i=T_i-I\), \(T_i V(x)=\mathrm{Ad}(U_i(x))V(x+e_i)\). For \(i<j\), base the positive plaquette at the lower corner with the i-step first, and put
\[
       F_{ij}=\log P_{ij},\qquad V_{ij}=\Im P_{ij}.
\]
Extend by antisymmetry. Write d for the exterior difference using \(\partial_i\), and \(\delta=d^*\). Put \(q_{pq}=|v_p\times v_q|\) and \(W=\sum_{\{p,q\}}q_{pq}^2\) over the pairs of (2). A pair lies in exactly one elementary three-cube.

Take the six transports \(\gamma_i\) from the lowest to the highest vertex of a cube on axes a,b,c in the order
\[
          abc,\ bac,\ bca,\ cba,\ cab,\ acb .
\]
Use cyclic subscripts and write \(A_i=\gamma_i\overline{\gamma_{i+1}}\), \(z_i=\Im A_i\), \(X_i=\log A_i\). Thus \(\prod A_i=1\). Their logarithms are, in order,
\[
       F_{ab},\quad T_b F_{ac},\quad F_{bc},\quad -T_c F_{ab},
            \quad -F_{ac},\quad -T_a F_{bc}.
\]
In particular \(\sum_iX_i=-(dF)_{abc}\).

We claim
\[
      \left|1-\exp\left(\sum X_i\right)\right|
         \le\sum_{i<j}|X_i\times X_j|\le5.46\sum_{\{p,q\}\text{ in cube}}q_{pq}.    \tag{4}
\]
For two pure quaternions X,Y compare the paths \(\exp(tX)\exp(tY)\) and \(\exp(t(X+Y))\) by their left velocities. The error in velocity is at most \(t|[X,Y]|\). Integrate from zero to one and telescope, using \(|[X,Y]|=2|X\times Y|\). Also \(|X_i|\le 2\pi|z_i|/(3\sqrt3)\).

For consecutive indices \(|z_i\times z_{i+1}|\) is the corresponding q since the two steps of path exchange use faces meeting along the middle link of the intermediate transport. For two even indices the faces already meet at the starting corner. For two odd indices, say 1 and 3, bring the two faces to their shared link. The two transports to that link use the paths bc and cb at the start, differing by \(A_2\). Removing this discrepancy costs at most \(2|z_3||z_1\times z_2|\) by rotating the first vector, or \(2|z_1||z_2\times z_3|\) by rotating the other. This uses \(|\mathrm{Ad}(A)v-v|=2|\Im A\times v|\). Average the two prices. The three odd pairs together therefore add at most \(\sqrt3/2\) times the sum of the six consecutive q's. Finally the commutator of \(A_i\) with the product of all other factors in cyclic order is zero. Expand it by the product rule and isolate the opposite factor. This bounds the opposite cross product by the sum of the four others involving i. Sum and divide by two. Thus the sum over all pairs is at most twice the sum over nonopposite pairs, proving (4) since \(2(1+\sqrt3/2)4\pi^2/27<5.46\).

## 3. Ruling out the long branch

Suppose \(\Theta\le.02\). The right side of (4) is at most \(5.46\cdot12\cdot(3/4)\cdot.02<2\sin(.52)\). Thus \(s=|\sum X_i|\) is either below 1.04 or above \(2\pi-1.04\). In the latter case \(s>5\pi/3\). All six \(X_i\) are nonzero and every consecutive pair has positive dot product. Indeed a negative dot product with sine at most .02 makes the norm of their sum at most the larger of their two norms. A zero dot product is impossible for two nonzero vectors of such small sine.

Write \(n_i=X_i/|X_i|\), \(\bar n=\sum n_i/6\). Then
\[
     \sum_i |n_i-\bar n|^2\le\sum_i|n_i-n_{i+1}|^2<6\cdot .000401
\]
by the spectral gap one on the six-cycle. Hence \(|\bar n|>.999\), and \(n=\bar n/|\bar n|\) has \(\sum_i |n_i-n|^2<.00241\). Put \(r_i=|n_i-n|\), \(\theta_i=|X_i|\). In the quaternion plane spanned by 1 and n, the orthogonal projection of \(A_i\) differs from \(\exp(n\theta_i)\) by at most \(r_i^2/2\). The perpendicular part has norm at most \(r_i\). Consequently
\[
       |1-\exp(n\textstyle\sum\theta_i)|
           \le\tfrac12\sum r_i^2+\sum_{i<j}r_i r_j\le3\sum r_i^2<.00723 .
\]
For the second-order remainder, telescope the product against its projected factors, keeping the original prefix and a projected suffix. Replacing the prefix too gives a term with just one perpendicular factor whose plane projection vanishes. The difference costs the indicated sum of pair products, by telescoping that prefix. But \(5\pi/3<\sum\theta_i<2\pi-6\cdot.0018\) by (1). Its chord is greater than .0107, a contradiction.

On the remaining branch the logarithmic length is bounded by 1.05 times the chord. Squaring (4), using Cauchy on the twelve terms, then summing gives
\[
                       \|dF\|_2\le20\sqrt W .                                \tag{5}
\]

## 4. Convert this to an energy bound

Use counting norms with one copy per unordered component and set \(E=\sum_{i<j,l}\|\partial_l F_{ij}\|_2^2\). These fields are square summable since \(\|F\|_2\le(\pi/3)\sqrt{2S}<4.87\). All shifts are unitary and all differences are bounded. The exact Wilson equation is \(\delta V=0\). At each link the negative incoming term is the corresponding oppositely oriented incident plaquette in that link's frame. On the ball of radius \(\pi/3\), the radial map \(X\mapsto\Im\exp X\) has derivative eigenvalues in \([1/2,1]\). Thus \(F-\tfrac43 V\) has Lipschitz constant \(1/3\) as a function of F, also across a transported edge. Applying Cauchy to the three terms of each divergence gives
\[
                         \|\delta F\|_2^2\le E/3.                             \tag{6}
\]

The covariant Hodge identity gives
\[
 \|dF\|^2+\|\delta F\|^2
       = E+\sum_{\text{distinct }i,j,k}\langle F_{ik},[T_i,T_{-j}]F_{jk}\rangle .
\]
Indeed use exterior multiplication \(\epsilon_i\), contraction \(\iota_j\) and \(\epsilon_i\iota_j+\iota_j\epsilon_i=\delta_{ij}I\) in \(d\delta+\delta d\). At \(y=x+e_i-e_j\) the commutator uses the \((-i,j)\) face and the \((j,k)\) face, both incident to the forward j-link at y. Its norm is at most \(2\cdot1.21\,q_{pq}\). There is no repetition of these unordered pairs since the first face extends in the negative i-direction and the other in the positive k-direction at that link. The first factor \(F_{ik}\) occurs four times per unordered component. Hence
\[
                \tfrac23 E\le400W+4\cdot4.87\cdot1.21\sqrt W .                 \tag{7}
\]

## 5. The scalar bound

Write \(B_{ij}=\|\,|V_{ij}|\,\|_4^2,\ B=\sum_{i<j} B_{ij}\), and \(E_{ij}=\sum_l\|\partial_l F_{ij}\|_2^2\). The scalar edge energy of \(|V_{ij}|\) is at most \(E_{ij}\) by the same derivative calculation and the reverse triangle inequality. Apply III (2) to get
\[
 B_{ij}^2\le E_{ij}\left(.098 B_{ij}+\tfrac16\min(B_{ij},3/4)\right).
\]
Here the sharp continuum coefficient is \(3/(4\pi\sqrt6)<.098\) and \(\|V_{ij}\|_\infty^2\le\min(B_{ij},3/4)\). It follows that \(B\le .265 E\). Also \(B^2\le6\sum_p |V_p|^4\le6\cdot(3/4)\cdot2S\), so \(B<9.85\). Using Cauchy in the displayed component inequalities gives
\[
                        B^2\le E(.098 B+3/4)\le1.72 E .
\]
For each two coordinate planes sharing one axis, there are four translated pairs per base point. Hölder bounds their total squared cross products by \(4\Theta^2 B_{ij}B_{jk}\). The graph on the six planes is complete tripartite with opposite planes in the same class. Thus the sum of these \(B_{ij}B_{jk}\) over unordered pairs of planes is at most \(B^2/3\), by grouping the three class sums. Therefore
\[
                     \sqrt W\le (2/\sqrt3)\Theta B\le .0265 B .
\]
For \(E>0\) the right side of (7) is at most
\[
      (400\cdot1.72\cdot .0265^2+
                 4\cdot4.87\cdot1.21\cdot .265\cdot .0265)E <\tfrac23 E .
\]
This strict coefficient forces \(E=0\). The components have constant norms and are square summable, proving flatness. In particular local commutativity throughout the lattice, even without any chosen common gauge, suffices.

## 6. Verification

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `AngleLaw.md` run

    python3 -E -B -O -W error layer.py
    python3 -E -B -O -W error anglelaw.py

Append `tail` to the first to start after LXXVI. The second script verifies the rational inequalities and audits the signs at 324 oriented cubes and 1,944 distinct hinges on a noncommuting periodic fixture, including a nonzero Ricci term. That test uses arbitrary imaginary two-forms. The theorem itself uses the full-lattice hypothesis. The Hodge and six-step arguments are independent of the small-chord exclusion in LXIX.
