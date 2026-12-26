# Nonnegative primitive intersections in every characteristic and a local implication to numerical Hodge standard

Paper proof. Work over an algebraically closed field, of arbitrary characteristic, with smooth connected projective varieties and geometric rational etale cohomology at one invertible prime \(\ell\). Suppress Tate twists. Use **codimension** as the grading in even cohomology.

## 1. Results

For X of dimension n put
\[
       C_\ell^j(X)=\operatorname{span}_{\mathbf Q_\ell}
                         \operatorname{cl}({\rm CH}^j(X)_{\mathbf Q}),
       \qquad N^j(X)={\rm CH}^j(X)_{\mathbf Q}/\equiv_{\rm num}.
\]
**Theorem A (unconditional homological inequality).** Let L be a rational ample divisor, \(2r\le n\), and z a rational algebraic cycle of codimension r. Then
\[
  L^{n-2r+1}\operatorname{cl}(z)=0
       \quad\Longrightarrow\quad
           (-1)^r\int_X L^{n-2r}z^2\ \ge 0.
\]
The primitive condition is in geometric cohomology. In particular any zero-norm **cohomologically primitive** class is orthogonal to every rational algebraic primitive class for this pairing. We do not conclude that it vanishes in cohomology.

For a statement with strict sign on numerical classes, the hypothesis on the single variety X is
\[
       \dim C_\ell^j(X)=\dim C_\ell^{n-j}(X)\qquad (0\le j\le n).       \tag{E}
\]
Equivalently, the complementary Lefschetz powers are surjective on these spans at one rational ample polarization, by ordinary hard Lefschetz.

**Theorem B.** Under (E), for every real ample class L and \(2r\le n\),
\[
\begin{split}
  L^{n-2r}:N^r(X)_{\mathbf R}&\xrightarrow{\sim}N^{n-r}(X)_{\mathbf R},\\
  (-1)^r\int_X L^{n-2r}z^2&>0\qquad
           (0\ne z\in N^r(X)_{\mathbf R},\ L^{n-2r+1}z=0).
\end{split}
\]
In particular, either the Lefschetz standard conjecture B on X or standard conjecture D on X implies the **numerical** Hodge standard conjecture on X. Under D the sign on homological classes follows too. No hypothesis about any other variety, any power of X or any initial choice of Hodge signs is made. There is no use of a Tate preprint in this implication.

Indeed B gives the complementary surjectivity directly. Under D, the rational homological space is identified with the numerical space. Its extension to \(\mathbf Q_\ell\) remains independent by a nonsingular rational intersection matrix, giving (E). The latter argument is needed because (E) concerns dimensions over the coefficient field. Without D we make no assertion that the pairing on the original full span of algebraic cycles is nondegenerate.

For example, on a \(2r\)-fold it suffices that numerical and homological equivalence agree for **cycles of dimensions below r**. To see this, the ranks of the numerical spaces bound their corresponding cohomological spans from below. Agreement for a j-dimensional cycle group identifies the upper span \(C_\ell^{2r-j}\) with the numerical space in that degree. Injection of the lower span by hard Lefschetz and equality of complementary numerical ranks then give equality throughout. In dimension four it suffices to know D for one-cycles on X itself. This improves the finite-cover reduction of the companion paper, which used it on all smooth fourfolds. Similarly the equality for divisors and curves in dimension five leaves just \(\dim C_\ell^2=\dim C_\ell^3\). This last equality is not assumed known in general.

### Inputs

We use the geometric real mixed Lefschetz theorem and the simultaneous spectrum test proved in the following companion arguments:

1. *A two-sided estimate for inverse Lefschetz intersections*, Sections 1–3, for the scalar pole estimate and tridiagonal square identity.
2. *Real mixed hard Lefschetz without a Hodge sign hypothesis*, Sections 2–4, for mixed real Lefschetz by normalized root covers and smooth test cycles.
3. *Numerical Hodge standard for codimension two by mixed Lefschetz and exterior powers*, Sections 2–3 **only**, for passage to paired quotients and the spectrum test. The fourfold theorem and the one-cycle theorem there are not inputs here.

Here is the exact interface, including the role of numerical equivalence on sections. Start with \(A=N^*(X)\) and C the direct sum of the spans in (E). The cohomological space maps onto \(A\otimes\mathbf Q_\ell\) by numerical passage, determined by pairing with complementary numerical bases. The paired algebra A has perfect top pairing, and its tests have rational algebraic lifts. In these circumstances real mixed hard Lefschetz holds on A. It continues to hold after external tensor products under sums of available polarizations and after cuts by products of available rational ample classes. In a cut by a product P the new algebra is \(A/\operatorname{ann}(P)\), paired by integration against P. Its cohomology cover is \(C/\operatorname{ann}(P)\), the image on a smooth complete intersection by weak Lefschetz, dual Gysin and rational mixed hard Lefschetz. It has symmetric dimensions by factoring a complementary power through P. This is a paired quotient with rational lifts, which is all the inverse estimate needs. In particular one does not assume every algebraic class of the cut comes from the ambient variety. The directions used below are ample classes and small perturbations by divisor classes from the original factors. They are ample on the original products and remain ample on the geometric cuts.

We work with this collection of algebras and with summands stable under the indicated divisor operators, with stable complements. A graded summand on a cut is obtained by factoring out the kernel of the cutting product on that summand. The centered weight of codimension i on an algebra of formal dimension n is \(i-n/2\). A cut by k classes increases the remaining weights by \(k/2\). Exterior powers of graded vector spaces here use ordinary alternation of even cohomology, available inside tensor powers. On them a sum of identical divisor classes acts by derivation. The spectrum test is as follows.

**Spectrum test.** On a summand in just weights \(-1/2,+1/2\), let a reference ample raising operator L identify the two spaces. On the bottom put \(T_D=L^{-1}D\) for any available divisor direction D. Then
\[
                \sum_i T_{D_i}\otimes B_i
                  \text{ has only real eigenvalues}                     \tag{1}
\]
for every list of directions and every list of real symmetric matrices of a common size. These directions include the identity after normalization. Briefly, a nonreal eigenvalue produces a zero permanent in a neighborhood of ample entries by perturbing the cyclic polynomial \(z^m+1\). External products with an elliptic-curve example realizing the symmetric matrices, projective lines and a complete-intersection cut convert an arbitrary sum in (1) into a limit of rescaled operators of this kind. The simultaneous version is essential below.

## 2. A middle-degree operator in every dimension

Use one of the above paired algebras A of formal dimension \(2r\) with top pairing Q, and write L also for multiplication by a rational ample class. By hard Lefschetz there is the usual string decomposition. Index primitive spaces by the half-length j, writing
\[
          P_j=\ker L^{2j+1}\big|_{A^{r-j}},\qquad
          A^r=\bigoplus_{j=0}^{r} L^j P_j.
\]
All summands in the middle are orthogonal, with perfect restricted forms, by primitivity. Let
\[
   R(L^j p)=(-1)^j L^j p,\qquad
   \Lambda L^i p=i(2j-i+1)L^{i-1}p\quad(p\in P_j,\ 0\le i\le2j).
\]
The formula at zero means zero. Use an allowed divisor direction D commuting with L. On all grades put
\[
                         Z_D=\tfrac12[D,\Lambda].
\]
It preserves degree. We claim that its **middle restriction** satisfies
\[
           c_0 I\otimes B_0 +\sum_i Z_{D_i}\otimes B_i
                            \text{ has real spectrum}                    \tag{2}
\]
for every real scalar \(c_0\) and arbitrary real symmetric coefficients as in (1).

### 2.1 The exponential minor

Let \(A_-,A_0,A_+\) be the sums of the negative, zero, and positive centered weights respectively. Take the exterior power of order \(1+\dim A_-\). Its bottom and top spaces are
\[
                    \det A_-\otimes A_0,\qquad\det A_+\otimes A_0.
\]
Indeed the bottom uses every negative weight space in full and one middle vector. We may suppose \(A_0\ne0\). The bottom and top weights are \(-s,s\), where \(s=\sum_{i<r}(r-i)\dim A^i\). We use this for \(r\ge1\) and \(s\ge1\). If the algebra used has a unit and positive ample volume this holds.

On this exterior power the operator \(\exp L\), with L acting by derivation, is the exterior power of the original exponential. This follows by differentiating at a common parameter. Its bottom-to-top block is the \(2s\)-th power of the raising divided by \((2s)!\). It also equals a fixed sign times the determinant of
\[
                   U_L=(\exp L)_{+,-}:A_-\to A_+
\]
times the Schur complement
\[
     (\exp L)_{0,0}-(\exp L)_{0,-}U_L^{-1}(\exp L)_{+,0}.               \tag{3}
\]
This is the minor using all bottom columns and one middle column and all top rows and one middle row.

In a string of index j, order the basis by increasing power of L. The exponential has entries \(1/(b-a)!\) in row b and column a, with negative factorial index meaning zero. For the consecutive rows \(c,\ldots,c+m-1\) and columns \(0,\ldots,m-1\) its determinant is
\[
                         \prod_{i=0}^{m-1}\frac{i!}{(c+i)!},
\]
by multiplying each row by \((c+i)!\) and evaluating the monic falling factorials. Thus \(U_L\) is invertible, using \((c,m)=(j+1,j)\). The ratio of the determinant with \((c,m)=(j,j+1)\) to this first determinant is one. Moving the middle row last contributes \((-1)^j\). Consequently (3) is exactly R, including on the trivial strings. The same proof works for \(L+tD\) near zero.

Cut the ambient product by \(2s-1\) copies of its sum polarization. This number is strictly less than the ambient formal dimension since the lowest weight was \(-s\). On the exterior summand only the two bottom degrees can survive. The bottom survives in full because the complementary power is invertible. The next quotient space identifies with the old top by the cutting product, since composing with the raising maps the bottom isomorphically onto that top. Thus for the bottom-to-top block \(Q(t)\) of \(\exp(L+tD)\) on this exterior power, the matrix \(Q(0)^{-1}Q'(0)\) is exactly \(2s\) times the operator in (1). Here one uses that the divisor operators commute. The determinant term in the minor formula contributes only a real scalar to the logarithmic derivative. Such a scalar can be subtracted using the identity direction in (1).

### 2.2 The derivative and its pairing

On the full algebra \([L,\Lambda]\) acts by twice the centered weight. Thus \([Z_D,L]=D\) by the commutator identity and \([D,L]=0\). Conjugating by \(I+t Z_D\) gives \(L+tD\) to first order. The conjugation is graded, so the derivative of (3) is \([Z_D,R]\) on the middle.

For \(p\in P_j\), decompose
\[
                    Dp=u_{j-1}+L u_j+L^2 u_{j+1},
                      \qquad u_i\in P_i ,
\]
omitting invalid terms. In fact \(L^{2j+1}Dp=0\), which removes all further powers. Direct substitution in the lowering rule gives
\[
          Z_D L^j p= j L^{j-1}u_{j-1}-(j+1)L^{j+1}u_{j+1}.            \tag{4}
\]
It follows that R anticommutes with the middle \(Z_D\). The logarithmic derivative \(R^{-1}[Z_D,R]\) is \(-2 Z_D\). This proves (2).

The lowering operator is self-adjoint for the pairing between complementary weights, as is seen from the string coefficients. Hence \(Z_D\) is skew-adjoint for Q on the middle. Anticommutation with R then gives self-adjointness for the nondegenerate symmetric form
\[
                             S=(-1)^r Q R .                             \tag{5}
\]
Positivity of (5) on \(L^jP_j\) is exactly the Hodge sign for \(P_j\). No positivity has been assumed in deriving (2).

## 3. Isolating the original primitive space by one additional cut

Assume for now that on A the Hodge signs on \(P_j\) are known for \(j>0\). We will prove that the form \((-1)^r Q\) is nonnegative on the primitive projection of
\[
                      \operatorname{span}\{D u:u\in A^{r-1}\}            \tag{6}
\]
where D runs over the available divisors. We take real spans.

Form \(A[y]/(y^2)\) by adding a projective-line factor, and cut once by \(H=L+y\). Denote the cut algebra by B, of formal dimension \(2r\). Normalize its integration by removing the positive multiplier from the integral cut. On the tensor product before cutting this is integration against H with coefficient extraction at y. Each string in A of index j gives in B two strings beginning at
\[
                       p,\qquad v=(L-2j y)p
\]
of indices j and \(j-1\), omitting the second if \(j=0\). To check this, before cutting the H-strings have lengths in steps \(2j+1,2j-1\). Use \(H^a=L^a+a yL^{a-1}\), so the last nonzero terms are as asserted and the two generators span the two-dimensional weight slices by a determinant of magnitude \(2j+1\). The quotient by \(\operatorname{ann} H\) deletes the last element of each. For two primitives p and \(p'\) of index j from A the primitive pairings in B are respectively
\[
 (2j+1)\int_A L^{2j}p p',\qquad
 -(2j+1)\int_A L^{2j}p p'.
\]
The second formula uses \((L-2j y)^2 H^{2j-1}\) before cutting. Different original strings orthogonal for the complementary pairing stay orthogonal. Consequently the form S in (5) for B and H is positive definite on the sum of all the middle pieces arising from \(j>0\). The remaining summand is precisely the original \(W=P_0(A)\), where the form equals \((-1)^r Q_A\). Distinguish it from the full H-primitive middle of B, which is \(P_0(B)=W\oplus\{(L-2y)q:q\in P_1(A)\}\). This latter extra summand has positive metric.

Use the operator \(Z_y\) in B for the direction y, with lowering now for H. It is zero on W. For each \(j>0\), since \(yp=(Hp-v)/(2j+1)\), (4) gives
\[
                      Z_y H^j p=-\frac{j}{2j+1} H^{j-1}v.
\]
On these two copies of \(P_j\) the operator exchanges the two middle pieces, with no other component. Indeed y preserves the initial string tensored with the projective line and the lowering on the cut respects this decomposition. The metrics on both copies are the same by the two displayed pairings and the opposite string signs. Thus by self-adjointness
\[
                  Z_y H^{j-1}v=-\frac{j}{2j+1}H^j p .
\]
The two eigenvalues are \(j/(2j+1)\) and its negative. We have therefore obtained a diagonalizable operator whose kernel is exactly W and whose other eigenspaces have definite positive metric.

Use (2) on B. Let \(\lambda_i\) be any list of nonzero eigenvalues of \(Z_y\), with repetitions allowed, and \(D_i\) any list of available directions from A. On a direct sum of copies of the middle of B take the operator with diagonal blocks
\[
             Z_y,\quad Z_y-\lambda_1 I,\quad \ldots,\quad
                          Z_y-\lambda_k I
\]
and with entries \(t Z_{D_i}\) in positions \(0i,i0\), all remaining blocks zero. It has only real eigenvalues for each real t by (2), using diagonal coefficient matrices and symmetric matrix units. At zero its zero eigenspace is the orthogonal sum
\[
                          W\oplus\bigoplus_{i=1}^k E_{\lambda_i}.
\]
The compression of the first-order term to this space has real eigenvalues. For a direct justification, split into this zero space of dimension m and the sum of the other eigenspaces. In the characteristic determinant evaluated at \(t x\), divide the first m rows by t. As t tends to zero the determinant converges as a polynomial in x to the characteristic polynomial of the compression times a nonzero constant from the invertible complementary block. Real-rootedness is preserved for a nonzero limit even when the degree drops, by continuity of finite roots, or by homogenizing.

The compression has off-diagonal blocks
\[
             F:\bigoplus E_{\lambda_i}\longrightarrow W,\qquad
             F((w_i))=\sum_i \operatorname{pr}_W Z_{D_i} w_i ,
\]
and its adjoint for S. Its diagonal blocks are zero. The square on the source of F is \(F^* F\), whose eigenvalues are nonnegative and which is self-adjoint on a positive definite space. Hence S is nonnegative on the whole image of F. By using a basis of directions and every nonzero eigenspace for each of them we get the joint span of the projections \(\operatorname{pr}_W Z_D(W^\perp)\).

Finally \(A^{r-1}=P_1+L A^{r-2}\), and the latter summand contributes nothing to the primitive projection in (6). For \(p\in P_1\) the vector Hp on B is in \(W^\perp\). By (4) its image under \(Z_D\), projected to W, is the W-component of Dp in the middle of B: the \(u_0\) term is retained and every other string is orthogonal to W. This component is exactly the primitive projection of Dp in A. Indeed pairing Dp with \(w\in W\) on B amounts to multiplying by H and extracting the y coefficient before the cut, giving \(\int_A Dp\,w\). The form on W is nondegenerate. This proves the claim for (6).

## 4. Induction and splitting

Use the data of Section 2 of the codimension-two paper. Thus on a smooth projective variety X we work with a graded \(\mathbf Q_\ell\)-subalgebra C in the cohomological span of cycles, symmetric in complementary dimensions, carrying a unital surjection to \(A_X\otimes\mathbf Q_\ell\) respecting top integration, with \(A_X\) a perfect rational paired algebra. Each rational basis element has a rational algebraic lift in C. Use a rational divisor space containing a rational ample class whose members have classes in C and rational images in \(A_X\). These are the available divisors. The inputs and operations of Section 1 apply with these data without change. We prove the conclusion of Theorem B on \(A_X\), with available ample classes, by induction on r for **all** such data. For \(r=0\) it is the positive volume of an ample class. Hard Lefschetz on the numerical ring is already available by the mixed property. For \(r=1\) enlarge the available directions to include the rational divisors representing a basis of \(A_X^1\), which are available by the lift hypothesis. Then the primitive projection of the expressions (6) already exhausts the desired primitive space in this case. This gives the base step via Section 3, as detailed below. Suppose now \(r>0,\ n\ge2r\), and take rational ample L. For a larger dimension than \(2r\), use
\[
                  A=A_X/\operatorname{ann}(L^{n-2r})
\]
as in Section 1, with the identity quotient in the equality case. This retains the original spaces up to degree r, by injection of the indicated power in these degrees. For \(i\le r\) the primitive conditions in A and on X agree: the condition in the quotient is multiplication by \(L^{2r-2i+1}\) followed by \(L^{n-2r}\). The primitive pairings are also identical. The induction hypothesis supplies all the lower signs on A. By Section 3 we have nonnegativity on primitive projections of all sums of a divisor times an arbitrary class of codimension \(r-1\). This statement has been obtained for every such choice of data. It remains to pass to an arbitrary primitive z.

It is crucial to split bundles without leaving the given subalgebra. For a rational class of codimension r in \(A_X\), choose its rational algebraic lift \(\tilde z\) with class in C. There is a virtual bundle in rational K-theory whose Chern character is just \(\tilde z\) in degree r and zero in **every other** degree. Indeed take a linear combination of structure sheaves in the prescribed codimension, resolve them by vector bundles, and subtract the higher Chern character components successively by the same procedure in increasing codimension. This terminates by dimension. The leading term formula is the standard Chern character formula for a sheaf with prescribed support cycle (Fulton, *Intersection Theory*, Chapter 15).

Clear denominators and write the virtual class as \([U_+]-[U_-]\). Let h be an available integral very ample class and embed \(U_-\) as a subbundle of \(\mathcal O(lh)^s\) by dual generation for \(l\gg0\). Taking the direct sum of the locally free quotient with \(U_+\) gives an actual bundle G with
\[
             \operatorname{ch}(G)=b\tilde z+s\exp(lh),\qquad b\ne0 .
\]
All its Chern classes therefore have images in C with rational images in \(A_X\), by Newton identities. Conversely the desired original rational class in \(A_X\) is recovered from \(\operatorname{ch}_r(G)\) and \(h^r\). Use a finite list of such bundles for the rational components of the given real class z.

Take a tower of projectivizations extracting line quotients of the bundles and then of their successive kernels. At each stage, for the bundle of rank \(d+1\) being projectivized, use the monic extension of C and of its paired quotient in powers \(0,\ldots,d\) of the tautological variable. They map as required by the projective bundle formula because all Chern coefficients belong to the data. The cohomological space embeds by the same formula. Dimensions remain symmetric and the quotient pairing remains perfect by the anti-triangular monic basis. Rational lifts are obtained by pullback and tautological powers. Enlarge the available divisor space by that variable. The next kernel has Chern classes in the data by the tautological exact sequence. Include the line at the final rank-one step among the available divisor classes as well, using its first Chern class in C with rational image. At the top the full pullback of z is a sum of products of available divisors. No assertion about the dimensions of other cycle spans anywhere in the tower is used.

Here are details of the limiting argument for a step \(\pi:Y\to X'\) of the tower, of fiber dimension d, where \(\dim X'=b\). Let \(\xi\) be the tautological class of the bundle of quotients, and take
\[
                       L_t=\pi^*L'+t\xi
\]
where \(L'\) is the chosen rational ample class on \(X'\). This is ample for positive rational t sufficiently small by relative ampleness. Identify the graded spaces by the bases \(1,t\xi,\ldots,(t\xi)^d\) over the chosen base ring. The relation for \(y=t\xi\) has coefficients of positive Chern index j multiplied by \(t^j\), so at zero it becomes \(y^{d+1}=0\). Divide integration by \(t^d\). It then takes the coefficient at \(y^d\) followed by integration on the base, including at zero. The limiting polarized algebra is the tensor product with the ordinary projective-space string, polarized by \(L'+y\). It has hard Lefschetz by the tensor rule for \(\mathfrak{sl}_2\) strings, or by the mixed theorem on \(X'\times\mathbf P^d\), with the external product of the chosen paired data and the projective-space ring.

The primitive projection in codimension r is continuous at zero, since its formula for a polarization M in dimension m is
\[
             v\longmapsto
               v-M (M^{m-2r+2})^{-1} M^{m-2r+1}v ,
\]
using the complementary inverse from degree \(m-r+1\) to \(r-1\). If \(v\) is already primitive on \(X'\), then \(v\otimes1\) is primitive in the limit: each term of \((L'+y)^{b+d-2r+1}\) either vanishes in the y factor or contains at least \(b-2r+1\) powers of \(L'\). Thus the primitive projection of \(\pi^*v\) tends to \(v\otimes1\). Its normalized signed square tends to
\[
              \binom{b+d-2r}{d}(-1)^r\int_{X'}(L')^{b-2r}v^2 .         \tag{7}
\]

Start with the specified primitive \(z_0=z\). At each step choose a sufficiently small positive rational parameter and set \(z_{i+1}\) equal to the primitive projection of the pullback of \(z_i\). At the top the result is still a sum of products of a divisor and a class of codimension \(r-1\). Indeed the original full pullback is a sum of divisor products, and each correction on the way is a divisor times a class and stays of that form under every later pullback. This is why (6) was proved with an arbitrary second factor. The primitive sign at the top is nonnegative by the result already proved for this type of expression. Let the parameters tend to zero **from the last to the first**, fixing all earlier choices in each individual limit. Formula (7) applies at every step because the preceding class has already been made primitive. Each factor is positive. This gives the required nonnegativity downstairs.

The primitive pairing is nondegenerate by the perfect pairing and hard Lefschetz. A nonnegative nondegenerate real symmetric form is positive definite. This proves the induction for rational L. For real ample L use real hard Lefschetz and continuity of the primitive projection as above: rational approximation gives nonnegativity and nondegeneracy gives strictness. This concludes the theorem.

## 5. Recovering the two theorems

For Theorem B take the whole algebraic span and the numerical quotient as in Section 1. For Theorem A, the case \(r=0\) is immediate. Cut by \(n-2r\) general very ample multiples of L to obtain a smooth variety of dimension \(2r\). The Gysin back on its cohomological degree \(2r+2\) is injective by dual weak Lefschetz. Applied to the restriction of \(Lz\) it gives a positive integral multiple of \(L^{n-2r+1}z\). Hence the restricted class is primitive in cohomology. Its middle square is the original weighted square times a positive integer. This reduces the question to \(n=2r\).

Suppose the signed square in middle dimension is strictly negative. Use only the algebra generated by L and \(\operatorname{cl}(z)\) inside cohomology. It has basis \(1,L,\ldots,L^{2r}\) and one extra vector \(\operatorname{cl}(z)\) in the middle, since \(L\operatorname{cl}(z)=0\) and the square of the latter vector has nonzero integral. Its square is a rational multiple of \(L^{2r}\). This gives a rational model with a perfect pairing, with symmetric dimensions and rational lifts. In the middle the pairing in the basis \(L^r,\operatorname{cl}(z)\) is diagonal with entries \(\int L^{2r}\) and \(\int z^2\). Use this model as the paired quotient and L as the available ample class, adding z itself as a divisor direction if \(r=1\). Section 4 now forces strict positivity of the signed square on that very algebra, a contradiction. This proves Theorem A. The assertion concerning its radical follows by evaluating the inequality on sums with arbitrary rational multiples of a second primitive class.

In particular the obstruction left for strict Hodge standard on cohomology is precise. For each degree it is equivalent to nondegeneracy on the space of rational cohomologically primitive algebraic classes, meaning that its only vector orthogonal to that space is zero. This formulation requires no choice of a real structure on etale cohomology.

## 6. Scope

This proves an implication on a single variety, in arbitrary dimension and without semisimplicity of its realization or lifting. For comparison, Milne, *Grothendieck's standard conjecture of Lefschetz type over finite fields*, Theorem 2, assumes the Lefschetz standard conjecture for varieties over an algebraic closure of a finite field and obtains the Hodge standard conjecture for abelian varieties. His Theorem 3 assumes the full Tate conjecture for all varieties there. Theorem B here is for the **numerical** sign, with (E) only on the given X. Theorem A has no assumption on cycle dimensions and gives a non-strict homological inequality. It does not assert that B on X implies D on X.

The first complementary-dimension obstruction for arbitrary varieties beyond the one-cycle case still remains, as does algebraicity of a first Lefschetz inverse in general. The argument gives no comparison of orders on nonrational \(\ell\)-adic scalars. All spectral statements are established in real paired quotients with rational algebraic lifts.
