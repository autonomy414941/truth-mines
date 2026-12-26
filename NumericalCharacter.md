# A numerical Lefschetz character and the first missing inverse

## Abstract

We associate to a polarized smooth projective X an integral polynomial Q, multiplicative for products with the sum polarization. It is computed by one linear system in numerical correspondences and categorical traces. Write the centered Betti polynomial P in the variable \(x=t+t^{-1}-2\). Then both \(P-Q\) and \(P+Q\) have nonnegative integer coefficients. Just the linear coefficient of \(P-Q\) detects the Lefschetz standard conjecture B. If B fails, the degree of the difference detects the first failed inverse and its leading coefficient gives the missed rank. All intermediate positive-degree coefficients are then strictly positive.

The proof works in any Weil realization, without a Betti-number shape hypothesis or prior hard Lefschetz. On the graded space for the radical filtration of the correspondence algebra, the obstruction is the displacement of homogeneous Jordan strings from the middle. If an initial range of inverses is realized in one theory, it is realized in a second exactly when their Betti numbers agree through that range. A common rational correspondence suffices in each degree. With algebraic degree projectors one numerical primitive square measures the total squared displacement. With just algebraic parity a second square measures the parity discrepancy.

A further consequence is a single rational numerically zero i-cycle on the square detecting all inverses through degree i, without any lower assumptions. Its rank at the first failure is the leading discrepancy. A geometric application gives a single smooth i-fold test in dimension \(2i+1\) in every initial range.

## 1. Polynomials and statements

Let X be smooth projective connected of dimension n over an algebraically closed field of arbitrary characteristic. Use rational cycles and a rational ample class L. We use the same symbol L for its multiplication correspondence and its actions. Cohomological degrees are ordinary degrees. A correspondence of codimension \(n+j\) on \(X^2\) has shift \(2j\). Let \(\mathcal N\) be the algebra of numerical self-correspondences in all shifts. Composition is read right to left, transpose is geometric transpose, and \(\operatorname{tr}_{\rm cat}\) denotes categorical trace, the intersection with the diagonal in degree zero, extended by zero on other shifts. In any Weil cohomology this is the even minus odd trace of a lift. Tate twists are suppressed.

For \(n>0\) take one rational cycle u of codimension \(n-1\) solving in \(\mathcal N\)
\[
                 [[L,u],L]=2L,\qquad h=[L,u].                             \tag{1}
\]
There is always such a solution. Define
\[
         x=t+t^{-1}-2,\quad
         P_X(x)=\sum_{a=0}^{2n} b_a t^{a-n},\qquad
         Q_{X,L}(x)=(-1)^n\operatorname{tr}_{\rm cat}((-t)^h).             \tag{2}
\]
Here \(b_a\) are the actual Betti numbers of the chosen Weil realization of X, for instance geometric rational etale cohomology at an invertible prime. We require only the axioms of Weil cohomology with characteristic-zero coefficients, including Poincare duality, the Kunneth formula and the usual cycle and trace formalism. There is no assertion for a formal list unrelated to X. The exponential notation on the right means the polynomial in h interpolating the values \((-t)^j\) at the integers from \(-n\) through n. For a point take both polynomials equal to one.

**Theorem 1.** Q is a well-defined element of \(\mathbf Z[x]\), independent of u, with no cohomology theory entering its definition. For the sum polarization,
\[
                     Q_{X\times Y,L\boxplus M}=Q_{X,L}Q_{Y,M}.
\]
Coefficientwise,
\[
                      P_X\pm Q_{X,L}\in\mathbf Z_{\ge0}[x].               \tag{3}
\]
In the chosen Weil realization the following are equivalent.
1. All the complementary powers of L are isomorphisms with inverses induced by rational algebraic correspondences.
2. \(P_X=Q_{X,L}\).
3. The coefficients of x in these polynomials are equal.

For \(0\le i<n\), existence of the inverses through degree i, denoted by \(B_{\le i}(X,L)\), is equivalent to
\[
                         \deg(P_X-Q_{X,L})< n-i,                          \tag{4}
\]
including the zero polynomial by convention. If the first failure is at i, put \(d=n-i\). The leading coefficient is the endpoint rank defect \(\delta_i(X,L)>0\) described in Section 4. In a realization with hard Lefschetz this is the primitive rank defect. For \(1\le j\le d\),
\[
          [x^j](P_X-Q_{X,L})\ \ge\
                         \binom{d+j-1}{2j-1}\delta_i(X,L).                \tag{5}
\]

**Theorem 2.** Suppose \(B_{\le i}\) holds in a Weil cohomology of X. Then it holds in any other Weil cohomology of X if and only if the Betti numbers agree through degree i. At the first disagreement through i the second theory has the larger Betti number. In each degree in the common initial range **one rational correspondence** realizes the inverse in all the theories having that initial range. This includes simultaneously all invertible primes for ordinary geometric rational etale cohomology. The statement does not assert independence of homological equivalence for arbitrary cycles.

Only classical inputs are needed, in particular no Tate conjecture. No effectivity of computing the algebra of numerical correspondences is intended. Sections 1–6 do not use the additional hard Lefschetz assumption made in Section 7 for the explicit detecting cycle.

## 2. The numerical character

The algebra \(\mathcal N\) is finite-dimensional semisimple. Indeed the ranks of rational numerical intersection matrices are bounded by Betti numbers. The trace pairing by composition is nondegenerate by transposed intersection. A numerically nilpotent correspondence has zero categorical trace, since all its large power supertraces vanish, so Vandermonde on the distinct nonzero eigenvalues gives the same for the first power. Apply this argument to every product of an element of the Jacobson radical with an arbitrary element to see that the radical vanishes. This is also a consequence of numerical semisimplicity in the sense of Jannsen.

Extend scalars to split the semisimple algebra. In each matrix factor put L into Jordan form. A block of length a has a usual lowering, with coefficients \(j(a-j)\) at position j starting from zero. Its commutator with L, in the order \([L,u]\), acts by \(2j-a+1\). Thus (1) has a solution over the splitting field. It is a rational linear system, so has a rational solution. Keep only the component of shift \(-2\), and average with its transpose if desired. Both operations preserve the equation. We may and do choose u symmetric where needed.

For any solution in a matrix factor the commutator h has the indicated integer spectrum with multiplicities, and is diagonalizable. Indeed let \(h_0\) be the commutator from the displayed Jordan lowering. Then
\[
               h-h_0\in\ker({\rm ad}\,L)\cap{\rm im}({\rm ad}\,L).
\]
In the decomposition of the endomorphism space under the Jordan \(\mathfrak{sl}_2\) this intersection consists of highest vectors in positive highest weights, since trivial strings contribute nothing to the image. Thus \(h-h_0\) strictly raises the \(h_0\)-weights. The diagonal blocks of h are distinct scalars on consecutive distinct weight spaces, so the claim follows by triangular elimination. Since \(L^{n+1}=0\), the interpolation interval in (2) suffices.

For the product take \(u_X\otimes1+1\otimes u_Y\), using exterior products and the numerical projection formula. Its commutator is the corresponding sum of the two h's, satisfying (1) for the sum polarization. Spectral idempotents obtained by interpolation tensor together, and categorical trace multiplies. This proves multiplicativity and also shows independence from the choice of u since trace on each matrix factor is a multiple of ordinary trace.

### 2.1. Interpreting the trace without a realization on numerical motives

Fix a comparison cohomology F with coefficient field K of characteristic zero. Let \(\mathcal S\) be the K-algebra spanned by all actions of rational correspondences in every shift. Its map to \(\mathcal N\otimes K\) is well-defined and onto. Indeed a K-linear cohomological relation gives zero intersection against a complementary numerical basis, hence zero in the scalar-extended numerical algebra. Its kernel is exactly the supertrace radical by numerical duality. For \(J=\operatorname{rad}\mathcal S\), nilpotence gives containment of J in this kernel. Set
\[
                F_0=\operatorname{gr}_{J^\bullet}F,\quad
                l=L|F,\quad l_0=L|F_0 .
\]
These spaces are graded by cohomological degree and parity. For the former, the action of degree scaling preserves \(\mathcal S\) and J, so every \(J^aF\) is graded. Every trace is unchanged on this associated graded, by the invariant filtration.

The numerical quotient is a direct factor of \(\mathcal S/J\). Lift the solution of (1) there by solving the same equation on the remaining factors, with L the given image of l. One can work over an algebraic closure of K. This lift need not come from the chosen original cycle u on those factors. It has the same categorical trace on every polynomial evaluation, since the kernel of the numerical projection has zero supertrace. Indeed after splitting, the supertrace on each matrix factor is ordinary trace times the difference between the even and odd multiplicities of its simple module. The factors lost to the numerical quotient have equal multiplicities, so they contribute zero even to polynomial evaluations with a constant term. Also \(l_0^{n+1}=0\), and the representation of \(\mathcal S/J\) on \(F_0\) is faithful. For the latter, elements acting by zero there lower the finite filtration, a nilpotent ideal contained in J before quotienting. Thus the interpolation interval also covers the remaining matrix factors. On \(F_0\) use the Jordan calculation on each parity separately. If \(\mu\) lists all the Jordan blocks of \(l_0\), labeled by length a and parity p, it gives
\[
              Q_{X,L}=\sum_{(a,p)\in\mu}(-1)^{n+p+a-1}[a],
 \quad [a]=\frac{t^a-t^{-a}}{t-t^{-1}}
                    =\sum_{j=0}^{a-1}\binom{a+j}{2j+1}x^j.               \tag{6}
\]
The last identity follows by induction using \([0]=0,[1]=1\) and \([a+1]=(x+2)[a]-[a-1]\). This proves integrality. Call a block matched if \(p\equiv n+1-a\pmod 2\), so its contribution has positive sign. No individual cohomological degree projector is assumed.

Equivalently, let \(s_k=\operatorname{tr}_{\rm cat}(v_k L^k)\) for any numerical inner inverse \(L^k v_k L^k=L^k\), available by semisimplicity, and \(s_0=\chi(X)\). By the same lifting to the product of simple factors, \(s_k\) is the even rank minus odd rank of \(l_0^k\). Therefore the coefficient of \([a]\) in (6) is
\[
                    (-1)^{n+a-1}(s_{a-1}-2s_a+s_{a+1}).
\]
This gives an expression using just intersection numbers and numerical inner inverses.

## 3. Homogeneous strings

Choose a homogeneous Jordan basis for \(l_0\). Such a basis exists because \(l_0\) raises degree by two. For instance choose homogeneous representatives of bases of
\[
      \ker l_0^a/(\ker l_0^{a-1}+l_0\ker l_0^{a+1})
\]
and take their forward strings, as in the usual Jordan construction. For a string of length a starting in degree b put
\[
                           e=b+a-1-n .
\]
Thus e is the difference between the string's central degree and n. The contribution to the centered Poincare series is \(t^e[a]\). Its contribution to Q in (6) is \((-1)^e[a]\), since the parity of b is the parity of that entire string. Poincare duality makes the total series P symmetric. Averaging it with its reflection, and putting \(C_m(x)=(t^m+t^{-m})/2\), gives
\[
                   P_X\pm Q_{X,L}=\sum_{\rm strings}
                               [a]\big(C_{|e|}(x)\pm(-1)^e\big).        \tag{7}
\]
For \(m\ge1\),
\[
                     C_m-1=(x/2)[m]+[m]-[m-1]-1 .
\]
The final three terms have nonnegative coefficients as a sum by (6), including constant coefficient zero. Also \(C_0=1\). Consequently all summands in (7) have nonnegative coefficients. The totals are integral polynomials by (6) and the integral symmetric Laurent expression for P. This proves (3) without hard Lefschetz or any shape assumption on the Betti numbers.

In particular
\[
 [x](P_X-Q_{X,L})=
             \tfrac12\sum_{\rm strings}a e^2
                        +2\sum_{e\ {\rm odd}}\binom{a+1}3 .             \tag{8}
\]
Here \([x]C_m=m^2/2\), for example by substituting \(t=\exp s\) and comparing quadratic terms. Each uncentered string contributes positively, and a centered one contributes zero to the entire difference. For an uncentered string put \(m=|e|\). Its contribution to the difference has degree \(a+m-1\), leading coefficient \(1/2\), and dominates
\[
                    \tfrac x2 [a][m]\ \ge_{\rm coeff}\
                    \tfrac x2 [a+m-1]
\]
by the displayed identity and \([a][m]=\sum_{j=0}^{\min(a,m)-1}[a+m-1-2j]\). In particular, if the difference is nonzero of degree d and leading coefficient c, it dominates \(c\,x[d]\). This will give (5).

### 3.1. Extremes and algebraic inverses

We prove the initial-range assertion by induction, working in the given Weil realization F. Assume success in degrees \(j<i\) and write \(d=n-i>0\). The already available strings can be removed by a rational algebraic projector R onto the remainder, commuting with L. Here is the precise construction.

At stage j compress the given inverse of \(L^{n-j}\) by the current remainder on both sides. The remaining degrees are between j and \(2n-j\). Thus its shift leaves only the source \(2n-j\) and target j. Denote this compressed inverse by \(v_j\). Subtract the projector
\[
                         \sum_{u=0}^{n-j} L^u v_j L^{n-j-u}.
\]
It is the identity on the strings from the current bottom, has no cross-level terms by degrees, and commutes with L by telescoping. The bottom and top disappear. The other given complementary isomorphisms restrict to the remainder since the removed strings are centered and hence carry isomorphisms in complementary degrees. No information about later degrees is used. The same splittings pass to \(F_0\) since all maps are in the filtered algebra, so the removed strings are still centered there.

Now \(RF\) and its associated graded have degrees between i and \(2n-i\), with both extreme dimensions equal to \(c_i=b_i-b_{i-2}\), where negative subscripts mean zero. Indeed the previously removed strings meeting degree i are exactly those meeting degree \(i-2\). Put \(f=L^dR\). Its action on the graded space has only the indicated extremes as possible source and target. Denote the rank there by r. Exactly r strings there connect both extremes. Each extreme has \(c_i-r\) further strings touching it. They are uncentered, and they are precisely the uncentered strings having \(a+|e|-1=d\), since that integer is the larger distance of the two string ends from n. Every other uncentered string has a strictly smaller value. Thus
\[
           \deg(P_X-Q_{X,L})\le d,\qquad
                     [x^d](P_X-Q_{X,L})=c_i-r .                        \tag{9}
\]
In particular the difference in that coefficient equals \(b_i-[t^{n-i}]Q_{X,L}(t+t^{-1}-2)\), as all higher Laurent coefficients already agree.

If the next inverse exists, its compressed action is inverse on the graded extremes too. Conversely suppose \(r=c_i\). The map f on the actual extremes is an isomorphism by its associated graded. The algebra \(\mathcal S/J\) is semisimple. Take there an inner inverse, retain its component of shift \(-2d\), lift in \(\mathcal S\) with that shift and compress by R. The resulting map v realizes the inverse on the graded extremes. Thus \(vf\) is invertible on the actual bottom. This gives an inverse over K in the correspondence algebra, by polynomial inversion on the bottom. If \(c_i=0\) simply take the zero map.

For rational descent choose a rational linear combination of the finitely many rational correspondences forming v, likewise compressed, which is invertible between the actual extremes. This is possible by the nonzero determinant polynomial over K and infinitude of the rationals. For this new v, \(vf\) is supported on the single remaining bottom in degree i. Its ordinary power traces on that bottom are rational by the categorical trace formula with sign \((-1)^i\). Its characteristic polynomial there is rational by Newton identities, so a rational polynomial inverts it there. Compose with v. On the previously removed strings the matrix units \(L^u v_j L^{n-j-w}\) send level w to level u. They restore the full inverse in degree i. This proves (4) inductively and identifies the first gap by (9).

If all inverses exist then all removed strings are centered and only degree n remains, itself centered. This includes \(n=0\). Conversely (8) and (9) prove both detection assertions. The estimate on \(x[d]\) after (8) proves (5) once the defect is identified.

## 4. The defect and common rational inverses

At a successful lower range choose R and f as above. For a numerical inner inverse v of f, compressed by R and of shift \(-2d\), put
\[
          \delta_i(X,L)=b_i-b_{i-2}-(-1)^i\operatorname{tr}_{\rm cat}(v f).
\]
This equals \(c_i-r\) in (9). To see this, lift to an inner inverse on the whole semisimple algebra \(\mathcal S/J\), keeping the chosen component in the numerical quotient. That is possible by solving on the complementary simple factors, then taking the indicated homogeneous component and compressing. The radical and the kernel of the numerical projection are homogeneous for shifts. The complementary summand is the annihilator of the corresponding ideal, hence also homogeneous. On the associated graded the product of this lift with f projects to rank r and is supported in degree i. Its categorical trace is therefore \((-1)^i r\), independent of choices by Section 2.1. This proves the formula and (5).

In the usual reference realization with hard Lefschetz, r also equals the largest attainable rank of an algebraic idempotent on the primitive space supplied by a primitive tensor of codimension i. Indeed f is then the endpoint isomorphism on the remaining strings. For a rational lift v of the numerical inner inverse as above, \(vf\) is numerically idempotent. Its positive power traces on the remaining bottom all equal r. The only nonzero eigenvalue is one with multiplicity r, by Vandermonde. A rational polynomial with zero constant term projecting to its generalized one-space therefore gives a rank-r idempotent there, still of the form \(v'f\) for a compressed rational algebraic correspondence \(v'\). Conversely any such idempotent has its rank preserved on the associated graded by trace, where it factors through the rank-r action of f. This identifies the primitive defect in the usual sense.

Theorem 2 now follows without first comparing the whole polynomials. For any theory the first missed inverse is exactly the first discrepancy between the Betti numbers and the Laurent coefficients of Q read from the outside in. The discrepancy is positive. In particular if one theory has the initial inverses through i, every other theory has them through i exactly when its Betti numbers agree with the first through i. Whenever they agree through i, either all have these inverses or none do. This comparison does not require hard Lefschetz in any theory.

For a common inverse in a successful degree j with all lower inverses available, choose a rational lift v of any numerical inner inverse of \(L^{n-j}\), of opposite shift. Put \(a=n-j,\ B_0=\max(1,b_j)\). Use
\[
                        v\sum_{q=0}^{B_0-1}(1-L^a v)^q .                \tag{10}
\]
Indeed in each such theory an algebraic complementary inverse is already available, with possibly different lifts. The projector onto degree \(2n-j\) is algebraic there by the lower strings and their levels including the j-th string. On this degree \(1-L^a v\) equals the composition of \(L^a-L^a v L^a\) with an actual complementary inverse on the right. That composition is numerically zero. Precompose with the projector onto this degree to give a numerical zero supported in one degree. Its power traces there are zero, so nilpotence follows with exponent at most \(B_0\). This proves (10) in all the theories at once.

The usual comparison of Betti numbers for invertible primes in geometric rational etale cohomology follows by descent and smooth proper base change to a common finite-field model and the weight-separated factors of the zeta function. For two primes one can use a common spread and a closed point avoiding both, which suffices. Thus (10) gives simultaneous inverses at all these primes.

## 5. Negative squares and the two contributions

Suppose in the comparison theory that all degree projectors \(\pi_i\) of X are algebraic. In \(\mathcal N\) put
\[
  H_0=\sum_i(i-n)\pi_i,\quad
  \varepsilon=\sum_i(-1)^i\pi_i,\quad
  \Sigma=\sum_i(-1)^{\lfloor i/2\rfloor}\pi_i,\quad
  Z=\Sigma(H_0-h),
\]
using a symmetric u in (1). Then Z is a specific numerically primitive middle class on \(X^2\) for the sum polarization and
\[
                 (-1)^n\int_{X^2}Z^2=-\sum_{\rm strings}a e^2 .        \tag{11}
\]
In particular nonnegativity on this one class, computed from any such numerical commutator solution, suffices for B. This measures twice the first summand of (8), which by itself detects all displacement. The other summand in (8) need not be omitted in the polynomial formula. Z is not asserted cohomologically primitive.

Indeed \(\Delta=H_0-h\) commutes with L numerically by (1), while \(\Sigma\) anticommutes with L. Thus \(LZ+ZL=0\) numerically. Both \(H_0\) and h are skew under transpose and \(\Sigma^t\Sigma=(-1)^n\varepsilon\). Therefore the left side of (11) equals \(-\operatorname{tr}_{\rm cat}(\varepsilon\Delta^2)\). Cyclicity gives \(\operatorname{tr}_{\rm cat}(\varepsilon\Delta h)=0\) since \(h=[L,u]\) and \(\varepsilon\Delta\) commutes with L. It remains to compute the ordinary trace difference for \(H_0^2-h^2\), using \(\varepsilon\) to undo the parity signs.

When \(\varepsilon\) is algebraic the supertrace radical of \(\mathcal S\) is its Jacobson radical. If z is in the former, the ordinary traces of all positive powers of \(az\) vanish for every a, by inserting \(\varepsilon\), so every \(az\) is nilpotent. This gives the reverse inclusion by the radical criterion. Hence (1) holds on the whole associated graded. On each homogeneous string of \(l_0\), degree minus n has the centered weights \(2j-a+1\), \(0\le j<a\), translated by e. The trace of \(h^2\) counts the squares of the untranslated weights by Section 2, with no need for h to preserve these very strings. Since the untranslated weights have sum zero, the difference is \(\sum a e^2\), proving (11). In particular the hypothesis on degree projectors holds over the algebraic closure of a finite field by Katz–Messing.

**A second test using only parity.** Assume just the algebraicity of \(\varepsilon\). Let \(p_j\) be the spectral projector of the numerical h at integer j and put
\[
 B_h=\sum_j(-1)^{\lfloor(n+j)/2\rfloor}p_j,\qquad
 \eta_h=\sum_j(-1)^{n+j}p_j,\qquad
 T_h=B_h(1-\varepsilon\eta_h)/2.
\]
All have shift zero. Then \(T_h\) is numerically primitive and
\[
                    (-1)^n\int_{X^2}T_h^2=-\sum_{e\ {\rm odd}}a .
\]
In fact \(p_j^t=p_{-j}\), \(B_h^t B_h=(-1)^n\eta_h\), and (1) says that L increases the h-weight by two, so \(B_h\) anticommutes with L. The parity involutions commute with L, with each other and with \(B_h\), and are self-transpose. Thus the left side is the categorical trace of \(\eta_h(1-\varepsilon\eta_h)/2\), equal to minus the ordinary rank of \((1-\varepsilon\eta_h)/2\) on the associated graded. Section 2 on each parity shows this rank counts exactly the indicated unmatched lengths. Consequently nonnegativity on this second test excludes the unmatched term, even without all the individual degree projectors. It need not by itself exclude nonzero even displacements.

## 6. Interpretation

The integral polynomial Q is the signed categorical character of the numerical triple of Section 7, defined without degree projectors or a choice of realization. Under the convention \(Z(g,s)=\exp(\sum_{j\ge1}\operatorname{tr}_{\rm cat}(g^j)s^j/j)\), the value in (2) is also \((-1)^n\) times the first coefficient of \(\log Z((-t)^h,s)\). The additional information here is in (7)–(10), which compare that character with actual Betti numbers. Equation (11) clarifies why signs for cohomologically primitive algebraic classes alone do not yet establish B.

For background compare Kleiman, *The Standard Conjectures* (1994), Jannsen, *Motives, numerical equivalence, and semi-simplicity* (1992), Katz–Messing, *Some consequences of the Riemann hypothesis for varieties over finite fields* (1974), and the radical-filtration method of Hanyong Wang, *The standard sign conjecture and Lefschetz inverses on the square*, DOI 10.5281/zenodo.25234082. For categorical zeta functions compare B. Kahn, *Zeta Functions and Motives*, Pure Appl. Math. Q. 5 (2009), Theorems 3.2 and 5.6. The polynomial, two coefficientwise bounds and the exact tests use the all-shift algebra on X itself. The proof does not establish the vanishing of every gap.


## 7. A single cycle for the entire initial range

We now use a homogeneous numerical lowering for L to construct explicit cycles. Here use a fixed reference theory with hard Lefschetz, for example geometric rational etale cohomology. Denote by \(\Lambda\) the cohomological Lefschetz lowering, normalized on a string \(x,Lx,\ldots,L^a x\) by
\[
                       \Lambda L^j x=j(a-j+1)L^{j-1}x .
\]
This operator is used to verify the formulas and is not required as an algebraic input.

**Theorem 3.** For \(1\le d\le n\), put \(i=n-d\). One can construct rational cycles \(w_d\) of dimension i on \(X^2\), all from one numerical linear solve as in (1), such that
\[
 \begin{split}
        &w_d\equiv_{\rm num}0,\\
        &{\rm cl}(w_d)=0\quad\Longleftrightarrow\quad
                       \Lambda^d\text{ is algebraic}
                       \quad\Longleftrightarrow\quad B_{\le i}(X,L).
 \end{split}                                                            \tag{12}
\]
If \(B_{<i}\) holds, \(w_d\) has only the primitive degree i bottom as source and its endpoint as target. Its rank is precisely \(\delta_i\). Thus the witnesses require no lower conjectures, and at the first failure their rank is the leading coefficient of \(P_X-Q_{X,L}\). For comparison Alderliefste, hexagon:2612.04457v2, Theorem 1 and Corollary 2, already gives a single-class algebraicity criterion with unequal weights and a codimension \(n+1\) comparison criterion. The distinction here is the explicit numerical zero, its test in every initial range and its rank at the first failure.

### 7.1. Numerical triple and lifts

Choose u and h as in (1). By Section 2 the operator \({\rm ad}\,h\) on the numerical algebra is semisimple with integer weights between \(-2n\) and \(2n\). Replace u by its component of weight \(-2\) for this operator, via rational polynomial interpolation. We still have \([L,u]=h\), since L has weight 2 and h weight zero. The three operators satisfy the \(\mathfrak{sl}_2\) relations numerically. Their original cohomological shifts are unchanged. Choose **any** rational lift of this u of the indicated shift. For a symmetric initial choice the projection also respects symmetry, as h is skew.

The following recursion takes place on rational correspondences. Use any integer \(b\ge\sum b_j\). Start with the diagonal \(Q_n=1\). For \(a=n,\ldots,1\), compute
\[
 \begin{split}
     f_a&=Q_a L^a Q_a,\qquad g_a=Q_a u^a Q_a/(a!)^2,\\
     v_a&=g_a\sum_{j=0}^{b-1}(1-f_a g_a)^j,\\
     Q_{a-1}&=Q_a-\sum_{j=0}^a L^j v_a L^{a-j}.
 \end{split}                                                             \tag{13}
\]
All formulas are homogeneous for the shift, even without any assertion that the lifted \(Q_a\) are cohomological projectors.

In each simple matrix factor of the numerical algebra over a splitting field, use the ordinary strings for the triple. The strings have length at most \(n+1\). Inductively \(Q_a\) is the projector onto lengths at most \(a+1\), and \(g_a\) is the endpoint inverse on length \(a+1\), zero elsewhere. Indeed on the top, \(u^a\) has coefficient \((a!)^2\) to the bottom. Thus \(v_a=g_a\) numerically and the update subtracts precisely these strings. This verifies (13) numerically with no assumption on the location of the strings in cohomology.

Set
\[
 \begin{split}
       V_d&=\sum_{a=d}^n\sum_{j=d}^a
                 \frac{j!(a-j+d)!}{(j-d)!(a-j)!}\ L^{j-d}v_a L^{a-j},\\
       w_d&=L^d-\frac{(-1)^d}{(2d)!}({\rm ad}\,L)^{2d}V_d .
 \end{split}                                                             \tag{14}
\]
Numerically \(V_d=u^d\) by its matrix entries on the strings. In any Lefschetz triple one has
\[
                      ({\rm ad}\,L)^{2d}u^d=(-1)^d(2d)!\,L^d .
\]
In the derivation rule each factor must be differentiated exactly twice, giving \(-2L\) and multinomial coefficient \((2d)!/2^d\). Therefore \(w_d\) is numerically zero. Its shift is \(2d\), as required.

### 7.2. Proof in cohomology

Suppose the complementary inverses exist through degree \(n-d\). We claim that (13) has the indicated string meaning in cohomology through \(a=d\). Given the result for the longer strings, \(Q_a\) is the true projector onto the remaining strings, spanning degrees between \(n-a\) and \(n+a\). The compressed \(g_a\) can only act from the top remaining degree to the bottom, by its shift. The inverse \(v_a^*\) of the endpoint map \(f_a\) is algebraic on this remainder by the given inverse and compression. Let \(p=f_a v_a^*\). Then
\[
                     (1-f_a g_a)p=(f_a-f_a g_a f_a)v_a^*
\]
is numerically zero, by the already proved numerical description of (13). It is supported on the remaining top \(Q_a H^{n+a}\), where it acts as \(1-f_a g_a\), and vanishes on previously removed pieces even in that same degree. In fact \(p f_a=f_a\) and \(g_a(1-p)=0\), so p commutes with \(1-f_a g_a\) and \(v_a=v_a p\). Each positive power has zero ordinary trace since it has zero categorical trace. Thus its b-th power is zero. Telescoping in (13) gives \(f_a v_a=p\), hence the actual inverse \(v_a^*\), proving the claim by induction. In (14) we now have \(V_d=\Lambda^d\), since shorter strings contribute zero. The same derivation identity proves cohomological vanishing in (12).

Conversely in the adjoint Lefschetz representation on all endomorphisms, the weight for a map of cohomological shift s is s. This uses only ordinary hard Lefschetz. The map
\[
                    ({\rm ad}\,L)^{2d} :
       \operatorname{End}(H)_{-2d}\longrightarrow\operatorname{End}(H)_{2d}
\]
is an isomorphism by the string decomposition of that representation. Hence cohomological vanishing in (14) forces \(V_d=\Lambda^d\). If this power is algebraic, for \(a=n,\ldots,d\) compress
\[
                         \Lambda^d(L^{d-1}\Lambda^d)^{a-d}                \tag{15}
\]
by the projector removing all strings longer than \(a+1\), already constructed in the preceding steps. The shift leaves just the two extreme degrees. Starting at level a, the parenthesis decreases the level by one with nonzero positive integer coefficient until level d. The last lowering power goes from there to zero with nonzero coefficient. This yields the endpoint inverse after rational division. Subtract its string and continue, restoring the previously removed components by their matrix units. This proves all equivalences.

### 7.3. Rank at the first failure

Suppose only the lower inverses through degree \(i-1\) hold. The terms of (14) with \(a>d\) are exact on their strings. On the remainder write \(f=f_d,\ g=g_d\), in the notation of (13). Only \(a=j=d\) contributes. Its coefficient in \(V_d\) is \((d!)^2\). In the expanded commutator only the term with d powers of L on each side survives, with coefficient \((-1)^d\binom{2d}d\), since \(L^{d+1}=0\) on the remainder. Thus
\[
                              w_d=f-fv_d f=(1-fg)^b f.                  \tag{16}
\]
The endomorphism \(fg\) is supported in degree \(n+d\) and is numerically idempotent. On the remaining top all positive power traces equal the same numerical rank \((-1)^i\operatorname{tr}_{\rm cat}(fg)\). Vandermonde gives only zero and one as possible eigenvalues, with that rank as the multiplicity of one. Hence \((1-fg)^b\) is zero on the generalized one-space and invertible on the generalized zero-space. Since f surjects on this top, (16) has rank \(\delta_i\) by Section 4. This argument is insensitive to Jordan blocks of either eigenvalue. For \(d=1\) the commutator is the double bracket, and for \(d=n\) there is only the initial string step, with \(i=0\). No interior-level argument is required in these cases.

More generally, without any assumptions, all terms of \(w_d\) on the strings already removed exactly in (13) vanish, and there are no cross terms with those strings. To see this, after exact removal the subsequent \(Q_a\) are supported on the remainder, even if no longer idempotent. Both L and the exact projector preserve this splitting. Each \(g_a\) is compressed and each \(v_a\) is supported there. This proves the assertion inductively. In particular for \(i\ge2\) the two factors of the cohomology class of \(w_d\) avoid all strings starting in degrees zero and one, since their inverses are classical.

## 8. One smooth representative on a small ambient variety

We now use geometric rational etale cohomology at an invertible prime and record a geometric consequence. It uses the connected smoothing lemma from *A single smooth subvariety detects a Lefschetz inverse* (SmoothDimensionTest.md, Section 3) and, only for the second parameter count, Theorem A of *Lefschetz inverses on generic cuts with one parameter per equation* (PencilProducts.md). These companion results are independent of the arguments of Sections 1–7.

**Corollary 4.** Let \(2\le i<n,\ d=n-i,\ r=2d-1\). There is a smooth connected i-fold Z on \(X^2\) over the original algebraically closed field k. It is contained in a smooth connected \((2i+1)\)-fold Y, the geometric generic intersection through Z of r high equations in a general linear family of projective dimension \(r+i-2\). With \(H=L_1+L_2\), after a sufficiently high very ample integral rescaling, there is a positive rational c such that
\[
   [Z]\equiv_{\rm num}c\, H^{i+1}|_Y,\qquad
   {\rm cl}_Y[Z]=c\,H^{i+1}|_Y\quad\Longleftrightarrow\quad B_{\le i}(X,L).
                                                                            \tag{17}
\]
Alternatively, allowing Z to be defined over the algebraic closure of the first \(n-i-1\) parameters, one can carry out the entire test in a total of \(n-2\) parameters. For all B on X at once take \(i=n-1\), so Z is already over k. No lower inverse hypothesis is used.

**Proof.** Write \(A=X^2\), \(a=2n=2i+1+r\). By connected smoothing take Z with
\[
               [Z]=\lambda w_d+\mu H^{a-i}\quad\text{in}\quad
               {\rm CH}^{a-i}(A)_{\mathbf Q},\qquad \lambda\ne0,\quad\mu>0 .
\]
The center is cut out as a degeneracy locus after an ample twist as in the cited lemma. Put \(q=r+i-2,\ P=\mathbf P^q,\ t=c_1(\mathcal O_P(1))\). Take r general equations of bidegree \((mH,1)\) on \(W=A\times P\) vanishing on \(Z\times P\), for m sufficiently large. Denote the total incidence by I and the geometric generic fiber by \(j:Y\hookrightarrow A\), understanding scalar extension.

We explain the change in the number of parameters from the single-degree test. Away from \(Z\times P\) the system generates first jets, since \(\mathcal I_Z((m-1)H)\) is generated. Along the center it fills the twisted conormal space on A. Thus the rank failure for r derivatives along the base has codimension \(a-i-r+1=i+2\) in the space of r conormal vectors. General choices give a singular set S of dimension at most \(i+q-(i+2)=q-2\), with smoothness elsewhere by the jet calculation. There is no component contained in the base, whose codimension is \(a-i>r\). I is a complete intersection of dimension \(a+q-r=2i+1+q\). On a fixed general fiber the same rank count for each partial intersection gives smoothness, and weak Lefschetz gives connectedness.

By affine vanishing on the r-open cover of \(W\setminus I\), duality and localization, \(H^{2i}(W)\to H^{2i}(I)\) is an isomorphism. Indeed compact support on the complement vanishes below \(\dim W-r+1=2i+2+q\). The local complete intersection depth bound gives support vanishing on S below \(\dim I-\dim S\ge 2i+3\), so \(H^{2i}(I)\to H^{2i}(I\setminus S)\) is also an isomorphism. For the latter bound use the constant complex shifted by \(\dim I\), in perverse degrees at least zero, and exceptional restriction to S, as in the fixed-center lemma.

For an arbitrary rational codimension-i cycle on Y, spread by normalized field trace and closure to I. Its geometric generic class is unchanged since weak Lefschetz identifies all of degree \(2i\) with constant cohomology. Inseparable degrees are counted with their lengths. Its cycle class on the smooth part comes from
\[
                    V=\sum_{j'=0}^{\min(i,q)}t^{j'}z_{j'}
                                      \in H^{2i}(W)
\]
and the test class on Y is \(j^*z_0\). Pushforward to W has class \((mH+t)^rV\) by Gysin on the smooth part and injectivity of restriction in this degree, since \(\operatorname{codim}_W S\ge a+2>i+r\). Thus each coefficient up through \(t^q\) is algebraic on A by multiplying by a complementary parameter power and integrating. In particular for \(0\le b'\le i-2\),
\[
              z_{b'}+\sum_{\nu=1}^r\binom r\nu(mH)^\nu z_{b'+\nu}
\]
is algebraic, with missing terms zero. Descending substitution gives \(z_0\) modulo algebraic classes in
\[
                     H^{i-1}\cdot H^2(A)+H^i\cdot H^0(A),
\]
where the factors on the left of the dots are powers of the polarization. Every Kunneth summand of the groups on the right of the dots has degree zero or one on some X factor, before multiplying by powers of L. Section 7.3 proves that these errors pair trivially with \(w_d\). The algebraic part pairs trivially by numerical equivalence. This proves numerical vanishing on Y of the difference in (17) with \(c=\mu/m^r\), since its pushforward to A is \(\lambda w_d\). Gysin on \(H^{2i+2}(Y)\) is injective by dual weak Lefschetz. Equation (12) now proves (17).

For the last assertion, cut X first to dimension \(i+1\) in \(n-i-1\) parameters by the cited small-system theorem, omitting this if \(n=i+1\). The initial range through i is preserved in both directions. Then use (17) there with \(r=1,\ q=i-1\). This gives the count \(n-2\), as claimed.

The conclusion is a pointwise reduction to one smooth representative. It does not show that the numerically proportional class has the asserted cohomology class. The two equivalences in (12) and the discrepancy formula (7) hold independently of this geometric realization.
