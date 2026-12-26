# Exact equality in the primitive Hodge inequality over every characteristic

Paper proof. Use geometric etale cohomology at an invertible prime. All cycles and ample classes below have rational coefficients. Let X be smooth connected projective of dimension n over an algebraically closed field. Write \(\equiv_{\rm num}\) for numerical equivalence.

**Theorem.** Let \(0\le 2r\le n\), let P be the product of \(n-2r\) arbitrary ample classes and M one more ample class. For a cycle z of codimension r assume
\[
                         P M\,{\rm cl}(z)=0.
\]
Then
\[
 (-1)^r\int_X P z^2\ge0,\qquad
      \int_X P z^2=0\quad\Longleftrightarrow\quad z\equiv_{\rm num}0.    \tag{1}
\]
In particular the signed intersection form is **positive definite on the image in the numerical group of cohomologically primitive algebraic classes**. No standard conjecture, divisorial Tate theorem, or equality of complementary dimensions is assumed.

The input is just the non-strict middle inequality of Theorem A in general-numerical-sign-w-4c91.md on smooth projective varieties. The new point is that the radical is tested against **all** complementary cycles, including those with no known algebraic primitive projection. An arbitrary middle test can be corrected on a blowup without changing the class, the square, or the required intersection of the primitive element being tested.

## 1. All middle tests

First let \(n=2r\) and write L for M. Degree zero is immediate. Fix an arbitrary rational codimension-r test y on X. Write in rational Chow
\[
                         L y=\sum_b c_b[Z_b],
\]
with the \(Z_b\) pairwise disjoint smooth connected subvarieties of dimension \(r-1\). Indeed the smooth degeneracy-locus construction of smooth-dimension-test-w-4c91.md, Section 3, writes any such class for \(r\ge2\) as a combination of one smooth center and a high ample complete intersection. Take the latter general so that it misses the first, since \(2(r-1)<2r\). For \(r=1\) take distinct points directly. Only the cohomological equality is needed.

Blow up all these centers, writing \(\pi:\widetilde X\to X\), and use a sufficiently small positive rational a so that
\[
                           \widetilde L=\pi^*L-a\sum_b E_b
\]
is ample. The pullback \(\widetilde z=\pi^*z\) is still primitive: each restriction of z to a center vanishes for dimension reasons. It has the same square as before and pairs to zero with any middle class pushed from the exceptional divisors.

We construct a rational algebraic correction of \(\pi^*y\) to a primitive class for \(\widetilde L\). Write \(j:E\hookrightarrow\widetilde X,\ p:E\to Z\) for one exceptional divisor and its projection, \(N=N_{Z/X}\), \(l=L|_Z\), and \(\xi=c_1(\mathcal O_E(1))\) with E the bundle of lines in N. Denote the matching coefficient by c. Put
\[
          y_r=-c/a,\qquad
          y_{s-1}=c_{r+1-s}(N)y_r-a^{-1} l\,y_s
                                    \quad (s=r,r-1,\ldots,2).
\]
Thus \(y_s\in {\rm CH}^{r-s}(Z)_{\mathbf Q}\). Add
\[
                      j_*\sum_{s=1}^r \xi^{s-1} p^* y_s                  \tag{2}
\]
for each center.

To verify the correction, \(\widetilde L|_E=l+a\xi\), omitting pullbacks. The excess formula reads
\[
               \pi^*[Z]= j_*\sum_{k=0}^r \xi^{r-k} p^* c_k(N).
\]
Hence multiplication of (2) by \(\widetilde L\) gives \(a y_r\pi^*[Z]\) plus terms at \(\xi^{s-1}\) for \(2\le s\le r\) with coefficients \(l y_s+a y_{s-1}-a c_{r+1-s}(N)y_r=0\). The constant coefficient \(l y_1-a c_r(N)y_r\) vanishes by dimension on Z. Also \((\pi^*y)|_E=0\) for the same reason. Summation gives a corrected middle test \(\widetilde y\) with \(\widetilde L\,\widetilde y=0\). This includes the empty recursion for \(r=1\).

Assume now \(\int_X z^2=0\). The middle nonnegative inequality applies to \(\widetilde z+t\widetilde y\) for every rational t. The constant term is zero, so the linear term vanishes. Thus
\[
                         0=\int_{\widetilde X}\widetilde z\widetilde y
                           =\int_X z y.
\]
As y was arbitrary, this proves the middle case. There is no estimate on the size of the correction and none is needed.

## 2. Higher dimensions and mixed weights

Let \(n>2r\), \(r>0\). Cut by sufficiently high multiples of the factors of P with smooth partial intersections, obtaining \(i:Y\hookrightarrow X\) of dimension \(2r\). The Gysin map on \(H^{2r+2}(Y)\) is injective by dual weak Lefschetz. On \(i^*M\,{\rm cl}(i^*z)\) it gives a positive multiple of \(PM\,{\rm cl}(z)=0\). Hence the class on Y is cohomologically primitive. Its square is the original weighted square multiplied by a positive integer. This proves nonnegativity. In case of equality it proves numerical vanishing on every such Y by Section 1.

We can take Y through any prescribed smooth r-fold S in X. For completeness, at high multiples the systems through S generate conormal fibers there and first jets off S by generation of the ideal at a lower twist and multiplication by very ample sections. The bad conormal rank for j equations at a given point of S has codimension \(n-r-j+1\ge r+1\). Away from S the nontransverse common zero costs \(n+1\) conditions. Thus all the partial intersections can be taken smooth. Numerical vanishing on Y gives \(\int_X z[S]=0\), and the smooth r-folds span the test group by the same degeneracy-locus construction. Thus z is numerically zero on X. The converse in (1) follows immediately from the definition. The case \(r=0\) is positive mixed volume.

## 3. Meaning of equality

Even over fields for which no comparison of homological with numerical equivalence is known, every primitive class with a nonzero numerical test has **strict** sign. This includes classes whose test has no primitive algebraic representative on X. On the rational subspace of numerical classes in the statement, extension of the form to the reals keeps strictness because its matrix in a rational basis is positive definite. We make no real primitivity assertion about arbitrary etale coefficients.

The theorem does not identify cohomological primitivity with numerical primitivity. Nor does a numerically zero class automatically vanish in cohomology in this argument. These are exactly the points left when applying (1) to the full standard conjectures.
