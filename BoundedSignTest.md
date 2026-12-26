# A sign projector in dimension 2i+1 controls all Lefschetz inverses through degree i

Paper proof. Throughout work over any algebraically closed field, with geometric rational etale cohomology at an invertible prime. Tate twists are suppressed. A correspondence is called algebraic here if its action is induced by a rational cycle. Write \(C^+\) for algebraicity of the even-degree projector and \(B_{\le i}(X)\) for the Lefschetz standard conjecture through cohomological degree i on X, for a specified polarization.

**Theorem.** Let X be a smooth projective connected n-fold with a very ample H, \(0\le i<n\). On \(A=X^2\) use \(M=(H\boxtimes H)^N\). For sufficiently large N take the geometric generic complete intersection Y of \(2(n-i)-1\) independently varying members of \(|M|\). Then
\[
                       C^+(Y)\quad\Longrightarrow\quad B_{\le i}(X).
\]
In particular the sign conjecture just for smooth projective varieties of dimension \(2i+1\) over algebraically closed fields of the given characteristic supplies all the indicated inverses in **arbitrarily high dimension**. For \(H^2\) this is a single fivefold test per X. The condition on Y is at the geometric generic point. Over an algebraic closure of a finite field it cannot be replaced in this proof by algebraicity on each closed member.

The case \(i=n-1\) over the complex numbers is Hanyong Wang's hypersurface theorem (*The standard sign conjecture and Lefschetz inverses on the square*, 15 December 2026, DOI 10.5281/zenodo.25234082, Theorem 1.1). We use his two-point incidence and tensor-rank approach. The new issues are the arbitrary power of the tensor sum and the absence of a known sign projector on X. For higher codimension, inserting the unit and restricting to a point only gives the even projector in a bounded range. Passing directly to a parity summand of the correspondence algebra on X is not justified. We address this by using the supertrace ideal just on the simple factors where a particular idempotent survives.

## 1. A sharp rank formula for all powers

Let l be nilpotent on a finite-dimensional characteristic-zero vector space F. Let \(l_0\) be its map on the associated graded for an invariant finite filtration. Put
\[
         g_k=\operatorname{rk}(l^k)-\operatorname{rk}(l_0^k)\ge0,\quad
         Q(l)=l\otimes1+1\otimes l.
\]
The rank inequality follows by taking the induced filtration on the image, or by a triangular matrix. Write \(\lambda,\mu\) for the multisets of block lengths of \(l,l_0\). For positive integers b,r write
\[
             b*r=\{|b-r|+1,\,|b-r|+3,\,\ldots,\,b+r-1\}.
\]
For every \(r\ge1\),
\[
 \operatorname{rk} Q(l)^r-\operatorname{rk} Q(l_0)^r
                   =\sum_{b\in\lambda\sqcup\mu}\ \sum_{k\in b*r} g_k .       \tag{1}
\]
In particular equality implies
\[
                         g_k=0\qquad(k\ge\lceil r/2\rceil).              \tag{2}
\]
This threshold cannot in general be decreased. If \(d=\lceil r/2\rceil>1\), take one block of length d and a complete invariant flag so the graded nilpotent is zero. The r-th powers on the tensor squares are both zero but \(g_{d-1}=1\).

For (1), the nullity on a pair of blocks a,b is
\[
 \sum_{c\in a*b}\min(c,r)
                      =\sum_{k\in b*r}\min(a,k).
\]
Indeed both sides count the Jordan blocks for the sum of the three raisings of lengths a,b,r, grouping in two different orders. Here one uses the standard Clebsch–Gordan decomposition for two irreducible \(\mathfrak{sl}_2\) modules and that the number of blocks on lengths c,r is \(\min(c,r)\). Replacing one multiset at a time, the difference of the sums of \(\min(a,k)\) upon replacing \(\lambda\) by \(\mu\) is precisely \(g_k\). The total dimensions agree. This proves (1).

For (2) suppose the left side of (1) is zero and the largest K with \(g_K>0\) satisfies \(K\ge d\). Recall \(g_0=0\), and
\[
        g_{k-1}-2g_k+g_{k+1}
                 =\#_\lambda(k)-\#_\mu(k)
\]
with the two multiplicities on the right. In particular \(K+1\) occurs in \(\lambda\). For \(r=2d\) one has \(K\in (K+1)*r\), impossible. For \(r=2d-1\ge3\), \(K-1\in (K+1)*r\), so \(g_{K-1}=0\). Thus K occurs in \(\mu\), and \(K\in K*r\), again impossible. For \(r=1\) use the first index k attaining the positive maximum of the g's. Its second difference is negative, hence k occurs in \(\mu\), contradicting (1). This proves (2).

## 2. A partial parity criterion on the square

Let \(D=2n,\ d=n-i,\ r=2d-1,\ L=c_1(H)\) and \(T=N(L_1+L_2)\) on A. Suppose there is a rational algebraic operator b of degree shift \(-2r\) on A such that
\[
                 T^r b T^r=T^r \pi_{\rm ev}(A)                           \tag{3}
\]
on the full cohomology. The right side is an assertion about the action. We do not assume either even projector algebraic. We claim that (3) implies \(B_{\le i}(X)\).

Write \(F=H^*(X)\), over the coefficient field K, and \(F=F_+\oplus F_-\) for even and odd parts as vector spaces. On \(F\otimes F\) write
\[
       M_0=(F_+\otimes F_+)\oplus(F_-\otimes F_-).
\]
Set \(q=T^r,\ e=(bq)^2\). On \(M_0\) the operator \(bq\) is idempotent, \(q e=q\), and \(e=bq\). On the odd part e is zero. Thus e is an algebraic idempotent supported on even cohomology.

Let R and S be the finite-dimensional unital K-algebras spanned by the actions of all rational correspondences of all shifts on X and A respectively. All such shifts preserve parity, and \(R\otimes R\) acts inside S. Set \(J=\operatorname{rad}R\). Let \(F_0\) be the associated graded for the filtration by \(J^a F\), and \(l_0\) the induced raising from \(l=L\). Parity gives \(F_{0,+},F_{0,-}\) without any algebraicity assumption. We prove
\[
 {\rm rk}(q|M_0)={\rm rk}\left((N Q(l_0))^r\bigm|
       (F_{0,+}\otimes F_{0,+})\oplus(F_{0,-}\otimes F_{0,-})\right).       \tag{4}
\]

Let I be the two-sided ideal in S generated by \(J\otimes R+R\otimes J\). Then
\[
                           {\rm str}_{F\otimes F}(I)=0.                  \tag{5}
\]
Indeed cyclically move the factors to test \(z\otimes a\) for \(z\in J,\ a\in R\) against a correspondence on A. Compose with \(1\otimes a\) and take the partial categorical trace over the second factor. The result is a correspondence on X, by contraction along the diagonal and pushforward. The original supertrace is the supertrace on F of a product in J, which is zero since this ideal is nilpotent. The other order of the factors works as well. This uses the standard Kunneth signs, in particular partial trace is a supertrace, and all correspondences here preserve parity.

Write \(S_0\) for the image algebra on \(M_0\), and use subscripts 0 temporarily for restrictions of ideals and idempotents. Then
\[
                             e_0 I_0\subset\operatorname{rad}(S_0).
\]
Indeed for \(u\in I\), \(a\in S\), the ordinary trace of \(a e u\) on \(M_0\) equals its supertrace on \(F\otimes F\) since it kills the odd part. It is zero by (5). For a faithful finite-dimensional matrix algebra in characteristic zero the ordinary trace radical agrees with the Jacobson radical: if \({\rm tr}(a z)=0\) for all a, then every positive power of \(az\) has zero trace as well, so \(az\) is nilpotent for all a. This gives the inclusion by the radical criterion.

Take a composition series of \(M_0\) over \(S_0\). The rank of q on the whole equals the sum of the ranks on its simple factors. Indeed \(q b q=q\) there, so the rank equals the trace of the idempotent \(bq=e\), also on every factor. On a simple factor W there are two possibilities.

* If e acts nontrivially, I kills W. Otherwise IW would be all of W by simplicity, contradicting \(e I W=0\). Thus W is semisimple on restriction to \(R\otimes R\), since it factors through \((R/J)\otimes(R/J)\), semisimple in characteristic zero.
* If e kills W, q kills W by \(q e=q\). Then q also kills every composition factor of W over \(R\otimes R\), since q itself belongs to this subalgebra.

It follows that the rank agrees with the rank on the semisimplification of \(M_0\) as an \(R\otimes R\)-module. This semisimplification is precisely the space on the right of (4) with its indicated action. Indeed the product filtration from the J-adic filtration of F has that associated graded, annihilated by \(J\otimes R+R\otimes J\), and Jordan–Hölder gives the assertion. This proves (4).

The rank difference in (4) is the sum of the two nonnegative quantities from (1), one for each parity on F. Hence both are zero. By (2),
\[
               {\rm rk} L^k={\rm rk} l_0^k\qquad(k\ge d).
\]
In a finite-dimensional unital algebra represented faithfully on F this rank equality makes \(L^k\) admit an inner inverse in R. For clarity, put \(z=L^k\), choose a lift v of an inner inverse in the semisimple quotient \(R/J\), and consider \(zv\). On the graded it is idempotent of rank \({\rm rk}(l_0^k)\). Thus its generalized 1-space on F has that dimension and is contained in \({\rm im}(z)\), hence is the full image. Its projector is a polynomial in \(zv\) with zero constant term, using the relatively prime powers of t and \(t-1\). Writing that polynomial as \(z w\) gives \(zwz=z\). Taking the homogeneous component shifting by \(-2k\) in w preserves this identity. It is still in R, since R is spanned by homogeneous correspondences. On \(H^{n+k}(X)\) this supplies the complementary inverse, so far over K.

To return to rational coefficients, insertion of 1 on the second factor of A followed by e and restriction to a point on that factor gives a rational algebraic degree-preserving endomorphism E of X which acts as the even projector in all degrees \(\le 2i\). In fact \(T^r\) is injective on A in degrees \(\le D-r=2i+1\) by hard Lefschetz, so (3) gives the assertion there. Fix \(d\le k\le n,\ j=n-k\), and a rational correspondence v of shift \(-2k\) such that \(v L^k\) is invertible on degree j. It exists by the K-linear result and polynomial density of rational coefficients in any fixed finite list of spanning correspondences. If the degree group is zero take the zero inverse. Otherwise set \(P=E\) for even j and \(P=1-E\) for odd j. The operator \(U=P v L^k\) vanishes in degrees above \(2j\) because its rightmost power does. In degrees at most \(2j\le2i\) it vanishes on the opposite parity. Its ordinary traces of all positive powers are therefore rational by the algebraic correspondence supertrace formula, with the fixed sign \((-1)^j\). Its characteristic polynomial is rational by Newton identities. After removing the power of t at zero, invert t modulo the remaining polynomial to get a rational polynomial in U inverting U on degree j. Composing with \(P v\) realizes the desired rational inverse. This proves the criterion without a global parity assumption.

## 3. The geometric generic section

Let \(m=2i+1=D-r\), write \(U:H^*(A)\to H^*(Y)\) for restriction, V for Gysin, so \(VU=T^r\). The geometric generic section is smooth and connected by Bertini and weak Lefschetz. The variable middle space
\[
                        \ker(V:H^m(Y)\to H^{m+2r}(A))
\]
is nonzero for large N. Indeed all nonmiddle Betti numbers are bounded by weak Lefschetz and duality. Adjunction and the Euler characteristic formula give
\[
 \chi(Y)=(-1)^m\binom{r+m-1}{m} N^{D}
         \int_A(L_1+L_2)^D+O(N^{D-1}),
\]
by expanding \(c(T_A)/(1+T)^r\) in degree m and multiplying by \(T^r\).

Suppose the even projector on Y is algebraic. An inducing rational cycle is defined over a finite extension of the function field of the parameter product \(|M|^r\). Push down and divide by the degree, then take closure over the base. This realizes the same action on the geometric generic fiber since the projector is invariant under conjugation, with inseparable degrees counted by their multiplicities.

On the incidence
\[
 I=\{(u,v,s_1,\ldots,s_r)\in A^2\times |M|^r:
               s_j(u)=s_j(v)=0\text{ for all }j\}
\]
the complement of \(u=v\) is an iterated projective bundle over \(A^2\setminus\Delta\), since evaluations at distinct points are independent. Its relative hyperplanes are from the parameter factors. The diagonal incidence has codimension \(D-r=m\), and is irreducible. The total incidence has the expected dimension: it is cut by \(2r\) equations with that codimension off the diagonal, and no component can be supported on the smaller diagonal stratum. By the projective bundle formula and localization, in codimension m the closure is a combination of ambient cycles with these relative hyperplanes, plus a scalar multiple of the diagonal incidence. More explicitly, lift the coefficients from \(A^2\setminus\Delta\) to the smooth \(A^2\), take their operational classes on the incidence against its fundamental cycle, and apply localization to the difference. Positive powers of parameter hyperplanes vanish on the generic fiber. Consequently
\[
                          \pi_{\rm ev}(Y)=U b V+\lambda\,1_Y
\]
for a rational algebraic operator b on A from a cycle of codimension m over the original field. The shift is \(-2r\). On the variable middle group both the left side and \(U b V\) vanish, since m is odd. Thus \(\lambda=0\). Composing with V on the left and U on the right yields exactly (3), as claimed.

## 4. Scope

The conclusion concerns all inverses in the specified range, with rational cycles over the starting algebraically closed field. There is no hypothesis on powers of X, on Kunneth projectors on X or on numerical equivalence. The argument does not supply the sign projector at the geometric generic point. In particular the theorem gives a dimension bound for a sufficient test for the Lefschetz standard conjecture. It does not assert that the indicated partial range of inverses by itself implies the sign conjecture on that geometric generic complete intersection.
