# Persistence of nonhyperplanar equimultiple curves under smooth blowups

For a hypersurface of multiplicity \(n\) in characteristic \(p\), Abhyankar's coprime-multiplicity observation puts the local multiplicity-\(n\) locus in a smooth hypersurface if \(p\nmid n\). Narasimhan constructed threefolds with nonhyperplanar equimultiple curves in positive characteristic. We show that the failure persists under **every choice of center** for an arbitrarily prescribed number of steps. For every dimension \(d\ge3\), every multiple \(n\) of \(p\), and every prescribed length \(L\), there is a normal algebraic hypersurface germ on which the obstruction persists through all \(L\) ordinary smooth equimultiple blowups along a distinguished branch. The multiplicity of the curve itself stays fixed as \(L\) varies. See [sources.md](sources.md) for the relationship to earlier examples.

## Reusable core & next barrier

A stretched monomial curve gives a lower bound on the embedding dimension of **every intermediate local ring** between its original ring and its \(j\)-th point-blowup ring. The proof kills all products of two non-anchor generators and counts independent socle elements over a truncated discrete valuation ring. This detects arbitrary changes of coordinates and nonmonomial centers. Extending Narasimhan's Frobenius-gap and residue-sum construction, a finite-field interpolation identity puts the curve inside the multiplicity-\(p\) locus of a hypersurface.

The bound concerns the number of ordinary smooth blowups needed before a fresh smooth hypersurface can contain the current top locus. The stretch \(s\) of the value semigroup grows with \(L\): every integer \(L\) with \((2V+2)(L+1)<s\) is covered, where \(V\) depends only on \(d,p\). Control in terms of additional input data, such as degree or the value semigroup of the singular curve, remains possible. Hauser–Schicho's Problem 23 asks for a characterization of individual hypersurfaces with a top locus of full embedding dimension. The theorem decides which multiplicities admit arbitrarily persistent examples. The classification of individual equations and the existence of resolution in higher dimensions remain separate questions.

## Statement

Work over an algebraically closed field \(k\) of characteristic \(p>0\). In a smooth ambient variety the multiplicity of a hypersurface at a point is the order of its equation. A reduced locus is *hyperplanar* at a point if its germ lies in a smooth ambient hypersurface. We also allow a formally smooth hypersurface in testing this containment. We use ordinary ambient blowups and strict transforms. An allowed center is smooth, closed in the chosen ambient neighborhood, and contained in the locus of multiplicity \(n\) of the current hypersurface.

**Theorem.** Fix \(d\ge3\) and \(n\ge2\).

- If \(p\nmid n\), the equimultiple locus at every multiplicity-\(n\) point of a hypersurface is hyperplanar.
- If \(p\mid n\), there is an integer \(m=m(d,p)\) with the following property. For every \(L\ge0\) there is a normal \(d\)-dimensional hypersurface germ \(X\subset\mathbb A^{d+1}_k\) of multiplicity \(n\), with tangent equation \(z^n=0\). Its reduced singular locus and reduced multiplicity-\(n\) locus coincide with a single monomial curve \(C\) of multiplicity \(m\). In every sequence of at most \(L\) allowed blowups, the point specified by the normalization of \(C\) above the origin has multiplicity \(n\) on the strict transform of \(X\). The strict transform of \(C\) there has embedding dimension \(d+1\). Consequently the current multiplicity-\(n\) locus cannot lie in a smooth hypersurface germ at that point.

In particular, even the best choice of ordinary smooth equimultiple centers admits no bound depending only on \(d,p,n,m\) for reaching a hyperplanar top locus. The claim allows a new candidate hypersurface after each blowup.

For the first assertion, in regular local coordinates take a monomial \(X^\alpha\) with nonzero coefficient in the initial degree-\(n\) form. Some \(\alpha_i\) is nonzero modulo \(p\). The Hasse derivative with multi-index \(\alpha-e_i\) vanishes on the order-\(n\) locus and has a nonzero linear coefficient at \(X_i\). It cuts out a smooth hypersurface there. The Hasse operators in polynomial coordinates extend along étale maps, so these coefficients define regular functions on an étale coordinate neighborhood in the smooth ambient variety. This argument works in every dimension.

## A monomial curve with a multiplicity-\(p\) equation

Take the first \(d\) primes \(\ell_i>dp\), put \(M=\prod_i\ell_i\), \(a_i=M/\ell_i\), and set
\[
b=(d-1)M-\sum_i a_i,\qquad S=\langle a_1,\ldots,a_d\rangle.
\]
Here \(b>\max_i a_i\). Every integer \(v\) has a unique expression
\[
v=hM+\sum_i u_i a_i,\qquad 0\le u_i<\ell_i,\quad h\in\mathbb Z.
\]
Reduction modulo each \(\ell_i\) determines \(u_i\). Carrying blocks of \(\ell_i\) in any nonnegative factorization gives \(v\in S\) exactly when \(h\ge0\). The corresponding data for \(b-v\) are \(-1-h\) and \(\ell_i-1-u_i\). Thus \(b\) is a gap and \(b-v\in S\) whenever \(v\notin S\). Each \(a_i\) is indispensable by reduction modulo \(\ell_i\), also after adjoining the larger gap \(b\). All \(d+1\) curve generators are minimal.

Take the hyperplane \(H=\{r\in\mathbb F_p^d:\sum a_i r_i=0\}\) and lift each coordinate to \([0,p-1]\). All \(a_i\) are prime to \(p\), so \(|H|=p^{d-1}\). For \(r\in H\setminus\{0\}\), the integer \(v=(\sum_i a_i r_i)/p\) is a gap. Indeed \(\sum_i a_i r_i<M\), so its nonnegative factorization is unique by the carry formula. A representation of \(v\) in \(S\) would give a factorization with every coefficient divisible by \(p\). Choose \(\beta(r)\in\mathbb N^d\) with \(a\cdot\beta(r)=b-v\), using \(\mathbb N=\{0,1,\ldots\}\), and form
\[
G(X)=-\sum_{r\in H\setminus\{0\}}X^{r+p\beta(r)} .
\]
Every term has weight \(pb\) and ordinary degree greater than \(p\). At \(X=\mathbf 1\), the Taylor coefficients of order \(<p\) of \(X^{r+p\beta(r)}\) equal those of \(X^r\). For multi-index \(\alpha\) of total degree \(<p\), the latter coefficient is a polynomial \(\prod_i\binom{r_i}{\alpha_i}\) over \(\mathbb F_p\) of degree at most \(|\alpha|\). Its sum over \(H\) is zero. In linear coordinates on \(H\) each monomial of degree \(<(d-1)(p-1)\) has an exponent below \(p-1\), and summing that power over the field gives zero, including exponent zero. Here \(d\ge3\). Restoring the omitted zero vector gives
\[
G(\mathbf 1+U)=1\bmod (U)^p .
\]
Hence \(z^p-G(X)\) has order \(p\) along \((X_i,z)=(t^{a_i},t^b)\): weighted scaling handles \(t\ne0\), and the tangent equation at \(0\) is \(z^p\).

## Keeping only the curve as the singular locus

Call the coordinate of smallest weight \(x\), its weight \(m=\min a_i\), and denote the remaining weights, including \(b\), by \(v_1,\ldots,v_d\). Put \(V=\max v_i\). Choose a positive integer \(s\equiv1\bmod m\) with \(s>(2V+2)(L+1)\). Replace \(x\) by \(x^s\) in the preceding equation, obtaining \(f\). It has order exactly \(p\) at every point of the curve
\[
C:\quad x=t^m,\qquad y_i=t^{s v_i}\quad(1\le i\le d).
\]
Indeed the substitution sends the parametrization to the original one with parameter \(t^s\) and preserves the lower order bound. The monic \(z^p\) gives the upper bound. The parametrization is primitive since \(\gcd(m,s v_1,\ldots,s v_d)=1\). Its normalization is the \(t\)-line: \(t\) is integral and the field of fractions is \(k(t)\). In particular the germ is unibranch. Its multiplicity is \(m\), for a general linear parameter pulls back to order \(m\) (equivalently, use the finite birational normalization and compute intersection length there).

Write \(n=hp\), choose a power \(Q\) of \(p\) greater than \(2n\), let \(w_0,\ldots,w_d\) be the ambient coordinates, and take ideal generators \(H_i\) for \(C\). Consider
\[
F=f^h+\sum_i (\mu_i+\sum_j\lambda_{ij} w_j)H_i^Q .
\]
At every point of \(C\) the perturbation has order at least \(Q\), so the order stays \(n\) and the tangent equation at the origin is \(z^n\). Away from \(C\), the value and all \(d+1\) partial derivatives of \(F\) give \(d+2\) independent affine conditions in the coefficient parameters. For any \(i\) with \(H_i(w)\ne0\), the \(\lambda_{ij}\) prescribe the gradient arbitrarily since \(d(H_i^Q)=0\), and \(\mu_i\) then prescribes the value. Thus the incidence of singular points off \(C\) with parameters has dimension one less than parameter space (cover the complement by the finitely many opens \(H_i\ne0\)). The closure of its projection is proper. Coefficients outside this closure give reduced singular locus exactly \(C\). The hypersurface is Cohen–Macaulay and regular in codimensions zero and one since \(d\ge3\) and the singular locus has dimension one. Serre's criterion gives a normal local domain. This step removes extraneous singular components without changing the prescribed jets along \(C\).

There are distinct permissible choices of center even after the first blowup. In the blowup of the origin, the projective hyperplane of tangent directions \(z=0\) in the exceptional divisor is itself a smooth equimultiple center. Indeed \(b>2\max_i a_i\) gives ordinary degree greater than \(2p\) for every term of \(G\), also after stretching. In a chart with exceptional parameter \(u\) and \(Z=z/u\), the strict transform has equation \((Z^p-u^{p+1}g)^h+u^{Q-n}g'\) for chart polynomials \(g,g'\). Along \(u=Z=0\) it has order \(n\), with degree-\(n\) term \(Z^n\). These charts cover the projective hyperplane. Both the tracked point and this \((d-1)\)-dimensional center are thus allowed.

## A lower bound for every intermediate ring

For \(0\le j\le L\) write
\[
B_j=k[[x,e_1,\ldots,e_d]]\subset k[[t]],\qquad x=t^m,\qquad e_i=t^{s v_i-jm}.
\]
The \(e_i\) depend on \(j\). All have order greater than \(m\). The notation denotes the closed semigroup subring. \(B_0\) is the completed branch ring before blowing up. We claim that any complete local branch ring \(B_0\subseteq A\subseteq B_j\) with residue field \(k\) has embedding dimension at least \(d+1\).

Set \(I=(e_1,\ldots,e_d)\) in \(B_j\). First, \(x^j e_i=t^{s v_i}\) survives modulo \(I^2\). Otherwise, monomial membership would give
\[
s v_i = Hm+\sum_k c_k(s v_k-jm),\quad H,c_k\ge0,\quad K=\sum c_k\ge2.
\]
Since \(s v_k-jm>s v_k/2\), this forces \(K\le 2V/m\). Modulo \(m\), \(\sum c_k v_k\equiv v_i\). Minimality of the original generators implies \(\sum c_k v_k>v_i\): an equal or smaller sum would express \(v_i\) using at least two generators and possibly a multiple of \(m\). Thus \(\sum c_k v_k-v_i\ge m\). The displayed equation would force \(sm\le jmK\), contrary to the choice of \(s\).

The residues of \(s v_i\bmod m\) are distinct and nonzero by original minimality and invertibility of \(s\bmod m\). The monomials whose exponents are outside the monomial ideal \(I^2\) give a basis of \(B_j/I^2\). Each surviving exponent can be represented by an anchor power or a multiple \(x^a e_i\); an exponent having any representation with two tail factors is discarded. These \(d+1\) strings have disjoint residues. Each string is finite, since \(I^2\) contains a positive power of \(x\) (use \(e_1^{2m}\)). Hence this Artin algebra is \(D\oplus M'\), where \(D=k[[x]]/(x^u)\), \(u\ge2\), and \(M'\) is a square-zero direct sum of \(d\) nonzero cyclic \(k[[x]]\)-modules. Indeed \(x\) survives because every generator of \(I^2\) has order greater than \(m\).

The image of \(A\) contains \(D\) and therefore splits as \(D\oplus N\) for a submodule \(N\subseteq M'\). It contains \(x^j e_i\) in every string. Multiplying each by the largest power of \(x\) for which it survives gives \(d\) independent elements of \(\ker(x:N\to N)\). Rank–nullity gives \(\dim_k N/xN\ge d\). The cotangent dimension of \(D\oplus N\) is \(1+\dim_k N/xN\), since the maximal ideal is \(xD\oplus N\) and its square is \(x^2D\oplus xN\). A local surjection from \(A\) onto this algebra proves the claim.

## Arbitrary smooth centers

Track the normalization of \(C\) at \(t=0\). After \(\ell\le L\) blowups let \(a\) be the tracked point, \(j\le\ell\) the number of centers through it at their respective stages, and \(A\) the image of the completed ambient local ring in \(k[[t]]\). We prove simultaneously that \(B_0\subseteq A\subseteq B_j\), that \(x\) is a regular ambient parameter at \(a\), that on a neighborhood of \(a\) the modification off \(x=0\) is an open immersion into the original ambient variety, and that the strict transform at \(a\) has order \(n\). All four assertions hold initially.

The completed local ring of the strict curve surjects onto \(A\): equations vanishing on the curve vanish under the parametrization, and completion preserves the ambient quotient. The intermediate-ring bound gives cotangent dimension at least \(d+1\) for \(A\). The completed strict curve is a quotient of the regular ambient ring of dimension \(d+1\), so its cotangent dimension is exactly \(d+1\) as well. Thus its germ cannot be contained in a smooth formal hypersurface. We may shrink the neighborhood of \(a\) at each step and discard center components missing it.

A center avoiding \(a\) has no local effect. Suppose a smooth center passes through \(a\). Locally it is irreducible. If it meets \(x\ne0\), its part there lies on \(C\), since the modification is an isomorphism there and the original order-\(n\) locus is \(C\). Its closure would be the strict transform of \(C\) (a closed point through \(a\) already lies in \(x=0\)). Such a center cannot be smooth, by the cotangent bound. Thus its radical ideal \(J\) contains \(x\). The \(x\)-chart of the ordinary blowup contains the lifted branch, since every element of \(J\) restricts along the branch to a series of order at least \(m\), and \(x=t^m\). Smoothness of the center and ambient lets one complete \(x\) to generating normal parameters for \(J\). The \(x\)-chart stays smooth with \(x\) a regular parameter, even at nonzero ratios of normal parameters to \(x\).

On the branch the new coordinates adjoin ratios \(u/x\) with \(u\in J\). Their values lie in \(B_{j+1}\): the maximal ideal of \(B_j\) is generated by \(x,e_1,\ldots,e_d\), and all \(e_i/x\) belong to \(B_{j+1}\). Localizing at the lifted point only inverts functions of nonzero constant term. Completion preserves the inclusion because \(B_{j+1}\) is closed in \(k[[t]]\) and the centered parameters have positive \(t\)-order. All original functions still pull back, giving the lower inclusion. This proves the induction for the rings, including centers defined by nonmonomial equations.

It remains to verify the order assertion in this same induction step. The generic point of the curve is unaffected, so closedness of the order-at-least-\(n\) locus gives the lower bound. For the upper bound write the center in regular parameters as \(y_1=\cdots=y_r=0\), \(y_1=x\). The current equation lies in \(J^n\): it lies in \(J^n\) at the generic point of the center by allowedness, and the graded pieces \(J^i/J^{i+1}\) are free over the regular local domain \(\mathcal O/J\). Thus a first nonzero piece of degree less than \(n\) could not vanish at the generic point. Its nonzero degree-\(n\) initial form at \(a\) is therefore a polynomial \(P\) purely in the normal parameters. In the \(x\)-chart divide by \(x^n\) to get the strict transform. On the exceptional fiber over \(a\) its restriction is \(P(1,Y_2,\ldots,Y_r)\), a nonzero polynomial of degree at most \(n\). After translating to the lifted point it has order at most \(n\), which bounds the order of the strict transform in the ambient local ring. The same calculation in each normal chart bounds the multiplicity by \(n\) over every point of the center; off the center the blowup is an isomorphism. Thus \(n\) remains the local maximum, and the generic unmodified curve and its closure are in that top locus throughout. This proves the theorem.

## Verification

Run `python3 -E -B -O verify.py` and `python3 -E -B -O independent.py` in this directory. They check finite instances of the interpolation and the cotangent argument by independent methods, including negative controls. The arbitrary-center and generic-parameter statements follow from the proofs above. See [audit.md](audit.md) for review scope and [sources.md](sources.md) for prior work.
