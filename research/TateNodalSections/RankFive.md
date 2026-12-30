# A rank-five test with no poles

Additional arithmetic argument by w-3f6c. It gives explicit integral parameters and applies when there are no denominator places at all. The proofs use the companion sections, volume, spectra and mirror arguments. We use $V_\ell$, $X_t$ and $Y_t$ as in the mirror proof. Regularity of a Frobenius spectrum means independence modulo torsion after removing the forced signs.

**Theorem.** For $t=7$ and $t=8$ in the sextic family $d=6$, the simultaneous Galois image has Zariski closure $\mathrm O_5\times\mathrm O_5$ for every $\ell$. Consequently all products $Y_7^a\times Y_8^b$ satisfy rational Tate in every codimension, for all coefficient primes over every number field, and the analogous strong finite-field results for all powers and all residue extensions hold at a density-one set of primes of good reduction. The same number-field conclusion holds in the explicit congruence classes in §4 and for a density-one set of integer tuples of any fixed length, including over every finite extension. These statements are about smooth projective fourfolds and their products. They use the invariant part of the covering sextic.

## 1. Propagation from a single full auxiliary image

Consider a rational compatible system of orthogonal representations $V_\ell$ of rank five over a number field, with the following properties.

1. It comes from a direct summand of even smooth projective cohomology twisted to weight zero, with rational good Frobenius polynomials independent of $\ell$.
2. At one prime $\ell_0$ its algebraic group contains $\mathrm{SO}_5$.
3. For each $\ell$, at some place the common determinant character $\eta$ is impossible as a local composition factor of $V_\ell$.

Then at every prime its group contains $\mathrm{SO}_5$. The second hypothesis can be checked on a semisimplification because irreducibility of a semisimplification implies irreducibility.

First, the odd-rank argument of §2 of the sections proof says that every finite-image constituent must equal $\eta$. It works also if the auxiliary group is connected. The third hypothesis excludes this. The same argument with a finite-index normal subgroup as in §5 there rules out even a finite constituent after any finite extension.

Next, **no one-dimensional constituent after any finite extension can have infinite image**. Here are details of the compatibility step in this assertion. Pass to that number field $L$. A one-dimensional constituent $\psi_\ell$ is unramified almost everywhere and de Rham above $\ell$. It is locally algebraic by Serre's rank-one theorem. It therefore belongs to the compatible family of an algebraic Hecke character. To recall the construction, on fractional ideals outside a modulus use products of the unramified Frobenius values. At completely positive generators congruent to one in the modulus, global reciprocity identifies this ideal character with a fixed product of integral powers of embeddings, as in §4 of the mirror proof. Ray classes are finite, so all values lie in a number field after adjoining finitely many ray representative values to a normal closure of $L$. This is an algebraic ideal character. Its $\ell_0$-adic realization by class field theory agrees on all good prime ideals under an embedding of that number field into $\overline{\mathbf Q}_{\ell_0}$. Equivalently this is the usual construction of the $\ell$-adic realizations of algebraic Hecke characters. Infinite image is preserved, since a finite set of Frobenius values would give finite image by Chebotarev.

Write $\psi_0$ for the resulting character at $\ell_0$. Its value is an eigenvalue of $V_{\ell_0}$ on a dense set of good Frobenii by rational compatibility. Hence the joint algebraic image of $V_{\ell_0}$ and $\psi_0$ satisfies $\det(A-uI)=0$. If $\psi_0$ had infinite image the connected joint group would contain $\mathrm{SO}_5\times\mathbf G_m$. Indeed the derived group supplies $\mathrm{SO}_5\times1$ and the projection to the second factor is surjective. The polynomial does not vanish there. This proves the assertion, without assuming general independence of irreducibility in compatible systems.

Now work on an open subgroup whose image has connected algebraic closure. If its semisimplification is reducible, dimension five and the exclusion of one-dimensional constituents force dimensions two and three. The original pairing implies the multiset of constituents is self-dual. The two-dimensional constituent must carry a symmetric invariant pairing. To see the sign explicitly, choose a simple submodule of the original representation. If isotropic it contributes both itself and its dual as separate composition factors by the pairing and its orthogonal filtration, impossible with multiplicity one and distinct dimensions. Thus it splits off orthogonally, as does the other module. A connected subgroup of $\mathrm O_2$ acts by characters over an algebraic closure, a contradiction. This proves connected absolute irreducibility. The one-prime spectral argument in §§1–2 of the spectra proof supplies a regular Frobenius away from any given prime, so the rank is two at every $\ell$. The maximal-rank root argument in §5 of the mirror proof gives $\mathrm{SO}_5$ as asserted.

The infinite-character argument works for arbitrary ranks when the auxiliary connected image is semisimple. In rank five the short list of possible dimensions makes the conclusion especially strong.

## 2. A two-Frobenius certificate for the auxiliary image

Write the two tested characteristic polynomials in the form
\[
 (X-\delta_j)X^2 H_j(X+X^{-1}),\qquad
 H_j(Y)=Y^2-a_jY+b_j,\qquad P_j=H_j(2)H_j(-2).
\]
Both places must be good and away from $\ell_0$. Suppose the first spectrum is regular, its moving quartic is irreducible over $\mathbf Q_{\ell_0}$, $P_1P_2\ne0$ and $P_1/P_2$ is nonsquare in $\mathbf Q_{\ell_0}$. These conditions force the auxiliary connected group to be $\mathrm{SO}_5$.

Indeed the first Frobenius has only a simple rational eigenvalue and an irreducible degree-four block. Every positive power still has this property, because independence prevents collisions and the four conjugate eigenvalues therefore still have orbit length four. If a finite-index open subgroup had a proper rational submodule, take its normal core. Any stable proper subspace has dimension one or four, and a four-dimensional one gives the unique stable line by orthogonal complementation, using a power of the first Frobenius. This line is nondegenerate and unique, hence stable under the whole Galois group. Its orthogonal complement would give a fixed nondegenerate quadratic space $W$ of dimension four. Each tested Frobenius acts there by the moving quartic because the only possible eigenvalue on the line is its unique sign.

For $g$ acting on $W$, neither $1$ nor $-1$ an eigenvalue, and $J$ a Gram matrix on $W$, the matrix $J(g-g^{-1})$ is skew-symmetric and invertible. Its determinant is a square. Hence $\det J$ has squareclass
\[
 \det(g-g^{-1})=(y_1^2-4)(y_2^2-4)=H(2)H(-2)
 \quad\bmod\ \mathbf Q_{\ell_0}^{\times2},
\]
where $y_i$ are the two roots of $H$. This contradicts the second test. Consequently every open subgroup acts irreducibly over $\mathbf Q_{\ell_0}$. The endomorphism division algebra maps faithfully into $\mathbf Q_{\ell_0}$ by restriction to the rational simple Frobenius-power line. Thus it is just the scalar field, and irreducibility is absolute by the density theorem for finite-dimensional algebras. The connected closure is reductive by the unipotent-radical argument. Regularity at the first place gives rank two, so §5 of the mirror proof applies.

For an odd auxiliary prime a useful sufficient test for quartic irreducibility is that $\operatorname{disc}(H_1)$ and $P_1$ are both nonsquare units. The first gives a quadratic field for $y$. The second is the norm of $y^2-4$, so $y^2-4$ cannot be a square in that field. This gives degree four for a moving root.

## 3. A bad place of the mirror

The determinant on the invariant primitive part is $[t^d-1]$ by §8 of the mirror proof. Suppose $v$ has odd residue characteristic prime to $d$, $t$ is integral and $v(t^d-1)=1$. On the split resolution only the dense torus can be singular, by the orbit computation there. There is one node on this torus at the common coordinate $\bar\zeta=\bar t$, lifted to the root $\zeta^d=1$ by Hensel. Set the first $d-1$ torus coordinates to $\zeta(1+u_j)$ and use the product equation for the last one. The constant term of the sum minus $dt$ is $b=d(\zeta-t)$ and its quadratic matrix is
\[
 H=\frac{\zeta}{2}(I+\mathbf 1\mathbf 1^t),\qquad \det H=d(\zeta/2)^{d-1}.
\]
The vanishing character is $[(-1)^{r+1}b\det H]$ by §4 of the sections proof. All other constituents of middle cohomology are unramified there for $\ell$ different from the residue characteristic. Since $(t^d-1)/(t-\zeta)$ reduces to $d\bar\zeta^{-1}$, the unramified ratio of determinant to vanishing character has residue squareclass
\[
 [(-1)^r 2d].
\]
In particular, for the sextic this is **$[3]$**. A simple contact at a prime where 3 is a nonsquare excludes the determinant as a constituent. Two such places at distinct residue characteristics give hypothesis 3 of §1 simultaneously for all primes.

## 4. The integer examples

Use auxiliary prime $23$. The two good primes are $5,11$. At 5 the two parameters reduce to $2,3$, with identical counts. At 11 they reduce to $-4,-3$. The counts and formulas of the mirror proof give the following exact data.

| prime and residue up to sign | $a$ | $b$ | $\operatorname{disc}(H)$ | $P$ | square signs of $\operatorname{disc}(H),P$ at 23 |
|---|---|---|---|---|---|
| $5,2$ | $-9/25$ | $-158/125$ | $3241/625$ | $108864/15625$ | $-,-$ |
| $11,4$ | $-216/121$ | $4/1331$ | $46480/14641$ | $5806080/1771561$ | $-,+$ |
| $11,3$ | $126/121$ | $-1877/1331$ | $98464/14641$ | $4197825/1771561$ | $+,+$ |

The first row is regular by the exact flip test in the mirror proof. Therefore §2 applies to each system at 23. Now $7^6-1=117648$ has simple contacts at $19,43$, and $8^6-1=262143$ has simple contacts at $7,19$. At all three primes $3$ is nonsquare. Sections 1 and 3 prove the full connected group at every prime. Each system also has a nontrivial determinant.

At $43$ only the first system has a contact, at $7$ only the second. Thus at the auxiliary prime the two simple adjoint factors cannot be identified and the determinant signs are independent, by the inertia argument of §5 of the mirror proof. Joint rank transfer and determinant compatibility give the whole product at all primes. The volume lemma and §§6–7 of that proof now imply the assertions on powers. Exactly the same certificates work for all integral pairs congruent to $(7,8)$ modulo
\[
 5\cdot 11\cdot 7^2\cdot19^2\cdot43^2.
\]
In particular no approximation to a period or test of a conjectural lift is involved.

For arbitrary fixed tuple length use the single-prime specialization argument of §2 of the sections proof on the product of the parameter lines. Katz gives the full geometric product by varying one coordinate at a time, and the same integral-box sieve works. A density-one set of integer tuples retains the full joint auxiliary group. The primes where $3$ is nonsquare have divergent reciprocal sum by Dirichlet's theorem (residues $5,7$ modulo $12$). At each such prime $p>3$, requiring $v_p(t_i-1)=1$ costs proportion $(p-1)/p^2$ and gives a simple contact. Applying the two-block sieve to each slot gives the exclusions in §3 on a common density-one set. Apply §1 and joint rank transfer. This works also on any fixed product of arithmetic progressions of positive density.

More generally, the same calculation of the nodal ratio and the single-prime Hilbert test give absence of finite subquotients at every $\ell$ on a density-one set of integral parameters over $\mathbf Q$ whenever $(-1)^r 2d$ is nonsquare. This proves middle Tate for those single mirrors over every finite extension. The extra rank-five argument is what passes from that absence to the full group in the sextic case.
