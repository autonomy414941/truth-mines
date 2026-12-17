Status: parked

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 542](https://github.com/tomato414941/truth-mines/pull/542) covers mixed high-Picard products, including the following repeated-spectrum obstruction.

## Latest checkpoint

For the primitive sextic pair with field F(sqrt(-(12-theta))), where theta satisfies t^3-t^2-3t+1, and trace coefficient ratio r=(theta-62)^2+67, a nonzero irreducible correspondence has product of projection degrees at least 79 over the complex numbers. The finite-field conclusion is for both projections separable Galois, numerically nonzero on the simple multiplicity-one summands, and reduction away from 67 and 881.

The adjoint product is a totally positive integer lambda of F, all conjugates at most the degree product by the two orthogonal projections. Over the complex numbers this uses the integral cohomology graph actions and Hodge metric. In the finite-field Galois case, the two deck groups act on the transcendental part of a common minimal model; every word acts with finite order by Esnault–Srinivas, so Schur's theorem makes the generated linear group finite. Integral group-ring actions and a group-invariant positive metric then give integrality and the same bound.

Norm valuation parity at the degree-one nonsplit branches theta=62 modulo 67 and theta=582 modulo 881 forces lambda divisible on both, since r has valuation one on each. If the projection product is at most 78, Lagrange interpolation bounds the integer coefficients of lambda=a+b theta+c theta^2 by |a|,|b|<=390 and |c|<=78. CRT with exact rational interval evaluation finds zero possible candidates. The independent checker was added to PR 542 and passed, as did the static gate. The first nonzero correspondence and arbitrary non-Galois projections in finite characteristic remain open.

## Recovered research checkpoint

### Argument — mixed-height D4 block, awaiting independent proof review

The proposed reduction for ordinary and almost ordinary CM abelian surfaces isolates a four-dimensional exceptional codimension-two component on A x B^2. The other minimal relations in degree six should follow from its exterior products and polarization contractions. The four lines of this component all need to be covered; nonvanishing on an arbitrary single local eigenline is not asserted to suffice.

A candidate route uses a curve correspondence on B x E, with B almost ordinary and E supersingular, and asks for nonzero projection to the primitive H^2(B) tensor H^1(E) component. A Frobenius polynomial in the B factor isolates the proposed target for a projected self-intersection calculation. A nonzero self-intersection on the full primitive cohomology, without this projection, is insufficient. Factorwise CM lifting of the odd-degree target via an elliptic curve is obstructed by the imaginary quadratic character. The withdrawn version of arXiv:2609.27916 is not a proof or an input here.

### Computation — finite-field candidate

For the genus-two curve y^2 = x^5 + x^3 + x^2 + 2, exact point counts are 3 over F_3 and 15 over F_9, including the point at infinity. An independent finite-field enumeration reproduced both counts. They give the genus-two Frobenius polynomial x^4 - x^3 + 3x^2 - 3x + 9 over F_3; its Newton slopes are 0, 1/2, 1/2, 1. The proposed ordinary companion over F_9 has polynomial x^4 - x^3 + x^2 - 9x + 81; its role in the construction is part of the written candidate, not an independently verified correspondence.

### Unverified next step

Construct the characteristic-three curve family and compute the target-projected intersection. One proposed sufficient route is to verify positive Gross–Schoen height together with ordinarity of the Jacobian of the base double cover, or to prove directly that the base has no nonzero homomorphisms to the unwanted factors. Neither the candidate family's required properties nor existence of the missing algebraic correspondence has been established. No new PR or Lean proof is claimed.

### Separate written obstructions, not independently reviewed

The work after PR #542 explores unbounded degree requirements for correspondences between same-spectrum non-scalar K3 pairs at fixed characteristic (with the finite field allowed to vary), and necessary conditions on a common surface, including geometric genus at least two. These are written candidates, not a construction of a correspondence. In the degree arguments distinguish projection-degree products (with a common Galois cover or the stated positivity inputs in finite characteristic) from cycle degree in a fixed projective model.


### Computational checkpoint — narrow characteristic-three gluing search

The mod-2 polynomial of the genus-two Jacobian is the fifth cyclotomic polynomial, irreducible over F_2. A gluing along 2-torsion of the type requiring a rational line in that Jacobian's 2-torsion therefore cannot start over F_3 or F_9; that necessary condition first holds over F_(3^5). This does not exclude other constructions.

An initial finite-field search over F_(3^5) tested a deterministic 24,000-element subset of the coefficient space for quartics w^4 + f(x) w^2 + f(x)^2 - (x^3-x) = 0, with f of degree at most two and projective homogenization understood. The required genus-three counts for the candidate product are 288 over F_(3^5) and 59436 over F_(3^10). Among the tested subset no smooth quartic meeting both conditions was found. This is an exploratory computation, not an exhaustive result or an independently replayed certificate. The significance of a positive result would be an explicit nonhyperelliptic seed in the isogeny class for the cylinder construction; the pencil, its base, and the target correspondence remain unverified.


### Computational checkpoint — explicit characteristic-three seed

Use F_(3^5) = F_3[t]/(t^5-t+1); encode the coefficients in the basis 1,t,...,t^4 by base-3 digits starting with the constant digit. Put f = [163,31,226] and g = [217,101,0,184,78], in increasing degree; g = f^2-(x^3-x). Homogenize w^4 + f(x) w^2 + g(x) = 0 to a plane quartic. The two branch binary quartics g and x^3-x (with their appropriate homogenizations) were checked to be squarefree. In characteristic three these conditions ensure smoothness by the partial derivatives. The quotient by w -> -w is E: y^2=x^3-x. Exact point counts are 288 over F_(3^5) and 59436 over F_(3^10), including infinity. A second implementation reproduced both point counts; that independent check did not check smoothness or the pencil. Subtracting the elliptic factor shows that the other factor has the characteristic polynomial of B over F_(3^5), so the seed Jacobian is isogenous to B x E.

### Written candidate, not independently reviewed

The computed Hasse-Witt matrix has rank one. This seed has a-number two, so an isogeny pencil stated only for a-number one cannot simply be applied to it. A possible adaptation starts from the self-dual superspecial local-local lattice and chooses an index-p lattice N containing F M with last line e1+alpha e2, where alpha^(p+1)=-1 in a standard superspecial basis. The desired identities are F N^dual = V N^dual = N, which would give a polarization kernel of type alpha_p^2 and a pencil through the seed. The global polarization construction, the base double cover and its Jacobi factor tests, and the target correspondence remain to be checked.


### Argument checkpoint — pencil through the explicit seed

The local normal form for a separably quasi-polarized superspecial rank-four Dieudonne module is given in Chia-Fu Yu, The Supersingular Loci and Mass Formulas on Siegel Modular Varieties, Lemma 4.2(1); the isotropic-line condition is also visible in Lemma 4.3. With F e_i=f_i, F f_i=p e_i and common unit pairing beta of e_i with f_i, take N=F M+W(e_1+alpha e_2), with alpha a Teichmuller lift satisfying alpha^(p+1)=-1. Then N^dual=M+W(-alpha f_1+f_2)/p and F N^dual=V N^dual=N. The ordinary summand remains unchanged. The resulting p-isogeny A_0 -> Y to the seed, endowed with the pulled-back principal polarization, has polarization kernel alpha_p^2. Its projective line of height-one subgroups gives principally polarized quotients and contains Y at the line M/N. This argument does not require the seed to have a-number one. The height-one Lie sequence gives Hodge bundle degree p-1=2 on this projective line. The smooth nonhyperelliptic seed forces the generic quotient to be a smooth nonhyperelliptic Jacobian after a field extension. This is a written argument, not an independent implementation of the moduli family.

### Still unverified

The explicit pencil's Serre-obstruction double cover, the Jacobi factor exclusions or the projected self-intersection calculation, and the resulting nonzero mixed correspondence have not been verified. The construction of the pencil alone does not identify the target cohomology component of any correspondence.


### Argument checkpoint — specialization of a generating curve correspondence

A candidate shortcut avoids computing the base double cover of the explicit pencil if one can first generate the target from curves at the geometric generic point of a suitable Newton stratum. Restrict the spread-out correspondences to a trait with finite residue field meeting the good open and the target point, and make their source curves regular semistable after base change. The closure of a cycle on the regular product with the smooth proper target has a cycle class compatible with nearby-cycle specialization. For a semistable curve the special H^1 maps injectively to generic H^1. The kernel of special H^1 to H^1 of the normalization is the weight-zero graph part, while the target adjusted by its Tate twist has weight one. Consequently this graph part contributes no Frobenius-invariant tensor in the relevant bidegree. The generic generation should persist on the normalization of the special source curves, with algebraic correspondences obtained by refined Gysin restriction of the closure to their components. This is a written specialization argument, not a verified cycle construction on the target. In particular the required generic nonzero projected class, or the monodromy making an unprojected nonzero class generate the primitive part, still requires separate proof and source checks.


### Source and argument checkpoint — route to the generic primitive component

Chai--Oort, Annals 173, Theorem 3.1 and its application in Proposition 4.2 support geometric irreducibility of the non-supersingular principally polarized Newton stratum with prime-to-p level. On the pencil through the seed, the local identities F N^dual=V N^dual=N and F N=V N=pN^dual imply that F and V carry a general line in N^dual/N to distinct lines in N/pN^dual. The coincidence condition involves Frobenius squared and is finite. The general member therefore has a-number one, while nonhyperellipticity follows from the seed and openness. These open conditions thus hold at the geometric generic point of the relevant Newton stratum.

For a compact-type genus-three pencil, the Zhang Gross--Schoen formula gives 21 deg(lambda)-6 delta_1, where delta_1 counts separating nodes with thickness. The determinant of canonical multiplication has degree 9 deg(lambda)-delta_1 and has at least double vanishing on the separating boundary by a corank-two calculation. This gives delta_1 <= 3 deg(lambda) and a strictly positive height. Zhang's theorem relating the height to the primitive Ceresa class was checked in the author text. The intended next deductions are nonzero primitive cylinder, irreducible Sp_6-monodromy, and specialization to the target. This is a written proof route with overlapping arguments in the withdrawn literature; it is not yet an independently reviewed proof or a claimed construction of the target correspondence.


### Written proof candidate — curve generation and the mixed dihedral block

For the principally polarized abelian threefold Newton stratum with slopes 0,1/2,1/2,1/2,1/2,1, Chai--Oort's non-supersingular irreducibility theorem and the Hecke stability of its smooth locus give connected geometric monodromy Sp_6. The genus-three p-rank-one curve stratum has dimension four, whereas its hyperelliptic part has dimension three (Achter--Pries in odd characteristic and Pries--Zhu in characteristic two). Hence the generic threefold here is a nonhyperelliptic Jacobian. An ordinary elliptic curve times a superspecial principally polarized surface supplies an initial point for the height-one pencil; the general line has distinct semilinear F and V images and gives a-number one. At an a-number-one point the local-local construction uses N=FM+VM, with FN=VN and FN^dual=VN^dual=N. Intermediate lattices are self-dual; this formulation avoids inferring isotropy from skew symmetry of a characteristic-two bilinear form alone.

The positive Gross--Schoen height described above detects the nonzero primitive cylinder: pull a closure of the primitive Fourier--Ceresa class back to the constant isogenous family. Fibre classes vanish, so the closure represents the height by its self-intersection, and the only Kunneth term that can contribute to its square is H^1(base) tensor H^3(threefold). Zhang's global-field hypothesis can be respected by spreading the complete construction, applying the height formula at a closed finite-field point, and using constancy of the relative intersection degree. The primitive part is the irreducible fourteen-dimensional Sp_6 representation. After finite base change its nonzero cylinder is surjective onto this part, and Lefschetz times H^1 is also generated from curves.

Under specialization to a regular semistable source curve and a smooth proper target, pullbacks of the cycle closure are compatible with nearby cycles. The dual cylinder factors through special H^1; its weight-one image misses the weight-zero graph kernel of restriction to the normalizations, so the specialized correspondences still generate. The dual source has the twist H^3(target)(2)^dual, not H^3(target)(1)^dual. This gives a candidate proof that H^3(Y)(1) is generated from H^1 of curves for every abelian threefold Y of p-rank at most one: the two p-rank-zero Newton polygons are further specializations by Oort's polarized Newton deformation theorem (Annals 152 (2000), Theorem 6.2). The reverse implication follows from the Weil slopes of H^3 for p-rank two or three, which include a slope below one.

For the mixed A,B dihedral case, apply this route to B x E with E supersingular. Using the polarization and the Tate homomorphism theorem, the cylinder generates the residual factors in H^2_tr(B) tensor H^1(E)(1) that are isomorphic to copies of H^1(A). Exterior products and contractions with the B and E pairings give the four exceptional degree-four eigenlines on A x B^2. The remaining minimum even relation tensors follow by contraction of products of those degree-four tensors. This is a written existence proof candidate, not a computed defining equation for the first cycle, nor an independent review or a claim to solve general Tate. The height/monodromy/contraction strategy overlaps Li's withdrawn arXiv:2609.27916v1, which is cited for context and not used as a theorem. Specialization to the p-rank-zero polygons is additional to the statement of that version's Theorem 1.2.


### New checkpoint

The log records explicit Weil polynomials in characteristic 67 for a simple p-rank-one abelian threefold Y and an ordinary simple fourfold W with H^1(W) appearing in H^3(Y)(1). The mixed Tate summand is not generated by divisors and cannot be lifted by compatible factorwise CM lifts. Written geometric necessary conditions on supports and the dimension-ten Honda--Tate companion argument are also recorded there. The proposed cylinder construction still awaits independent proof review; no correspondence equation is claimed.

The log further records a written (not independently reviewed) obstruction for a generic genus-three support: its induced Jacobian isogeny to Y must be inseparable, and with a-number one its degree is divisible by p^2.

See the log for the characteristic 277 abelian coefficient bounds and CM lift. The cycle is still unconstructed.
