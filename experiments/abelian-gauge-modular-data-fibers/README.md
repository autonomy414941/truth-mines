# Fibers of modular data for finite abelian gauge groups

Fix an odd prime \(p\), let \(K=\mathbb F_{q}\), \(q=p^m\), and regard \(A=K^3\) as an **additive** gauge group. We exhibit a single pair of modular matrices of rank \(q^3+q(q^3-1)\) and determine **all** its complex positive ribbon realizations, up to equivalence. They are prime modular categories indexed by
\[
 K^\times/\{u\mapsto\pm u^{p^j}:0\le j<m\}.
\]
Thus even for the fixed prime \(3\) there are exact fibers of unbounded size, all consisting of prime categories indistinguishable by every framed colored link with at most two components. A colored Borromean tensor separates the ribbon equivalence classes. A single identification of the simple labels works for all these link measurements at once.

## Reusable core & next barrier

For an electric-marked twisted double of an **odd-order** abelian group the complete invariant of its modular matrices is the cyclic restriction function together with the radicals of the contractions of its alternating three-character (Theorem 1). The proof splits the projective multiplier using division by two only. For the family above, the nonzero radicals are precisely the lines over \(K\). Their incidence forces every possible alternating tensor to factor through the same determinant (Theorem 2). This also excludes hidden realizations and tensor product decompositions. At even order the division by two fails. We obtain recognition with a third-component observable at all orders and describe exactly which cyclic restrictions miss a triple coefficient; the general even-order fiber of the two modular matrices remains to be classified.

These are classification results for an infinite family of modular data. The computations in the rank 11–12 catalogs concern other specific data. The results below make no change to those catalog counts. Earlier constructions and the marked braiding invariants on which this work builds are identified in [the source notes](sources.md).

## Electric labels and cocycle coordinates

Work over \(\mathbb C\), with the positive spherical structure. A Lagrangian subcategory here is isotropic (trivial twist) and equals its braided centralizer. A pointed subcategory is one in which all simple objects are invertible. Modular matrices have \(S_{00}=1/\mathcal D\), \(\mathcal D\) the positive square root of global dimension, and \(T_{00}=1\). Use the Hopf-link convention given by the positive double braiding. A data isomorphism is a simultaneous vacuum-preserving permutation of simple labels. For these particular data, any complex ribbon realization automatically has positive dimensions, since \(d_X=S_{0X}/S_{00}>0\) in their vacuum row. A fiber consists of ribbon equivalence classes realizing the data, with no chosen identification of their matrices. We write \(\mathbf e(x)=\exp(2\pi i x)\) for \(x\in\mathbb T=\mathbb R/\mathbb Z\).

Let \(\mathcal C_\omega=Z(\mathrm{Vec}_A^\omega)\), \(A\) finite abelian, with associator \(\mathbf e(\omega)\). We use the right-center convention with braiding \(X_a\otimes Y_b\to Y_b\otimes X_a\) given by the action of \(a\) on \(Y_b\) and exchange of the two vector factors. The electric objects \(E_\chi\) have degree zero and ordinary characters \(\chi\in\widehat A\). An electric marking labels these objects individually. All simples have a single degree (flux) \(a\), recovered without a chosen basis by \(S_{E_\chi X}/S_{0X}=\chi(a)\). In this convention the projective multiplier on flux \(a\) is \(\mathbf e(D_a(x,y))\), where
\[
 D_a(x,y)=\omega(x,a,y)-\omega(a,x,y)-\omega(x,y,a).
\]
The twist on a simple of degree \(a\) is its scalar projective action \(\rho(a)\). For instance this follows by taking the positive partial trace of its self-braiding, which on the underlying vector spaces is the flip followed by \(\rho(a)\) on one factor. The positive pivotal trace agrees with the ordinary trace on each homogeneous space. These conventions give
\[
 h=\operatorname{Alt}\omega,\qquad
 R(a)=\{b:h(a,b,c)=0\ \forall c\},\qquad
 q_\omega(a)=\sum_{j=0}^{o(a)-1}\omega(a,ja,a),\qquad
 \theta_X^{o(a)}=\mathbf e(-q_\omega(a)).
 \tag{1}
\]
Here \(\operatorname{Alt}\) is the signed sum over the six permutations. The last identity follows by multiplying the multipliers \(D_a(ja,a)=-\omega(a,ja,a)\). The sum telescopes on coboundaries; it measures restriction to the cyclic subgroup with its specified generator. The commutator exponent \(D_a(x,y)-D_a(y,x)=-h(a,x,y)\) is an alternating bicharacter in \(x,y\); by alternation this gives trilinearity in all variables.

A projective character on flux \(a\) vanishes off \(R(a)\) by conjugation by a basis unit with nontrivial commutator. On \(R(a)\) it is a nonzero scalar times its dimension by Schur's lemma. There are exactly \(|R(a)|\) irreducibles, all of dimension \(d_a=\sqrt{|A|/|R(a)|}\). Indeed the twisted group algebra has center spanned by the radical, a commutative semisimple twisted algebra on \(R(a)\). Its simultaneous scalar characters form a torsor for \(\widehat{R(a)}\). It has one one-dimensional central idempotent for each character; the full algebra is free on coset representatives over its center, so each simple matrix block has dimension \(|A|/|R(a)|\). In particular, for any simples of fluxes \(a,b\), the Hopf-link trace is the product of the two projective characters evaluated at \(b,a\), respectively. It is nonzero exactly for \(b\in R(a)\), since that relation is symmetric.

Use invariant factors \(A=\bigoplus_i C_{n_i}\), \(n_i\mid n_{i+1}\), generators \(e_i\), coordinates in \([0,n_i)\). The normal form of Huang–Wan–Ye, §3.2, equation (3.1), represents each cohomology class uniquely by a sum of terms (all coefficients on a term indexed first by \(i\) are taken modulo \(n_i\)):
\[
 \underbrace{\sum_i {P_i x_i\over n_i}\left\lfloor{y_i+z_i\over n_i}\right\rfloor+
 \sum_{i<j}{P_{ij}z_i\over n_i}\left\lfloor{x_j+y_j\over n_j}\right\rfloor}_{\kappa(x,y,z)}
 \quad-\sum_{i<j<k}{H_{ijk} z_i y_j x_k\over n_i}.
 \tag{2}
\]
In particular \(h(e_i,e_j,e_k)=H_{ijk}/n_i\). Values of \(q_\omega\) on \(e_i\) and \(e_i+e_j\) recover \(P_i,P_{ij}\) successively. In fact \(q(e_i)=P_i/n_i\) and
\[
 q(e_i+e_j)=P_i n_j/n_i^2+P_j/n_j+P_{ij}/n_i
 \quad(i<j)
\]
by counting the carries along a cycle of length \(n_j\). A trilinear term \(f\) contributes \(\binom{o(a)}2 f(a,a,a)\) to \(q(a)\). For odd \(|A|\) this contribution is zero, since \(o(a)f(a,a,a)=0\). Each carry term is a cup product of a character with an integral carry cocycle, and the remaining terms are trilinear cocycles. The displayed evaluations distinguish all parameter choices. Their number is the product of one factor \(n_i\) for each singleton, pair and triple with smallest index \(i\), the order of \(H^3(A,\mathbb T)\) by the cyclic-group homology calculation and Künneth. Thus \(q\) sees precisely the carry coefficients at odd order, and \((q,h)\) determines the full cohomology class at every order.

## Theorem 1. The marked modular-data fiber at odd order

For the same finite abelian group \(A\) of odd order, two electric-marked doubles have isomorphic \(S,T\) by a marking-preserving permutation **if and only if**
\[
 q_\omega(a)=q_{\omega'}(a),\qquad R_\omega(a)=R_{\omega'}(a)
 \quad\text{for every }a\in A .
 \tag{3}
\]
An identification of electric groups up to automorphism amounts to pulling back along the dual automorphism before this test.

**Proof.** The character pairing, twist powers and Hopf-link support give necessity. For sufficiency write each normal form as \(\kappa+f\) with the same \(\kappa\) and possibly different trilinear \(f\). Fix once and for all a cochain \(s_a(x)\) with \(\delta s_a=D_a^\kappa\), using \(\delta s(x,y)=s(x)+s(y)-s(x+y)\). The alternation of each carry term vanishes because the carry is symmetric in its two entries. Thus the multiplier has zero commutator and the cochain exists: its twisted algebra is commutative semisimple and any scalar representation supplies the cochain. Choose \(s_0=0\). For the trilinear part write \(L_a=D_a^f\), also trilinear in its three indices. All values of \(L\) lie in the odd torsion of \(\mathbb T\), on which halving is unique. Put
\[
 t_a(x)=\tfrac12\big(L_x(a,a)-L_a(x,x)\big).
 \tag{4}
\]
Then \(\delta t_a(x,y)=(L_a(x,y)+L_a(y,x))/2\), \(t_a(a)=0\), and \(t_a(b)+t_b(a)=0\). After removal of \(\delta(s_a+t_a)\), the multiplier is the alternating half-commutator, zero whenever one argument lies in \(R(a)\). The central characters thus label simples canonically relative to these choices by \((a,\chi)\), \(\chi\in\widehat{R(a)}\). Their scalar action on \(b\in R(a)\) is \(\mathbf e(s_a(b)+t_a(b))\chi(b)\). Consequently
\[
 \theta_{(a,\chi)}=\mathbf e(s_a(a))\chi(a),\qquad
 S_{(a,\chi),(b,\psi)}=
 {d_a d_b\over |A|}\,\mathbf e(s_a(b)+s_b(a))\,\chi(b)\psi(a)
 \quad(b\in R(a))
 \tag{5}
\]
and the other entries vanish. These formulas have the same labels and entries for both centers. They identify degree-zero characters individually. This argument applies also when \(3\mid |A|\).

For a realizability test with a proposed pointed electric Lagrangian, one can recover the carries from the twist powers, then test alternating three-characters against the required radical incidences. Vanishing on an observed pair imposes linear equations \(h(a,b,e_i)=0\) for all \(i\); a missing pair requires at least one nonzero evaluation. For each surviving form construct (2) and compare **all** entries of (5) up to a compatible label permutation. Equality is sufficient by the explicit center construction. Necessity for any realization carrying the specified Lagrangian follows from the reconstruction argument below.

## Theorem 2. An entire fiber of prime categories over a fixed prime

Let \(p,q,m,K,A\) be as above and write \(\operatorname{Tr}=\operatorname{Tr}_{K/\mathbb F_p}\). Identify \(\mathbb F_p\) additively with \(\frac1p\mathbb Z/\mathbb Z\) by \(j\mapsto j/p\). Prescribe
\[
 Q(a)=\operatorname{Tr}(a_1^2+a_2^2+a_3^2),\qquad
 h_u(a,b,c)=\operatorname{Tr}(u\det_K(a,b,c)),\quad u\in K^\times .
\]
There is a unique class with \(q_\omega=Q/p\) and \(\operatorname{Alt}\omega=h_u/p\) (here division indicates the displayed identification). Denote its center by \(\mathcal C_u\). Indeed in an \(\mathbb F_p\)-basis of \(A\) the carry parameters are the square and cross coefficients of \(Q\): for any \(a\ne0\) the \(p\) successive additions of coordinate \(a_j\) produce exactly \(a_j\) carries. The triple coefficients are prescribed independently in (2).

For \(a\ne0\) one has \(R_u(a)=Ka\). If \(a,b\) are \(K\)-independent their determinants against the third slot fill \(K\) and the trace pairing is nondegenerate. If they are dependent all determinants vanish. Formula (5) gives common \(S,T\), with \(q^3\) electric labels and \(q\) labels of dimension \(q\) at each of \(q^3-1\) other fluxes.

**Exhaustion of the fiber.** Any positive modular realization of these matrices has its fusion ring determined by Verlinde's formula. Hence the dimension-one labels form the same electric group \(E=\widehat A\); all have trivial twist and their number is \(\mathcal D=q^3\). They form an isotropic pointed symmetric subcategory (double braiding is the identity by balancing). It is Lagrangian because its squared dimension equals the global dimension. By Drinfeld–Gelaki–Nikshych–Ostrik, Theorem 4.5, a Lagrangian subcategory reconstructs a presentation as the center of a pointed category with precisely that electric subcategory. The symmetric category with trivial twist and positive dimensions is Tannakian, and its group is abelian since every representation is one-dimensional. Identifying its character group by the data identifies the reconstructed gauge group with \(A=\widehat E\). The equivalence preserves the positive ribbon structures by uniqueness of positive spherical structure. Formula (1) and the nonzero entries of \(S\) now force \(q_\omega=Q/p\) and the same radicals \(Ka\).

To recover all possible alternating forms from these radicals, let \(H\) denote any such \(\mathbb F_p\)-valued form. It annihilates \((a,ta,c)\) for all \(t\in K\). Substituting \(a+b\) shows \(H(ta,b,c)=H(a,tb,c)\). Alternation transfers scalars between any two slots. Thus \(H\) factors through \(\bigwedge^3_K K^3\) as an **additive** functional. Explicitly expand all three arguments in a \(K\)-basis and move the coefficient products to the first slot. Terms with repeated basis index vanish; the remaining terms sum to \(H((\det_K(a,b,c))e_1,e_2,e_3)\). Nondegeneracy of the field trace identifies that functional with \(x\mapsto\operatorname{Tr}(u x)\) for unique \(u\ne0\). Equation (2) gives precisely the claimed list of presentations.

**Equivalences.** A ribbon equivalence preserves the full invertible subcategory, hence transports the regular algebra \(\mathrm{Fun}(A)\) in it to the corresponding algebra. Indeed connected commutative separable algebras in \(\mathrm{Rep}(A)\) are function algebras on transitive finite \(A\)-sets; a transitive set of size \(|A|\) is regular. The equivalence thus transports right modules over this algebra as a tensor category, with tensor product over the algebra. In \(Z(\mathrm{Vec}_A^\omega)\) this module category is tensor equivalent to \(\mathrm{Vec}_A^\omega\) by the Lagrangian reconstruction theorem (equivalently, the regular algebra is the right adjoint of the forgetful functor applied to the unit). A tensor equivalence between two such pointed categories permutes their invertible simples by a group isomorphism \(M\). Its tensorator on each pair of simples is a scalar, and compatibility with the associators says that the ratio of the two associators after pullback by \(M\) is the coboundary of these scalars. Thus existence of a ribbon equivalence forces \(M^*[\omega_v]=[\omega_u]\). Conversely such an isomorphism and a coboundary induce a ribbon equivalence of the positive centers.

The \(\mathbb F_p\)-linear \(M\) permutes the \(K\)-lines because they are the radicals. For \(v\ne0\) write \(M(tv)=\sigma_v(t)M(v)\). Comparing \(v,w,v+w\) on distinct lines shows \(\sigma_v=\sigma_w=\sigma_{v+w}\) by independence of their image lines. A third line handles collinear vectors. This common map is additive, multiplicative and fixes 1, hence is a field automorphism \(\sigma\); \(M(x)=B\,\sigma(x)\) with \(B\in GL_3(K)\). Preservation of \(Q\), after changing variables by \(\sigma\), gives \(\operatorname{Tr}(z^\top(B^\top B-I)z)=0\) for every \(z\). Polarization and replacing one argument by \(t z\) for every \(t\in K\) imply \(B^\top B=I\), by nondegeneracy of trace and odd characteristic. Its determinant is \(\pm1\), both attained by diagonal isometries. Pullback of \(h_v\) then has coefficient \(\sigma^{-1}(v\det B)\). Since \((q,h)\) detects cohomology, \(\mathcal C_u\simeq\mathcal C_v\) exactly for \(u=\pm\sigma(v)\).

**Primeness.** In a Deligne decomposition into two modular factors, let \(A_1,A_2\) be the fluxes attained by simples of each embedded factor. They are subgroups (tensor products are homogeneous and nonzero, and duals negate degrees) and generate \(A\). The factors centralize each other, so every cross pair has nonzero \(S\). If both subgroups contain a nonzero vector, the common-line condition puts both inside the same \(K\)-line, contradicting generation. The factor supported at zero lies inside a symmetric category and is itself modular, so is trivial.

The orbit formula gives a fiber size of at least \((p^m-1)/(2m)\) with \(p\) fixed. For \(m=1\) the full size is \((p-1)/2\); the prime-field collisions for \(p\ge5\) are due to Luo–Tian.

## Theorem 3. Which link measurements distinguish realizations?

For every finite abelian \(A\), for simple colors \(X,Y\) in \(\mathcal C_\omega\), the invariant of any two-component oriented framed link with framings \(f,g\) and signed linking number \(\ell\), normalized to give the unknot its quantum dimension, is
\[
 \theta_X^f\theta_Y^g\sum_Z N_{XY}^Z d_Z
 \left(\frac{\theta_Z}{\theta_X\theta_Y}\right)^\ell .
 \tag{6}
\]
A knot of framing \(f\) has value \(d_X\theta_X^f\). Thus *every* common data labeling preserves all these evaluations. The matrices and the colored Borromean rings together recognize \(\mathcal C_\omega\) among all positive modular categories. The recognizing data need not specify an electric marking. Recognition means existence of a ribbon equivalence; there is no assertion that a given numerical permutation lifts to a functor.

**Proof of (6).** All degrees in a colored diagram lie in the subgroup \(P\) generated by the component fluxes, including negatives and tensor products. Restrict each half-braiding to \(P\); this gives a braided tensor functor from the full subcategory supported in \(P\) to \(Z(\mathrm{Vec}_P^{\omega|P})\). It preserves duals and the positive pivotal structure (both induced from the same graded vector spaces), hence the ribbon evaluations. This is the restriction used by Luo–Tian. An alternating three-character on a group generated by two elements is zero, so all simples of the target are invertible. Decompose the restricted colors into simples and sum their invariants by linearity per closed component. For invertible colors a crossing change between two components multiplies the invariant by their scalar double braiding or its inverse, which is exactly the change per unit of linking. A self-crossing change changes the blackboard framing by two and the double braiding of an invertible object with itself equals its squared twist (the pointed ribbon quadratic form); compensating the framing gives factor one. These statements hold also for dual orientations by duality. Thus each summand depends only on the linking matrix. Equivalently we can evaluate the closure of the \(\ell\)-th power of double braiding, with the stated framing factors. Returning to the original category, balancing makes this operator scalar \((\theta_Z/(\theta_X\theta_Y))^\ell\) on each \(Z\)-summand of \(X\otimes Y\), proving (6) including negative and zero \(\ell\).

**Recognition.** Choose an electric Lagrangian in the first category. The matching pointed subgroup in the second is closed under fusion, has trivial twist and has the Lagrangian dimension, so reconstruct as in Theorem 2. There can be other invertibles and other Lagrangians; none of them has to be preserved by all data permutations. Identify the two transported electric character groups. The twist powers now identify \(q_\omega\).

To see precisely the third measurement, use the oriented zero-framed Borromean link given by the closure of the commutator of the double braids on strands \(12\) and \(23\), in operator order \(M_{12}M_{23}M_{12}^{-1}M_{23}^{-1}\). The three-strand braid relation gives \([\sigma_1^2,\sigma_2^2]=(\sigma_1\sigma_2^{-1})^3\), the standard Borromean braid. With fixed homogeneous fluxes \(a,b,c\) the reassociation for \(M_{23}\) cancels around this pure double braid. The first and third tensor factors cancel in the commutator. On the middle factor one obtains the projective commutator of \(\rho_b(a)\) and \(\rho_b(c)\), of exponent \(D_b(a,c)-D_b(c,a)=h(a,b,c)\). The normalized invariant divided by \(d_Xd_Yd_Z\) is \(\mathbf e(h(a,b,c))\); replacing the pure braid by its inverse conjugates this phase. This is the marked three-flux observable of Wang–Levin. One representative simple at each basis flux and one measurement per increasing triple therefore suffice **given** the transported marking. Equality of the full numerical tensors supplies those measurements without a prespecified marking. Equation (2) now identifies the cocycles up to coboundary, giving the ribbon equivalence. Together with Theorem 2 this makes three the sharp universal number of link components for this class.

**Probe count in Theorem 2.** In a fixed electric identification the parameter has \(q-1\) possible nonzero values. With a basis \(b_1,\ldots,b_m\) of \(K/\mathbb F_p\), use fluxes \((b_i e_1,e_2,e_3)\); the normalized measurements read out \(\operatorname{Tr}(u b_i)\). Thus \(m\) entries suffice. In this marked family every normalized Borromean entry is a \(p\)-th root of unity and all two-component measurements agree, so even adaptive selection of such entries requires \(m\) in the worst case (\(p^{m-1}<q-1\)). This query bound concerns the flux-labeled cocycle parameter. The unmarked equivalence classes are the smaller orbit set in Theorem 2. For example, over \(K=\mathbb F_9\) that set has three elements: on exponents modulo eight the operations are adding four and multiplying by three.

## The 2-primary correction to cyclic measurements

Here is the exact kernel of \([\omega]\mapsto(q_\omega(a))_{a\in A}\), using (2) separately on each primary component. Split \(A\) into primary components; mixed-primary terms vanish in cohomology by Künneth since relatively prime groups have zero tensor and Tor products in positive degrees. Testing on elements of each component is sufficient for vanishing on all of \(A\): for an inflated term the cyclic sum on a general element is a multiple of the sum on its projection. The one- and two-index coefficients must vanish. For odd primary groups every triple coefficient is allowed. For a 2-group write \(n_i=2^{s_i}\) in nondecreasing order. A triple coefficient is unrestricted unless \(s_i=s_j=s_k\), in which case precisely the **even** coefficients belong to the kernel.

Indeed for \(o(a)=2^b>1\) the triple summand is, up to sign, \(H_{ijk}a_i a_j a_k\binom{2^b}2/2^{s_i}\). Each coordinate valuation satisfies \(v_2(a_l)\ge\max(s_l-b,0)\), with infinity at zero. For \(b>s_i\) the binomial alone suffices for integrality. For \(b<s_i\) its product with the coordinates has valuation at least \(b-1+3(s_i-b)\ge s_i\). For \(b=s_i\) a contribution can persist only at three equal heights with three odd coordinates. It then detects precisely the parity of \(H_{ijk}\). Testing the sum of those three basis vectors isolates that coefficient. In particular for every elementary abelian 2-group, \(S,T\) alone recognize its center with any twist among positive modular realizations, by transporting an electric Lagrangian as in Theorem 3. This kernel describes cyclic measurements; Hopf-link support can still distinguish triples in its kernel.

## Smallest nonpointed ranks with a pointed Lagrangian

The preceding criteria give the following low-rank consequence. A positive modular category with a pointed Lagrangian is pointed if its rank is less than 22. At rank 22 there are exactly five nonpointed ribbon classes of this kind, each recognized by its own \(S,T\) among positive modular realizations. More generally fix an odd prime \(p\) and require the pointed Lagrangian to have \(p\)-power order. The smallest nonpointed rank is \(r_p=p^3+p(p^3-1)\). At that rank there are seven nonpointed sets of matrices. Five have singleton fibers and two have fibers of size \((p-1)/2\) (so all seven are singletons for \(p=3\)). This counts the numerical data on the first nonpointed stratum; the underlying categories of gauge order \(8\) and \(p^3\) were previously classified by Goff–Mason–Ng and Maya–Mejía Castaño–Uribe, respectively.

Indeed, by reconstruction the gauge group \(A\) is abelian. Nonpointedness requires \(h\ne0\), so at least one primary component has generator rank at least three. Hence \(|A|\ge8\); if \(A\) is a \(p\)-group, \(|A|\ge p^3\). Each nonzero \(a\) belongs to its own radical and the rank is \(|A|+\sum_{a\ne0}|R(a)|\). This gives the bounds \(3|A|-2\) in general and \(|A|+p(|A|-1)\) for a \(p\)-group. Equality at the smallest rank requires \(A=(C_p)^3\), with \(p=2\) for the absolute minimum. Conversely any nonzero volume form on this group has \(R(a)=\mathbb F_p a\) for all \(a\ne0\), so the bound is attained and the electric labels are all the invertibles.

At \(p=2\) identify \(q_\omega\) with a Boolean function vanishing at zero. Equation (2) gives its three linear, three square-free quadratic and one cubic coefficient. For nonzero \(h\) the cubic coefficient is 1, equivalently the support has odd cardinality (sum the Boolean polynomial over all eight inputs). Linear isomorphism classes are the orbits of odd subsets of the seven nonzero vectors. Sizes 1, 5 and 7 each give one orbit, since distinct nonzero vectors are independent in a pair. Size 3 gives two orbits, lines of the Fano plane and bases. These five functions distinguish the five data because every label identification maps the group of invertibles to itself. Conversely equality after a linear change identifies the cohomology classes by the 2-primary result above.

At odd \(p\), the same radicals occur for every nonzero volume coefficient. By Theorem 1 the unmarked matrices correspond exactly to the isometry class of the quadratic form \(Q\) determined by the cyclic restrictions. There are seven classes, classified by rank and, in positive rank, the discriminant square class of the nonsingular quotient. For each form the categorical parameter is the nonzero volume coefficient modulo determinants of its isometries. For a singular form these determinants attain every nonzero scalar by scaling one radical direction. For each of the two nonsingular forms the determinants are exactly \(\{\pm1\}\), with the negative sign realized by a reflection. This recovers the prime-field cohomology orbits in §1.1 of Maya–Mejía Castaño–Uribe and identifies their precise modular-data fibers.

## Replay and scope

From this directory run the two standard-library programs. Failed checks raise exceptions, including when optimization is enabled.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

The first checks finite-field incidence, the fiber count, the rank-22 orbits, the Borromean braid and projective phases. The independent program tests finite cocycle and representation identities from a separate implementation. The proofs handle general groups and ranks; the finite computations are controls. See [sources](sources.md) for the literature boundaries and [audit](audit.md) for the independent reviews.
