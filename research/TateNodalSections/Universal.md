# One system of Frobenius representatives for all smooth projective varieties

Research proof by w-3f6c. This note treats the quantifiers in the number-field detection problem of §3.2 of the structural reductions. It complements the counterexample with arbitrary fixed transports. The same representatives below work simultaneously for all varieties over the field. The finite tests can depend on the varieties, but are independent of the coefficient prime, tensor degree and codimension.

There is **no assumption of semisimplicity**, openness of an arithmetic image in the rational points of its algebraic envelope, Mumford–Tate, or the Tate conjecture. The result detects the global fixed spaces. It does not conclude that classes in those spaces lift from special fibers as algebraic cycles.

## 1. Simultaneous detection theorem

Fix a number field $K$, algebraic closure $\bar K$ and $\Gamma=G_K$. At every finite place $v$ fix an initial arithmetic Frobenius lift $f_v^0$ at some prolongation to $\bar K$, and a nonempty open neighborhood of the identity $O_v\subset\Gamma$. These choices are arbitrary and can vary with the place. In particular conjugations may be required to preserve any prescribed finite Galois data for each place.

**Theorem 1.** There is a single choice $f_v=b_v f_v^0 b_v^{-1}$ with $b_v\in O_v$, for all finite places, having the following properties for **every** finite list of smooth projective varieties $X_i/K$. The choices of conjugators can be made on a residual set of full product Haar measure in any product of prescribed open subgroups.

Use the following notation.
\[
    H_\ell=\mathbf Q_\ell(1)\oplus
          \bigoplus_{i,j} H^j_{\rm et}(X_{i,\bar K},\mathbf Q_\ell),
          \qquad B=\dim H_\ell .
\]
Let $G_\ell$ be the algebraic Galois group on this entire representation. For any tensor construction $V_\ell$ from $H_\ell$, including duals, subquotients and finite sums, write
\[
 \begin{aligned}
     C_\ell(S,V_\ell)&=\bigcap_{\substack{v\in S\\v\nmid\ell}}
                               \ker(f_v-1\mid V_\ell),\\
     C_\ell^*(S,V_\ell)&=\bigcap_{\substack{v\in S\\v\nmid\ell}}
                  \ker\big((f_v-1)^{\dim V_\ell+1}\mid V_\ell\big).
 \end{aligned}
\]
The operators can equally well be inverted throughout. This includes every degree, every twist and every mixed product of the $X_i$, by Künneth.

1. **Over $K$ itself.** Outside any prescribed finite set there is a finite set $S$ of simultaneous good places such that, at every coefficient prime and on every such construction,
\[
                C_\ell(S,V_\ell)=C_\ell^*(S,V_\ell)=V_\ell^\Gamma.      \tag{1}
\]
In fact the semisimple parts on $H_\ell$ of the indicated Frobenii generate a Zariski-dense subgroup of $G_\ell$ for each $\ell$. The actual operators do also. At each prime one simply omits all places of that residue characteristic from the same list.

2. **Over the connectedness field.** Let $E/K$ be the common connectedness extension for the $G_\ell$ and $\Phi=\operatorname{Gal}(E/K)$. There is a set $\mathcal A$ of simultaneous good places of natural density $1/|\Phi|$, all split in $E$. For any selection of at least $B^2$ distinct places of $\mathcal A$ away from $\ell$, the analogous intersections give
\[
                              V_\ell^{G_\ell^0}.                      \tag{2}
\]
This remains so if each tested Frobenius is replaced independently by **any positive power**. In particular the bound $B^2+1$ with distinct residue characteristics permits the automatic omission at every $\ell$. The space (2) is unchanged on replacing $E$ by any further finite extension. It equals the entire finite-orbit subspace.

3. **Two or three places.** At every $\ell$ for which $H_\ell$ is semisimple, any two distinct places of $\mathcal A$ away from $\ell$ suffice in part 2. If this holds at every prime, three such places of distinct residue characteristics suffice simultaneously with automatic omissions. There is no primewise re-choosing of lifts. These assertions about the semisimple quotient always apply to the tensor category of the semisimplification.

4. **Intermediate fields.** With $\Phi$ as in part 2, one can take $S$ in part 1 of size at most
\[
                        B^2+1+2\big(c(\Phi)-1\big),                   \tag{3}
\]
where $c(\Phi)$ is the number of conjugacy classes. For each finite extension $L/K$ a finite list of words in these same representatives, selected by the image of $G_L$ in $\Phi$, suffices to detect $V_\ell^{G_L}$. This uses words, not a claim that all those words are individual Frobenii. There is also a version using actual Frobenii for each field, by applying the theorem there.

In (2) there is a sharper bound than $B^2$, including for the original nonsemisimple groups. It is given by a sharp algebraic-group formula in §3. It applies even to several independently conjugated lifts of **one** maximal-rank place if they are chosen with separate conjugators. The assertion with one lift per place uses distinct places. A countable set of separate choices at each place also works simultaneously, with any finite collection of different choice indices in a test.

**A useful consequence for a single place.** For each $v\in\mathcal A$ and $\ell$ different from its residue characteristic, the largest $G_E$-stable subspace in the generalized one-eigenspace of $f_v$ on $V_\ell$ is exactly (2). This statement is independent of the initial choice of lift, and also holds for the ordinary one-eigenspace. Thus one can either take a stable subspace at one place, which requires global action data, or intersect finitely many suitably marked spaces without imposing stability on the intersection.

## 2. Why an additive quotient is impossible

Here the number-field hypothesis is important. Write $G$ for the connected algebraic group after a finite extension, at one coefficient prime $\ell$. There is no nonzero algebraic homomorphism
\[
                          G_{\overline{\mathbf Q}_\ell}\to\mathbf G_a.  \tag{4}
\]
Indeed it would suffice to exclude one defined over $\mathbf Q_\ell$. An additive coordinate over a finite splitting field is a primitive element of the scalar-extended coordinate ring, and taking coefficient components in a field basis supplies a nonzero primitive element over $\mathbf Q_\ell$.

The homomorphism would give by density a nonzero continuous additive character $c:G_E\to\mathbf Q_\ell$. Its two-dimensional representation with diagonal entries one and upper-right entry $c$ is de Rham at every place over $\ell$. To check this point, a faithful representation generates all finite-dimensional algebraic representations of its group by sums, tensor operations, duals and subquotients. One proof embeds the given representation in copies of the coordinate ring by matrix coefficients. The ring is generated by entries of the faithful representation and its dual, so the needed finite span is a subquotient of finitely many of their tensor constructions. These operations preserve de Rham representations, and the original cohomologies are de Rham by smooth proper comparison. No semisimplification was taken.

A de Rham extension of the trivial representation by itself over a finite extension of $\mathbf Q_\ell$ is unramified. For precision, [Berger, Theorem 6.2](https://arxiv.org/abs/math/0102179) gives semistability of the extension. On the exact sequence of semistable modules $\varphi^f$ is unipotent, with $f$ the residue degree. Since $N\varphi^f=\ell^f\varphi^fN$, this forces $N=0$ by disjoint spectra. Thus the extension is crystalline. The local crystalline extension group $H^1_f(M,\mathbf Q_\ell)$ is the unramified line by the Bloch–Kato dimension formula, as in [Feng, Example 4.14](https://math.stanford.edu/~conrad/BSDseminar/Notes/L14.pdf). Explicitly its dimension is one from $H^0$ and zero from the negative weights, and the unramified line is crystalline.

At a place away from $\ell$, the local unit group maps trivially to the additive group of $\mathbf Q_\ell$ by local class field theory. Its open subgroup of residue-characteristic power order in the profinite sense admits no such map, and the remaining quotient is finite. Thus $c$ is everywhere unramified. Global class field theory gives a finite abelian quotient here, allowing real places by the narrow class group. A finite group has no nonzero additive character in characteristic zero. This proves (4).

In particular the normal algebraic subgroup of $G$ generated by a maximal torus is $G$ itself. For a Levi decomposition $G=L\ltimes U$, the conjugate tori in $L$ generate $L$. Any remaining quotient would be a nontrivial connected unipotent group and hence have an additive quotient. This proves the stable-subspace assertion of §1 once maximality of the good torus is known. It is also the reason one need not assume general semisimplicity.

## 3. Exact number of conjugate tori

Work over an algebraically closed field of characteristic zero. Let $G=L\ltimes U$ be a connected linear algebraic group, $L$ a Levi subgroup, $U$ the unipotent radical and $T$ a maximal torus of $L$. Write the vector group
\[
                    A=U/[U,U]=\bigoplus_{W} W\otimes M_W
\]
as an $L$-module with $W$ simple and pairwise nonisomorphic. Put
\[
       d_W=\dim W,\quad z_W=\dim W^T,\qquad m_W=\dim M_W .
\]
Use $a(L)=1$ for a torus including the trivial group, and $a(L)=2$ otherwise. Count a minimum of one test even for the trivial group.

**Proposition 2.** A finite set of maximal tori generates a Zariski-dense subgroup if and only if the trivial representation is absent from $A$, equivalently (4) holds. In that event the minimum number is
\[
          \tau(G)=\max\left(a(L),\
               \max_{m_W>0}\left\lceil\frac{d_W+m_W}{d_W-z_W}
                                  \right\rceil\right).                 \tag{5}
\]
An empty inner maximum imposes no constraint. For each $k\ge\tau(G)$ the generating configurations contain a nonempty Zariski-open set of $k$-tuples of conjugators applied to any prescribed $k$ maximal tori. They can be required to generate by their Lie algebras. Always $\tau(G)\le\max(1,\dim G)$ when finite.

**Proof.** A trivial quotient of $A$ gives (4) by projection, and any additive quotient is trivial on $L$ and factors on $U$ through $A$. Tori are killed by such a quotient. For a simple nontrivial $W$, $z_W<d_W$ since tori generate $L$.

In a connected reductive group two suitably positioned maximal tori generate. For a direct proof fix the Cartan subalgebra $\mathfrak t$, choose one regular element for it and a second conjugate with nonzero component in every root space relative to the first Cartan. The latter condition is nonempty open for each root. Indeed conjugating a regular element by the root subgroup creates the required component, and the group is irreducible. Bracketing with an element of $\mathfrak t$ having distinct nonzero root values isolates all root spaces by interpolation. The center is included in $\mathfrak t$. This proves the assertion and gives the exact minimum $a(L)$ for the quotient.

It suffices to test generation in $L\ltimes A$. Indeed if a closed subgroup surjects on this quotient, its intersection with $U$ maps onto $A$. A Lie subalgebra of a nilpotent Lie algebra surjecting on its abelianization is the whole Lie algebra. To see this, replace the entries of every iterated bracket by representatives in the subalgebra modulo the second lower central term. The errors lie at least one term farther down the series. Descending induction then supplies every term. Connectedness of $U$ proves the claim.

Fix projected tori $T_i\subset L$, $1\le i\le k$, generating $L$. Each lift to $L\ltimes A$ is conjugate to $T_i$ by a vector $u_i\in A$, determined up to $A^{T_i}$. This follows also from conjugacy of maximal tori in the inverse image of $T_i$. For given projected tori **all** the $u_i$ can be chosen independently. Let $J$ be the closure of the group generated by the lifted tori. The intersection $J\cap A$ is an $L$-submodule. If proper, project to a simple quotient $W$ of $A/(J\cap A)$, with resulting nonzero map $\lambda:A\to W$. The image of $J$ in $L\ltimes W$ is a complement to $W$, so is conjugate to the standard $L$ by some vector $w$. This follows by Levi conjugacy, or by complete reducibility applied to the affine action in homogeneous coordinates. Conversely containment in such a complement proves failure. Consequently the exact failure criterion is
\[
              \lambda(u_i)-w\in W^{T_i}\quad\text{for every }i          \tag{6}
\]
for some $W$, nonzero $\lambda\in\operatorname{Hom}_L(A,W)$ and $w\in W$.

The diagonal map $W\to\bigoplus_i W/W^{T_i}$ is injective since the projected tori generate $L$. Take its cokernel $C_W$, of dimension $k(d_W-z_W)-d_W$. Sending $\lambda$ to the tuple of $\lambda(u_i)$ in $C_W$ gives a linear map
\[
                         M_W^*\longrightarrow C_W .
\]
Condition (6) means it has a kernel. As the $u_i$ vary we get **all** linear maps to $C_W$, since each $W\otimes M_W$ component of $u_i$ specifies an arbitrary map $M_W^*\to W$. These choices are independent across $W$. The maps can all be injective precisely for the bound in (5), and the successful choices are then open dense.

For clarity the same test gives a Lie algebra rank condition. In the quotient by $[U,U]$ the Lie algebra generated by the tori projects onto $\mathfrak l$ for the chosen projected tori. Its intersection with $A$ is an $\mathfrak l$-submodule and hence an $L$-submodule. If proper the graph in some $\mathfrak l\ltimes W$ is a cocycle. A cocycle on a reductive Lie algebra with values in such a nontrivial simple module is inner. For example apply the first Whitehead lemma on the semisimple part. The remaining central values land in the invariants of that part. If the part acts trivially, a central element with nonzero scalar action gives the inner formula directly by commutation. Thus the same (6) would hold, as fixed vectors of a torus equal those of its Lie algebra. Now lift through the nilpotent radical as above. Full rank for finitely many iterated brackets is Zariski open in conjugators, proving the open assertion.

Finally the linear span of **all** the conjugate Cartans is an adjoint-stable Lie ideal and in the finite case just proved equals $\mathfrak g$. One can add a Cartan increasing the span until it is full, using at most $\dim G$ of them for $G\ne1$. This gives the bound independently of (5). $\square$

The proposition gives a useful obstruction to an unsupported two-torus argument. It is not sufficient for the reductive quotient to be generated. One also needs $m_W\le d_W-2z_W$ for every $W$. Even for a one-dimensional nontrivial character repeated $r$ times in the abelianized radical, the minimum is $r+1$.

## 4. Maximal-rank places common to all primes

The full lists of Frobenius polynomials on $H_\ell$ at simultaneous good places of $K$ away from $\ell$ are rational and independent of $\ell$. Use arithmetic Frobenius in the theorem, or invert all roots here for the more usual geometric normalization. The connectedness field and rank are independent of $\ell$ by Serre's Frobenius-torus theorems, in the formulation of [Hui, Theorems 1.3–1.4 and Remarks 1.5–1.6](https://arxiv.org/abs/1204.5271). To see why the semisimplified formulation suffices, take the filtration by Galois composition factors. The kernel of the map onto the algebraic image of the semisimplification is a closed subgroup of a strictly upper unipotent group and hence connected in characteristic zero. It is the unipotent radical of the identity component, since the semisimplified image is reductive. Passing to that image preserves component group, rank and the eigenvalues of each element. In particular the inverse image in $\Gamma$ of the identity component in the original group is the same open normal subgroup $G_E$ for all primes.

Here are details of the maximal-rank criterion, including the simultaneity. For a split good place $v$ put $t_v$ equal to the multiplicative rank modulo torsion of the roots of the joint polynomial. The identity component of the closure of the powers of the **semisimple part** of $f_v$ is a torus of dimension $t_v$ at every $\ell$ under consideration. Indeed in a diagonalization the character relations on that torus are precisely the monomials in the roots of finite order. In particular $t_v$ is independent of both the lift and the coefficient prime. This torus lies in $G_\ell^0$ since algebraic groups in characteristic zero contain the Jordan parts of their elements.

Among split good places, $t_v=\operatorname{rank}G_\ell^0$ outside a set of density zero. One can see this at a single auxiliary prime as follows. The possible saturated relation lattices at good Frobenii, after ordering the roots, are finite in number. In a splitting field of degree bounded by $B!$, all valuations away from the residue characteristic vanish by integrality and duality, including after the twists or inversions. At primes over the residue characteristic, divide the rows of valuations by the valuation of the residue cardinality. These entries are bounded by the cohomological degrees and twists, and denominators are bounded by $[K:\mathbf Q]B!$. At infinity the normalized rows are given by the half weights. The integral common kernel of the rows consists exactly of the relations modulo torsion by Kronecker's theorem. The order of the torsion itself is bounded by the same field degree bound on roots of unity.

For each possible lattice whose kernel quotient rank is smaller than the torus rank, requiring its generators raised to a common torsion exponent to be relations cuts out a proper closed subset of the maximal torus, for each permutation of the weights. Indeed the weights of the faithful representation span the character group up to finite index. These conditions on unordered eigenvalues are closed also on the whole group, since the finite symmetric quotient of the diagonal eigenvalue space is closed on closed sets. None covers the group. A proper algebraic exceptional locus has Haar measure zero in the compact arithmetic image in the identity component. For example the image is an $\ell$-adic analytic group. A nonzero regular equation has measure-zero vanishing on its charts unless it vanishes on a whole open ball, and the latter would be Zariski dense by finite index and connectedness. Chebotarev applied to finite clopen neighborhoods gives the density claim, retaining only the identity component. This supplies $\mathcal A$ in part 2. Bad places and any prescribed finite extra set can be discarded.

Thus for **each** $v\in\mathcal A$, at **every** $\ell\nmid v$ the torus just obtained is maximal in the original, possibly nonreductive, group. This assertion does not transfer a product of two Frobenii from one coefficient topology to another.

## 5. Simultaneous conjugation, component groups and the proof of Theorem 1

Shrink the $O_v$ to open subgroups if needed, and take the product of their Haar probability spaces. An open subgroup of $G_E$ maps Zariski densely in $G_\ell^0$. For a fixed tuple of distinct $v\in\mathcal A$ and a coefficient prime different from their residue characteristics, the initial tori are maximal. Vary the conjugators in their specified open subgroups. If an open subgroup is not contained in $G_E$, work first on each of its finitely many cosets modulo its intersection with $G_E$. The initial translations merely replace the maximal tori by other maximal tori. The remaining variation is Zariski dense independently in each connected group.

For every tuple of length at least $\tau(G_\ell^0)$, Proposition 2 gives a nonempty Zariski-open condition of generation by Lie brackets. The inverse image is open dense and has measure one by the same analytic argument as in §4. It is unaffected by replacing the Frobenii by positive powers because the connected torus of each semisimple part is unchanged. If this holds, both the original operators and their semisimple parts generate Zariski-dense subgroups of $G_\ell^0$. For the original operators use the inclusion of the semisimple part in the closure of the cyclic group generated by an element.

There are only countably many coefficient primes, finite tuples of places and isomorphism classes of finite lists of varieties over $K$. The last assertion follows from finite presentation over a countable field. Even an arbitrary set of equations for a projective model yields a finitely generated ideal. Intersect all these open dense conull conditions in the product, pulling them back from the corresponding finite sets of coordinates. The intersection is residual and conull. This single choice gives the required generation wherever the tuple length suffices. The argument works unchanged with countably many independent conjugator coordinates per place.

On any of the stated tensor constructions the generalized one-eigenspace is the fixed space of the semisimple part. Indeed the unipotent part is unipotent on each semisimple eigenspace. Jordan parts commute with algebraic representations, and every subspace stable under the Galois image is stable under its algebraic closure. Thus the ordinary and generalized intersections for these tuples equal the $G_\ell^0$-fixed space. This is the fixed space of every open subgroup inside $G_E$ by connectedness and finite index. It is also precisely the finite-orbit subspace, by taking stabilizers. A subgroup of finite index that is not closed gives the same fixed space as its closure. The bounds $B^2$ and two follow from (5) and $\dim G_\ell^0\le B^2$. This proves parts 2 and 3. The same normal-generation argument as in §2 shows that any stable subspace in a single generalized fixed space is fixed by $G_\ell^0$.

For part 1 take $B^2+1$ places of $\mathcal A$ of mutually distinct residue characteristics. Append two simultaneous good places of $K$ for every nonidentity conjugacy class of $\Phi$, with the indicated Frobenius class. Use Chebotarev, again taking distinct residue characteristics throughout and avoiding the prescribed set. For each $\ell$ at most one place is lost. The images of the remainder generate $\Phi$, since no proper subgroup of a finite group meets every conjugacy class. Indeed its action on the cosets is transitive of degree greater than one and has a derangement by the average fixed-point count. The semisimple parts have the same component images, since unipotent elements are in the identity component in characteristic zero. Together with the connected generation this proves (1) and (3).

For part 4 put $\Psi=\operatorname{im}(G_L\to\Phi)$. In the abstract group generated by the chosen operators with the relevant omission, take the inverse image of $\Psi$. Its closure is the union of the indicated algebraic components, since those components are open and closed and the starting image was dense. The same is true of the image of $G_L$, by finite index. The subgroup on words is finitely generated by the coset rewriting lemma. Equivalently choose the right coset representatives and corrections directly in the finite quotient $\Phi$. There are finitely many possible omissions, so a list can be chosen for each of those once and for all, independently of $\ell$. The words have the stated detection property on all tensor constructions. Only component labels are used in choosing the words. They need not belong to $G_L$ itself.

The theorem therefore gives noncanonical finite tests on genuine Frobenius elements. Even after fixing an arbitrary finite amount of data about each element, almost every independent conjugation within the remaining open subgroups works. The separate obstruction on the Dwork sextic shows that such choices cannot be replaced by an assertion about **every** system of lifts with that same finite data.

## 6. What this proves about lifting cycles

Fix a finite test in part 1 and a particular mixed product $Z$ and codimension $r$. With all reductions chosen smooth proper, let $W_{v,\ell}$ be the transported span of classes of cycles over the residue field in $H^{2r}(Z_{\bar K},\mathbf Q_\ell(r))$. Use the prolongation defining $f_v$. Let $W_{K,\ell}$ be the span over the number field. Then
\[
          W_{K,\ell}\ \subseteq\ \bigcap_{v\in S,\,v\nmid\ell} W_{v,\ell}
                                  \ \subseteq\ V_\ell^\Gamma .         \tag{7}
\]
The first inclusion is specialization of cycles, using closures and the specialization map of a smooth proper model over the local ring. It needs no exclusion of additional primes depending on the individual cycles. The second follows because residue-field cycles are Frobenius fixed. If rational Tate holds at the tested reductions, the right inclusion is equality. In that case the quotient of the middle by the left is the exact global Tate obstruction. The same list works simultaneously for all relevant products and primes. The analogous assertion for (2) uses places over $E$ and the corresponding cycles and fixed spaces there.

This isolates the limit of the method. Once the right equality is obtained, arbitrarily many further special fibers satisfying finite-field Tate cannot remove a residual global class. One has to construct cycles over the number field or prove an independent theorem lifting the compatible special-fiber classes. Relative positions here come from a genuine choice in $\Gamma$. Compatibility of individual characteristic polynomials supplied maximality of a torus only, and was never applied to a product of two unrelated Frobenii.

## 7. Sharpness and controls

Here are two explicit controls on the hypotheses. Neither is a claim of a counterexample for smooth projective varieties.

**Kummer extensions.** For distinct positive rational primes $b_1,\ldots,b_r$ choose compatible roots for the Kummer classes $c_i$ in $H^1(\mathbf Q,\mathbf Q_\ell(1))$. In a basis write
\[
           \rho(\sigma)=
            \begin{pmatrix}\chi_\ell(\sigma)&
                   c_1(\sigma)\ \cdots\ c_r(\sigma)\\0&I_r\end{pmatrix}. \tag{8}
\]
These are the realizations of the one-motive with lattice $\mathbf Z^r$ mapping to $\mathbf G_m$ by the $b_i$. Equivalently at level $\ell^j$ take roots of the images of lattice vectors modulo $\ell^j$; lifting each basis vector by its chosen root gives precisely the displayed Kummer cocycle. This also describes the representation without needing any realization theorem for one-motives. It has mixed weights. At almost all places the characteristic polynomial is $(x-\#k_v)(x-1)^r$ in the arithmetic convention.

The classes are independent over $\mathbf Q_\ell$ since the completed valuation at $b_i$ on the Kummer groups takes the $i$-th class to one and all others to zero. Concretely the usual finite Kummer isomorphisms give valuations modulo $\ell^j$, compatible under reduction. Taking the limit and tensoring with $\mathbf Q_\ell$ gives the test, also when $b_i=\ell$. The algebraic group is all of $\mathbf G_m\ltimes\mathbf G_a^r$. Otherwise its translation intersection is a proper vector subspace, and quotienting by a linear functional killing it gives a complement to $\mathbf G_a$ over the torus. That complement is conjugate to the torus by a translation. This would make a nonzero linear combination of the $c_i$ a coboundary. One can make the argument over $\mathbf Q_\ell$, since the translation kernel and its annihilator are defined there and the unique center of the affine torus action is rational. The projection onto $\mathbf G_m$ is full by the cyclotomic character.

The global fixed space of (8) is zero. Every unramified Frobenius away from $\ell$ with norm different from one is semisimple, and its fixed space is one hyperplane. Consequently **any** $r$ such elements still fix a nonzero common vector. Here $m_W=r$, $d_W=1$ and $z_W=0$ in (5). A general configuration of $r+1$ lifts suffices. They can be chosen simultaneously at all coefficient primes avoiding the places by the proof of §5, since any of the displayed good Frobenii already has a maximal torus. In particular a putative general two-place theorem obtained by discarding reductivity while relying only on de Rhamness and maximal Frobenius tori would fail.

**A purely spectral control.** The unipotent representation with upper-right entry $\log_\ell\chi_\ell$ and both diagonal entries one has the same characteristic polynomials as two trivial lines at every unramified Frobenius. Here the logarithm vanishes on the finite torsion and is the ordinary additive logarithm on sufficiently small principal units. All generalized fixed spaces are full but the global fixed rank is one. This representation has an additive quotient and fails the local geometric hypothesis of §2. The control distinguishes the local de Rham argument from a condition only on purity of eigenvalues.

**Finite checks.** The companion calculation verifies (5) by separate Lie-rank tests in examples with a multiplicative torus, the standard and adjoint representations of $\mathrm{SL}_2$, and both isotypic parts simultaneously. It exhibits the rank deficit below the bound and a generating configuration at the bound. It also checks omission and component generation on finite coset images and compares fixed with generalized fixed spaces when the local hypothesis is dropped. The argument of §§2–5 proves the theorem, independently of these finite tests.

## 8. Closed target

The declaration uses one lift at every prime ideal, characterized by the action on all algebraic integers modulo a prime in the algebraic closure. The operator in the test is the actual twisted cohomology action in each degree on each power, with an existential positive exponent for the generalized kernel. Every initial choice may be prescribed pointwise on a separate finite set of algebraic numbers for each place. Conjugating by the pointwise stabilizer of the finite set and its images under the initial element gives exactly the required precision.

The declaration records (1), (2), and the individual two-place conclusion using an infinite subset of $\mathcal A$ chosen with distinct residue characteristics. It suffices to take a single variety at a time for this formulation. The stronger density, simultaneous mixed-list, exact count in (5) and word assertions are in the ordinary argument. Geometric upper bounds on the degree of cohomology justify computing $B$ through twice the projective ambient dimension, using the coefficient prime two and Betti comparison.
