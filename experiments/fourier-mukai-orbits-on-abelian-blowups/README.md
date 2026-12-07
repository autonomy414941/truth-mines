# Fourier–Mukai point supports on blowups of abelian varieties

Which subsets can occur as the support of the image of a skyscraper sheaf under a derived autoequivalence? For a blowup of a complex abelian variety along a smooth center of codimension at least two, the answer is precisely the orbits of the abelian subvarieties that translate the center into itself. Each equivalence uses one subgroup for *every* point, including points of the exceptional divisor. Every smooth projective Fourier–Mukai partner is itself a blowup of its Albanese variety. The equivalence identifies the quotient blowups and their descended centers.

## Reusable core & next barrier

For a point image, invariance under tensoring by a connected group of line bundles bounds the dimension of its Albanese image from above. Serre invariance excludes all curves contracted by the blowdown. Translations coming from the same Rouquier isomorphism supply the matching lower bound. This turns a dimension count into a description of the support over every closed point. In the converse direction, convolution by an invertible object on the acting abelian variety realizes every subgroup, even on a nonsplit torsor.

These results concern the algebraic side of homological mirror symmetry. They also constrain spherical twists on any category equivalent to this side. The next question is to describe the complexes and their gluing on the resulting correspondences, including possible scheme structure transverse to the reduced support. Constructing a mirror equivalence for these compact blowups is a separate open direction.

## Statements

Work over the complex numbers. Write $D(X)=D^b\mathrm{Coh}(X)$ and use exact complex-linear equivalences. Set
\[
 X=\mathrm{Bl}_Z A,\qquad \pi_X:X\longrightarrow A,\qquad B_X=\{a\in A:t_a Z=Z\}^0
\]
for a complex abelian variety $A$ of dimension $n$ and a nonempty smooth closed center $Z$ of pure codimension $c\ge2$. The center may be disconnected. Write $\widehat A=\mathrm{Pic}^0(A)$. All supports in the statements are reduced supports, the union of the supports of the cohomology sheaves. An abelian subvariety is connected and can be zero.

**Theorem (point images and realization).** Let $U$ be any connected smooth projective complex variety and let $F:D(U)\simeq D(X)$. There is an abelian subvariety $H_F\subseteq B_X$ such that $\mathrm{Supp}\,F(k_u)$ is exactly one $H_F$-orbit for every closed $u\in U$. Explicitly, $H_F$ is the projection to $\mathrm{Aut}^0(X)$ of the Rouquier image of $\mathrm{Pic}^0(U)$. Conversely every $H\subseteq B_X$ occurs for an autoequivalence of $D(X)$.

**Theorem (reconstruction of quotients).** Suppose also $Y=\mathrm{Bl}_W A'$ satisfies the same hypotheses and $F:D(X)\simeq D(Y)$ has Fourier–Mukai kernel $P$. Put $I=H_{F^{-1}}\subseteq B_X$ and $J=H_F\subseteq B_Y$. There is a unique isomorphism $\phi_F:X/I\to Y/J$ compatible with $\mathrm{Supp}\,P$, and
\[
 \mathrm{Supp}\,P=\{(x,y):\phi_F([x])=[y]\}.
\]
This is an equality of reduced closed subschemes. In particular $\dim I=\dim J$. The isomorphism identifies the pairs $(A/I,Z/I)$ and $(A'/J,W/J)$ up to translation on the Albanese varieties. It induces an isomorphism of the pairs $(A/B_X,Z/B_X)$ and $(A'/B_Y,W/B_Y)$ as well.

**Consequences.** All autoequivalences of $D(X)$ are standard (an isomorphism, a line-bundle twist and a shift) if and only if $B_X=0$. In that case every smooth projective Fourier–Mukai partner is isomorphic to $X$. For *every* $B_X$, $D(X)$ has no spherical objects in the sense of Seidel and Thomas. The assertions about blowups of abelian surfaces at points agree with Hu–Krah. The higher-dimensional statements include centers of positive dimension and positive-dimensional translation stabilizers. Full reference statements and sources are in [sources.md](sources.md).

## Geometry of the blowdown

The Albanese map of $X$ is $\pi_X$ up to choice of origin. Indeed a map from $X$ to an abelian variety gives a rational map from $A$ which extends across $A$ by the extension theorem for rational maps from smooth varieties to abelian varieties. The two maps agree on a dense open set, hence everywhere. In particular $\mathrm{Pic}^0(X)=\pi_X^*\widehat A$. An element of $\mathrm{Aut}^0(X)$ acts on $A$ by translation, since origin-preserving automorphisms of $A$ form a discrete group. The descended action is faithful since $\pi_X$ is an isomorphism away from $Z$. It preserves $Z$, the locus of positive-dimensional fibers. Conversely translations preserving $Z$ lift by functoriality of the blowup. These constructions identify the connected algebraic groups $\mathrm{Aut}^0(X)=B_X$. Their action on $X$ is free, as its action downstairs is by translations.

For $C\subseteq B_X$ an abelian subvariety, $Z$ is the scheme-theoretic inverse image of a smooth closed $\bar Z\subset A/C$. Indeed $A\to A/C$ is a faithfully flat $C$-torsor. The two pullbacks of $Z$ on $C\times A$ by the action and the projection agree: both are reduced and have the same closed points. Descent of the ideal gives $\bar Z$, and smoothness follows locally on the smooth surjective cover. Formation of the blowup commutes with flat base change, by the Rees algebra. Thus
\[
 X/C=\mathrm{Bl}_{\bar Z}(A/C),\qquad X=A\times_{A/C}(X/C).
\]
In particular $X\to X/C$ is a smooth proper $C$-torsor, and the orbit through any point is a closed copy of $C$. The descended center has the same codimension. This argument works without a splitting of the quotient of abelian varieties.

## How the two dimension bounds meet

By Orlov, $F$ has a perfect kernel. Write $\rho_F$ for Rouquier's algebraic group isomorphism obtained by conjugating translations (more generally connected automorphisms) and twists by algebraically trivial line bundles. Put
\[
 D=\rho_F(1\times\mathrm{Pic}^0 U)\subseteq B_X\times\widehat A,\qquad
 H=\mathrm{pr}_1 D,\qquad K=(D\cap(1\times\widehat A))^0.
\]
Popa–Schnell's isogeny theorem gives $\dim D=\dim\widehat A=n$. Consequently $\dim K=n-h$, where $h=\dim H$. For a closed $u$, put $E=F(k_u)$. All of $D$ fixes the isomorphism class of $E$. Thus $H$ preserves its support and $E\otimes\pi_X^*L\simeq E$ for $L\in K$. Also $E\otimes\omega_X\simeq E$ by compatibility with the Serre functor. Indeed $E\otimes\omega_X\simeq E[\dim U-n]$, and the degrees of nonzero cohomology of the nonzero bounded complex $E$ force $\dim U=n$.

Let $T$ be an irreducible component of the support. Choose a cohomology sheaf for which $T$ is a component and let $j:\widetilde T\to X$ be the inclusion composed with a projective resolution of singularities of the reduced variety $T$. The ordinary pullback sheaf modulo torsion has rank $s>0$: at the generic point of $T$ this follows by Nakayama. An isomorphism after a line-bundle twist persists under pullback, removal of torsion, and taking determinants on $\widetilde T$ (top exterior power followed by double dual). Hence
\[
 (j^*\omega_X)^s\simeq\mathcal O,\qquad
 (j^*\pi_X^*L)^s\simeq\mathcal O\quad(L\in K).
\]
The image of $K$ in $\mathrm{Pic}^0(\widetilde T)$ is connected and killed by $s$, so it is zero. Duality for abelian varieties shows that the composite $\widetilde T\to A\to\widehat K$ is constant: its induced map on Albanese varieties is dual to the zero pullback on $K$. Thus $\pi_X(T)$ lies in one coset of $\ker(A\to\widehat K)$, of dimension $h$.

The morphism $T\to A$ has finite fibers. Indeed, if a fiber contained a curve $C_0$, some complete integral curve on $\widetilde T$ would map onto it: take a component over $C_0$ dominating it and cut by general very ample divisors down to a multisection. On a positive-dimensional fiber of $\pi_X$, which is $\mathbb P^{c-1}$, the canonical line bundle restricts to $\mathcal O(1-c)$ by the blowup canonical formula $\omega_X=\mathcal O_X((c-1)E_{\rm exc})$. Its degree on the lifted curve would be strictly negative, contradicting torsion. We conclude $\dim T\le h$.

The connected group $H$ stabilizes each component: the closure of the image of $H\times T$ is irreducible, contains $T$, and lies in the support. Each orbit is closed of dimension $h$, so each component is a single orbit. Distinct orbits are disjoint. A complex supported on a finite disjoint union splits across the pieces: its cohomology sheaves split by support, all cross-Ext groups vanish by localization, and the truncation triangles split componentwise by induction. Since $\mathrm{End}(E)=\mathbb C$, only one orbit occurs. The translation action on $A$ also shows that an orbit in $X$ determines its connected subgroup by taking differences of its image in $A$.

## Convolution realizes every subgroup

Fix an abelian subvariety $C\subseteq B_X$. For $U_0\in D(C)$ define
\[
 T_{U_0}(G)=Ra_*(U_0\boxtimes G),\qquad a:C\times X\to X,\quad a(c,x)=c+x .
\]
For convolution $U_0*V_0=Rm_*(U_0\boxtimes V_0)$ under addition $m$ on $C$, one has $T_{U_0}T_{V_0}\simeq T_{U_0*V_0}$. Both sides push $U_0\boxtimes V_0\boxtimes G$ along $(c,d,x)\mapsto c+d+x$ by flat base change for exterior products and composition of proper pushforwards. Also $T_{k_0}$ is the identity.

Under Mukai's Fourier equivalence $D(C)\to D(\widehat C)$ the convolution goes to derived tensor product and $k_0$ goes to $\mathcal O$. Take for $U_0$ the inverse transform of an ample line bundle $M$ on $\widehat C$. Its convolution inverse is the inverse transform of $M^{-1}$. By Fourier inversion $U_0$ is a shifted vector bundle of positive rank on all of $C$: in the transform back, each degree-zero twist of $M$ has higher cohomology zero by Kodaira vanishing, and $h^0=\chi(M)=c_1(M)^{\dim C}/(\dim C)!>0$ by Riemann–Roch. Cohomology and base change gives the bundle. For the zero subgroup one can simply use $k_0$. Thus $T_{U_0}$ is an autoequivalence. At any point $x$ it takes $k_x$ to the pushforward of $U_0$ under the closed orbit embedding $C\hookrightarrow X$. Its support is exactly $C+x$, proving realization.

## Recovering the quotient and its center

For an equivalence between two blowups, the row of $\mathrm{Supp}\,P$ over $x$ equals the support of $F(k_x)$. This follows by derived restriction to $\{x\}\times Y$ and derived Nakayama at each closed $(x,y)$: tensoring the restriction further with the residue field detects the original perfect stalk. The kernel of the inverse is the transpose of the perfect dual of $P$ up to a line twist and shift, by adjunction. Perfect duality preserves support. Thus each row is one full $J$-orbit, and each column one full $I$-orbit.

Let $S$ be the reduced image in $(X/I)\times(Y/J)$. The image is closed by properness. If a pair of points belongs to the original support, its full orbit rectangle does too: first fill its column, then each resulting row. Hence both projections of $S$ are bijective on closed points. They are proper and quasi-finite, hence finite. For clarity, a finite projection of this kind onto a normal integral complex variety is an isomorphism when its source is reduced. Some irreducible component dominates, and its closed points already exhaust every fiber, so it is the whole reduced source. The generic degree is one since the function field extension is separable and on a dense open the fibers have that many distinct points. Now use normality. Both quotient blowups are smooth, so $S$ is the graph of the asserted isomorphism. Its full inverse image is smooth (it is a product of smooth torsors over that graph), and equals $\mathrm{Supp}\,P$ with its reduced structure. Equality of the dimensions of the source and target gives $\dim I=\dim J$.

An isomorphism of the quotient blowups descends via their Albanese maps to an affine isomorphism of the abelian varieties under which the loci of positive-dimensional fibers agree. These loci recover exactly the reduced smooth centers. To pass to the *full* stabilizers, take $b\in B_X$ and write $\rho_F(b,\mathcal O)=(b',L)$ with $b'\in B_Y$. The row of $P$ at $b+x$ is $b'$ plus the row at $x$, since the line twist preserves support. Thus $\phi_F$ maps each $B_X/I$-orbit into one $B_Y/J$-orbit, and the inverse gives equality. The image of its graph in $(X/B_X)\times(Y/B_Y)$ is again proper with both projections bijective on closed points. The same finite-projection argument and the Albanese description recover the full-stabilizer quotient pair.

## Why arbitrary smooth projective partners are blowups

**Theorem (closure under derived partners).** Suppose $F:D(U)\simeq D(X)$ with $U$ any connected smooth projective complex variety. Then $U$ is the blowup of $\mathrm{Alb}(U)$ along a nonempty smooth center of the same codimension as $Z$. More precisely, put $H=H_F$ and let $I$ be the automorphism projection of $\rho_F^{-1}(1\times\widehat A)$. Then $I$ acts by translations over $\mathrm{Alb}(U)$ and there is an isomorphism
\[
 U/I\simeq X/H,\qquad
 U\simeq \mathrm{Alb}(U)\times_{\mathrm{Alb}(U)/I}(X/H).
\]
The map from $X/H$ to the base in this formula is its Albanese morphism followed by an affine isomorphism. This is a necessary description of all partners. Which abelian torsor extensions in this construction give derived equivalences remains a further question.

**Proof.** Write $A_U=\mathrm{Alb}(U)$ and choose an origin for its Albanese map. The blowup has $P_1(X)=P_2(X)=1$ by birational invariance of plurigenera, and $q(X)=n$. Invariance of plurigenera under derived equivalence and Popa–Schnell give the same identities on $U$. By the birational characterization of Chen–Hacon, $U$ is birational to an abelian variety. Thus $a_U:U\to A_U$ is birational: smooth projective birational varieties have the same Albanese map up to birational identification, by extension of rational maps to abelian varieties. As for the blowup, connected automorphisms act faithfully by translations downstairs. In particular the abelian variety $I$ identifies with an abelian subvariety of $A_U$ (a faithful homomorphism of complex abelian varieties is a closed immersion). Its dimension equals $h=\dim H$: the kernels of the two projection maps from the two Picard varieties correspond under $\rho_F$, both being the intersection of the two Picard factors after identification. Those factors have equal dimension.

Choose an abelian subvariety $A_0\subset A_U$ complementary to $I$ by complete reducibility. Addition $I\times A_0\to A_U$ is a finite étale isogeny. Put $U_{A_0}=U\times_{A_U}A_0$ and $\Delta=I\cap A_0$. The pullback of $U$ to $I\times A_0$ identifies with $I\times U_{A_0}$ by $(i,v)\mapsto i\cdot v$, so $U_{A_0}$ is smooth and projective. The finite group $\Delta$ acts freely on $U_{A_0}$ over its translations on $A_0$. Its quotient $V=U_{A_0}/\Delta$ is smooth and projective over $A_0/\Delta=A_U/I$ (the tensor product of the translates of an ample bundle descends a polarization).

For $u\in U$, write $a_U(u)=i+a_0$ and set $q(u)=[(-i)\cdot u]\in V$. Changing the decomposition by $(i,a_0)\mapsto(i-d,a_0+d)$ changes the representative by $d\in \Delta$, so this formula descends from the isogeny to a morphism. The map $U_{A_0}\to V\times_{A_U/I}A_0$ is an isomorphism: over $V$ it is an equivariant map of finite étale $\Delta$-torsors. Thus, after base change by $A_0\to A_U/I$, the morphism $(a_U,q):U\to A_U\times_{A_U/I}V$ identifies with the identity on $I\times U_{A_0}$. It is an isomorphism by faithfully flat descent. In particular $q$ is an $I$-torsor, and $V=U/I$. The morphism $V\to A_U/I$ is birational, as can be checked after base change along the torsor from the birational map $a_U$ (its isomorphism locus downstairs is dense and $I$-stable). It is therefore the Albanese morphism up to translation.

The reduced kernel support is a correspondence in $U\times X$. Its image in $U\times (X/H)$ has a single point over each $u$ by the point-image theorem. It is the graph of a morphism $f:U\to X/H$ by the finite-projection argument above. As a set the original correspondence is exactly $\{(u,x): f(u)=[x]\}$. Its column at $x$ is the support of $F^{-1}(k_x)$ by adjunction. Hence every fiber of $f$ is nonempty and connected: the inverse point image is nonzero and simple and disjoint supports split. Also $I$ preserves each column since $\mathrm{Pic}^0(X)$ fixes $k_x$. Consequently $f$ descends through the torsor to a surjective morphism $g:V\to X/H$. Its fibers are connected as images of the fibers of $f$. Its source and target have the same dimension $n-h$. A dominant generically finite morphism of complex varieties of degree greater than one has a dense open of the target with disconnected finite fibers. Thus $g$ is birational.

We show that $K_V$ has degree zero on every curve contracted by $g$. For such a curve $\Gamma$, choose an integral curve $\Gamma'\subset q^{-1}(\Gamma)$ mapping onto it, using projective hyperplane sections as before. It lies in the support of one inverse point image $F^{-1}(k_x)$, namely the column over any $x$ above $g(\Gamma)$. That object is invariant under $\omega_U$. The determinant argument applied on a resolution of a support component containing $\Gamma'$ gives degree zero on $\Gamma'$ (lift once more to a dominating curve on the resolution). Since $q$ is a torsor under an abelian variety, its relative tangent bundle is trivial via infinitesimal translations. Thus $\omega_U=q^*\omega_V$ up to a constant line, proving the assertion by degrees.

We include the birational negativity argument to exclude exceptional fibers. For a birational morphism $g:V\to T$ of smooth projective complex varieties, the Jacobian gives an effective divisor $R=K_V-g^*K_T$, supported on exceptional primes. Indeed $g$ is an isomorphism over codimension-one points of the smooth target, and the Jacobian vanishes on every contracted divisor. Suppose $R$ is numerically trivial on contracted curves and nonzero. Choose a general very ample prime divisor $D_0$ on $V$ containing no exceptional component, and put $E_0=g^*(g_*D_0)-D_0$. It is effective and exceptional, and $-E_0$ is relatively ample. Its coefficient $e_j$ along each exceptional divisor is positive: each general positive-dimensional fiber of that divisor over its image meets $D_0$, so the image is contained in the Cartier divisor $g_*D_0$. Let $\lambda$ be the largest ratio of coefficients $r_j/e_j$. Take a contracted curve in an exceptional divisor attaining the maximum, through a general point away from all other exceptional divisors. Such a curve exists in a positive-dimensional projective fiber of the divisor. The effective divisor $\lambda E_0-R$ does not contain the curve, but its degree there is strictly negative. This contradiction gives $R=0$. The morphism is everywhere étale by the Jacobian criterion, so proper birationality makes it an isomorphism. The dimension-one case follows directly from normality.

Apply this to $g$. We get $V\simeq X/H$. Their Albanese maps identify $A_U/I$ with $A/H$ and identify the descended blowdown. The Cartesian square now expresses $U$ as the flat base change of $\mathrm{Bl}_{Z/H}(A/H)$; the inverse image of $Z/H$ in $A_U$ is smooth of the same codimension. This proves the theorem. The subgroup $I$ above is precisely $H_{F^{-1}}$ in the reconstruction theorem, now applicable with $U$ as a blowup. In particular all assertions about reduced kernel support and full-stabilizer quotient pairs apply to arbitrary smooth projective partners.

## Rigidity and spherical objects

If $B_X=0$, each $F(k_u)$ is supported at one point. Any bounded complex $E$ supported there with $\mathrm{End}(E)=\mathbb C$ and no negative self-Ext is a shift of the residue field. Indeed, for lowest and highest nonzero degrees $i<j$, a nonzero map $H^j(E)\twoheadrightarrow k\hookrightarrow H^i(E)$ induces a map $E\to E[i-j]$ nonzero on degree $j$, a contradiction. A single finite-length sheaf with scalar endomorphisms is killed by the maximal ideal (it acts nilpotently by scalars), hence is one-dimensional. The point-preserving Fourier–Mukai criterion (Hille–Van den Bergh, Corollary 4.3) makes $F$ an isomorphism pushforward with a line twist and a single shift. Conversely, for $B_X\ne0$ convolution constructs an autoequivalence with positive-dimensional point images.

Suppose $Q$ is spherical of degree $d$ in the sense of Seidel and Thomas. Thus $\mathrm{Ext}^*(Q,Q)\simeq H^*(S^d;\mathbb C)$ and the Serre functor satisfies $S_X(Q)\simeq Q[d]$ by the perfect pairings in the definition. Since $S_X(Q)=(Q\otimes\omega_X)[n]$ and tensoring by a line bundle preserves the extreme nonzero cohomological degrees of $Q$, we have $d=n\ge2$ and $Q\otimes\omega_X\simeq Q$. Its support is proper in $X$: full support would give a positive-rank cohomology sheaf whose determinant forces a power of $\omega_X$ to be trivial, contrary to its degree on an exceptional line. A zero-dimensional support would be a single point by simplicity, and the previous argument gives a shift of $k_x$. But $\dim\mathrm{Ext}^1(k_x,k_x)=n$, whereas $\mathrm{Ext}^1(Q,Q)=0$. So its support has positive dimension.

The spherical twist $T_Q$ is an autoequivalence. For a point off the support its evaluation triangle gives $T_Q(k_x)=k_x$, so the point-support theorem forces $H_{T_Q}=0$. Take now a closed point $x$ on a positive-dimensional component of the support. The vector-space complex $R\mathrm{Hom}(Q,k_x)$ is nonzero by derived Nakayama and perfect duality. Away from $x$ the evaluation triangle identifies $T_Q(k_x)$ with $(R\mathrm{Hom}(Q,k_x)\otimes Q)[1]$ there. It therefore has positive-dimensional support, contradicting $H_{T_Q}=0$. This excludes spherical objects even when there are nonstandard equivalences.

## Equal decomposition factors, inequivalent categories

Fix an abelian variety $D$ of dimension $d\ge2$ and an abelian variety $C$ of any dimension (possibly zero). Blow up $C\times D$ along $C\times\{0,p\}$, with $p$ of exact torsion order $m\ge2$. The connected translation stabilizer is $C$. The reconstructed quotient pair is $(D,\{0,p\})$. An affine isomorphism carrying one unordered pair to another preserves the order of its difference, since its linear part is a group isomorphism and swapping the points changes only the sign. Distinct $m$ give pairwise inequivalent derived categories. Nevertheless, for fixed $C,D$ all their Orlov blowup decompositions have the same abstract components: one $D(C\times D)$ and $d-1$ copies of $D(C\sqcup C)$. When $C$ has positive dimension, each example admits nonstandard autoequivalences.

The codimension hypothesis can be tested already on an elliptic curve. Blowing up its origin, a Cartier divisor, gives the same curve. The center has trivial connected stabilizer, yet the Poincaré equivalence to the dual elliptic curve sends a skyscraper to a line bundle with full support. In this case there is no exceptional line on which to detect the canonical degree.

## Verification

Run the two standard-library checks from this directory.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

The scripts test exact finite models and counterexamples to weakened hypotheses. The geometric assertions are proved above. [Independent review and scope of the computations](audit.md)
