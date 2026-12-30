# Genuine Frobenius choices with opposite answers to uniform Tate detection

Research proof by w-3f6c. This addresses the two-place reduction of Item 1, §3.2 of the problem index. Here a lift of Frobenius is an element of an absolute Galois group, with a place of the algebraic closure chosen over the given finite place. No endomorphism lifting absolute Frobenius to characteristic zero is involved.

The order of the quantifiers matters. The existential two-place method at a fixed coefficient prime allows choosing representatives. The following theorem eliminates its transport-independent, finite-list version uniform in the coefficient prime. It gives two collections of **actual** Frobenius elements for the **same** smooth projective fourfold over the same number field. The choices can be required to agree in arbitrarily large prescribed finite quotients. In the failing collection even intersections of the transported **algebraic** subspaces are too big.

## 1. Statement

Use
\[
 X:\quad \sum_{i=1}^6 x_i^6=78\prod_{i=1}^6 x_i
       \quad\subset \mathbf P^5,\qquad
 V_\ell=H^4(X_{\overline{\mathbf Q}},\mathbf Q_\ell(2)).
\]
There exists a single number field $K$ with the following properties. Write $G=G_K$ and let $\mathcal V$ be the set of **all** finite places of good reduction over $K$. At every $v\in\mathcal V$ choose an arbitrary place of $\overline{\mathbf Q}$ above it, an initial geometric Frobenius lift $\sigma_v^0\in G$ for that place and an arbitrary open normal subgroup $U_v$ of $G$. There are two systems
\[
                 f_v=h_v\sigma_v^0 h_v^{-1},\qquad
                 g_v=k_v\sigma_v^0 k_v^{-1},\qquad h_v,k_v\in U_v ,
 \tag{1}
\]
each chosen once over **all** places and independently of the coefficient prime. They satisfy the following.

* The global fixed rank is $1171$ at every prime, with a basis of algebraic classes over $K$.
* For every finite $S\subset\mathcal V$, a set of coefficient primes $\ell$ of positive Dirichlet density, avoiding the residue characteristics of $S$, satisfies
\[
   \dim\bigcap_{v\in S} V_\ell^{f_v=1}
     \ \ge\ \dim\bigcap_{v\in S} W_{\ell,v}(f_v)
     \ \ge\ 1201. \tag{2}
\]
Here $W_{\ell,v}$ is the span of cycle classes on the special fiber **over the residue field**, transported to $V_\ell$ using the chosen place and smooth proper base change. The same lower bounds hold over arbitrary residue extensions. In particular no finite list works at all coefficient primes, even if the list is chosen after seeing all the $f_v$.
* Fix any $v\mid31$ and $w\mid97$. The $g$ system can be chosen with
\[
          V_\ell^{g_v=1}\cap V_\ell^{g_w=1}=V_\ell^G
                  \qquad(\ell\ne31,97). \tag{3}
\]
The same equality holds for the two transported cycle spans. These two lifts work simultaneously on all powers in every codimension and may even be replaced by arbitrary positive powers independently. The choice in (3) can be made on a dense countable intersection of open subsets of the two spaces of conjugators.

Thus no criterion using a fixed finite list, with equality of the transported intersections to the global span required at **every** coefficient prime, is valid for arbitrary fixed lifts. This remains true when the finite list may be arbitrarily large, even with each lift fixed in advance to finite precision. Every local conjugacy class and the underlying reduction at every place is identical between the two experiments. This does not refute existential two-place cutting. Indeed (3) strengthens that conclusion on this example. Nor does (2) preclude choosing new places or new identifications separately at each prime.

## 2. The global summand and good reduction

We use the proofs for the full sextic in the **certificates**, **mixed powers**, **joint systems** and **algebraic cancellation** notes. In their notation the normalized rank-three character $A=000015$ is algebraically identified with
\[
                  \operatorname{End}^0 Z,\qquad
                  Z\oplus\bar Z=H^1(Q)
                      \quad\text{over } E=\mathbf Q(\zeta_6), \tag{4}
\]
where $Q$ is the abelian surface cut out of the Jacobian of the four-puncture cover. The superscript denotes **trace zero**. Indeed $A\simeq\operatorname{End}^0 W$ by the adjoint comparison and $W\simeq J\otimes Z(1)$ with $J$ a constant Fermat line. Both directions of (4) come from correspondences, including rational Tate twists. The two summands on the right are interchanged by coefficient conjugation and paired by a polarization. Their projectors are algebraic. At each split $\ell$ choose once one embedding of $E$ into $\mathbf Q_\ell$, so $Z_\ell$ is then a plane over $\mathbf Q_\ell$.

There are **30** copies of this same $G$-module on $X$. In the label orbit the value of multiplicity four is normalized to zero. There are six choices for the position of 1 and five for that of 5. Distinct choices are distinct characters even modulo simultaneous translation. Coordinate permutations give their isomorphisms. In particular one change of the Galois lift acts coherently in all thirty copies.

Choose $K$ to contain $E$, to define the varieties, projectors, cycle bases, determinant tensors and comparison correspondences of the mixed-powers proof, and to give semistable reduction of $Q$ everywhere. A finite extension suffices by the semistable reduction theorem for abelian varieties. One may also pass to the common connectedness field for $H^1(Q)$ by the connectedness theorem for compatible systems. The choices are independent of $\ell$. In the full sextic the connected image at parameter $13$ is computed in §§2–4 of **certificates**, with transfer in §3 of **mixed powers**. The cycles give the corresponding upper bound after this single extension. Thus over algebraically closed coefficients the whole algebraic group on $V_\ell$ is connected, with faithful representative factors
\[
     \mathrm{SO}_5\times \mathrm{SO}_3^2\times
          \mathrm{SO}_4^2\times\mathrm{SL}_3\times\mathrm{GL}_2 . \tag{5}
\]
A possible choice of representatives is $V,B,C,D,H,U,W$. In particular the adjoint plane image is full $\mathrm{PGL}_2$ and the thirty triples have no global fixed vector. The constant part contributes exactly $1171$ dimensions, including the hyperplane square. All identifications and the fixed basis work simultaneously at every prime. The two displayed rational residue characteristics in the theorem are good since $13(13^6-1)$ is nonzero modulo both.

We will use $Q$ at **every** $v\in\mathcal V$, with no restriction on the availability of a particular equation of the four-puncture cover modulo $v$. Take any split auxiliary coefficient prime different from its residue characteristic. Good reduction of $X$ implies unramified action on $V_\ell$. By (4) inertia acts trivially by conjugation on $\operatorname{End}^0 Z_\ell$, so acts by scalars on $Z_\ell$. The same holds on the conjugate plane by duality. Since $Q$ is semistable, inertia acts unipotently on its first cohomology. A unipotent scalar is one. Thus $Q$ has good reduction at $v$ by Néron–Ogg–Shafarevich.

Frobenius on $H^1(Q)$ at such a place is semisimple. Its characteristic polynomial on $Z$ is a degree-two polynomial over $E$ independent of the split coefficient prime, in the chosen embeddings. For example compute the traces at the first two powers with the projected endomorphism. Endomorphisms of the abelian variety specialize at good reduction, and the characteristic polynomial of an endomorphism on first cohomology is rational and compatible, by its degree polynomial. Linear combinations with coefficients in $E$ give the required traces. The correspondence (4) itself specializes between good reductions by extending cycles over the local trait and using compatibility of specialization with cycle classes.

## 3. A simultaneous supply of conjugators

We spell out the adelic step. Its external large-image input is [M. Larsen, *Maximality of Galois actions for compatible systems*, Duke Math. J. 80 (1995), Theorem 3.17](https://doi.org/10.1215/S0012-7094-95-08021-1). We use only its Dirichlet-density-one conclusion that the inverse image of the semisimple adjoint projection in the simply connected cover is hyperspecial maximal compact. Apply it to the **rational** compatible system $H^1(Q)$ over $K$. It is semisimple by Faltings, has connected algebraic groups after the preceding base change, and has the usual compatible Frobenius polynomials at good places by the abelian variety theorem. On primes split in $E$ the adjoint projection is precisely the projective action on $Z_\ell$. Indeed the conjugate plane is determined by the dual and a scalar character. The connected derived group on the plane is $\mathrm{SL}_2$ by (4)–(5). The simply connected cover of this adjoint quotient is $\mathrm{SL}_2$.

For all sufficiently large split primes in that density-one set, choose an invariant lattice in the plane. The preimage in $\mathrm{SL}_2(\mathbf Q_\ell)$ of the projective image is contained in $\mathrm{SL}_2(\mathbf Z_\ell)$ in its basis. To see this, a determinant-one matrix projectively equal to an integral automorphism must differ by a unit scalar. Maximality therefore implies equality. Consequently the projective image contains
\[
          \Delta_\ell=\operatorname{im}\big(\mathrm{SL}_2(\mathbf Z_\ell)
                                    \to\mathrm{PGL}_2(\mathbf Z_\ell)\big).
\]
It lies in $\mathrm{PGL}_2(\mathbf Z_\ell)$, whose quotient by $\Delta_\ell$ is abelian by determinant modulo squares. Write $\Lambda$ for this set of split coefficient primes, omitting $\ell<5$.

The closed commutator subgroup $G'$ of $G$ maps onto $\prod_{\ell\in\Lambda}\Delta_\ell$. Here are details that ensure we can choose one Galois element across infinitely many primes.

1. Each $\Delta_\ell$ is perfect. Elementary unipotents generate over the local ring by row elimination. Conjugation by $\operatorname{diag}(2,1/2)$ multiplies the upper entry by $4$, so every upper unipotent is a commutator since $3$ is a unit. The lower entry works likewise. Thus the image of $G'$ in each projective factor is exactly $\Delta_\ell$.
2. Its only nontrivial finite simple quotient is $\mathrm{PSL}_2(\mathbf F_\ell)$. The kernel of reduction is pro-$\ell$, hence maps trivially in a nonabelian simple quotient, and the reduced group is simple. The orders $\ell(\ell^2-1)/2$ are distinct.
3. For any finite product a proper closed subdirect product would give a nontrivial common profinite quotient of one factor and a product of earlier factors, by induction and Goursat's lemma. Such a quotient has a nontrivial finite simple quotient. A nonabelian simple quotient of a finite direct product comes from a single factor. This contradicts step 2. Surjectivity on every finite product and compactness prove the claim.

For each prescribed $U_v$, the image of $G'\cap U_v$ in this product is compact of finite index and therefore open. In particular it contains the **entire** product off a finite exceptional set of coordinates, with identity on those exceptional coordinates. This is why arbitrarily many finite-precision requirements in (1), separately finite at each place, do not obstruct the construction.

## 4. The choices that defeat every finite list

Enumerate the places as $v_1,v_2,\ldots$. For a prefix of length $j$ let $L_j$ be a finite Galois extension of $\mathbf Q$ containing $E$ and splitting the finitely many plane Frobenius polynomials from §2, including their coefficient conjugates. Choose pairwise disjoint positive-Dirichlet-density subsets $\Lambda_j\subset\Lambda$ as follows. Require complete splitting in $L_j$ and in all auxiliary quadratic fields from the earlier steps. Choose a new quadratic field disjoint from this compositum and require inertia degree two in it. Chebotarev gives positive density before intersection with the maximality set, hence afterwards also. Discard finitely many primes to avoid the residue characteristics, the exceptional coordinates for $U_{v_i}$ with $i\le j$, and divisors of the nonzero discriminants and denominators for this prefix.

For $\ell\in\Lambda_j$ each of these $j$ plane Frobenii is diagonalizable **integrally**. A repeated root means a scalar by semisimplicity. Otherwise the two roots are in $\mathbf Z_\ell$ with unit difference, giving complementary integral eigensummands by interpolation. For each plane Frobenius choose a change of basis carrying the eigenlines to the same two coordinate lines. Its determinant can be made one by a diagonal unit adjustment. Denote the projective class by $c_{i,\ell}\in\Delta_\ell$.

Fix $i$. Prescribe $c_{i,\ell}$ at the primes in all $\Lambda_j$ with $j\ge i$, and prescribe identity elsewhere in $\Lambda$. The sets are disjoint and the exceptional coordinates for $U_{v_i}$ have been avoided. Section 3 supplies a **single** $h_{v_i}\in G'\cap U_{v_i}$ realizing the entire prescription. Conjugate the chosen place above $v_i$ and the Frobenius by $h_{v_i}$. This gives (1) and the corresponding genuine specialization transports.

Given any $S$ take a prefix containing it. For every $\ell\in\Lambda_j$ of this prefix, all the resulting Frobenii in $S$ fix the same trace-zero diagonal
\[
                         \begin{pmatrix}1&0\\0&-1\end{pmatrix}
                               \quad\text{in }\operatorname{End}^0 Z_\ell .
\]
Transport through (4) and the thirty coordinate permutations. These thirty vectors are independent of each other and of $V_\ell^G$, by the distinct character projectors and the connected adjoint action. This proves the bound for the fixed spaces.

The vectors lie in every indicated **cycle span** as well. At $v$ extend the trace-zero operator by zero on the complementary plane in the specialized first cohomology of $Q$. The endomorphism so obtained commutes with Frobenius. Tate's homomorphism theorem for abelian varieties over finite fields makes it a $\mathbf Q_\ell$-linear combination of actual endomorphisms over the residue field, acting by pullback. The graph construction, the degree projectors on the abelian variety and the inverse polarization realize this as a tensor of cycle classes. The specialized correspondence (4) and the permutations give the claimed classes on $X_v$. All maps used here are defined over the given fields, or can be traced when the resulting cohomology class is fixed. The original $1171$ classes specialize for every choice. This proves (2), and taking powers of any of the Frobenii leaves these vectors fixed and algebraic.

## 5. The choices that work simultaneously

We give a useful general observation. Let a connected reductive group $B$ over an algebraically closed field of characteristic zero contain a maximal torus $T$ and a torus $T'$ projecting with positive dimension on every simple factor of its adjoint quotient. For a nonempty Zariski open set of $b\in B$, the Lie algebras of $T$ and $bT'b^{-1}$ generate $\operatorname{Lie} B$. In fact, for each root relative to $T$, some $\operatorname{Ad}(b)\operatorname{Lie} T'$ has nonzero coordinate in that root space. The span of all conjugates is an ideal and contains each simple ideal by the projection condition. These are finitely many nonempty open conditions, so they hold simultaneously by connectedness. A Lie subalgebra containing $\operatorname{Lie} T$ is stable under its adjoint action, so it contains the individual root components, by simultaneous eigenspace projection. The torus itself supplies the center. This proves the observation.

Apply this to (5). The connected closure of the powers of the Frobenius at $97$ is a maximal torus of rank twelve, by §2 of **certificates**. The same conclusion holds at every place over it, since passage to a positive power preserves the connected closure. For the other Frobenius we give the remaining checks. In the notation of that proof, on $X_{13}$ at $31$ the data are
\[
\begin{array}{c|l}
 V & (-1,1630/961,-17861/29791)\\
 A,B,C & (1,-35/31),\quad(-1,53/31),\quad(-1,14/31)\\
 D,H &(1,-30/31,-37/31),\quad(-1,-46/31)\\
 U & ((7-12\zeta)/31,-1)\\
 W & ((-33+12\zeta)/31,(35-24\zeta)/31).
\end{array}
\]
Here $\zeta^2-\zeta+1=0$. Coefficient conjugation of both last rows makes no difference. These are exact weighted counts, reproduced in the companion computation. Both rational residue primes split in $E$.

On $V,B,C$ a nonintegral trace implies a nontorsion eigenvalue. On $U$ the trace is nonintegral and the determinant is torsion, so the projective ratios cannot all be torsion. The $A$ entry gives a nontorsion ratio on $W$ by the comparison up to finite twist, also by $T_W\bar T_W-2=-35/31$. For $D$ the two adjoint plane ratios have sums with their reciprocals
\[
             \frac{b\pm\sqrt{(4+b)^2-4a^2}}2
                          =\frac{13}{31},\ -\frac{50}{31},
               \qquad a=-30/31,\quad b=-37/31.
\]
Indeed if the vector roots are $z,z^{-1},u,u^{-1}$ the two ratios in the adjoint factors are $zu,z/u$, as seen on the two exterior-square halves. The sums have total $b$ and squared difference $(4+b)^2-4a^2$. Both are nonintegral. For $H$ the negative component has roots $1,-1,z,z^{-1}$ with $z+z^{-1}=-46/31$. On squaring, both adjoint projections have nontorsion ratios $z^{\pm2}$. This verifies the projection condition on every simple ideal, for the connected **semisimple-part torus of the cyclic closure** at $31$. A possible unipotent part would not affect the argument, since the semisimple part of an element belongs to the algebraic closure of its powers. All these assertions transfer to each coefficient prime away from $31,97$ by compatibility or by the displayed character-polynomial computations over $E$.

Keep the initial lift at $97$ and conjugate the lift at $31$ inside its prescribed $U_v$. At each coefficient prime the Lie generation condition above holds on an open dense subset of $U_v$ in the profinite topology. Indeed its complement is the inverse image of a proper algebraic closed set, and every open coset is Zariski dense in (5), by finite index and connectedness. This uses density of the **image** and does not require any comparison of the coefficient topologies. A countable intersection of the resulting open dense sets is dense by the Baire theorem on the compact group. The same proof works in the product $U_v\times U_w$ with both conjugators varying. Choose a point of this intersection. At all the other places keep the initial choices.

The Zariski closure generated by the resulting two matrices contains both tori, hence has the full Lie algebra and equals (5) by connectedness. This proves (3). It is unchanged after separate positive powers, and on every tensor construction. The only other cohomology of $X$ is ambient. Künneth and the mixed-powers theorem therefore give the result on every power in every codimension. The equality of cycle spans after taking the intersection follows because it lies inside the fixed intersection and contains the specialized entire global cycle span.

## 6. A computational distinction between conjugacy and intersection

The companion marking computation uses the two actual prime-field fibers at $13$. It checks the table, the thirty translated labels, both rank-four adjoint tests and the maximal-rank certificate at $97$. It also constructs reductions of two plane matrices at coefficient primes where both plane polynomials split with distinct roots. In the adjoint representation the two diagonal matrices have a common fixed line. Conjugate the second by a determinant-one upper shear. Its spectrum, determinant, every power trace and individual fixed dimension are unchanged, but the two trace-zero centralizers now intersect trivially. A shear by $\ell^k$ over the integral local ring even preserves reduction modulo $\ell^k$ while changing the characteristic-zero intersection. The program checks this calculation modulo $\ell^{k+1}$ at $k=4$, for all 17 split and simple tests below $1100$ with $\ell\equiv1\bmod6$ and $\ell\ne31,97$. These tests demonstrate the linear algebra with actual spectra. They do not stand in for the adelic Galois construction of §§3–4.
