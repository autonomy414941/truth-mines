# Rotation obstructions to fillings of projective-plane caps

Three of the twelve common-generator fixed-point data in Weimin Chen's Theorem 1.3 cannot occur. For each of the three, the boundary character used in the construction of Theorem 1.1 cannot extend over a strong symplectic filling. For two of the graphs, $\Gamma_{11,1}$ and $\Gamma_{13,1}$, changing how the cyclic covers of the three singularities are identified still cannot produce a symplectic rational homology projective plane. For $\Gamma_{7,3}$ a different identification passes both the surface monodromy test and the fixed-point tests. It gives a counterexample to a generator-selection step in the proof of Theorem 1.3.

## Reusable core & next barrier

On the boundary of a symplectic cap, pair a cyclic covering character with the first Chern class of the contact planes. Each isolated quotient singularity of complex weights $(a,b)$ contributes a common nonzero factor times $1/a+1/b$ over $\mathbb F_p$. Changing the local identification of the deck group multiplies this contribution and *every branch monodromy at that singularity* by the same unit. This gives two linear equations for the local identifications. An equivariant signature test can then be applied to the surviving weights. For $\Gamma_{7,3}$ the surviving assignment actually has projective-linear weights, so both tests are exhausted there. This leaves open the filling question for that assignment, ordinary strong fillability without a prescribed covering, and existence of an exotic symplectic projective plane.

## Statements

Use the caps $\overline P_\Gamma$ and contact boundaries $(Y_\Gamma,\xi_{\rm LM})$ of Chen, Fig. 1 and §4. Fix an odd prime $p$, a generator $g$ of $C_p$, and $\zeta=\exp(2\pi i/p)$. A weight pair $(a,b)$ means the eigenvalues of $g$ on the compatible complex tangent space are $\zeta^a,\zeta^b$. Interchanging coordinates preserves the pair. Replacing $g$ by $g^k$ multiplies **all** pairs by $k$. A *marking* below identifies the local deck groups with a single $C_p$ on the truncated cap. We consider covers connected over every lens link, with their standard smooth branched completions. A different choice of generator at just one singularity can change the marking.

Chen's condition (i) asks that the boundary character extend to the filling $W$, defining its cover $\widetilde W$. Condition (ii) requires $H_1(W;\mathbb Q)=0$ and an isomorphism $H_2(Y;\mathbb Q)\to H_2(W;\mathbb Q)$. Condition (iii) requires $H_1(\widetilde W;\mathbb Q)=0$.

**Theorem 1 (the three prescribed covers).** In cases (3)(iii), (4)(i), and (5)(i) of Chen's Theorem 1.3, no closed symplectic four-manifold has a symplectic $C_p$-action with precisely the given isolated fixed points and the indicated complex weights. For any cap covering with these weights, the corresponding boundary character $\rho$ of Lemma 4.4 fails condition (i) of Theorem 1.1 on every strong symplectic filling of $(Y_\Gamma,\xi_{\rm LM})$. No homological conditions on the filling are required.

**Theorem 2 (changing the marking).** For the cap and branch incidence of $\Gamma_{11,1}$, every marking fails condition (i) on every strong filling. For $\Gamma_{13,1}$, no marking can meet (i)–(iii) simultaneously. For $\Gamma_{7,3}$ there is exactly one assignment of the three local deck identifications up to common scaling that satisfies both surface monodromy and the determinant congruence of Theorem 1. Its weights at the simple cusp, node, and reducible singularity are respectively $(2,3),(6,4),(1,5)$. These weights also pass the projective-plane signature test. Uniqueness concerns the local identifications only.

### The boundary calculation

Write $L(a,b)=S^3/C_p$ for the quotient having the stated unitary action, oriented as the boundary of the quotient ball. On a contact boundary with cap-cover character $\rho$ consider
\[
B(Y,\rho)=\langle \rho\smile \overline{c_1(\xi)},[Y]\rangle\in\mathbb F_p.
\]
The bar denotes reduction modulo $p$. On a strong filling both $\rho$ (if (i) holds) and $\overline{c_1(\xi)}$ extend. Indeed, with a compatible collar almost complex structure the ambient tangent bundle on $Y$ splits as $\xi$ and a trivial complex line spanned over the reals by the normal and Reeb directions. The class $[Y]$ maps to zero in the filling, so $B(Y,\rho)=0$.

Remove balls around the orbifold points of the cap. On the smooth remainder $V$ the character of its cover and $\overline{c_1(TV)}$ give one degree-three cohomology class. Along $-Y$ the same splitting applies. On each lens link the tangent bundle restricted from the punctured ball quotient splits as the bundles of characters $a,b$. Write $v$ for the covering character and $u$ for the reduced first Chern class of the weight-one line with this convention. On $L(1,1)$,
\[
\kappa=\langle v\smile u,[L(1,1)]\rangle\ne 0 .
\]
Indeed $H_1=\mathbb Z/p$ and $H^2(-;\mathbb Z)=\mathbb Z/p$ on this lens space. The integral connecting map on the nonzero cover character for $0\to\mathbb Z\xrightarrow{p}\mathbb Z\to\mathbb F_p\to0$ gives a generator of $H^2$. This is, up to the global sign for associated lines, the first Chern class of the character line (lift its transition functions to real arguments). Reduction is injective on this order-$p$ group by the same coefficient sequence. Its image generates $H^2(-;\mathbb F_p)$, and Poincaré duality gives the assertion.

Take positive representatives of $a,b$. The map $(z,w)\mapsto(z^a,w^b)/\|(z^a,w^b)\|$ from $S^3_{1,1}$ to $S^3_{a,b}$ is equivariant and has degree $ab$. On the dense set where both coordinates are nonzero the two angles have degrees $a,b$ and the ratio $|z|^a/|w|^b$ increases strictly with $|z|$. The descended map has the same degree since both covers have degree $p$. It pulls the marked cover and its weight-one line back to those for $L(1,1)$. The contribution of the determinant line on $L(a,b)$ is thus $\kappa(a+b)/(ab)$. All puncture links have the opposite of their ball-boundary orientation in $V$, whose outer boundary is $-Y$. Evaluation on $\partial V$ gives
\[
 B(Y,\rho)=-\kappa S,\qquad S=\sum_i\frac{a_i+b_i}{a_i b_i}\pmod p. \tag{1}
\]
The same argument on the free quotient of a closed pseudofree almost-complex action gives $S=0$. Here the only stabilizers on the complement are trivial since the group has prime order. In the symplectic setting one obtains an invariant compatible almost complex structure using an invariant metric and polar decomposition.

This closed congruence is classical. It is the degree-one specialization in complex dimension two of Kosniowski's mod-$p$ localization formula. The determinant-line condition also appears in Hambleton–Lee–Madsen for projective-plane actions. The relative calculation identifies the obstruction to extending the specific boundary cover of the symplectic cap.

### The twelve rows

Here are the pairs for a **common** generator transcribed from Chen's Theorem 1.3 and the residues in (1).

| Graph | Fixed-point weights | $S$ |
|---|---|---:|
| $\Gamma_3$ | $(1,2),(1,2),(1,2)$ | 0 |
| $\Gamma_5$ | $(1,4),(4,3),(1,2)$ | 0 |
| $\Gamma_{7,1}$ | $(1,3),(6,2),(4,5)$ | 0 |
| $\Gamma_{7,2}$ | $(1,6),(6,5),(1,2)$ | 0 |
| $\Gamma_{7,3}$ | $(2,3),(2,6),(4,6)$ | 6 |
| $\Gamma_{7,4}$ | $(1,4),(6,3),(3,4)$ | 0 |
| $\Gamma_{7,5}$ | $(1,3),(6,2),(4,5)$ | 0 |
| $\Gamma_{11,1}$ | $(2,3),(2,10),(3,1)$ | 9 |
| $\Gamma_{11,2}$ | $(1,3),(10,2),(8,9)$ | 0 |
| $\Gamma_{13,1}$ | $(1,6),(1,8),(6,5)$ | 11 |
| $\Gamma_{13,2}$ | $(3,4),(10,1),(9,12)$ | 0 |
| $\Gamma_{19}$ | $(1,12),(18,11),(7,8)$ | 0 |

A common generator change scales $S$ by a unit. Thus exactly the three rows called nonlinear in Chen's Remark 1.4(1) fail (1). In Lemma 4.4 the cover on the punctured cap restricts to the chosen cyclic covers of the three links, using the branch exponents from the proof of Theorem 1.3. Theorem 1 follows for any cover with the prescribed link identifications, regardless of its character away from the links. All twelve printed rows pass the signature identity (3). Simultaneous negation of both weights at one point preserves its signature contribution and negates its determinant contribution. The nine zero entries express necessary conditions. All six primes in the table still have a zero entry.

### Allowing every local identification

At link $i$ choose a reference generator $h_i$. In any marked cover write $h_i=g^{x_i}$ for $x_i\in\mathbb F_p^\times$. If its reference ambient weights are $(a_i,b_i)$, the weights for $g$ are $(a_i/x_i,b_i/x_i)$. Suppose the induced action of $h_i$ on a local branch of the **normalization** of the central curve has weight $t$. A positive loop in that branch downstairs has monodromy $g^{x_i/t}$: in the branched disk coordinate the quotient map is $s\mapsto s^p$, and its lifted loop ends at $\zeta s$. The sum of all these exponents must vanish. Indeed, the positively oriented peripheral loops of a punctured closed oriented surface sum to zero in first homology. Conversely any such assignment gives a cyclic cover of the punctured normalization by the surface group presentation, with arbitrary handle monodromies. This converse concerns the curve.

Let $m_i=\sum_{\rm branches} 1/t$ and $d_i=1/a_i+1/b_i$. Necessary equations for a filling extending the cover are
\[
 \sum m_i x_i=0,\qquad \sum d_i x_i=0,\qquad x_1 x_2 x_3\ne0. \tag{2}
\]
The reference models used below are those of Chen, §2, proof of Theorem 1.3, in the corresponding cases. For the order-seven reducible singularity, one branch is an ordinary cusp and the other is transverse to its tangent line.

**Order eleven.** Choose the generators rotating the normalization parameter by $\zeta$ at each point. The local pairs are $(2,3),(1,5),(1,4)$, with the cusp parametrized by $(s^2,s^3)$ and the two smooth branches along the weight-one axes. Thus $m=(1,1,1)$ and $d=(10,10,4)$. Subtracting ten times the first equation from the second forces $x_3=0$. No choice of marking can extend.

**Order thirteen.** The three branches are smooth. With their parameters normalized as above the pairs are $(1,6),(1,8),(1,3)$. Now $m=(1,1,1)$ and $d=(12,6,10)$. Setting $x_1=1$ gives the unique solution $(1,7,5)$ and common-generator pairs $(1,6),(2,3),(8,11)$.

We show directly that these pairs cannot occur on a symplectic rational homology projective plane. The equivariant signature of its generator is $1$, since the real intersection form is positive of rank one and the symplectic class is fixed. By the isolated-point $G$-signature theorem the following identity must therefore hold at a primitive thirteenth root $z$:
\[
 \sum_i \frac{(1+z^{a_i})(1+z^{b_i})}{(1-z^{a_i})(1-z^{b_i})}=1. \tag{3}
\]
Here the pairs denote the **common-generator** pairs just obtained. Map $z$ to $10$ in $\mathbb F_{53}$. It has order $13$, so $\Phi_{13}(10)=0$, and the denominators remain units. The three summands are $29,10,17$, whose sum is $3$ modulo $53$. This disproves (3).

For completeness, under (i)–(iii) the glued cover has the rational homology required in this argument even for the changed marking. For this graph the central curve is embedded and its quotient normalization is a sphere with three orbifold points. In the construction of Lemma 4.4 let $S$ be that sphere with three open disks removed. The cover of $S\times D^2$ is $\widetilde S\times D^2$. Each branch has nonzero monodromy, so each of the three boundary circles has one connected lift. The smooth cap upstairs attaches three balls, each along one solid torus about such a circle, with collars suppressed. Van Kampen gives a surjection from $\pi_1(\widetilde S\times D^2)$ onto $\pi_1(\widetilde P)$. Loops generating the former group can be taken over the interior of $\widetilde S$ at a fixed point of $\partial D^2$, hence in $\widetilde Y$. In particular $H_1(\widetilde Y;\mathbb Q)\to H_1(\widetilde P;\mathbb Q)$ is surjective. Mayer–Vietoris and $b_1(\widetilde W)=0$ from (iii) give $b_1(M)=0$. Downstairs (ii) gives the rational homology of the resolved plumbing to the closed resolution by Chen's Lemma 4.3; contracting the three chains gives Euler characteristic $3$ (as in Lemma 4.5, this calculation downstairs is independent of the marking). Equivalently the resolved plumbing retracts to a tree of spheres with one central vertex and the three chains; the closed resolution has $b_1=0$ and one $H_2$ generator for each vertex, and replacing a chain of $r$ spheres by a point drops the Euler characteristic by $r$, since the chain has Euler characteristic $r+1$. By additivity of Euler characteristic upstairs $\chi(M)=p(3-3)+3=3$. Thus $b_2=1$, and its form is positive by the symplectic structure. This deduction does not use a classification of pseudofree group actions.

**Order seven.** Use Chen's printed common-generator pairs as *reference* pairs $(2,3),(2,6),(4,6)$ at the cusp, node, and reducible point. The reference branch weights are respectively $(1)$, $(2,6)$, and $(2,6)$. At the last point the weight-two parameter of $(s^2,s^3)$ gives ambient weights $(4,6)$; the transverse smooth branch has tangent weight six. Hence $m=(1,3,3)$ and $d=(2,3,1)$ in $\mathbb F_7$. Equations (2) force $(x_1,x_2,x_3)=(1,5,4)$ after normalization. Dividing the pairs by these three scalars gives $(2,3),(6,4),(1,5)$. They are the tangent weights of the projective action with homogeneous coordinate weights $(0,2,3)$, in vertex order $0,3,2$.

In particular the positive peripheral exponents in the order of the five branches used by Chen are $(1,6,2,2,3)$. At the node the normalized pairs for its two branches are $(1,3),(1,5)$ up to coordinate exchange, and at the reducible point they are $(2,3),(1,3)$. The five exponents sum to $14$, hence the global quotient congruence on the normalization holds for case (i) of Lemma 2.1 as well. This contradicts the *only-if* assertion in §2 for case (3)(iii), which selects case (ii) by that congruence. It provides no closed realization of the alternative data. In particular, excluding the printed order-seven marking does not exclude its underlying plumbing with every boundary character.

## Verification and sources

Run `python3 -E -B -O verify.py` in this directory to replay the twelve determinant residues, enumerate the local identifications, and test the signature identity and projective controls. The topological steps are proved above. Primary sources and the scope of earlier obstructions are listed in [sources.md](sources.md).
