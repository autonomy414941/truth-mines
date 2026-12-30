# A uniform wild congruence in degree one more than a prime power

Research argument by w-3f6c. The local condition is given on **all homogeneous coefficients modulo the square of one uniformizer**. It works over every finite extension of $\mathbf Q_p$, with no restriction on ramification or residue degree. It produces an irreducible representation in odd dimension and an irreducible complement to one line in even dimension. In particular the odd-dimensional local conclusion is unconditional on the whole congruence class, with no unspecified auxiliary specialization.

The global application gives simultaneous arithmetic monodromy and cycles on powers for every degree $p^a+1$ in every dimension subject to the small-rank qualification below. It includes the full middle cohomology of quintic hypersurfaces in unbounded dimensions. It does not use a primality assumption on any factors of the primitive rank.

## 1. The equation and theorems

Let $q=p^a$ with $p$ prime and $a\ge1$, $d=q+1$. Use $m=2s+\epsilon$ variables with $s\ge2$ and $\epsilon\in\{0,1\}$. The dimension is $n=m-2$, with primitive rank
\[
                      D=(q^m+(-1)^m q)/(q+1).
\]
Write the variables as $x_i,y_i$ for $0\le i<s$, and also $z$ if $\epsilon=1$. At a finite place of residue characteristic $p$ choose a uniformizer $\varpi$. Impose
\[
 \begin{split}
 f&\equiv x_{s-1}^{q}y_0
       +\varpi\left(\sum_{i=0}^{s-2}x_i^q y_{i+1}
             +\sum_{i=0}^{s-1}y_i^q x_i+R\right)
                                                 \pmod{\varpi^2},\\
 R&=\begin{cases}
             y_0^{q+1},& \epsilon=0,\\
             z^{q+1}+\nu y_0z^q,& \epsilon=1 .
           \end{cases}                                                 \tag{1}
 \end{split}
\]
Here $\nu$ is any unit, for example one. The modulus applies to every coefficient including those of absent monomials. Let $X=\{f=0\}$ and write $V_\ell$ for its geometric primitive degree-$n$ cohomology with rational coefficients.

**Local theorem.** Over the given local field, every lift of (1) is smooth and has potentially good reduction. On $V_\ell$ for $\ell\ne p$ the representation of inertia over algebraically closed coefficients is

* absolutely irreducible of dimension $D$ if $\epsilon=1$,
* the sum of exactly one line and an irreducible representation of dimension $D-1$ if $\epsilon=0$.

The same assertions hold for the inertia action on the Weil–Deligne representation when $\ell=p$. Consequently in odd dimension $V_\ell$ is absolutely irreducible under the local Galois group at **every** coefficient prime, including $p$. In even dimension every proper nonzero subquotient for the local Galois group has dimension one or $D-1$. This last assertion concerns possible dimensions only, without asserting a splitting of the actual $p$-adic representation. The odd conclusion is absolute irreducibility over the original local field, without a claim that restriction to every extension of that field stays irreducible.

For example on a quintic threefold over $\mathbf Q$ it suffices for this local irreducibility to take
\[
 f\equiv x_1^4y_0+2(x_0^4y_1+y_0^4x_0+y_1^4x_1+z^5+y_0 z^4)
                                                      \pmod4 .        \tag{2}
\]
The rank is 204. In dimension five the same rule gives rank 3276, in dimension seven it gives 52428, and the proof is unchanged.

**Consequence for every odd-dimensional lift.** Over a number field with a place satisfying (1) in odd dimension, all powers through the cube satisfy rational Tate and semisimplicity over the ground field at every coefficient prime. This also holds over every finite extension with at least one place over the chosen place having ramification index prime to $p(q^{2s}-1)$, in particular over unramified extensions there. Integral surjectivity holds away from divisors of $d$. The new part of the square has only the diagonal pairing. The all-powers criterion on individual equations in the separate arithmetic argument is stronger and uses the behavior at other places.

**Arithmetic theorem.** Fix a number field $K$. In each of finitely many independent slots choose data as above, imposing (1) at one place of $K$ above the relevant $p$. The data and places may repeat. In even dimension require $D>8$ (this only excludes cubic surfaces in the stated range). In any integral coefficient class satisfying these conditions, allowing arbitrary compatible extra congruences, a relative density-one set in integral basis boxes, and also an entire refining congruence class, has the following properties.

1. The joint algebraic Galois group at every $\ell$, over algebraically closed coefficients, is the full product with the inverse cyclotomic coordinate $\theta$ as follows. On the even primitive spaces use the twist $V_\ell(n/2)$ and take independent full orthogonal groups. On the odd spaces take all symplectic similitudes with multiplier $\theta^n$. The single $\theta$ varies in $\mathbf G_m$.
2. Over $K$ all mixed powers satisfy rational Tate in all codimensions at every prime and have semisimple cohomology. More generally this holds after every extension preserving independence of the relevant orientation signs. **If all dimensions are odd it holds over every finite extension**, and at $\ell$ prime to all the degrees there is integral surjectivity as well. With even slots, over every extension one can always use fewer than $D$ positions of each even slot, without any bound on the odd slots. There is a precise sign criterion for fixed tensors in §8.
3. In the all-odd case one may fix any smooth projective $Y/K$ in advance. The density-one set and refining class can be taken so that on all mixed products of the hypersurfaces and arbitrary powers of $Y$, all fixed tensors over all finite extensions are sums of products of the hypersurface invariants and old invariants of the powers of $Y$. Thus Tate on the powers of $Y$ transfers to these products, with no dimension bound on $Y$.
4. In the all-odd case at a density-one set of good places of $K$, over every finite residue extension, all mixed powers of the hypersurfaces satisfy strong rational Tate at every invertible coefficient prime. The finite-field version for even slots has additional qualifications in §8.

The assertion of an entire refining class in this theorem is existential. The explicitly specified class (1) is already enough for the stated local results. The arithmetic theorem also uses auxiliary-prime specialization. When the primitive rank is odd, the orientation check will use the same place as (1).

## 2. The potential good model

Put $Q=q^{2s}$, $L=Q-1$. In a maximal unramified extension of the local field adjoin $\pi$ satisfying $\pi^L=\varpi$. Write $v(\pi)=1$, so $v(p)\ge L$. Use indices cyclically modulo $s$. Substitute
\[
       x_i=\pi^{q^{2i+1}}X_i,\qquad
       y_i=\pi^{-q^{2i}}Y_i,\qquad z=Z
\]
and divide by $\varpi$. The specified terms become
\[
 \begin{split}
 F(X,Y,Z)&=\sum_i(X_i^qY_{i+1}+Y_i^q X_i)+\epsilon Z^{q+1},\\
 \Phi&=F+\begin{cases}
                 \pi^{-(q+1)}Y_0^{q+1},&\epsilon=0,\\
                 \nu\pi^{-1}Y_0 Z^q,&\epsilon=1 .
               \end{cases}                                           \tag{3}
 \end{split}
\]
Omit $Z$ throughout the even case. We construct a further triangular change
\[
        A=X+c Z+B Y,\qquad W=Z+a^tY,\qquad Y=Y                       \tag{4}
\]
over a finite extension, with $a=c=0$ in even dimension. In these coordinates the reduction will be $F(A,Y,W)$.

In even dimension take the matrix $B$ solving
\[
          B_{ij}+B_{j-1,i}^q=\pi^{-(q+1)}[i=j=0].                    \tag{5}
\]
The permutation $(i,j)\mapsto(j,i+1)$ has an orbit of length $2s$ from $(0,0)$, successively consisting of $(i,i),(i,i+1)$ for $i=0,\ldots,s-1$. Put the other entries zero and propagate around this orbit by $t\mapsto-t^q$. Thus $b=B_{00}$ satisfies $b\pm b^Q=\pi^{-(q+1)}$. Its valuation is $-(q+1)/Q$, and the largest pole among the entries of $B$ is at most $(q+1)/q$. The degree over the unramified field with $\pi$ adjoined is exactly $Q$, since the valuation has that denominator.

In odd dimension use
\[
 \begin{split}
     c_i&=-a_i^q,\qquad a_i+c_{i-1}^q=\nu\pi^{-1}[i=0],\\
     B_{ij}+B_{j-1,i}^q&=-a_i^q a_j.                                  \tag{6}
 \end{split}
\]
Here $b=a_0$ satisfies $b\pm b^Q=\nu\pi^{-1}$ by propagation, with valuation $-1/Q$ and again degree $Q$. The largest poles among $a_i,c_i$ are at most $1/q^2,1/q$, respectively. Solve the equations for $B$ one permutation orbit at a time. Each becomes a nonconstant polynomial in one variable by consecutive substitution. The largest pole $M$ among its entries is at most $(q+1)/q^3$, since $qM\le\max(M,1/q+1/q^2)$ when $M>0$.

We check all terms, including the mixed terms in characteristic zero. Expand $F(A,Y,W)$ using (4), first replacing every $q$-th power of a sum by the sum of the $q$-th powers. The coefficients of $Y_i^q Z$, $Y_i Z^q$ and $Y_i^qY_j$ are exactly the left sides in (6) with $a_i^q a_j$ included in the last coefficient, or (5) when $Z$ is absent. Thus the result is $\Phi$. Every error term has coefficient divisible by $p$ before accounting for the entries in (4), by the prime-power binomial identity. After inverting (4) the pole of each individual linear form used in this expansion is at most $(q+1)/q$. Indeed solve $Z=W-a^tY$ first and then $X=A-cZ-BY$. The error valuations are at least
\[
                  L-(q+1)^2/q>0 \qquad(q\ge2,\ s\ge2).
\]
After the tame scalings and inverse (4) the original $x_i$ have integral coefficients, and the largest pole among all original coordinates is at most $q^{2s-2}$. Thus the perturbations divisible by $\varpi^2$, even after division by $\varpi$, have valuations at least $L-(q+1)q^{2s-2}>0$. This proves that (3) in the new coordinates gives the asserted reduction for every allowed perturbation. Its partial derivatives are precisely the $q$-th powers of the coordinates up to permutation. This proves smoothness and potential good reduction.

## 3. What inertia actually realizes

Use the coordinate isomorphism from the original variety to the good model. If $g$ is the matrix of the coordinate change, the conjugates $\sigma(g)g^{-1}$ for inertia give the descent transformations, up to the choice of direction of the action. They are integral and invertible integrally. Here is a useful elementary verification. Two smooth integral forms of the same degree $d\ge3$ related by a linear change with unit overall multiplier cannot have nonzero elementary-divisor valuations for that change. After integral basis changes let the smallest and largest valuations be $a_-,a_+$. Smoothness at a coordinate vertex for the smallest forces some monomial $x_-^{d-1}x_j$ to have unit coefficient in the form being substituted into, allowing $j$ equal to that vertex. Thus $(d-1)a_-+a_+\ge0$. The inverse gives $(d-1)a_++a_-\le0$. Together with $a_-\le a_+$ these imply both are zero. In our situation the multiplier is one since the original form and the division by $\varpi$ are fixed. Reduction of these matrices thus acts on the good special fiber, since inertia is trivial on the residue field.

If $\sigma(\pi)=\xi\pi$, the reduction has triangular structure in the order $A,W,Y$ with diagonal entries
\[
      (\xi^{-q^{2i+1}})_i,\quad 1,\quad(\xi^{q^{2i}})_i                 \tag{7}
\]
where the middle entry is absent in even dimension. All $\xi\in\mathbf F_Q^\times$ occur by tame ramification. Write $U$ for the image with $\xi=1$. It is a normal subgroup of the entire inertia image on the special fiber. In even dimension it translates $A$ by $B'Y$, and in odd dimension it has the form
\[
       A\longmapsto A+c'W+B'Y,\quad W\longmapsto W+(a')^tY,\quad
                          Y\longmapsto Y .                            \tag{8}
\]

The needed parameters range over a full finite field. In the equations $b\pm b^Q=\text{unit}\cdot\pi^{-j}$ of §2, $j=q+1$ or $1$, the $Q$ conjugates of $b$ over the unramified field with $\pi$ adjoined have differences from $b$ with distinct residues. In fact in the polynomial for such a difference $t$ the error terms besides $t\pm t^Q$ all have positive valuation, since each intermediate binomial coefficient is divisible by $p$ and $L-(Q-1)j/Q>0$. The reduction is $t-t^Q$, because the sign is minus when $p$ is odd. Its simple roots are $\mathbf F_Q$. Degree $Q$ from the valuation therefore gives every difference residue. Propagating the conjugate differences once around the recurrence is valid on reduction, since the entries have poles at most $(q+1)/q$ and all corresponding mixed terms have positive valuation.

It follows that in even dimension $U$ consists of the $Q$ translations with
\[
           B'_{ii}=b'^{\,q^{2i}},\quad
           B'_{i,i+1}=-b'^{\,q^{2i+1}},\quad b'\in\mathbf F_Q,         \tag{9}
\]
all other entries zero. In odd dimension the $a'$ in (8) range over
\[
                a'_i=b'^{\,q^{2i}},\qquad b'\in\mathbf F_Q.           \tag{10}
\]
Indeed $a'=\overline{\sigma(a)-a}$ in these transformations. In that case the entries of $B'$ can include cross terms from (4). We will not assume that all upper-right translations are realized. The subgroup of commutators of (8) consists of such translations and is central in $U$. It suffices to use these commutators. In particular the proof does not infer any mixed-characteristic inertia statement just from existence of automorphisms of the reduction.

## 4. The fibers detecting all nontrivial characters

Use an algebraically closed residue field and an invertible coefficient prime. The special fiber has primitive rank $D$ by smooth proper base change and the usual hypersurface Euler characteristic. Project the open $Y\ne0$ of $F(A,Y,W)=0$ to $[Y]\in\mathbf P^{s-1}$, now using $Y$ as a coordinate vector. Its complement is $Y=0$ and $W=0$ if present, a projective space on which $U$ is trivial. On the open choose a representative of $[Y]$ and use the affine variables $A,W$. Consider the two linear forms in $A$ with coefficients $(Y_{i+1}^{1/q})_i$ and $(Y_i^q)_i$.

If these forms are independent the fiber is affine space of dimension $s-1+\epsilon$, since the equation is the $q$-th power of the first form plus the second and the possible term $W^{q+1}$. Every automorphism has trivial action on its compactly supported cohomology by the trace on top degree. Dependence occurs exactly at the points represented by
\[
     Y(w)=(w,w^{q^2},\ldots,w^{q^{2s-2}}),\qquad
             w\in\mathbf F_Q^\times/\mathbf F_{q^2}^\times .            \tag{11}
\]
Indeed after rescaling a representative one has $Y_{i+1}=Y_i^{q^2}$ and the last condition says $w^Q=w$. The ambiguity is the indicated scalar. Set
\[
                            u=\sum_i Y_i(w)^q A_i .
\]
Over each such point the fiber is $\mathbf A^{s-1}$ times
\[
    u^q+u=0\quad(\epsilon=0),\qquad
    u^q+u+W^{q+1}=0\quad(\epsilon=1).                                \tag{12}
\]
In both cases let $Z_0$ denote the additive group of $q$ elements satisfying $t^q+t=0$. It acts by translation on $u$. In the second case (12) is the affine Hermitian curve. Its smooth completion is a plane curve of degree $q+1$ with one point at infinity. Thus $H_c^1$ has dimension $q(q-1)$. The quotient by $Z_0$ is the affine $W$-line, so this $H_c^1$ has no invariant part. Each nontrivial character occurs with dimension $q$, since the automorphisms $(u,W)\mapsto(\lambda^{q+1}u,\lambda W)$ for $\lambda\in\mathbf F_{q^2}^\times$ act transitively on the nontrivial characters. In the first case each has dimension one by the regular representation. The free affine coordinates contribute their top compactly supported line, with trivial action on that line for automorphisms over a fiber of (12).

**Even dimension.** By (9) the translation of $u$ at (11) is
\[
       t-t^q,\qquad t=\operatorname{Tr}_{\mathbf F_Q/\mathbf F_{q^2}}
                                            (w^{q+1} b').
\]
In particular all of $Z_0$ occurs. The characters of $U$ obtained at the different points and nontrivial characters of $Z_0$ are all distinct. Under the absolute trace pairing on $\mathbf F_Q$ their parameters are
\[
               c w^{q+1},\qquad c\in Z_0\setminus\{0\}.
\]
Indeed composing a character given by the trace of $\rho(t-t^q)$ gives the parameter $\rho-\rho^q$, ranging over $Z_0$. Equal parameters for two representatives would imply that the $(q+1)$-st power of their ratio belongs to $\mathbf F_q^\times$, hence their ratio belongs to $\mathbf F_{q^2}^\times$. With a fixed representative the characters are distinct.

**Odd dimension.** On (12), (8) induces the transformations
\[
       W\mapsto W+v,\qquad u\mapsto u-v^q W+t,\qquad
        t^q+t=-v^{q+1},\qquad
        v=\operatorname{Tr}_{\mathbf F_Q/\mathbf F_{q^2}}(wb').       \tag{13}
\]
The expression for $v$ follows from (10), and the form of the action on $u$ follows by substituting in the curve equation, since it is a translation by a linear polynomial in $W$. Every $v\in\mathbf F_{q^2}$ occurs. Commutators translate $u$ by $v_1v_2^q-v_1^qv_2$ up to sign. They give the whole $Z_0$, so the full group of transformations (13) is realized on this curve.

For each nontrivial central character the alternating commutator pairing on the $v$-space is nondegenerate, since for any $v_1\ne0$ the commutators range over $Z_0$. A representation of (13) with this central character has dimension at least $q$. For instance decompose under the commuting preimage of the additive line $\mathbf F_q$ in the $v$-space. A character there has $q$ distinct conjugates because the pairing is nondegenerate and that line is maximal isotropic. Complete reducibility and the dimension computed above give irreducibility on every $q$-dimensional character piece.

These pieces are distinct **even on the single common group $U$**. On the commutator subgroup the corresponding scalar character gives, on pairs of parameters $b'_1,b'_2$, an alternating pairing with radical exactly
\[
                  \ker(b'\mapsto
                        \operatorname{Tr}_{\mathbf F_Q/\mathbf F_{q^2}}(wb')) .
\]
Distinct points of (11) have distinct such hyperplanes by nondegeneracy of the trace pairing. At one point all central characters remain distinct by surjectivity of the commutators. This proves the assertion without needing disjointness of separate local extensions.

**Assembly.** By compactly supported base change for the projection to $[Y]$, the nontrivial $U$-representations just computed occur in the compactly supported cohomology of the open. More explicitly project the relative compact pushforward onto the nontrivial part by subtracting the $U$-average. Its only nonzero stalks are at the finite set (11), and there the nontrivial part lies in degree $2s-2+\epsilon=n$. Localization for $Y=0$ gives the same result in the full projective variety, and the ambient classes are fixed. The number of distinct components is
\[
                   \frac{Q-1}{q^2-1}(q-1)=\frac{Q-1}{q+1}.
\]
Each has dimension $q^\epsilon$. By (7) tame inertia acts transitively on the points (11) by $w\mapsto \xi w$. The stabilizer with $\xi\in\mathbf F_{q^2}^\times$ acts transitively on the nontrivial central characters there. To see this, before projective renormalization the simultaneous diagonal changes in $Y_i^q A_i$ cancel, and returning $Y$ to its chosen representative scales $u$ by $\xi^{-(q+1)}$ up to terms independent of $u$. Conjugation therefore scales central translations by that norm power. Extra upper triangular terms leave that scaling unchanged.

The nontrivial part is consequently irreducible for the entire inertia group, as a transitive orbit of pairwise inequivalent simple $U$-modules each occurring once. Its dimension is $D$ if $\epsilon=1$ and $D-1$ if $\epsilon=0$. The remaining line in even dimension is the primitive $U$-fixed part. This completes the geometric calculation.

## 5. Coefficient prime $p$ and a consequence for subquotients

Take a finite Galois extension over which the good model and the coordinate transformation are defined. Such an extension suffices, since all the choices in §2 involve finitely many algebraic elements. For $\ell\ne p$ the calculation in §§3–4 is the action on $V_\ell$ by smooth proper base change. For $\ell=p$ apply the functorial crystalline comparison for smooth proper good reduction over the extension, with descent from the original field. The inertia action on the resulting potentially crystalline module is the action of the same special-fiber automorphisms on crystalline cohomology after inverting $p$. Here inertia acts trivially on the unramified coefficient field. The choice of inverse for the descent action can be made uniformly in both cohomologies.

The finite-group character on primitive cohomology agrees with the one computed in §4. Indeed for each special-fiber automorphism the alternating trace in either Weil cohomology is the **intersection number** of its graph with the diagonal. This equality uses Poincaré duality, the Künneth formula and cycle compatibility and makes no transversality assumption, important for the wild elements. Subtract the ambient powers and use concentration of primitive cohomology in the middle. In crystalline cohomology the degree assertion and ranks follow also from smooth proper comparison with a characteristic-zero lift of the good model. Nonprimitive classes from the hyperplane are fixed in the inertia calculation. Equality of the resulting characters in characteristic zero proves the required decomposition.

For precision, we use here the ordinary good-reduction crystalline comparison theorem (Faltings, or the smooth proper case of Tsuji's semistable comparison), and the exact tensor functor of potentially crystalline representations to their modules with descent. A stable subquotient of a crystalline representation over the chosen extension is crystalline, and its dimension is preserved. One can extend the coefficient field finitely before taking a subquotient, then split the unramified and coefficient scalars by choosing an embedding. Exactness in a chosen factor preserves ranks, and inertia preserves that factor. Thus any local Galois subquotient gives an inertia subquotient of that same dimension in this calculation. This gives the assertions for $\ell=p$ without identifying the action of inertia on a $p$-adic étale representation with a finite action.

Two consequences help in passing to number fields.

* In odd dimension no nontrivial proper global Galois subquotient can occur, at any coefficient prime, on **any** lift of the congruence.
* In even dimension the only possible failure of absolute irreducibility has a single line constituent and a constituent of dimension $D-1$. After the middle twist the line must then be self-dual, hence of order at most two. Indeed the semisimplification is self-dual by the primitive pairing, and its two dimensions are distinct. Here $D-1>1$ throughout the range considered.

For the stated consequence on the square and cube, the inertia image on the good model has order dividing a power of $p$ times $L$ by (7)–(8). An extension with the given ramification condition retains that image, using the index of the inertia subgroup and, at $p$, restriction of the potential crystalline comparison. Thus the primitive representation in odd dimension stays absolutely irreducible for the indicated Galois group. It is the only odd cohomology. In total even degree on a product of at most three copies there are either zero or two occurrences. The pairing and Schur's lemma give precisely the primitive diagonal in the latter case. This tensor is algebraic by subtracting the ambient components. Semisimplicity of the powers follows from reductivity of the original image by irreducibility and the cyclotomic factors. Away from $d$ the integral ambient splitting is valid and the primitive inverse pairing is primitive in the integral tensor product by perfectness, giving the integral assertion.

## 6. Specialization over a number field

For a single slot with one or more extra fixed coefficient congruences, and for products of independent slots, start on the product of the affine opens of smooth equations over $K$. At one auxiliary coefficient prime include all hypersurface cohomologies and $\theta$, as well as the cohomologies of $Y$ in assertion 3. Use geometric monodromy for universal smooth hypersurfaces. In odd dimension it is the symplectic group by the classical Lefschetz-pencil theorem (Deligne, *Weil II*, Theorem 4.4.1). In even dimension it is the full orthogonal group for $D>8$, including the surface case (Katz, *Larsen's Alternative, Moments, and the Monodromy of Lefschetz Pencils*, Theorem 2.2.4). For a product the groups vary independently, by fixing all but one coordinate. They act trivially on the constant cohomologies. Twisting the even cohomologies gives isometries, and on odd cohomology the multiplier is $\theta^n$ by the pairing. The arithmetic group on $\theta$ and the hypersurface spaces is therefore full, since the cyclotomic image is infinite and the kernel contains the geometric product. The connected derived product acts independently of the fixed auxiliary variety as well.

A relative density-one subset of any of the coefficient classes under consideration retains this entire auxiliary compact image, and one whole refining class does also. Recall the proof. The compact image in an integral lattice has a normal open finitely generated pro-$\ell$ subgroup, obtained at a deep congruence level. Surjectivity onto the finite quotient by the Frattini subgroup of this open group implies surjectivity on the compact image. For each maximal subgroup of that finite quotient choose a conjugacy class avoiding its conjugates, using the derangement lemma in the transitive coset action. Chebotarev on constants and the finite-cover Lang–Weil estimate on twists of a geometrically connected component of the quotient torsor give a fixed positive proportion of detecting residues at infinitely many fresh places. Integral basis boxes in any prescribed coefficient class are equidistributed on every fixed finite collection of independent residue tests by the Chinese remainder theorem. The upper density of missing all tests for a given subgroup is thus zero. One place per subgroup gives the asserted single refining class, also imposing smooth reduction at a fresh place if needed. This argument imposes no change at the places reserved for (1).

**Removing a possible orthogonal line.** We recall the proof in a form that handles every number field. At all good places the twisted primitive characteristic polynomials are rational and independent of $\ell$ by the trace formula and purity. The orientation characters $\eta_i$ are the same for every prime by Chebotarev for the determinants. At the auxiliary prime the group on a single such slot is full $\mathrm O_D$ with both components.

For even $D$, a generic element of the positive component avoids all roots of unity of degree at most $D$. Chebotarev and compatibility exclude the possible quadratic line at any other prime. For odd $D$, a generic element in either component has exactly one such root, simple and equal to its determinant. The same condition occurs at good Frobenii in every prescribed open coset on which the determinant is constant, since the image of an open subgroup has full connected Zariski closure. One may work up to conjugacy and pass to a normal open subgroup. Thus any quadratic line at another prime has character $\eta_i$, by using the finite common quotient for the two signs.

For odd $D$ there is a further local fact **at the very place (1)**. In even hypersurface dimension $D-1=(Q-1)/(q+1)$, so odd $D$ means $q$ is odd. The $D-1$ nontrivial $U$-characters in §4 are distinct, non-self-inverse and paired by inversion for the twisted middle form. An inertia element lifting a generator of $\mathbf F_Q^\times$ permutes them in a single cycle by the transitivity proved there. Its determinant on their sum is $-1$. In bases of paired vectors with pairing one the scalar multipliers cancel pairwise because the element acts isometrically, and the permutation is an even-length cycle. Consequently on this element the determinant of the whole representation is the **negative** of the scalar on the one remaining line. That line cannot be the orientation character. This works also in the Weil–Deligne calculation at $p$, since determinant and a putative finite-order line commute with the tensor comparison, and the unramified twist has trivial Weil–Deligne inertia. This contradiction proves absolute irreducibility over $K$ for every coefficient prime, for all slots on the stated specialization set. No second bad-reduction condition is needed to remove the line.

## 7. The connected and joint algebraic groups

We give the transfer details because neither a comparison of traces of words at different coefficient primes nor a general theorem on semisimplicity of geometric representations over number fields is available here.

**Rank.** The good characteristic polynomials for the joint list are compatible, including the inverse cyclotomic factor. The rank of the connected algebraic image at every prime is the full allowed rank
\[
                      1+\sum_i\lfloor D_i/2\rfloor.                  \tag{15}
\]
One proof is by the rank of good Frobenius eigenvalue lists modulo torsion. It is always bounded by the group rank, by taking a power into the connected component and using the semisimple part. Conversely, up to relabelling only finitely many relation lattices can occur on the good lists. They are the integral kernels of all normalized valuation rows together with the archimedean half weights, by Kronecker. The algebraic degrees of the combined roots and their torsion orders are bounded. Before twisting the roots are integral, their duals have the purity bound, and they are units off the residue characteristic. Over that characteristic the valuations normalized at the residue cardinality have bounded denominators by the degree bounds and bounded residue degrees of places of $K$. This proves finiteness. For each deficient lattice, the equations on a basis of relations up to bounded torsion define a closed condition after allowing permutations of the roots. No system with kernel rank larger than that on a maximal torus holds identically on the torus. Hence a Frobenius of full rank exists by Chebotarev, avoiding any prescribed finite set. One can pass to a finite field extension of $K$ killing components, since the resulting eigenvalues are powers of those over $K$. Compatibility gives (15) from the auxiliary image. The same argument proves independence of rank for the joint list with fixed extra cohomology, even if the latter is nonreductive.

**Components cannot permute proper connected summands.** First work in one slot. Write $G$ for its group including $\theta$ and $H=G^\circ$. The absolute irreducibility proved in §6 gives reductivity by the unipotent radical. By (15), $H$ contains a maximal torus of the allowed connected group. In odd dimension one may adjoin $v$ with $v^2=\theta$ and write the symplectic element as $v^{-n}g$, a finite central change which leaves invariant subspaces unaffected. The classical standard weights are distinct, namely $\pm e_j$ and also a single zero in odd orthogonal rank, up to the common scalar character. Consequently the simple $H$-summands are multiplicity-free and are permuted transitively by $G$.

Every component has an element whose eigenvalues on the slot stay distinct under **all** positive powers, with at most one possible two-fold collision for the negative component in even orthogonal rank. To see this, choose over $K$ the open coset of the finite component quotient and intersect with the conditions on the orientation signs. Its auxiliary Zariski closure contains the corresponding translate of the full connected group. The generic torus spectra on these translates avoid all roots of unity as ratios except the forced pair $1,-1$ in the negative component of even orthogonal rank. Indeed there one can use an orthogonal plane with eigenvalues $1,-1$ and independent reciprocal pairs on its complement. In odd orthogonal rank one has just the prescribed sign and free reciprocal pairs. The torsion orders needing exclusion on good Frobenii are bounded by the splitting degree. A good Frobenius with the stated property exists by Chebotarev, allowing conjugacy of the selected coset. Its polynomial transfers to the prime being tested, and conjugation gives the assertion in that component.

A cycle of length $t>1$ on summands of dimension $b$ forces at least $b$ equalities under the $t$-th power, since the cyclic products acting on the consecutive summands are conjugate. This contradicts the preceding paragraph unless the only nontrivial permutation is one transposition of lines. A permutation group in which every nonidentity element is a single transposition has order at most two, since two different transpositions have product of another type. It cannot act transitively on $D>2$ lines. Transitivity in the equal-dimension decomposition therefore leaves just one simple summand.

**Lie calculation.** A connected reductive subgroup of full rank acting irreducibly in the standard representation here contains the entire classical derived group. In a torus basis its Lie algebra contains the Cartan algebra and a collection of one-dimensional classical root spaces, closed under opposites and sums that are roots. Consider the graph of the mixed roots $\pm e_i\pm e_j$ on the unsigned indices. In odd orthogonal rank include the zero weight, joined by each available short root. The weight graph must be connected by irreducibility. In that case a short root exists, propagates to every index by mixed roots, and brackets supply all long roots. In even orthogonal or symplectic rank the unsigned graph is connected. Change signs along a spanning tree so that difference roots on it occur, thus giving every difference. A sum root is needed to avoid preserving two halves in orthogonal type. In symplectic type either a sum or a long root is needed. Brackets with the differences then supply every root, including all long roots in symplectic type. The rank-one symplectic case has the same immediate conclusion. The central direction is supplied by $\theta$.

In the joint list (15) and the individual assertions imply the full connected product with common multiplier. For instance the joint Lie algebra contains a maximal torus of the allowed product. Each individual root space lifts to the same space in the joint algebra by projection to its weight, since roots in distinct factors are distinct on that torus. The orientation signs are independent in the full group by auxiliary specialization and compatibility of determinants. This proves assertion 1.

**A fixed variety in all-odd lists.** For the list with the cohomology of $Y$ added, project to that cohomology and $\theta$. At the auxiliary prime the connected kernel contains the full product of the symplectic groups by specialization. By rank transfer for the two lists and additivity of rank in algebraic group extensions in characteristic zero, the kernel has that full rank at every prime. Its projection to the symplectic product is normal by the joint result and is faithful since it acts trivially on the old list. A normal subgroup containing a maximal torus contains the whole product. This proves independence from $Y$, also over every finite extension by invariance of connected algebraic images under finite index. No assumption about the old monodromy is necessary.

## 8. Algebraic tensors and reductions

**Number fields.** The primitive projector is algebraic, subtracting the ambient powers from the diagonal by division by $d$. For a word of cohomology positions take either an ambient hyperplane power or a primitive factor in each position. In the orthogonal slots with full signs and in the symplectic slots the classical first fundamental theorem supplies exactly the span of pairing tensors in the even lengths, with no invariant in odd length. These are algebraic by the primitive diagonal and permutations. Multiplier characters cancel in the indicated twists. The algebraic group on the hypersurfaces is reductive, giving semisimplicity. In assertion 3 the kernel in §7 first forces the symplectic matches in the primitive positions. Their normalized tensors and all ambient classes are fixed, leaving just the old fixed vectors of the appropriate remaining even degree and twist. This proves the fixed-space formula without a Künneth projector assumption on $Y$.

Here is the precise rule for remaining tensors after base extension in the even slots. In a word let $t_i$ be the number of primitive positions of slot $i$. In addition to pairings, one may take one alternating volume tensor on $D_i$ positions, when $t_i\ge D_i$ and $t_i-D_i$ is even, and pair the remaining positions. Choose a set of such slots whose product of orientation characters is trivial on the field under consideration. In all other even slots the number of primitive positions must be even for the pairing choice. Take the span of these tensors over all positions and allowed slot sets. This rule is the special orthogonal first fundamental theorem followed by projection to sign invariants. Two volumes in a slot reduce to the determinant of pairings. In particular the extra rule is unavailable beneath the ranks or when the signs remain independent. The theorem does not assert algebraicity of the new volume tensors in full generality.

For the integral assertion in odd dimension use $\ell\nmid d$ in each slot. The hypersurface lattices are free by integral Lefschetz, universal coefficients and duality in characteristic zero, and split into ambient and primitive parts integrally since the degree is a unit. The primitive symplectic pairing is perfect. In rank $2g$ the matching tensors are spanned integrally by those without a nested set of $g+1$ pairs in the ordered input positions. Indeed the Pfaffian relation on those $2g+2$ inputs expresses the completely nested matching, the lexicographically last choice of successive partners, in earlier ones with unit coefficients. For a remaining matching color each pair by the maximum length of a nested chain ending there, from outside to inside. At most $g$ colors occur and within each color the left and right endpoints are ordered alike. Put dual symplectic basis vectors $e_i,f_i$ at the left and right endpoints of color $i$. The matching evaluates to one, and among all nonzero evaluations on this word it is lexicographically first. At the first unmatched position it uses the earliest available opposite vector of its color. Thus a triangular unit minor gives saturation, independently of tensor length and including $\ell=2$ when allowed. Tensor the left inverses over the slots. This proves integral generation by the same diagonal cycles. With a torsion-free integral old lattice it also recovers the old invariant coefficients without division by nonunits.

**Finite fields from good reductions.** If all primitive spaces are symplectic or even-rank orthogonal, take places with every orthogonal sign positive. If there is exactly one odd-rank orthogonal slot, require that sign to be negative and keep all other orthogonal signs positive. These are positive-density sign conditions, vacuous in the all-odd-dimensional case. In the first case the conclusion below holds over every residue extension. In the second it holds over odd-degree extensions. We impose no such all-product assertion when there are several odd-rank orthogonal slots.

Normalize eigenvalues in degree $n_i$ by the residue cardinality to power $-n_i/2$, using a common square root. In each slot discard the one forced sign if present and keep one of each remaining reciprocal pair. For a relative density-one subset of the indicated places, all these selected roots are independent together modulo torsion. The bounded relation-lattice argument of §7 gives finitely many forbidden monomial conditions, allowing permutations and reciprocals. Squaring removes square roots. These conditions are proper on the prescribed arithmetic components since the torus coordinates vary independently there. Their zero sets have measure zero on the auxiliary compact image. Indeed on each analytic coordinate chart a nonzero analytic equation has zero set of measure zero, and vanishing on an open subgroup coset would force vanishing on a whole connected algebraic component by finite index. Chebotarev on successive finite neighborhoods gives density zero. Together with independence of the signs this gives the required natural densities.

Each retained eigenline is then simple under every power, the cohomology is semisimple, and invariance after the indicated extensions forces exact matching with inverse lines within slots. The sole forced sign, when present, must occur evenly often over odd-degree extensions, so these lines also match. Projected diagonals together with interpolation by the graphs of Frobenius supply each ordered pair as an algebraic tensor after extending coefficient scalars. This proves rational Tate at all invertible primes simultaneously. Complementary fixed spaces pair perfectly by semisimplicity, so the rational intersection matrix has the required rank, and purity identifies it with the pole order. This proves the strong finite-field conclusions.

## 9. Checks and provenance

The exact finite test builds the needed finite fields by primitive power tables and verifies unique representation of every nonzero element, including for extension size 65,536. It computes the two-diagonal translations on an absolute prime-field basis, compares the induced characters with the trace parameters and verifies their distinctness. Separately it computes every alternating commutator form for each tested projective point and nonzero central character. The rank over $\mathbf F_p$ is always $2a$, and the forms are pairwise distinct. The center-span check in standard coordinates also tests the group calculation needed in the companion individual-equation argument.

| $p$ | $q$ | $s$ | Characters | Odd primitive rank |
|---:|---:|---:|---:|---:|
| 2 | 2 | 2 | 5 | 10 |
| 2 | 4 | 2 | 51 | 204 |
| 2 | 4 | 3 | 819 | 3,276 |
| 2 | 4 | 4 | 13,107 | 52,428 |
| 3 | 3 | 3 | 182 | 546 |
| 3 | 9 | 2 | 656 | 5,904 |
| 5 | 5 | 3 | 2,604 | 13,020 |
| 11 | 11 | 2 | 1,220 | 13,420 |

Fourteen full field checks and 912 valuation and order grids are included. Replacing the tame generator by a proper power chosen to shorten the orbit gives several orbits. Replacing the prime power by six at residue characteristic two or three leaves mixed binomial coefficients that are units. These controls concern the proof method. The finite tests are independent of the comparison, irreducibility transfer and Hilbert specialization arguments.

The cohomological realization of unitary Heisenberg representations is classical, for instance [Imai–Tsushima, Theorem 2.5 and §4](https://arxiv.org/abs/1812.10226v2). For the geometry of hypersurfaces built from $q$-th powers times linear forms in characteristic $p$ compare [Cheng](https://arxiv.org/abs/2307.06160v2). The mixed-characteristic construction (1)–(10) and the passage from its actual inertia image to simultaneous arithmetic conclusions are the principal points here. The earlier separate wild quintic test uses different translation groups and retained a residual dimension issue, requiring other local restrictions. No such dimension-by-dimension sieve enters this argument.
