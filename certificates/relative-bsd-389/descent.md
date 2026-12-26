# The Selmer calculation

Here is the arithmetic reduction for the [theorem](README.md). We use the integral **inclusion** for Kato's element. A test of order two at 101 will make the inclusion sharp, even in the presence of arbitrarily many powers of 5 in the conductor. Throughout, the analytic input is [the Fourier calculation](fourier.md). In particular, we know the order at the identity and the central values away from it separately.

## 1. A square matrix compatible with subfields

The reduction will work with an arbitrary finite abelian 5-extension $K/\mathbf Q$. For this curve we prove
$$
 \operatorname{ord}_{s=1}L(E/K,s)=2
 \quad\Longleftrightarrow\quad
 \operatorname{corank}_{\mathbf Z_5}\mathrm{Sel}_{5^\infty}(E/K)=2,
$$
with the point equality, finiteness and leading-term formula of the theorem whenever these equivalent conditions hold. No assertion of stability outside the stated tower is needed. In this reduction the weight of an orbit means the valuation in (1) at its primitive conductor.

Fix such a $K$. It is unramified at 389, since $5\nmid388$ and the tame inertia order divides 388 by abelianity. Let $C$ be the cyclic degree-five field of conductor 101, $U=KC$, and $S$ the union of $\{\infty,5,389\}$ and the primes ramifying in $U$. In particular $S=S(U)$ in the convention of [Bullach–Honnor](https://arxiv.org/abs/2511.07203v1) (BH). Keep $S$ fixed under projections unless explicitly indicated. For $\mathbf Q\subseteq J\subseteq U$ put
$$
 G_J=\operatorname{Gal}(J/\mathbf Q),\quad R_J=\mathbf Z_5[G_J],\quad T=T_5E,\quad
 \mathcal X_J=\mathrm{Sel}_{5^\infty}(E/J)^\vee,
$$
where $\vee$ is Pontryagin duality. All fields are real and $E(J)[5]=0$ by residual irreducibility (a nonzero space of invariants over $J$ would have nonzero invariants under the 5-group). The ring $R_J$ is local with residue field $\mathbf F_5$ at augmentation modulo 5.

We record the complexes and their maps to specify the integral lattice in this calculation. We use perfection and derived coefficient change for local and global Galois cohomology as in Fukaya–Kato, *A formulation of conjectures on $p$-adic zeta functions in noncommutative Iwasawa theory*, Proposition 1.6.5, and BH Lemmas 3.5 and 4.4. Shapiro uses the inverse tautological action on the group ring tensored with $T$. Projection to a subfield computes corestriction. Write
$$
 A_J:R_J^{b+1}\longrightarrow R_J^b
$$
for a free representative of $R\Gamma(\mathcal O_{J,S},T)$ in degrees one and two, chosen at $U$ and projected to $J$. Indeed, after cancellation of unit entries over the local ring at $U$, ranks are read off modulo its maximal ideal. The residual complex computes cohomology over $\mathbf Q$ with coefficients $E[5]$, with $H^0=0$, cohomological dimension at most two and Euler characteristic $-1$.

The local singular quotient
$$
 W_J=\bigoplus_{v\mid5}H^1(J_v,T)/H^1_f(J_v,T)
$$
is free of rank one over $R_J$ and commutes with these projections. Here $H^1_f$ denotes the completed Kummer condition. To verify this also at wild layers, let $T^+$ be the height-one formal part and $T^-$ the unramified quotient of the ordinary Tate module. The latter has Frobenius eigenvalue congruent to $-3$ modulo 5. Neither $T^-/5$ nor its Tate dual $T^+/5$ has invariants over $\mathbf Q_5$, the latter by cyclotomic inertia. This persists in every local 5-extension, as does the absence of local 5-torsion. On the residual complex for $T^-$, $H^0,H^2$ vanish by these observations and duality. The local Euler characteristic gives dimension one in degree one. Thus the semilocal complex for $T^-$ over $R_U$ is a free rank-one module placed in degree one by the same minimal representative argument.

For each $v\mid5$, $H^2(J_v,T^+)=0$ by duality. Hence $H^1(J_v,T)$ surjects onto $H^1(J_v,T^-)$ with kernel $H^1(J_v,T^+)$. This kernel contains the Kummer image since the reduction has order prime to 5 and division of formal points can be taken in the formal group over the algebraic closure. Equivalently use the reduction argument of [Greenberg, Proposition 2.2](https://arxiv.org/abs/math/9809206) at every finite exponent. Both lattices have rank $[J_v:\mathbf Q_5]$ by local Euler characteristic and the logarithm. The compact Kummer image is saturated by the Kummer exact sequence, proving equality. This identifies $W_J$ with degree one of the indicated complex.

Choose a generator $w_U$ and let $w_J$ be its images. Localization followed by the quotient to $T^-$ is represented by a row from the source of $A_U$ to $R_U$ in these coordinates. Stack it with $A_U$ to get a square matrix, denoted $H_J$ after projection. Write $Y_J=\operatorname{coker}H_J$. Then there is a natural exact sequence
$$
 0\longrightarrow\mathcal X_J\longrightarrow Y_J\longrightarrow
 Z_J:=\bigoplus_{v\mid S_f} E(J_v)[5^\infty]^\vee\longrightarrow0. \tag{5}
$$
In fact $Y_J$ is degree two of the fiber of global cohomology mapping to $W_J[-1]$. For the usual Selmer complex the same fiber also imposes the local quotients at the other finite places. At $v\nmid5$ the entire compact $H^1$ is Kummer, by local duality since the discrete Kummer condition is zero. The omitted quotient complex therefore has just $H^2=E(J_v)[5^\infty]^\vee$ in degree two. At 5 this torsion term is zero. By Poitou–Tate, degrees two and three of the usual complex are $\mathcal X_J$ and $E(J)[5^\infty]^\vee=0$ (BH Lemma 3.8 and Remark 3.9). The fiber triangle proves (5), with maps on $\mathcal X$ dual to restriction on discrete Selmer groups. There are no real Tate terms at this odd prime. This argument only uses base change on the global complex and at 5.

## 2. The determinant and its Fourier factors

Write $S(J)=\{\infty,5,389\}\cup\mathrm{Ram}(J/\mathbf Q)$. We use [Bullach–Burns, Theorems 9.2, 9.4 and Corollary 9.7](https://arxiv.org/abs/2509.13894v2), equivalently BH Theorems 2.8 and 3.6 in their finite-level notation. The hypotheses hold by good reduction and the full $\mathrm{SL}_2$ image checked in the Fourier calculation. We need just
$$
 z_U^{\rm Kato}\in\operatorname{im}\Theta_{U,S}.
$$
For clarity, the triangle of BH Lemma 3.5 adds to global cohomology a based free rank-one summand in degree two. It splits because the possible obstruction lies in degree three. In this representative the determinant contraction against the specified real basis has image generated by the signed maximal minors of $A_U$, viewed as a column in $\ker A_U$ (BH Definition B.2 and Lemma B.5). Indeed over each character field contraction is the cofactor vector when the rows have full rank and zero when they do not. The kernel is torsion-free over $\mathbf Z_5$. Thus the inclusion gives a scalar $\alpha\in R_U$ multiplying this column to give $z_U^{\rm Kato}$. The row evaluating the singular localization on that column gives $\det H_U$ up to sign, absorbed in $\alpha$.

Fix embeddings into $\mathbf C$ and $\overline{\mathbf Q}_5$. For a character of $G_J$ put
$$
 r_{J,\chi}=\sum_{\sigma\in G_J}\chi(\sigma)
       \sigma(\exp^*_{\omega_E} w_J),
$$
where the embeddings evaluate elements of $J\otimes\mathbf Q_5$, and $\exp^*_{\omega_E}$ is the Bloch–Kato dual exponential in minimal differential coordinates. Its kernel on rational cohomology is the finite part. Trace compatibility identifies this sum with the one over $U$ for the inflated character. Explicit reciprocity in the above theorems gives
$$
 \alpha(\chi)\,\det H_J(\chi)\,r_{J,\chi}
       = L_S(E,\chi,1)/\Omega. \tag{6}
$$
Here and below the character evaluation on the group ring is taken in the Fourier convention of the displayed sum (the group action on the argument corresponds to inverse evaluation). Changing conventions inverts the indexing characters. We only take products over inversion-stable sets. Period conventions differing by the number of real components give a 5-unit. For the **sum over embeddings**, with no averaging, see [Kataoka, Theorem 6.1, formulas (6.1)–(6.2)](https://arxiv.org/abs/2008.02422), with the omitted bad Euler factors as in BH Theorem 2.8. One can first work in a field obtained from the prime-to-5 conductor and a full cyclotomic layer and trace down. Each embedding downstairs then contributes the sum over all its lifts.


We compute the valuation of the product of the $r_{J,\chi}$. Put $d_J=v_5(D_J)$ for the discriminant exponent and $u_J=\sum_{v\mid5}f_v$ for the sum of residue degrees. The latter equals the number of characters unramified at 5. Then
$$
 \sum_{\chi\in\widehat G_J} v_5(r_{J,\chi})=-u_J-d_J/2,\qquad
 v_5(r_{J,1})=-1. \tag{7}
$$
To prove this, take the logarithm of the completed local points in $J\otimes\mathbf Q_5$ and measure lattice determinants relative to $\mathcal O_J\otimes\mathbf Z_5$. The logarithm has zero kernel there since local 5-torsion vanishes. On a sufficiently deep formal subgroup it identifies that subgroup with $\mathfrak m_v^k$. The index up to the full formal group is $5^{(k-1)f_v}$, and reduction has order prime to 5, so the log lattice has determinant valuation $u_J$. This computation does not presume the logarithm takes every point to the integers. By local Tate duality and the defining adjointness of $\exp^*$ to the logarithm with trace pairing, $\exp^* W_J$ is the trace-dual lattice. Its determinant valuation is $-u_J-d_J$. The conjugates of $w_J$ form an integral basis of $W_J$, and the embedding matrix adds $d_J/2$. Its determinant on the exponential images is the group determinant $\pm\prod_\chi r_{J,\chi}$ by Fourier diagonalization. This proves the first equality. Projecting the generator to $\mathbf Q$ gives the second.

Put $t_J=\log_5\# Z_J$, always with the current $S$. Suppose the nonidentity characters of $J$ have nonzero central values, and let $V_J$ be the sum of their orbit weights, one per orbit. We obtain
$$
 \sum_{\chi\ne1} v_5\bigl(\alpha(\chi)\det H_J(\chi)\bigr)
        = V_J+t_J-t_{\mathbf Q}. \tag{8}
$$
Here are the details of the cancellation.

* By (1) and $\tau(\chi)\tau(\bar\chi)=\operatorname{cond}(\chi)$ for these even characters, the product of primitive $L(E,\chi,1)/\Omega$ over nonidentity characters has valuation $V_J-d_J/2$ by conductor-discriminant. The product multiplied by $\sqrt{D_J}$ is positive rational, since it is a product of nonzero norms from (1) divided by $u^{[J:\mathbf Q]-1}$. Conjugate pairing gives positivity.
* At 5 only unramified characters acquire a factor on passing to $L_S$. Each has multiplier $1-A_5 x/5+x^2/5$ with $x$ a 5-power root of unity, of valuation $-1$ since $x\equiv1$ and $A_5\equiv2$. This contributes $-(u_J-1)$.
* For every good $q\in S_f$ other than 5, the product of the removed factors over all characters trivial on inertia is
  $$
     \prod_{v\mid q}\#E(\mathbf F_{q^{f_v}})/q^{f_v}.
  $$
  Indeed in the quotient by inertia, Frobenius has order $f_v$. Its character values run through all $f_v$-th roots with multiplicity the number of places. Multiply the two linear factors using the Frobenius eigenvalues. The formal kernel is pro-$q$, so these valuations count exactly the corresponding local 5-torsion. At 389 the reduction stays split $I_1$ since the fields are unramified there, and the same calculation uses $1-x/389$ and $\#\mathbf G_m(\mathbf F_{389^{f_v}})$. Subtracting the identity contribution gives $t_J-t_{\mathbf Q}$ in total.

Subtract (7) for the nonidentity characters in (6) to get (8).

## 3. The test forcing a unit

Use $J=C$ and initially $S_C=\{\infty,5,389,101\}$. Denote by $H_C^0$ a matrix constructed as in §1 for just this set, together with its augmentation $H_{\mathbf Q}^0$. The local torsion terms at $C$ and $\mathbf Q$ vanish for these primes. Indeed $5\nmid9\cdot388\cdot106$ and absence of invariants persists under local 5-extensions. Consequently $\operatorname{coker}H_{\mathbf Q}^0=\mathcal X_{\mathbf Q}$ has rank at least two by the two independent points. If
$$
 s=\dim_{\mathbf F_5}(\mathcal X_{\mathbf Q}/5),
$$
elimination of unit pivots over $R_C$ leaves a square block of size $s\ge2$ all of whose entries are in the maximal ideal. Thus
$$
 \sum_{\rho\in\widehat G_C,\ \rho\ne1} v_5(\det H_C^0(\rho))\ \ge\ s \ \ge\ 2. \tag{9}
$$
Indeed each entry specializes into $(\zeta_5-1)$ at each of the four nontrivial characters.

Now compare $H_C$ projected from $U$ for the larger set $S$ with $H_C^0$. Enlarging the set by a good prime $q\ne5$ unramified in $C$ adds via the localization triangle the complex
$$
 R\Gamma(\mathbf F_q,T(-1)\otimes R_C)[-1]
$$
with inverse group action on coefficients, in degrees one and two. This is the unramified residue term by purity, or by taking the degree-one tame inertia quotient. Its differential is $1-\mathrm{Fr}_q$ and its determinant is $1-A_q x/q+x^2/q$ for $x$ inverse Frobenius. The triangle remains valid on taking fibers of the same localization at 5, since the map at 5 restricts to the original one. In free representatives the resulting differential can be taken block triangular. Changing representatives or bases changes its determinant by a unit (cancel contractible unit blocks). Thus the extra contribution to the left side of (9) on using $H_C$ is precisely $t_C-t_{\mathbf Q}$ for $S$, by the local product calculation above. All these extra factors are nonzero by the complex absolute values of the Frobenius eigenvalues.

The auxiliary check at 101 gives $V_C=2$. Equation (8) with $J=C$ now forces equality in (9), $s=2$, and
$$
 \sum_{\rho\ne1}v_5(\alpha(\rho))=0 .
$$
These valuations are nonnegative by the integral inclusion. The character maps $R_U\to\mathbf Z_5[\zeta_5]$ are local, so $\alpha$ is a unit in $R_U$. Also $\mathcal X_{\mathbf Q}$ is free of rank two over $\mathbf Z_5$ since it has rank at least two and two generators. Kummer now gives rank two and $\mathrm{Sha}(E/\mathbf Q)[5^\infty]=0$. This step does not use a rank-two case of BSD.


## 4. Descent without integral idempotents

Take $J=K$ and write $G=G_K$, $R=R_K$. By (6), (7) and the unit test, for each nonidentity character $\det H_K(\chi)$ is nonzero exactly when the central value is nonzero. In the unramified Euler multipliers none of the roots has complex absolute value 1. The augmentation of $H_K$ presents $Y_{\mathbf Q}$, of rank two by (5). By rational character decomposition, $Y_K$ and $\mathcal X_K$ have rank two exactly when all those determinants are nonzero. Artin factorization, the analytic order over $\mathbf Q$ and holomorphy of the twists now prove the equivalence.

Assume this nonvanishing, as proved for every finite subfield of $M_\infty$ in the Fourier calculation. By the Kummer sequence and the points over $\mathbf Q$, this proves rank two and finiteness of primary Sha over $K$.

In fact $E(K)=E(\mathbf Q)$. At 5, good reduction makes inertia act trivially on all prime-to-5 torsion, and global 5-torsion is zero. At any ramified prime $q\ne5$ the ramification index is a power of 5 dividing $q-1$ by abelianity, hence strictly less than $q-1$ since $q$ is odd. The formal logarithm is injective on the formal group there, so the entire torsion injects into the reduction and inertia acts trivially. These inertia groups generate $G$ since $\mathbf Q$ has no nontrivial everywhere unramified extension, so torsion is rational. Since the ranks agree, for any point its differences with its conjugates give a homomorphism from $G$ to that prime-to-5 torsion group, hence vanish.

Let $I$ be the augmentation ideal of $R$, and let $H_I$ be the restriction of $H_K$ to the copies of $I$ in source and target. It is injective with finite cokernel and
$$
 \ell(\operatorname{coker} H_I)
  =\sum_{\chi\ne1}v_5(\det H_K(\chi))
  =V_K+t_K-t_{\mathbf Q}, \tag{10}
$$
where $\ell$ denotes $\mathbf Z_5$-length. The first equality computes the determinant of an endomorphism of the **same lattice** on both sides, and the second uses the unit just proved. Apply the snake lemma to augmentation on the two free modules. The kernel of $H_K$ equals $(\sum_{g\in G}g)\ker H_{\mathbf Q}$ inside the free source. Indeed rationally only the trivial component can occur and the integral invariants in $R$ are the integral norm multiples. Its augmentation is $|G|\ker H_{\mathbf Q}$, where the latter kernel has rank two. Thus
$$
 0\longrightarrow(\mathbf Z_5/|G|\mathbf Z_5)^2\longrightarrow
 \operatorname{coker} H_I\longrightarrow Y_K\longrightarrow Y_{\mathbf Q}
 \longrightarrow0 .
$$
The last surjection induces an isomorphism on torsion-free quotients since they have equal rank. Consequently (10) is also
$$
 2\log_5|G|+\ell((Y_K)_{\rm tor})-\ell((Y_{\mathbf Q})_{\rm tor}).
$$

Finally (5) gives
$$
 \ell((Y_J)_{\rm tor})=h(J)+t_J-i_J\qquad (J=K,\mathbf Q),
$$
where $i_J$ is the length of the cokernel on torsion-free quotients of $\mathcal X_J\to Y_J$. Here the torsion of $\mathcal X_J$ has length $h(J)$ by Kummer and finiteness. The indices $i_K,i_{\mathbf Q}$ agree. Indeed the vertical map on the free quotients of $Y$ is the above isomorphism, and on those of $\mathcal X$ it is dual to inclusion on points tensored with $\mathbf Q_5/\mathbf Z_5$, also an isomorphism. The square commutes by naturality in (5). Cancelling the local lengths proves
$$
 V_K=2\log_5[K:\mathbf Q]+h(K).
$$
By Artin factorization and (1), $V_K$ is exactly the valuation of the positive rational leading-term quotient in the theorem. All finite Tamagawa numbers are one since 389 stays unramified. The point lattice is unchanged and the summed height pairing scales by $[K:\mathbf Q]$, accounting for the factor of two in the logarithmic degree term. This completes the reduction.
