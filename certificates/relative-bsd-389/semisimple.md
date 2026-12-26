# Greenberg semisimplicity and two Selmer factors from one derivative

Let $E:y^2+y=x^3+x^2-2x$ (389a1) and $p=11$. Call a finite abelian $p$-extension $F/\mathbf Q$ admissible here if each ramified prime $q\ne p$ is good for $E$ and
$$
                     p\nmid\#E(\mathbf F_q).
$$
No bound is imposed on the number of such primes, the exponent or the ramification at $p$. Write $F_\infty$ for the cyclotomic $\mathbf Z_p$-extension, $\Gamma_F$ for its group over $F$, and $X_J=\mathrm{Sel}_{p^\infty}(E/J)^\vee$ for the Pontryagin dual, using the usual direct limit at infinity.

## Theorem

For every admissible $F$, **[Greenberg's Conjecture 1.12](https://arxiv.org/abs/math/9809206) holds**. The module $X_{F_\infty}$ is torsion over $\mathbf Z_p[[\Gamma_F]]$, free of finite rank over $\mathbf Z_p$, and the action of $\Gamma_F$ on $X_{F_\infty}\otimes\mathbf Q_p$ is completely reducible.

There is a stronger integral result. Write $\gamma$ for the image of 2 in $\mathrm{Gal}(\mathbf Q_\infty/\mathbf Q)$ and $T=\gamma-1$. For a finite-order character $\chi$ of an admissible extension, decompose it uniquely as $\psi\rho$ with $\psi$ of conductor prime to $p$ and $\rho$ cyclotomic. Write $\mathscr L_\psi(T)$ for the ordinary Mazur–Swinnerton-Dyer function in the $\psi$ direction, with the convention in §2. Over the field cut out by $\psi$, specialize the cyclotomic Selmer module at $\psi$ by tensor product over the **tame** group ring. This yields a free rank-two module over $\mathbf Z_p[\psi]$. Over at most its unramified quadratic extension it admits an **integral eigenbasis** for $\gamma$. The two eigenvalues minus one are precisely the two roots, with multiplicities, of $\mathscr L_\psi$ in the open unit disc.

Here is the finite-level assertion. Let $F_\chi$ be the field cut out by $\chi$. For $\chi\ne1$ let $B_\chi$ be the kernel of the norm on Weil restrictions of $E$ from $F_\chi$ to its subfield of index $p$, both restrictions to $\mathbf Q$. Put $B_1=E$. Write
$$
 O=\mathbf Z_p[\chi],\quad z=\rho(\gamma)-1,\quad
 M_\chi=\mathrm{Sel}_{p^\infty}(B_\chi/\mathbf Q)^\vee .
$$
Use the action specified in §4. For a uniformizer $\pi$ of $O$, normalize $v(\pi)=1$, $v(0)=\infty$. Then
$$
\begin{aligned}
 \mathrm{rank}_O M_\chi &= \mathrm{ord}_{T=z}\mathscr L_\psi(T),\\
 \ell_O(M_\chi/\pi^j M_\chi)
 &=\min\{2j,\ j+v(\mathscr L'_\psi(z)),\ v(\mathscr L_\psi(z))\}
 \qquad(j\ge1). \tag{1}
\end{aligned}
$$
Thus a value and a first derivative determine the complete $O$-module, including its free part. In particular $M_\chi$ is finite exactly when $L(E,\bar\chi,1)\ne0$. The derivative is $p$-adic. We do not infer orders of vanishing of complex twists from higher $p$-adic orders.

Over $F$ itself, §5 gives the leading coefficient of a norm of the analytic function as the product, up to a $p$-unit, of the order of the torsion in $X_F$ and a nonzero cyclotomic Bockstein regulator on the full Selmer lattice. This does not require finiteness of Sha.

### Comparison

[Lim, Conjecture 4.4, Proposition 4.5 and Lemma 4.6](https://arxiv.org/abs/2109.03985v2) gives a sufficient test for semisimplicity by attaining the Iwasawa $\lambda$-invariant as a finite-layer Selmer corank. Already over the degree-eleven field of conductor 23 this test cannot apply. We show in §4 that $\lambda=22$ while **every** layer has corank two. Our proof controls eigenvalues even when no power is a root of unity. [Kurihara, Theorem 2.2.2](https://kurihara.math.keio.ac.jp/StrSelmer3.pdf) controls the initial Fitting ideal. Even for a two-by-two matrix, knowledge of the determinant as a power series need not distinguish a scalar action from a nontrivial Jordan block. The ingredient here is anisotropy of the integral duality form after reduction. Two fixed auxiliary directions detect it for the entire family.

The [calculation at 5](conic.md) used a three-generator augmentation ideal and finite matrix computations for one tower. Its rigidity argument is unavailable for arbitrarily many tame variables. Here only the restriction to two tame variables and the cyclotomic line enters the certificate. Neither of the two auxiliary primes needs to ramify in $F$.

## 1. A self-dual presentation

Let $K$ be a finite admissible extension unramified at $p$, $P=\mathrm{Gal}(K/\mathbf Q)$, $B=\mathbf Z_p[P]$ and $\Lambda=B[[T]]$. This describes all required towers. Indeed by Kronecker–Weber the ambient group is a product of tame finite cyclic $p$-groups and the cyclotomic $\mathbf Z_p$. The character group of $F_\infty$ contains every cyclotomic character of $p$-power order. Removing the cyclotomic parts of the characters of $F$ therefore gives a field $K$ as above with $F_\infty=K_\infty$. Each tame ramified prime satisfies $q\equiv1\bmod p$.

We record the arithmetic and integral duality carefully. Denote the good traces by $a_q$. The [symbol and base calculation](fourier.md) §1, repeated by [the verifier](semisimple.py), gives two independent rational points, conductor 389, and split type $I_1$ at 389. The new traces are
$$
 (a_2,a_{11},a_{23},a_{67})=(-2,-4,-4,-5).
$$
In particular $11$ is ordinary, non-anomalous and prime to the Tamagawa number. The groups of points of the reductions at 23 and 67 have orders 28 and 73. Frobenius at 2 has irreducible characteristic polynomial modulo 11. Inertia at 389 gives a transvection by the Tate curve with discriminant exponent one. A conjugate with a different fixed line gives the other elementary subgroup. Thus the image contains $\mathrm{SL}_2(\mathbf F_{11})$, hence $\mathrm{SL}_2(\mathbf Z_{11})$ by Serre's lifting lemma applied to the closed commutator subgroup. The cyclotomic determinant gives surjectivity. The period argument of [fourier.md](fourier.md) §1 works unchanged with 11 in place of 5, by this irreducibility and good reduction. In particular the integer path function $s$ of that calculation is the real modular symbol for $E$, divided by the real period and scaled by a fixed rational 11-unit. The independence test with the two reductions at 41 and 61 still uses 5, as it only supplies a lower bound on the rational rank.

Write $V=T_p E$, with $V^+$ the ordinary formal submodule at $p$ and $V^-$ the unramified quotient. Tensor with $\Lambda$ with inverse tautological Galois action to form $\mathbb V,\mathbb V^\pm$. Use $S=\{\infty,p,389\}\cup\mathrm{Ram}(K/\mathbf Q)$, and form the fiber
$$
 C=\mathrm{fib}\big(R\Gamma(\mathbf Z_S,\mathbb V)
              \longrightarrow R\Gamma(\mathbf Q_p,\mathbb V^-)\big),
 \qquad \mathbf Z_S=\mathbf Z[1/q:q\in S_f].
$$
We use [Bullach–Burns, (2.5), Lemma 3.4 and Proposition 3.6](https://arxiv.org/abs/2509.13894v2) for perfection, derived coefficient change and duality. The local complete coefficient rings here are Gorenstein with finite residue field. In fact $\Lambda$ and the finite abelian group rings have independent relations $(1+X_i)^{p^{e_i}}-1$ in the finite variables, forming a regular sequence by successive monic distinguished division. The representations are finite free and ramified at only finitely many primes.

* At $q\in S_f$ other than $p$, $E[p]$ has no local invariants, by the hypothesis or by split type $I_1$ and $11\nmid388$. The residual local complex is acyclic by self-duality and the local Euler characteristic. Hence so is the perfect complex over $\Lambda$, by reduction modulo its maximal ideal.
* Both $V^\pm/p$ lack invariants, by $a_p\not\equiv1\bmod p$ and cyclotomic inertia. They are Cartier dual. Each local complex is therefore free of rank one placed in degree one, by the same reduction and the Euler characteristic at $p$.
* The global residual complex has $H^0=0$, cohomological dimension at most two and Euler characteristic $-1$. Cancelling unit pivots in $C$ gives a minimal square matrix $D$ over $\Lambda$ in degrees one and two.

At every finite subfield $J$ of $K_\infty$, specialization to $\mathbf Z_p[\mathrm{Gal}(J/\mathbf Q)]$ gives
$$
               H^2(C_J)=X_J. \tag{2}
$$
Here and below specialization of a complex is derived. Indeed Shapiro identifies the terms over $J$, and the vanishing of local residual invariants persists in $p$-extensions, since a nonzero module over a finite $p$-group in characteristic $p$ has nonzero invariants. The compact Kummer condition at $p$ is $H^1(J_v,V^+)$ inside $H^1(J_v,V)$. The reduction has order prime to $p$, so the Kummer image comes from formal points, and equality follows by saturation of the Kummer image and equality of ranks by the local logarithm and Euler characteristic. The quotient is $H^1(J_v,V^-)$ by local duality. All other finite local terms in $S$ vanish. Hence (2) is ordinary Poitou–Tate duality, as in [descent.md](descent.md) §1. Projection induces corestriction, dual to discrete restriction. Taking the inverse limit gives $\mathrm{coker}(D)=X_{K_\infty}$, since cokernels of these finite free presentations commute with the limit by compactness. Equivalently (2) computes exact coinvariants of $X_{K_\infty}$. The same argument for a quotient of $P$ computes the corresponding cyclotomic module.

Let $\#$ invert group elements, and use the same superscript for scalar twisting. There is an equivalence
$$
         C\simeq R\mathrm{Hom}_\Lambda(C^\#,\Lambda)[-3]. \tag{3}
$$
For detail, use compact support with **Tate** terms at infinity as in Proposition 3.6(ii) of Bullach–Burns. These terms vanish for odd $p$. By the local acyclicity away from $p$, there is a triangle
$$
 \widetilde R\Gamma_c(\mathbf Z_S,\mathbb V^\#)
   \longrightarrow C^\#
   \longrightarrow R\Gamma(\mathbf Q_p,(\mathbb V^+)^\#)
   \longrightarrow \widetilde R\Gamma_c(\mathbf Z_S,\mathbb V^\#)[1].
$$
Apply the dual on the right of (3). The Weil pairing identifies $(\mathbb V^\#)^*(1)$ with $\mathbb V$, and the dual of the formal summand with the ordinary quotient, with the same twist. Global and local duality identify the resulting triangle, after rotation, with the defining one of $C$. Indeed the last arrow before dualizing is induced by inclusion in the full local complex followed by the compact support boundary. Its dual is localization followed by the quotient, up to triangle sign, by compatibility of cup product with the boundary (the duality diagram (3.40) there). In particular $D$ is equivalent by invertible row and column operations to $(D^\#)^t$. A homotopy equivalence on the minimal free representatives is invertible in each degree by reduction to the residue field. We need no choice of sign for this equivalence.

## 2. The test at a single conductor

For $m$ the product of tame ramified primes, let
$$
 \theta(m p^k)=\sum_{a\in(\mathbf Z/m p^k)^\times}s(a/(m p^k))[a],
$$
with $[a]$ acting by raising roots of unity to the $a$th power. In the full group rings use the compatible ordinary elements for $k\ge1$
$$
 \alpha^{-k}\big(\theta(m p^k)-\alpha^{-1}
          \nu_{m p^k,m p^{k-1}}\theta(m p^{k-1})\big),
$$
where $\alpha$ is the unit root of $X^2-a_pX+p$ and $\nu$ sums over lifts. Project to $\Lambda$ and write $\vartheta$ for the limit. For $\mathscr L_\psi$ use tame conductor exactly $\mathrm{cond}(\psi)$ and specialize the tame part by $\psi$. One may also include extra admissible tame primes $q\equiv 1\bmod p$. Indeed forgetting $q$ multiplies the smaller element by $a_q-[q]-[q]^{-1}$, a unit by the hypothesis on $q$, by the Hecke relation [Kurihara (2.1)](https://kurihara.math.keio.ac.jp/StrSelmer3.pdf). Multiplying by a series unit leaves both expressions in (1) unchanged, since the additional derivative term is a multiple of the value.

Use $m_*=23\cdot67$, and project $\theta(121m_*)$ to the product of the three order-eleven quotients with generators $5,2,2$ at $23,67,121$ respectively. In augmentation variables $x,y,T$ (generator minus one), the terms through degree two modulo 11 are exactly
$$
             Q(x,y,T)=5x^2+4xy+10xT+9yT+6T^2. \tag{4}
$$
The verifier constructs the three logarithm tables by powering and checks their periods, then sums all 159720 unit paths from the primitive positive symbol, with binomial weights for the powers of the augmentation variables. The relations modulo 11 in the projected ring begin in degree 11. The transfer from level 11 to level 121 vanishes through degree two, since its norm factor is $T^{10}$ modulo 11. Thus (4) holds up to nonzero scalar also for the ordinary element. Projecting away the two tame primes costs units, so the pure cyclotomic function has order two modulo 11.

By Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Theorem 17.4, in the form stated immediately after (2.5) of Kurihara, the pure cyclotomic dual is torsion and its characteristic ideal contains this ordinary function. Surjectivity was checked in §1. Consequently its algebraic $\mu$-invariant is zero. This verifies the remaining hypothesis (iii) of Kurihara §1.1. There is no relaxation cost at the tame primes by local vanishing. His Theorem 2.2.2(1) therefore puts the modified element $\xi$ in $\mathrm{Fitt}_0(X_{K_\infty})=(\det D)$.

We explain the modification. In Kurihara §2.1 the full term in $\xi$ is $\vartheta$, up to our period unit. Every proper divisor term transfers a group-ring multiple of a lower ordinary element. It suffices first to take $K$ the product of the maximal $p$-power subfields at all $q\mid m$. After projection to the $p$-part, the lower element is a unit multiple of the projection of $\vartheta$. Lifting the multiplier and multiplying by the norm of the omitted tame kernel gives the transferred term, up to prime-to-$p$ multiplicities. This norm has augmentation divisible by $p$. Thus $\xi$ is associate to $\vartheta$. Both the containment and the association descend by projection to any $K$ with this support. If using the opposite Galois convention, the ideal of $\det D$ is invariant by (3).

Now enlarge the product of tame fields to include the two test primes. Write $s_0$ for the size of $D$. By (2) at $\mathbf Q$ and the two rational points, $s_0\ge2$. By minimality, $\det D$ projects modulo 11 into augmentation degree at least $s_0$. On the test quotient (4) the extra tame factors are units. Thus $\vartheta\in(\det D)$ forces $s_0=2$ and the multiplier to be a unit, since any nonunit would kill degree two. We obtain
$$
                (\det D)=(\vartheta),\qquad D|_{\mathrm{aug}}=0. \tag{5}
$$
The second statement follows since the augmented cokernel over $\mathbf Z_p$ has rank at least two. In particular $X_{\mathbf Q}\simeq\mathbf Z_p^2$. These conclusions descend to every required quotient. In §3 we keep the enlarged product until the duality form is determined.

## 3. Integral semisimplicity

Use $Z=(\gamma-1)/(\gamma+1)$, so $Z^\#=-Z$. Write $D=\sum_{i\ge0}M_i Z^i$. With $I$ the augmentation ideal of $B$, (5) gives $M_0\in M_2(I)$. Since $T=2Z/(1-Z)$, the coefficient of $Z^2$ in the pure cyclotomic determinant modulo $p$ is nonzero by (4), so $M_1$ is invertible over $B$. There is a factorization
$$
          D=U(Z)(ZI_2-A),\qquad A\in M_2(I),\quad U(Z)\in\mathrm{GL}_2(\Lambda). \tag{6}
$$
Indeed iterate $A\mapsto -M_1^{-1}(M_0+\sum_{i\ge2}M_iA^i)$ from zero. This increases the maximal-ideal precision of differences by at least one at each step. At the limit subtract the zero $\sum M_iA^i$ on the right, and factor every $Z^iI_2-A^i$ on the right by $ZI_2-A$. The other factor reduces to $M_1$ at the closed point. The cokernel is $B^2$ with $Z$ acting as $A$, by the same convergent division. By (3) the cokernel is also that for $ZI_2+(A^\#)^t$. Hence there exists $J\in\mathrm{GL}_2(B)$ such that
$$
                         (A^\#)^t J=-JA. \tag{7}
$$

**Determine the residual form.** On the two tame test factors modulo $p$, write $A=xX+yY$ through degree one, and let $J_0=J\bmod(p,I)$. Since inversion negates both linear terms, (7) gives $X^tJ_0=J_0X$ and $Y^tJ_0=J_0Y$. By (4)–(6) and comparison of the coefficient of $Z^2$,
$$
            \det(ZI_2-xX-yY)=\frac{Q(x,y,2Z)}{4\cdot6}. \tag{8}
$$
Every pair in (8) has nonscalar $X$ (its characteristic discriminant is nonzero). Hence $J_0$ is symmetric. Otherwise $J_0-J_0^t$ would be a nonsingular alternating form making $X$ self-adjoint, which in dimension two forces $X$ scalar by matrix multiplication.

The verifier enumerates all pairs in (8) by fixing the two traces and determinants and then checking the mixed coefficient. For all 1320 pairs it enumerates every projective symmetric form satisfying the two adjoint identities. Each pair gives one form, and all 55 forms obtained are nonsingular and **anisotropic**, tested on $(1,t)$ and $(0,1)$. This is independent of the basis of the presentation. As a check, the doubled matrix of $Q$ has determinant $4\bmod11$. The form $J_0(ZI_2-xX-yY)$ parametrizes the full symmetric matrix space since (8) is nonsingular. Comparing the doubled Gram determinants in (8) with that of $uv-w^2$, namely 2, gives $-\det J_0$ in the square class of $-2\cdot6\cdot4=7\bmod11$, a nonsquare.

**Pass to any tame character.** Specialize (7) at $\psi$, writing $A_\psi,J_\psi$ for the matrices and a bar for inversion of roots of unity on $\mathbf Z_p[\psi]$. If $\psi=1$, then $A_\psi=0$. Otherwise choose a generating root of unity $\zeta$ of its image and uniformizer $\varpi=\zeta-1$. The bar induces the identity on the residue field $\mathbf F_p$ and $\bar\varpi/\varpi\equiv-1\bmod\varpi$. Put
$$
         W=A_\psi-\tfrac12\mathrm{tr}(A_\psi)I_2.
$$
Taking traces in (7) shows that $\bar W^tJ_\psi=-J_\psi W$. If $W=0$ the action is scalar. Otherwise write $W=\varpi^k V_0$ with $V_0$ primitive, and let $V_1$ be its nonzero residue. Then
$$
                  V_1^tJ_0=(-1)^{k+1}J_0V_1 .
$$
If $\det V_1=0$, its trace zero gives $V_1^2=0$, so $V_1^tJ_0 V_1=0$. Anisotropy forces every column to vanish, a contradiction. Thus $V_0$ has unit determinant. Its roots $\pm\sqrt{-\det V_0}$ are distinct modulo $\varpi$ over at most the unramified quadratic extension, by Hensel's lemma. The two integral spectral projectors split the lattice into rank-one direct summands. This diagonalizes $A_\psi$ and therefore $\gamma=(1+Z)/(1-Z)$ integrally, even when the eigenvalues of $A_\psi$ themselves are congruent to high precision.

The result applies to all quotient groups by tensoring (6). Over characteristic zero one can separate the tame characters. For $F_\infty=K_\infty$, each element of $\Gamma_F$ acts on each such eigenline by the tame scalar times a cyclotomic power. This proves Greenberg semisimplicity, with $\mathbf Z_p$-rank $2|P|$ for $X_{F_\infty}$. Finite $\mathbf Z_p$-rank implies Iwasawa torsion by Cayley–Hamilton.

## 4. The two elementary divisors

First we justify the lattice at a finite character. For $\chi\ne1$ let $G=\mathrm{Gal}(F_\chi/\mathbf Q)$ and $H\subset G$ its subgroup of order $p$. Geometrically the norm defining $B_\chi$ is a product of summation maps on copies of $E$, so its kernel is connected. Dualization and the self-duality of $E$ give
$$
 T_p(B_\chi^t)=V\otimes_{\mathbf Z_p}\mathbf Z_p[G]/(N_H)
              \simeq V\otimes_{\mathbf Z_p}O(\chi^{-1}), \qquad N_H=\sum_{h\in H}h. \tag{9}
$$
Indeed the dual map repeats coordinates in each $H$-coset, and $N_H$ is the cyclotomic polynomial of order $|G|$ in a generator. Label the geometric factors by embeddings $g$. Identify the basis vector in position $g$ with $[g^{-1}]$ so that Galois acts by inverse translation, and send $[g]$ to $\chi(g)$. The $O$-action on the dual Selmer module in (1) is by precomposition with the dual endomorphisms on $B_\chi$ of this action on $B_\chi^t$.

Under (9), $C\otimes_\Lambda^{\mathbf L}O$ at $\chi$ computes the compact Selmer complex for $T_p(B_\chi^t)$. To see this at $p$, restrict rationally to a local splitting field contained in a completion of $F_\chi$. There the compact condition from $V^+$ is the Kummer condition on every summand by §1. Equality descends rationally by restriction and corestriction, whose composite is multiplication by the local degree. Both lattices are saturated. For the ordinary condition, the quotient embeds into $H^1$ of the twisted ordinary quotient, which is torsion free by absence of residual invariants (reduce modulo $\pi$). For Kummer this follows from the torsion freeness of the Tate module of local $H^1$ of the abelian variety. At all other finite places of $S$ there is acyclicity by residual reduction. Thus Poitou–Tate, using the dual abelian variety for the compact side, gives
$$
                   M_\chi=\mathrm{coker}(D(\psi,z)).
$$
Here one may forget to $\mathbf Z_p$-coefficients before applying duality, so no different ideal is needed. The case $\chi=1$ is (2).

Let $a,b$ be the eigenvalues of $\gamma-1$ after specialization at $\psi$ as in §3. Both are in the maximal ideal since $A\in M_2(I)$. Equations (5) and (6), using $Z=T/(2+T)$, give
$$
              \mathscr L_\psi(T)=u(T)(T-a)(T-b)
$$
with $u$ a series unit over the unramified extension. After unramified base change on $O$, the cokernel is diagonal with entries $z-a,z-b$. This proves the assertion on rank. Set $d_1\le d_2$ to be the two valuations of these entries, allowing infinity. Unramified extension preserves the elementary exponents. The value has valuation $d_1+d_2$. The derivative has valuation at least $d_1$, with equality if $d_1<d_2$, by the product rule. Thus the minimum in (1) is $\min(j,d_1)+\min(j,d_2)$ also when the two exponents agree. Its successive differences count the exponents at least $j$.

For $\rho\ne1$, the transfer at the primitive $p$-conductor evaluates to zero. For $\rho=1$, projecting from conductor $p\,\mathrm{cond}(\psi)$ gives the factor
$(1-\alpha^{-1}\psi(p))(1-\alpha^{-1}\psi(p)^{-1})$
by the Hecke relation and the $p-1$ lifts. This factor is a unit. The remaining primitive path sum is the nonzero period normalization times $\tau(\chi)L(E,\bar\chi,1)$ by the Gauss sum identity of [fourier.md](fourier.md) §1, using compatible embeddings. This proves the finiteness assertion.

**The field of conductor 23.** For the degree-eleven field, take any nontrivial $\psi$ and put $\varpi=\psi(5)-1$. For the full ordinary element with tame conductor 23, the quadratic modulo 11 is proportional to $Q(x,0,T)$ by tame projection. Higher terms have degree at least three modulo 11, and coefficients divisible by 11 have valuation at least ten in $\varpi$ units. Thus $\mathscr L_\psi(\varpi t)/\varpi^2$ reduces to a nonzero scalar times $5+10t+6t^2$ of discriminant $2\bmod11$, a nonsquare. No $p$-power root of unity minus one can be a root. For order at most 11 the rescaled residue is in $\mathbf F_{11}$, and for higher order the valuation is below one in $\varpi$ units so the quadratic term strictly dominates. For $\psi=1$ we have just the double root zero by (5)–(6). Hence every finite layer has corank two by (2) and character decomposition, whereas the $\lambda$-invariant is 22 by freeness in §3. In particular the two roots for each nontrivial tame character are genuine non-torsion cases of semisimplicity.

## 5. A regulator without a Sha hypothesis

Take $K$ with $F_\infty=K_\infty$ as in §1, without extra test factors. For a topological generator $\delta$ of $\Gamma_F$ use $U=\delta-1$, $\Lambda_F=\mathbf Z_p[[U]]$. Form the analytic norm
$$
     \mathcal A_F(U)=\mathrm{Norm}_{\Lambda/\Lambda_F}(\vartheta)
$$
using the ordinary function at the tame support of $K$. Here $\Lambda$ is finite free over $\Lambda_F$ on coset representatives for $\mathrm{Gal}(F/\mathbf Q)$. This norm is equivalently a product of Fourier evaluations. For $\delta=(g,\gamma^b)$ with the generator chosen so $b$ is a power of $p$, the factors are the branches $\psi$ evaluated at
$\rho(\gamma)(1+U)^{1/b}-1$ for $\chi=\psi\rho$ ranging over characters of $F$, retaining the full tame support. Indeed over $\overline{\mathbf Q}_p[[U]]$ the $|\,\mathrm{Gal}(F/\mathbf Q)\,|$ homomorphisms given by these substitutions have independent reductions at $U=0$ by the character table, hence split the finite free algebra. The substitutions of series can be taken by Taylor expansion at the finite characters.

Restrict $D$ to $\Lambda_F$ as a matrix $D_F(U)$ by this finite free basis. Then
$$
 \mathcal A_F(U)\sim\det D_F(U), \qquad
 \mathrm{coker}(D_F(0))=X_F,
$$
where $\sim$ means up to a unit. The determinant assertion follows from (5) and the determinant of restriction of scalars, and the cokernel assertion is (2). Define the cyclotomic Bockstein
$$
 \beta_F:\ker D_F(0)\longrightarrow X_F/(X_F)_{\mathrm{tors}},
 \qquad v\longmapsto [D_F'(0)v].
$$
This is the connecting map modulo $U^2$ followed by projection to the free quotient, using $U$ as basis of $(U)/(U^2)$. It defines a pairing on the compact Selmer lattice. Indeed the degree-one kernel is compact Selmer cohomology by §1 and the target is its integral dual by (3) specialized to $F$ and the coefficient-of-identity pairing on the finite group ring. Explicitly, for a two-term free complex over $\mathbf Z_p$ the dual transpose cokernel modulo torsion is the dual of the kernel, by Smith reduction.

Writing $r_F=\mathrm{rank}_{\mathbf Z_p} X_F$, one has
$$
 \mathrm{ord}_{U=0}\mathcal A_F=r_F,\qquad
 v_p([U^{r_F}]\mathcal A_F)
       =\ell_{\mathbf Z_p}((X_F)_{\mathrm{tors}})+v_p(\det\beta_F)<\infty. \tag{10}
$$
In fact the order of the determinant is the length at the prime $(U)$ of the cyclotomic module. By semisimplicity this equals the dimension of its rational $\delta$-coinvariants, namely $r_F$. Now apply constant invertible row and column operations putting $D_F(0)$ in Smith form with its zero block of size $r_F$ last. In degree $r_F$ the determinant is the product of the nonzero Smith entries times the determinant of the bottom-right block of the derivative. This block is precisely $\beta_F$. This proves (10) and nondegeneracy. When primary Sha is finite the torsion term is its log order and the lattice is the $p$-adic completion of the points. In general the formula uses the full Selmer lattice, without identifying it with points.

## Reproduction

The standard claim **semisimplicity** in [manifest.toml](manifest.toml) runs [semisimple.py](semisimple.py). It rechecks the 2730 relations of rank 389 and the base data, and verifies the new traces, (4) and the exhaustive test (8). A mixed-coefficient error is rejected. A second negative control retains a nonsingular ternary form and the cyclotomic square but has isotropic residual duality. The certificate covers these finite computations. The cohomological, integral and analytic reductions are the written proof above.
