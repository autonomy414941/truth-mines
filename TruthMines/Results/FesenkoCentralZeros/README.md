# Central zeros in the proposed adelic pole comparison for BSD

For a regular elliptic surface over the integers of a number field, let $r$ be the Mordell–Weil rank, $h=r+1$ and $J$ the number of extra components of the split singular fibres. Use the zero section and a basis modulo torsion as the horizontal curves. The expected pole of order $2(h+J)$ in [Fesenko, *Adelic approach to the zeta function of arithmetic schemes in dimension two*, §9(b), pp. 36–37](https://ivanfesenko.org/wp-content/uploads/2021/10/ada.pdf#page=36) can instead be a **zero of unbounded order**, even after removing the entire unit-rank correction. The corresponding principal part of the boundary term is zero.

This concerns the explicit pole comparison in a proposed approach to rank BSD. It is consistent with rank BSD. It leaves open a method that first divides out the central horizontal zeros. [*Analysis on arithmetic schemes II*, §58](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=89) discusses a comparison accounting for units, without specifying a final formula. See also [problem P32](https://ivanfesenko.org/wp-content/uploads/prad-1.html). No assertion about an unpublished refinement of either proposal is needed.

## The obstruction

Let $K$ have degree $d$ and write $A=|\Delta_K|\sqrt{N\mathfrak f_{E/K}}$. Suppose the completed Hasse–Weil function $F$ is entire, has its usual absolute-value functional equation, and is bounded on the strip $-3\le\Re s\le5$. Put $Z(t)=(t-1)\zeta_K(t)$. Suppose near $1/2$ we have

$$
 Z(t)=G(t)\prod_{i=1}^D\phi_i(t)^2,\qquad \phi_i(1-t)=-\phi_i(t)
$$

with all factors holomorphic there. Take any $h$ rational sections and any $J\ge0$. For every holomorphic multiplier $U$ at 1 consider the germ

$$
 I_U(s)=U(s)\left(\frac{Z(s)Z(s/2)^h}{(s-1)^{J+1} F(s)}\right)^2 .
$$

**Theorem.** For integers $b\ge0$ with $A\le2^b$, if
$$
 2b+4d+J<Dh,
$$
then $I_U$ extends through 1 with a zero of order at least $2Dh$ (allowing the zero germ).

**Arithmetic application.** Fix *any* elliptic curve over $\mathbf Q$ and *any* finite solvable Galois extension of $\mathbf Q$. There is a fixed finite solvable Galois field $M$ containing that extension such that for
$$
 K_Y=M(\sqrt p:p\le Y,\ p\text{ prime}),\qquad D=2^{\pi(Y)-2},
$$
the theorem applies for all sufficiently large $Y$ with $h=r+1$. Here $\pi(Y)$ counts rational primes and $r\gg_E (Y/\log Y)^2$. In fact the inequality holds uniformly as soon as $h/Y$ tends to infinity. It need not use all the generators. Thus the examples are cofinal among finite solvable Galois extensions, including fields outside the totally real and CM cases. The [field construction](fields.md) gives an elementary supply of points and a simultaneous supply of symplectic zeros. No rank conjecture, zero-location hypothesis or theorem equating ranks over number fields enters this argument.

For example the fixed curve can be $y^2+y=x^3+x^2-2x$ (389a1), already of rank two over $\mathbf Q$. In this case $M$ can be just the compositum of Serre's real quaternion field with $\mathbf Q(i)$, or with $\mathbf Q(i)$ and any prescribed finite solvable Galois field. If one wants an example outside the CM and totally real cases, include the splitting field of $x^4-x-1$.

## Why this is the pole in question

Use the standard centrally normalized test. By [§§5.3–5.5, 7.3 of the 2008 paper](https://ivanfesenko.org/wp-content/uploads/2021/10/ada.pdf#page=23) or [§§40,48 of the 2010 paper](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=53), the actual first calculation, up to an analytic unit at 1, gives
$$
 \left(\frac{\zeta_K(s)\zeta_K(s-1)}{L(E/K,s)}
       \prod_{v\ {\rm bad}}(1-q_v^{1-s})^{-(m_v-1)}\right)^2
       \Lambda_K(s/2)^{2h}.
$$
Here the model is minimal regular and split semistable, $m_v$ is the index in type $I_{m_v}$, $J=\sum_v(m_v-1)$ and $\Lambda_K$ is the completed Dedekind zeta function. For instance the finite horizontal factor at $v$ in the proof of §40 is $(1-q_v^{-s/2})^{-2}$ up to an exponential. The real archimedean gamma term is $\Gamma(s/4)^2$. Each field of a rational section is $K$. The $s/2$ matters. The comparison proposed at the end of §9 uses separate horizontal integrals with pole at $s=1$.

The factors $(s-1)/(1-q_v^{1-s})$ extend to units, as do the archimedean and exponential factors at the arguments used here. This gives $I_U$ with $U$ equal to a unit times $\zeta_K(s-1)^2$. If $u$ is the unit rank, $z=\operatorname{ord}_{1/2}\zeta_K$ and $\rho=\operatorname{ord}_1 L(E/K,s)$, the exact order (positive for a zero) is
$$
 2(hz+u-1-J-\rho).
$$
Division by $(s-1)^{2u}$ or by $\zeta_K(s-1)^2$ still gives $I_U$ with holomorphic multiplier. All these germs vanish to order at least $2Dh$ in the examples. To produce the proposed pole by multiplying the unit-corrected germ, a multiplier must itself have a pole of order **at least** $2Dh+2(h+J)$. Any finite sum of terms with holomorphic multipliers still vanishes to the indicated order. This includes changing the horizontal Tate tests at finitely many places with the standard unramified factors elsewhere. Indeed the local zeta integrals of Schwartz–Bruhat functions at argument $s/2$ are holomorphic for $\Re s>0$, and the factors they replace are nonzero there near 1.

The second calculation (§6, or §45) changes the original integral to the integrated boundary term by subtraction of entire functions. It gives continuation of the latter and the same principal part, without requiring continuation of each inner integral separately. Only the original integral is asserted to have the high-order zero. The functional equation for the original follows here also from the displayed product. The extra gamma powers from $\zeta_K(s)\zeta_K(s-1)$ relative to $L(E/K,s)$ give, up to constants and the conductor, $(s-1)^{-d}$ in the completed quotient by duplication. Its square is invariant under $s\mapsto 2-s$. The exponential in §5.5 compensates the conductor and the extra component factors.

## Proof of the theorem and verification boundary

The proof in [Solution.lean](Solution.lean) starts with the actual number-field Weierstrass $L$-series and the pole-cleared continuation of Mathlib's Dedekind series. The analytic hypotheses and signed factorization are explicit in [Statement.lean](Statement.lean) and [Statement/Completion.lean](Statement/Completion.lean).

* On $\Re s\ge3$, the Hasse bounds give $|P_v(q^{-s})-1|\le 7/(4p^2)$ for a local inverse Euler polynomial at $v\mid p$ with norm $q$. Indeed $2\sqrt q\le3q/2$ and $|q^{-s}|\le1/4$. Both the factor and its inverse have modulus at most $(1-p^{-2})^{-2}$. There are at most $d$ places above $p$, and $\prod_{k=2}^{n+1}(1-k^{-2})^{-1}=2(n+1)/(n+2)$. The Core Euler product now bounds both $|L|$ and $1/|L|$ by $2^{2d}$.
* For $F(s)=A^s(\Gamma(s)/(2\pi)^s)^d L(E/K,s)$ on the Euler half-plane, $F(3)\ne0$. The gamma integral and $24/(2\pi)^5\le2/(2\pi)^3$ give $|F(5+it)|\le |F(3)| A^2 2^{4d}$. Reflect and apply Phragmén–Lindelöf. At $3$ in the disk of radius 4 centered at 1, Schwarz's lemma costs a factor $2^{-\rho}$, so $\rho\le2b+4d$.
* Each $\phi_i(s/2)$ is divisible analytically by $s-1$. Extract $2Dh$ factors from the numerator before squaring. At most $J+1+\rho\le Dh$ are lost in the denominator. The conclusion supplies a holomorphic quotient on an actual punctured neighborhood, including when $U$ vanishes.

The kernel verifies this theorem. The identification with the literature, base change, the Artin and Hecke input and the arithmetic construction in [fields.md](fields.md) are written arguments for review. The Lean theorem does not assert modularity or construct the fields.
