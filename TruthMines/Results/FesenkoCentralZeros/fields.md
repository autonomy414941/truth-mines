# Serre’s field and the Artin factor in the comparison

## The quaternion field

Use Serre's example as recorded in [N. Ng, *Limiting distributions and zeros of Artin L-functions*, §2.5, p. 23](https://www.cs.uleth.ca/~nathanng/RESEARCH/phd.thesis.pdf#page=32). Here are the details needed for the sign. Put
$$
 a=\sqrt5,\quad b=\sqrt{41},\quad U=(5+a)/2,\quad V=(41+ab)/2,\quad
 L=\mathbf Q(a,b,\sqrt{UV}).
$$
Both factors are totally positive. Their products with their respective conjugates are $5$ and $9\cdot41$. For the three sign changes of $a$, of $b$ and of both, respectively, the quotient of the conjugate of $UV$ by $UV$ is the square of
$$
 \frac aU\frac{3b}V,\qquad \frac{3b}V,\qquad \frac aU.
$$
Each multiplier times its transform under that sign change is $-1$. Thus $UV$ is not a square in the biquadratic field (a coboundary would give $+1$), all three nontrivial involutions lift to order four, and the group is $Q_8$.

Only $5,41$ ramify. Away from $2,5,41$, only primes above 3 need consideration. A prime over 3 dividing $V$ cannot divide its conjugate since their difference is $ab$. The valuation is therefore two. At 2, put $u=(1+a)/2$, $v=(1+b)/2$. Then
$$
 UV-(uv+v+1)^2=-12u-4v+20 .
$$
Consequently $(\sqrt{UV}+uv+v+1)/2$ is integral and its relative quadratic discriminant $UV$ is a unit at 2.

At $p=5,41$ inertia maps nontrivially to the biquadratic quotient. It is tame cyclic, hence of order four. Frobenius acts by the $p$-th power, hence trivially on inertia. Its centralizer in $Q_8$ is inertia itself. The faithful degree-two representation $\psi$ has determinant one and restricts locally as $\xi\oplus\xi^{-1}$ with $\xi$ tamely ramified of order four. By the root-number identity for a character and its inverse the local sign is
$\xi(-1)=(-1)^{(p-1)/4}$. The two signs are $-1,+1$. Infinity contributes $+1$.

## Witness for the Artin hypotheses

Write $K=L$, $k=\mathbf Q(a,b)$ and $\psi$ for the faithful two-dimensional character. In [Statement/Artin.lean](Statement/Artin.lean) use $D=1$. The single conductor $n$ is 1, $\chi$ is the trivial character modulo 1, $f=L(s,\psi)$ and $G=(s-1)\zeta_k(s)$. These are the complete witness data, with the following verifications.

1. **Quartic characters.** Send $2\bmod5$ and $6\bmod41$ to $i$. The verifier checks they generate the unit groups and that $-1$ has exponents 2 and 20. Both characters have exact order four and are primitive since the moduli are prime. Replacing a character by its inverse leaves the pair unchanged.
2. **Local factors.** The trivial $\chi$ has conductor one, is even and quadratic in the sense $\chi^2=1$, and its Gauss sum is 1. At 5 and 41 inertia has no invariants in $\psi$. At every other prime $\psi$ has determinant one. Its trace is zero off the center and $2,-2$ on the two central elements. The first case occurs if either of 5 and 41 is nonsquare at an odd prime, and also at 2 by the unramified quadratic field of discriminant 5. At 3 the test for 5 already fails. If both are squares, the remaining test is whether $(5+a)(41+ab)$ is a square modulo $p$. It is a unit there by the norms above, and the sign-change formulas give independence of the choices. This is precisely the reciprocal polynomial in the product for $f$, absolutely convergent for $\Re s>1$.
3. **Continuation and sign.** Inducing a faithful quartic character of any index-two subgroup gives $\psi$ by the character table of $Q_8$. Hence the Artin function is an entire finite-order Hecke character L-function over the corresponding quadratic field, by induction and Hecke's theorem. Its dual is itself. At each ramified prime the tame Artin conductor exponent is two. At infinity the two characters are trivial. Thus the completed weight is $(205/\pi)^s\Gamma(s/2)^2$. The local epsilon computation uses Tate's one-dimensional formula on the inverse pair at each ramified prime, with the standard rational additive character of conductor zero there. The unramified parts at a uniformizer cancel within the pair. At unramified places and infinity the factors are one. The result is
$$
\frac{\tau(\xi)\tau(\xi^{-1})}{5}
\frac{\tau(\eta)\tau(\eta^{-1})}{41}.
$$
Changing the sign of the additive character does not affect the product. This is the expression in the functional equation in the statement, since both remaining factors for conductor one equal 1. It evaluates to $-1$ by [Epsilon.lean](Epsilon.lean), independently of the generator check. Reflection in the opposite direction gives the same sign.
4. **Dedekind product.** The regular representation decomposes as the inflated regular representation of the biquadratic quotient plus two copies of $\psi$. The zeta product, including the ramified factors by inertia invariants, is $\zeta_L=\zeta_k f^2$. The only pole of $\zeta_k$ is simple at 1, so $G$ is entire. This gives the required right-half-plane identity. [Horizontal.lean](Horizontal.lean) transfers it to the Core continuation.

These identifications use classical results on Artin and Hecke L-functions. They are the written part of the reduction. The prime data used in the interval proof for the separate degree-four tensor $L(E\otimes\psi,s)$ are the same, but that tensor has a different functional equation and sign.
