# A common rank of two with no boundary pole

This is the finite witness for the [boundary pole obstruction](../../TruthMines/Results/FesenkoCentralZeros/README.md). The four abelian factors contribute orders $0,0,1,1$. The remaining isotypical factor is nonzero. We give the analytic error bounds and the arithmetic reduction here, so that the verification does not depend on numerical rank software or any recent general BSD claims.

## The curve, field and pole prediction

Take $E=X_0(11)$, with equation $y^2+y=x^3-x^2-10x-20$ (11a1). The change $(x,y)\mapsto(4x,8y+4)$ gives the integral model with cubic coefficients $-4,-160,-1264$ in the Lean statement. The displayed minimal equation has $c_4=496$, $c_6=20008$, $\Delta=-11^5$. At 11, $-c_6\equiv1$, so the only bad fibre is split multiplicative $I_5$.

Take $L$ to be [Serre's real quaternion field](../../TruthMines/Results/FesenkoCentralZeros/fields.md#the-quaternion-field) with quadratic generators $\sqrt5,\sqrt{41}$, and let $k$ be the biquadratic subfield they generate. The primes 5 and 41 have inertia of order four in $L$, so the tame discriminant is $205^6$. At 11 the two quadratic symbols are $+1,-1$. Frobenius has order four, giving two places of residue degree four and no ramification. Thus $J=2(5-1)=8$, $u=7$, $A=205^6\cdot11^4<2^{60}$. The eight component norms in the calculation are all $11^4$. The constant $C$ in the vertical factor is $11^{40}$.

We will prove that both ranks over $L$ are two. Thus $h=3$. The one quaternionic sign-minus factor with multiplicity two gives $D=1$, hence horizontal order $l\ge12$. The corrected criterion predicts a pole of order $2(3+8-7)=8$ for the integrated boundary. Instead the **whole integral has a zero of order at least four**, since
$$
     l+2u-2(J+2+1)\ \ge\ 12+14-22=4.
$$
The integrated boundary is holomorphic and strictly negative at the center. Even with the full shifted zeta factor removed, the whole integral can have a pole of order at most ten, compared with the proposed twenty-two. These inequalities use the same first calculation and section count as the general theorem.

## Arithmetic reduction

Write $\psi$ for the two-dimensional faithful character of $\operatorname{Gal}(L/\mathbf Q)=Q_8$. The characters of the abelianization are the Kronecker characters $\chi_d$ for $d=1,5,41,205$. Artin formalism gives
$$
 L(E/L,s)=\prod_d L(E\otimes\chi_d,s)\ L(E\otimes\psi,s)^2.
$$
Here and below use the primitive local factors in the elliptic normalization. At primes of possible ramification of a character the curve has good reduction, and at 11 all these characters are unramified.

For the abelian factors we apply Gross–Zagier and Kolyvagin, or [S. Zhang, *Heights of Heegner points on Shimura curves*, Theorem A, p. 2](https://www.williamstein.org/people/zhang/H4.pdf#page=2) over $\mathbf Q$. For the other factor let $\delta$ be the quadratic character of $L/k$. Its induction to $\mathbf Q$ is $2\psi$, by restriction of the five characters to the center. The elliptic curve $E^\delta/k$ consequently has $L$-function $L(E\otimes\psi,s)^2$. It is modular by cyclic base change from $\mathbf Q$ followed by twisting. The base change stays cuspidal, as explained in [the field construction](../../TruthMines/Results/FesenkoCentralZeros/fields.md#reduction-continuation-and-size). It has rational Hecke eigenvalues, parallel weight two and trivial central character. The field $k$ is totally real and every place above 11 has conductor exponent one, since $\delta$ is unramified there. Thus Zhang's Theorem A applies in even degree as well. The nonvanishing below gives rank zero for $E^\delta(k)$.

The two successive decompositions under the abelian group of $k/\mathbf Q$ and the involution of $L/k$ give
$$
 \operatorname{rank} E(L)=\sum_d\operatorname{rank} E^d(\mathbf Q)+\operatorname{rank}E^\delta(k)
   =0+0+1+1+0.
$$
The same input gives finite Tate–Shafarevich groups, which pass to $E/L$ by Weil restriction and isogeny. In particular the $p^\infty$-Selmer corank is two for every prime $p$. Only the rank comparison is needed for the obstruction.

## The analytic input to the verifier

The normalized weight-two form of level 11 is $\eta(z)^2\eta(11z)^2$. One can identify it by the eta-quotient criterion and $\dim S_2(\Gamma_0(11))=1$, together with modularity and the conductor above. The verifier uses Euler's pentagonal number identity twice and exact integer polynomial multiplication for its coefficients $a_n$.

For a real primitive twist in the list, the conductor is $11d^2$ and the root number is $(d/11)$. Indeed the original sign is positive by the split fibre and infinity. The coprime even quadratic twist contributes the character at 11. Set $\lambda=2\pi/(d\sqrt{11})$. For positive sign the central value is
$$
 2\sum_{n\ge1} \frac{a_n\chi_d(n)}n e^{-\lambda n}.
$$
For negative sign the central derivative is the same expression with $e^{-x}$ replaced by
$E_1(x)=\int_1^\infty e^{-xt}\,dt/t$. These follow by splitting the Mellin integral at the symmetry point, or integrating the completed function at $1+w$ against $1/w$ and $1/w^2$, respectively. In the derivative case the central value is zero, so the derivative of the completion weight contributes nothing. For $x\ge1$, $E_1(x)\le e^{-x}$. Since $|a_n|\le d_2(n)\sqrt n\le 2n$, the error after $M=3000$ is at most
$$
 4e^{-\lambda(M+1)}/(1-e^{-\lambda}).
$$
All four lower endpoints are positive. The two of order zero exceed $0.25,2.83$ and the two derivatives exceed $3.14,11.02$, in increasing order of $d$.

For $L(E\otimes\psi,s)$ one can induce from the quartic character of the cyclic extension $L/\mathbf Q(\sqrt5)$ and apply quadratic base change and the standard twisted $\mathrm{GL}_2$ functional equation. Its completion is, up to a positive constant,
$$
    (11\cdot205^2)^s (2\pi)^{-2s}\Gamma(s)^2 L(E\otimes\psi,s).
$$
The conductor exponents are two at 11 and four at 5 and 41. The representation is self-dual in unitary normalization with sign $+1$. At infinity there are two copies of the archimedean factor of the curve. At 11 the two unramified twists of Steinberg have inverse unramified characters and the signs multiply to $+1$. At 5 and 41 the unitary Satake characters of the curve form an inverse pair. They twist two mutually inverse tame characters of order four. The four contributions group into two inverse pairs with equal value at $-1$, hence product $+1$.

To compute the coefficients $b_n$ of this degree-four series, put $b=p$ at good primes and $b=0$ at 11. At 5 and 41 the local factor is one. Elsewhere put $r=\psi(\mathrm{Frob}_p)/2$.
If $r=\pm1$, the local denominator is $(1-ra_p T+bT^2)^2$. If $r=0$ the Frobenius eigenvalues are $i,-i$, giving
$1+(a_p^2-2b)T^2+b^2T^4$. The [splitting test](../../TruthMines/Results/FesenkoCentralZeros/fields.md#simultaneous-zeros) gives $r$. In particular 2 and 3 both have trace zero. The code uses reciprocal power series followed by multiplicativity. After each prime, all coefficients supported on the primes processed so far have their final values.

Put $k_0=4\pi/(205\sqrt{11})$, $x_n=k_0^2n/4$. The central value is
$$
  2\sum_{n\ge1} \frac{b_n}{n} W(x_n),
  \qquad W(x)=\int_0^\infty e^{-t-x/t}\,dt=2\sqrt x\,K_1(2\sqrt x).
$$
Indeed the inverse Mellin kernel of $\Gamma(1+w)^2/w$ is the displayed integral, by taking its Mellin transform. Shifting the line from $\Re w=2$ to $-2$ crosses just the central residue, and the sign $+1$ makes it twice the integral on the right. The completed twisted cusp form decays rapidly in fixed strips. This gives the formula and the Bessel identity also follows from the standard integral for $K_1$.

The verifier sums through $250000$ in Arb balls and bounds the rest with
$$
 W(x_n)\le8e^{-\beta\sqrt n},\qquad \beta=k_0\sqrt{7/8}.
$$
This follows by retaining $t/8$ and using $7t/8+x/t\ge2\sqrt{7x/8}$. Through $M=2000000$ it sums the resulting upper bounds with the actual $|b_n|$. After that, $|b_n|\le d_4(n)\sqrt n$ by the local parameters. Since $y e^{-\beta\sqrt y}$ decreases for $\beta\sqrt y>2$, the remaining error is at most
$$
 16 M e^{-\beta\sqrt M}\sum_{n\ge1} d_4(n)n^{-3/2}
 \ \le\ 16\cdot81 M e^{-\beta\sqrt M}.
$$
Here $\zeta(3/2)\le 1+\int_1^\infty x^{-3/2}dx=3$. The first sum is between 2.7503 and 2.7504. The two errors are below 0.0224 and 0.0624. In particular the tensor value lies strictly between two and three.

## Verification boundary

The [manifest](manifest.toml) checks the five analytic decisions with the pinned python-flint version. The negative tests demand a false tensor lower bound and a wrong parity. The [Lean theorem](../../TruthMines/Results/FesenkoCentralZeros/Statement.lean) handles the pole comparison under explicit analytic inputs. The identifications, classical theorems and analytic reduction above are written parts of the proof. There is no claim of a Lean derivation of Zhang's theorem, the modularity input or the approximate functional equations.
