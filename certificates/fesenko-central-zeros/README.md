# The arithmetic instance of the conditional comparison

This is the finite witness for the [boundary pole obstruction](../../TruthMines/Results/FesenkoCentralZeros/README.md). The four abelian factors contribute orders $0,0,1,1$. The remaining isotypical factor is nonzero. We give the analytic error bounds and the arithmetic reduction here, so that the verification does not depend on numerical rank software or any recent general BSD claims.

## The curve, field and pole prediction

Take $E=X_0(11)$, with equation $y^2+y=x^3-x^2-10x-20$ (11a1). The displayed minimal equation has $c_4=496$, $c_6=20008$, $\Delta=-11^5$. At 11, $-c_6\equiv1$, so the only bad fibre is split multiplicative $I_5$.

Take $L$ to be [Serre's real quaternion field](../../TruthMines/Results/FesenkoCentralZeros/fields.md#the-quaternion-field) with quadratic generators $\sqrt5,\sqrt{41}$, and let $k$ be the biquadratic subfield they generate. The primes 5 and 41 have inertia of order four in $L$, so the tame discriminant is $205^6$. At 11 the two quadratic symbols are $+1,-1$. Frobenius has order four, giving two places of residue degree four and no ramification. Thus $J=2(5-1)=8$, $u=7$, $A=205^6\cdot11^4<2^{60}$. The eight component norms in the calculation are all $11^4$. The constant $C$ in the vertical factor is $11^{40}$.

## Two independent points without any rank theorem

For $d=41,205$ use the twist
$$
 (2y-d)^2=4x^3-4dx^2-40d^2x-79d^3 .
$$
The verifier uses the exact fractions in [arithmetic_inputs](verify.py) and checks both equations, including the point of large height for 205. The map to $E$ sends $(x,y)$ to
$$
 \left(\frac xd,\ \frac{(2y-d)/(d\sqrt d)-1}2\right).
$$
It preserves infinity and its conjugate under a change of sign of $\sqrt d$ is its negative.

The two curves have good reduction at 17 and 23. Direct enumeration including infinity gives 16 and 25 points for 41, and 20 and 23 for 205. The two counts in each pair are coprime. Prime-to-residue-characteristic torsion injects under reduction. The count at 17 is prime to 23 and the count at 23 is prime to 17, so even these exceptional torsion primes are excluded. Both points therefore have infinite order. The characters of $\sqrt{41}$ and $\sqrt{205}$ are distinct on the biquadratic group. Applying a sign change to an integral relation modulo torsion and subtracting isolates twice one term, proving independence. This establishes the rank lower bound in the statement.

## Mapping the elliptic inputs to the theorem

Use $K=L$, $W=E_L$ and the five functions $a,b,c,d,e$ given by the four linear twists in discriminant order $1,5,41,205$ and the tensor by $\psi$. Unlike the field generators, these letters in the Lean statement denote functions of the complex variable.


Write $\psi$ for the two-dimensional faithful character of $\operatorname{Gal}(L/\mathbf Q)=Q_8$. The characters of the abelianization are the Kronecker characters $\chi_d$ for $d=1,5,41,205$. Artin formalism gives
$$
 L(E/L,s)=\prod_d L(E\otimes\chi_d,s)\ L(E\otimes\psi,s)^2.
$$
Here and below use the primitive local factors in the elliptic normalization. At primes of possible ramification of a character the curve has good reduction, and at 11 all these characters are unramified.

Thus the equality in the Lean statement holds on the half-plane of absolute convergence. All five functions are entire by modularity and twisting, using induction as detailed below. The zeros of $c,d$ are forced by their signs. The four linear decisions and one tensor decision checked below supply the remaining five inequalities. The model and field above give the unit rank and fibre inputs. The [Artin audit](../../TruthMines/Results/FesenkoCentralZeros/fields.md) verifies the input for the horizontal part. The last argument $T$ in the Lean theorem is the sum of the two entire upper integrals in the second calculation.

It follows that the analytic rank is two and the integrated boundary is holomorphic for every possible arithmetic rank of this curve. This already excludes the positive pole of the published proposal.

## Checking rank equality for the two equivalences

For the abelian factors we apply Gross–Zagier and Kolyvagin, or [S. Zhang, *Heights of Heegner points on Shimura curves*, Theorem A, p. 2](https://www.williamstein.org/people/zhang/H4.pdf#page=2) over $\mathbf Q$. For the other factor let $\delta$ be the quadratic character of $L/k$. Its induction to $\mathbf Q$ is $2\psi$, by restriction of the five characters to the center. The elliptic curve $E^\delta/k$ consequently has $L$-function $L(E\otimes\psi,s)^2$. It is modular by cyclic base change from $\mathbf Q$ followed by twisting. At each quadratic step the base change stays cuspidal, since a nontrivial quadratic self-twist would give dihedral type, whereas the local representation above 11 is Steinberg up to twist. Equivalently a quadratic self-twist would force CM, excluded by multiplicative reduction. It has rational Hecke eigenvalues, parallel weight two and trivial central character. The field $k$ is totally real and every place above 11 has conductor exponent one, since $\delta$ is unramified there. Thus Zhang's Theorem A applies in even degree as well. The nonvanishing below gives rank zero for $E^\delta(k)$.

The two successive decompositions under the abelian group of $k/\mathbf Q$ and the involution of $L/k$ give
$$
 \operatorname{rank} E(L)=\sum_d\operatorname{rank} E^d(\mathbf Q)+\operatorname{rank}E^\delta(k)
   =0+0+1+1+0.
$$
In particular the unit-corrected prediction is $2(3+8-7)=8$. This upper bound on rank from classical theorems is only needed to test the implication from rank equality.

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
$1+(a_p^2-2b)T^2+b^2T^4$. The [splitting test](../../TruthMines/Results/FesenkoCentralZeros/fields.md#witness-for-the-artin-hypotheses) gives $r$. In particular 2 and 3 both have trace zero. The code uses reciprocal power series followed by multiplicativity. After each prime, all coefficients supported on the primes processed so far have their final values.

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

The [manifest](manifest.toml) verifies the point identities, torsion tests, fibre and character computations, and five analytic inequalities with pinned python-flint. The three negative tests shift a rational point, demand a false tensor lower bound or prescribe a wrong parity. The [Lean theorem](../../TruthMines/Results/FesenkoCentralZeros/Statement.lean) derives the analytic order and exclusion of the proposed pole from the stated inputs. The reduction arguments, including the classical theorems justifying these inputs, the identification with the integrated boundary and the independent rank upper bound, are written proofs.
