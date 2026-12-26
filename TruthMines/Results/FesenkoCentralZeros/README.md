# Failure of the adelic boundary pole criterion for rank BSD

For the curve 11a1 over Serre's real quaternion field the analytic rank, Mordell–Weil rank and every $p^\infty$-Selmer corank equal **two**. The unit-corrected boundary criterion calls for an **eighth-order pole** at $s=1$. The boundary is holomorphic and nonzero there. The whole integral has a **zero of order at least four**. See the [interval certificate and arithmetic proof](../../../certificates/fesenko-central-zeros/README.md).

## Which rank criterion fails?

Use the zero section and the sections of a basis modulo torsion on the minimal regular model, with split multiplicative bad fibres. Write $h=r+1$ for the number of sections, $r$ for the arithmetic rank, $J$ for the total number of extra components and $u=r_1+r_2-1$ for the unit rank of the number field $K$.

* [Fesenko (2008), §9(b), pp. 36–37](https://ivanfesenko.org/wp-content/uploads/2021/10/ada.pdf#page=36) proposes to obtain a pole of order $2(h+J)$ from a restricted boundary calculation. [Fesenko (2010), §58, pp. 88–90](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=88) accounts for units in the proposed comparison and leaves details open. See also [*Problems in higher adelic theory*, slides 17, 21–22](https://ivanfesenko.org/wp-content/uploads/hatprob.pdf#page=46) and [problem P32](https://ivanfesenko.org/wp-content/uploads/prad-1.html).
* [Czerniawska, *Higher adelic programme, adelic Riemann-Roch theorems and the BSD conjecture* (2018), §§8.1–8.2, especially Theorem 8.2.5 and Corollary 8.2.6, p. 173](https://eprints.nottingham.ac.uk/56069/1/Thesis.pdf#page=176) makes the numerical criterion explicit. The two equivalences together imply that rank equality is equivalent to pole order $2(h+J-u)$ of the integrated boundary $\omega$. The example disproves **that combined implication** as written. It requires no interpretation of the auxiliary condition on the weak closure in Definition 8.2.4. We do not decide which step involving that condition fails, or attribute any statement to the unpublished work cited there.

There is a general incompatibility. Whenever $\zeta_K(1/2)=0$ and $h+J>u$, **rank equality excludes the predicted pole**. This holds for any holomorphic change of multiplier on the whole integral and any holomorphic subtraction at 1. We also give cofinally many solvable Galois examples for every fixed curve over $\mathbf Q$ in which the whole integral vanishes to unbounded order, independently of any equality of ranks. Division by the horizontal factor has different consequences before and after the boundary calculation, quantified below.

## The missing order

Write $\rho=\operatorname{ord}_1 L(E/K,s)$ and $z=\operatorname{ord}_{1/2}\zeta_K$. Use positive order for a zero. The first calculation with the centrally normalized test, [2008, §§5.3–5.5 and 7.3](https://ivanfesenko.org/wp-content/uploads/2021/10/ada.pdf#page=23) or [2010, §§40 and 48](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=53), gives up to a positive constant
$$
 I=H V,\qquad H(s)=\Lambda_K(s/2)^{2h},\qquad
 V(s)=C^{1-s}\left(\frac{\zeta_K(s)\zeta_K(s-1)}
 {L(E/K,s)\prod_{j=1}^J (1-q_j^{1-s})}\right)^2 .
$$
Here $\Lambda_K$ is the completed Dedekind zeta function, $C=\prod_{v\ {\rm bad}} q_v^{f_v+m_v-1}$, $f_v$ is the conductor exponent, and a fibre of split type $I_{m_v}$ contributes $m_v-1$ copies of its norm. In §40 each rational section has finite factors $(1-q_v^{-s/2})^{-2}$ up to exponentials, with real gamma term $\Gamma(s/4)^2$ and complex gamma term $\Gamma(s/2)^2$. Its field is $K$. In particular the horizontal argument is $s/2$.

Thus, with $l=\operatorname{ord}_1 H=2hz$ and $p=2(J+\rho+1)$,
$$
 \operatorname{ord}_1 I=l+2u-p,\qquad
 \operatorname{ord}_1 I_0=l-p,\qquad I_0=I/\zeta_K(s-1)^2 .
$$
The second calculation subtracts entire functions from $I$. At a predicted pole of positive order, agreement would imply $\rho=r+hz$. Under rank equality the missing $2hz$ orders make this impossible. There is no need to assume the arithmetic sections are independent for an auxiliary height pairing. The ordinary functional equation hypotheses of the comparison hold in the examples. Indeed after the duplication formula, the archimedean quotient for $\zeta_K(s)\zeta_K(s-1)$ relative to $L(E/K,s)$ is proportional to $(s-1)^{-(r_1+r_2)}$. Each complex place contributes just one inverse power. The square is reflection invariant and $C^{1-s}$ balances the conductors and the extra components.

The same obstruction persists with any finitely many changes to the horizontal Tate tests retaining the standard unramified factors elsewhere. The local integrals of Schwartz–Bruhat functions are holomorphic at argument $1/2$ and the standard individual factors are nonzero there. Further horizontal curves can only add zeros at the center.

## Uniform version and inputs

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) use the actual Mordell–Weil rank, Hasse–Weil Euler series and the Core continuation of the Dedekind series. The proof has the following inputs and conclusions.

* [Completion](Statement/Completion.lean) specifies an entire completion $F$ with conductor weight $A^s$, usual absolute-value reflection and boundedness on $-3\le\Re s\le5$. Here $A=|\Delta_K|\sqrt{N\mathfrak f_{E/K}}\le2^t$ and $d=[K:\mathbf Q]$. Hasse's bounds give $|P_v(q_v^{-s})-1|\le7/(4p_v^2)$ on $\Re s\ge3$, with $p_v$ the residue characteristic. Both the local polynomial and its inverse have modulus at most $(1-p_v^{-2})^{-2}$. There are at most $d$ places above each rational prime. Telescoping over the integers from 2 bounds $|L|$ and $1/|L|$ by $2^{2d}$. The gamma integral then gives $|F(5+iy)|\le|F(3)|A^2 2^{4d}$. Reflect, apply Phragmén–Lindelöf and use Schwarz in the disk of radius 4 centered at 1, evaluated at 3. Hence $\rho\le2t+4d$.
* [Artin inputs](Statement/Artin.lean) give the half-plane Euler factorization, entire continuations and functional equations of the quaternionic twists, with the epsilon constants expressed by finite Gauss sums. Fourier inversion, the signs, the center zeros and $l\ge4Dh$ follow in Lean. Here $D>0$ counts twists with multiplicity two. The exact order for $I_0$ and the lower bound of $u$ for the order of the shifted zeta follow from the split component calculation and Core Tate zeta theory. The exact order $u$ in the prose also follows classically from the Dedekind functional equation.
* [The section bound](Statement/Sections.lean) applies to two disjoint prime sets $P,Q$ with suitable simple roots and small radicals in $K$. From the arithmetic construction through independence of actual points the proof gives $r\ge R$, where $R$ is the bound in [fields.md](fields.md#points-with-two-prescribed-prime-divisors). If $2t+4d+J<D(R+1)$ then even $I_0$ has a zero of order at least $2Dh$.

For any fixed elliptic curve over $\mathbf Q$ and any prescribed finite solvable Galois extension, [fields.md](fields.md) constructs a fixed solvable Galois $M$ containing that extension. In $K_Y=M(\sqrt p:p\le Y,\ p\ {\rm prime})$, $D=2^{\pi(Y)-2}$, $R\gg_{E,M}(Y/\log Y)^2$ and $2t+4d+J=O_{E,M}(DY)$. Thus the last criterion applies for all large $Y$. This includes, for example, the rank-two curve 389a1 and fields that are neither totally real nor CM.

## Removing the horizontal factor

[Boundary calculations](boundary.md) documents the two obstructions.

1. Before radial splitting, $I/H=V$ has no absolutely integrable log-modulus density on $\Re s=4$.
2. After splitting, put $N=l+2u-p$. When $N>0$, $\omega$ is holomorphic with $\omega(1)<0$. Thus $\omega/H$ has a pole of order exactly $l$, whereas $V$ has pole order at most $l-N$ if it has a pole. To achieve even the latter order bound by adding a holomorphic correction $B$ to the boundary before division requires full rank for the central derivative Hankel matrix of $B$ of size $\lceil N/2\rceil$. Matching the principal part requires size $\lceil l/2\rceil$. The same conclusions apply to the integrated inner-boundary contribution in §58.

The results concern the proposed pole mechanism for this integral. They allow a new normalization with a different radial theory, or restoration of sufficiently many Taylor coefficients. They do not contradict BSD.

## Verification and prior work

The kernel proves the uniform theorem with the hypotheses in the [claim](Statement.lean). The arithmetic instantiations, the identification with the cited first and second calculations and the reduction of five analytic decisions to the [verified finite computation](../../../certificates/fesenko-central-zeros/) are written arguments. The kernel does not construct the towers or prove cyclic base change, Artin formalism, modularity, or Gross–Zagier–Kolyvagin theory. No general rank theorem in higher rank over number fields is used.

The factorization itself is classical. [Suzuki, 0805.4547, pp. 3–4](https://arxiv.org/pdf/0805.4547#page=3) explicitly gives the same product and radial split. [Suzuki, math/0703052, Theorems 3–4](https://arxiv.org/abs/math/0703052) studies boundary signs and poles over $\mathbf Q$. [Suzuki–Ricotta–Fesenko, 0803.2821, Remark 5.11 and §6.3](https://arxiv.org/abs/0803.2821) studies mean-periodicity and also discusses a vanishing central Dedekind value in a different quotient. [Oliver, 1311.6964, Corollary 7.13](https://arxiv.org/pdf/1311.6964#page=27) treats the two parts of the boundary. Fesenko's 2008 §8.5 already uses the product with $\zeta_K(s/2)$ for a different pole question. The advance here is the failure of the proposed rank criterion including its unit adjustment, demonstrated at common rank two, its persistence for cofinal fields independently of rank equality, and the quantification of why division fails to preserve the boundary comparison.
