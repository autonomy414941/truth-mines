# No bounded residue degree detects integral descent for these unramified quotients

## Theorem 9

Fix $p=11$, $K=\mathbb Q(\mu_{11})$ and the Heisenberg extension $L/K$ of [Theorem 6](unramified.md). Keep $LK_\infty/K$ and its group $P\times\Gamma$ fixed. A continuous character of $\Gamma\simeq\mathbb Z_p$ with values in a finite extension $E/\mathbb Q_p$ is determined by the image of a generator, in $1+\mathfrak m_E$. At such a character test the entire tuple on $P$ against **one** unit in $O_E[P]$. Given any prime $d>11$ there is a rational-coefficient pure motive $V$ of weight 11 and rank $8d^2$ over $K$ with the following property.

For every sufficiently large $N$ one can choose two pairs of places as in Theorem 6, unramified in the whole tower and for $V$, and a higher Tate twist $n\ge7$, so that the quotient of inverse Euler determinants satisfies all of the following.

* Every character test over **every** finite extension of residue degree not divisible by $d$ passes, with no restriction on ramification index. This includes arbitrary $p$-power torsion translates of those characters after adjoining the roots.
* Some character over the unramified extension of degree $d$ has a nonunit coordinate. It can be chosen away from all zeros and poles.
* On the finite layers the actual imprimitive value ratios have order $p^{\max(0,j-N+1)}$ at layer $j$ modulo integral determinants. At the first failing layer all proper sections pass.

Thus neither unbounded ramification of the testing fields nor all their continuous characters compensate for bounding their residue degrees as the motive varies. The bad test over the degree-$d$ field is an evaluation of the Euler fraction on the cyclotomic parameter. We do not attach a complex special value to an arbitrary continuous character.

## 1. A local calculation with an unramified coefficient field

Let $D/\mathbb Q_p$ be unramified of degree $d$, with ring $R$, residue field $k$ and residue Frobenius $\sigma$. Write $q_*=1+p$ for the chosen generator of $\Gamma$ in cyclotomic coordinates. For every linear factor of a motive polynomial at two split primes $q_1,q_2$, write $A_i,B_i$ for its two eigenvalues **after** incorporating the Tate twist and taking powers $1/e_1,1/e_2$ with $e_l=\log(q_l)/\log(q_*)$, as in Theorem 7. The index $i$ labels paired factors. Suppose $e_l\equiv1\bmod p$, the two lists are equivariantly paired over $D$, and for some $c\ge1$, $N\ge c+2$,
$$
 A_i,B_i\in 1+p^cR,\qquad
 \frac{A_i-1}{p^c}\equiv\frac{B_i-1}{p^c}\equiv a_i,\qquad
 \frac{B_i-A_i}{p^{c+N-1}}\equiv b_i\pmod p ,
$$
where $a_i$ has degree $d$ over $\mathbb F_p$. Assume
$$
 \sum_i b_i/a_i\ne0 \quad\text{and}\quad \{A_i\}_i\ne\{B_i\}_i
 \quad\text{as multisets}. \tag{9}
$$
Put $U(X)=\prod_i(1-A_i X)/(1-B_i X)$. Up to integral units the nonlinear coordinate of the Euler quotient is $(U(\zeta t)/U(t))^p$ and the linear coordinates are 1. Indeed the binomial unit factors of [Theorem 6, §6](unramified.md) converge on the open unit disc about 1, and their products descend to $\mathbb Z_p$ by conjugacy. The same reasoning applies to $zt$ because $e_l\equiv1\bmod p$.

At $M=p^N$ the geometric-sum computation in Theorem 6 replaces each ratio, up to a unit in $R[C_M]$, by $1+\lambda_i W/p$ with $W=\sum t^j$ and
$$
 \lambda_i=p(B_i-A_i)/(1-B_i^M)\equiv-b_i/a_i\bmod p .
$$
Here $v_p(1-B_i^M)=c+N$. The difference from the replacement is integral since $B_i\equiv1\bmod p$, and the two augmentations are $1\bmod p$ as before. The product descends and has coefficient $\lambda\equiv-\sum b_i/a_i\bmod p$ because $W^2=MW$. This proves failure at $N$ and success below it.

For any $s\in1+\mathfrak m_E$ with $d\nmid [k_E:\mathbb F_p]$, the residue field of $E$ does not contain $a_i$. In the compositum $ED$ this gives
$$
 v_p(1-A_i s)\le c,\qquad v_p(1-B_i^p s^p)\le c+1 .
$$
Indeed closer approximation would put $a_i$ in $k_E$, by reducing the difference from 1 divided by $p^c$ or $p^{c+1}$, respectively. The latter uses $(B_i^p-1)/p^{c+1}\equiv a_i$. With $\zeta$ still formal,
$$
 \frac{(1-A_i\zeta s)(1-B_i s)}{(1-B_i\zeta s)(1-A_i s)}
 =1+\pi\,\frac{(B_i-A_i)s\sum_{j=0}^{p-1}(B_i\zeta s)^j}
                  {(1-B_i^p s^p)(1-A_i s)}.
$$
The fraction is integral in $O\otimes O_{ED}$ since $c+N-1\ge2c+1$. After taking the product and the $p$th power, the coordinate belongs to $1+p\pi(O\otimes O_E)$ by descent, for example by the normalized unramified trace since $[ED:E]$ divides $d\ne p$. This is exactly the test in Theorem 1. The denominator and numerator evaluations are nonzero by the same bounds with $A_i,B_i$ interchanged. Adjoining $p$-power roots does not introduce residue degree divisible by $d$, since the extension degree divides $(p-1)p^a$ for some $a$. In particular all root tests pass, so [Theorem 8](propagation.md) proves the precise order at all layers.

Finally $U$ is a nonconstant rational function by (9). Its zeros and poles after cancellation lie in $1+p^cR$, while those of $U(\zeta X)$ have distance of valuation $1/(p-1)$ from 1. There is no cancellation between these two sets. Taking $s\in1+p^cR$ sufficiently close to a zero or pole of $U$, and distinct from the finitely many exceptional values, gives a nonunit nonlinear coordinate. The integral unit corrections do not change valuations. This proves the sharp degree assertion under the local hypotheses.

## 2. The motive

Take $k_0=\mathbb Q(\sqrt{-2})$ in which 11 splits. Choose a totally real cyclic degree-$d$ field $F^+$ in which 11 is inert. Here is one construction. In $\mathbb Q(\mu_{2d})$ the prime 11 is unramified, so 11 is not a $d$th power by valuations. By Chebotarev in the extension obtained by adjoining its $d$th root, choose a prime $s$ split in $\mathbb Q(\mu_{2d})$ at which 11 is not a $d$th power mod $s$. The degree-$d$ subfield of $\mathbb Q(\mu_s)$ has the required properties. Put $F=k_0 F^+$. This abelian CM field has two conjugate primes over 11, both unramified of degree $d$. Let the bar denote complex conjugation.

Write $h_F$ for the class number and $w_F$ for the number of roots of unity in $F$. For a fractional ideal $\mathfrak a$ choose $(x)=\mathfrak a^{h_F}$ and set
$$
 \theta(\mathfrak a)=(x/\bar x)^{w_F},\qquad e=h_F w_F,\quad c=1+v_p(e).
$$
For a unit the ratio to its conjugate is an algebraic unit of absolute value 1 at every embedding, hence a root of unity. The formula is consequently well-defined, multiplicative, equivariant under $\operatorname{Gal}(F/\mathbb Q)$, and on principal ideals equals $(x/\bar x)^e$ with $x$ now the generator of the original ideal. This is an algebraic Hecke character of weight zero with values in $F$.

Use the classical rank-one motive for an algebraic Hecke character in the category of motives for absolute Hodge cycles, with the convention giving eigenvalue $\theta(\mathfrak q)$ at good primes. One may dualize to match the opposite convention. The existence input is [Schappacher, *Periods of Hecke Characters*, Chapter I, Theorems I.4.1 and I.5.1](https://doi.org/10.1007/BFb0082096), also stated in the [introduction of Jin–Liu–Sun](https://arxiv.org/abs/2509.18921). No critical-value or period conjecture is used. Forget the $F$ coefficient action down to $\mathbb Q$, then take restriction of scalars from $F$ to $\mathbb Q$. This gives a weight-zero motive of rank $(2d)^2$. At a rational prime split in $F$ its eigenvalues are the $2d$ conjugates of the chosen $\theta(\mathfrak q)$, each repeated $2d$ times. Indeed there is one summand for every prime over the rational prime, with one value per coefficient embedding, and $\theta$ is equivariant. Tensor with the rank-two weight-11 motive $M_\Delta$ and base change to $K$ to obtain $V$.

## 3. Controlling the modular factor independently of the ray class

We need a small image argument for the representation $\rho$ of $\Delta$ over $\mathbb Z_{11}$. It uses the same two Frobenius matrices as [Theorem 7, §3](symmetric-powers.md). Let $G_F$ denote the absolute Galois group of $F$ and use closed commutator subgroups. We claim that
$$
 \rho([G_F,G_F])\supseteq
 K_1'=\ker(\mathrm{SL}_2(\mathbb Z_p)\longrightarrow\mathrm{SL}_2(\mathbb F_p)).
 \tag{10}
$$
The notation $K_1'$ here denotes a principal congruence subgroup.

First let $h,x_0$ be at 2 and 5 respectively, and take $g=h^{120}$. The commutator $\kappa=x_0g x_0^{-1}g^{-1}=1+pD$ is the image of a commutator over $\mathbb Q$. In the diagonal basis of $h$ over the unramified quadratic ring, the reduction of $D$ has nonzero diagonal entry, as shown in Theorem 7. Its two off-diagonal entries are also nonzero. Both off-diagonal entries of $x_0$ are nonzero, and its diagonal entries are conjugate with nonzero sum because $\tau(5)=4830\equiv1\bmod11$. Conjugating $\operatorname{diag}(a,-a)$ by $x_0$ therefore gives both off-diagonal entries nonzero. The eigenvalue ratio of the residual $h$ has order four, from the eigenvalues $-1\pm\iota$. Thus conjugation by $h$ on trace-zero matrices has three distinct eigenvalues $1,\iota,-\iota$. The three conjugates of $D$ by $1,h,h^2$ span the trace-zero space by Vandermonde, over $\mathbb F_{121}$ and hence in the original basis over $\mathbb F_{11}$. Commutators have determinant 1. By taking successive $p$th powers, the same span occurs in every successive congruence quotient since $(1+p^jX)^p\equiv1+p^{j+1}X\bmod p^{j+2}$ for $j\ge1$. Successive approximation and compactness therefore put $K_1'$ in the image of the commutator subgroup over $\mathbb Q$, hence in $\rho(G_F)$ since $F$ is abelian.

Now $h^{2d}$ and $x_0^{2d}$ belong to $\rho(G_F)$. The first is still nonsplit modulo 11, with eigenvalue ratio $-1$, and the second is split with distinct eigenvalues, since the residual eigenvalue ratio of $x_0$ has order five. On trace-zero matrices the sum of the images of their two conjugation operators minus the identity is the whole space. Its orthogonal complement for the nondegenerate trace pairing consists of the trace-zero matrices commuting with both. A nonscalar matrix commuting with a split regular matrix would be diagonal with distinct entries in that basis, forcing the nonsplit one to be diagonal too. The only trace-zero scalar is zero. Taking commutators with $K_1'$ gives the asserted span modulo $p^2$ in $\rho([G_F,G_F])$, and the same powering argument proves (10).

We will also use that $\bar\rho(G_F)$ has abelianization of order prime to 11. It is irreducible since it contains the nonsplit element just exhibited. If its order is divisible by 11, it contains a nontrivial unipotent and an element conjugating its fixed line to a different line. Using these two lines as axes, powers of the two unipotents give all upper and lower elementary unipotents over the prime field. They generate $\mathrm{SL}_2(\mathbb F_{11})$, which is perfect. The remaining determinant group has order prime to 11. This proves the assertion in both cases.

## 4. Prescribing the primes

Choose $a\in k=\mathbb F_{p^d}$ of degree $d$. For each $u\in\mathbb F_p$, the condition
$$
 \operatorname{Tr}_{k/\mathbb F_p}
 \left(\delta\left(\frac1{a-u}+\frac1{a+u}\right)\right)=0
$$
cuts out a proper hyperplane in $\delta$, since $2a/(a^2-u^2)\ne0$ and the trace pairing is nondegenerate. The $p$ hyperplanes do not cover $k$. They have a common zero, so their union has at most $1+p(p^{d-1}-1)<p^d$ elements. Fix $\delta$ avoiding them and lift $a,\delta$ to $R$. Fix $N\ge c+2$, put $s_0=c+N+1$, and prescribe
$$
 \lambda_1=1+p^c a,\qquad
 \lambda_2=\lambda_1+p^{c+N-1}\delta .
$$
Only these congruences modulo $p^{s_0}$ will matter.

In $F\otimes\mathbb Q_p=D\times D$ identify the completions by complex conjugation. Choose local generator components $U_i,V_i\in1+pR$ with
$$
 U_i V_i=q_*^{1/d},\qquad (U_i/V_i)^e=\lambda_i.
$$
The norm to $\mathbb Q_p$ of the first right-hand side from $D$ is $q_*$. The second root exists since $e\log(1+pR)=p^c R$, and products and quotients determine the components by square roots in $1+pR$. Approximate the pair modulo $p^{s_0+1}$ by an element of $F$ and prescribe its principal ray class at this modulus. This ray class has $p$-power order, since the local components are 1 modulo $p$. A prime ideal in it is principal with a generator satisfying the same congruences. Its norm is $q_*\bmod p^{s_0+1}$, and the value of $\theta$ is $\lambda_i\bmod p^{s_0+1}$.

The ray class field of this modulus contains the cyclotomic field over $F$ at that level by the norm description of cyclotomic Frobenius. Its intersection with the residual representation field over $F$ is an abelian extension of degree prime to $p$ by §3. Hence a chosen ray class element is compatible with the identity residual matrix. Lift these prescriptions together to $G_F$. By (10) we may modify this lift **without changing its ray class** to prescribe the following matrix modulo $p^{s_0+1}$:
$$
 q_*^{11/2}\operatorname{diag}(1+p^{s_0},(1+p^{s_0})^{-1}).
$$
Indeed the determinant is already prescribed as the 11th power of the cyclotomic character, and this target has the same determinant modulo $p^{s_0+1}$ and the same residual matrix. A determinant-one correction modulo that power lifts to $K_1'$ by adjusting one diagonal factor after lifting. The two eigenvalues of any matrix with this congruence are in $\mathbb Q_p$ and equal $q_*^{11/2}$ modulo $p^{s_0}$. Subtract the common scalar and divide by $p^{s_0}$ to see the distinct residual roots.

Finally impose the Heisenberg conditions of Theorem 6. The extension $FK/K$ has degree prime to 11, so $FL^*/FK$ retains the Galois group of $L^*/K$ and the inertia of 11-power order used there at 2, 3 and 23. More explicitly, the ramification indices of $FK/K$ divide its prime-to-11 degree, so the 11-parts of the previous ramification indices cannot decrease. Restriction of the new inertia into the old one is injective, hence an equality at these primes. The intersection with the ray and modular compositum over $FK$ is consequently trivial by the same inertia argument as in Theorem 6, since the latter compositum is unramified away from 11. Both choices act trivially on $FK/F$ because $q_*\equiv1\bmod11$. Chebotarev over $F$ now realizes the simultaneous prescription. We can choose primes of absolute degree one because the others have density zero. Avoid the finitely many ramified and bad primes and use distinct rational primes for the two choices. They split in $F$ by normality. Lifting to $FK$ and then conjugating by the automorphism fixing $F$ and inverting $\mu_{11}$ gives places of $K$ with the two desired Frobenius images on $L$, exactly as in Theorem 6.

## 5. Verification of the local hypotheses

Choose any integer $n\ge7$ such that $n-11/2\in p^{c-1}\mathbb Z_p$. There are infinitely many. With $u=(n-11/2)/p^{c-1}\bmod p$ the residues $a_i,b_i$ in §1, counted with multiplicity, are
$$
 (\sigma^j(a)-u,\ \sigma^j(\delta)),\qquad
 (-\sigma^j(a)-u,\ -\sigma^j(\delta)),\qquad 0\le j<d ,
$$
each repeated $4d$ times. Indeed $q_i\equiv q_*\bmod p^{s_0+1}$, both modular eigenvalues are $q_*^{11/2}\bmod p^{s_0}$, and $e_i\equiv1\bmod p^{s_0}$. The common scalar after the twist is $q_*^{11/2-n}\equiv1-p^c u\bmod p^{c+1}$. The sign switch comes from inverting the Hecke value, and terms beyond the prescribed difference have valuation at least $c+N$. The multiplicity counts the $2d$ coefficient and base-conjugacy copies and the two modular eigenvalues.

All $a_i$ have degree $d$. The sum in (9) equals $4d$ times the nonzero trace chosen in §4. Also the two lists are distinct. The positive and negative orbits of $a$ are disjoint since $d$ is odd and $a\ne0$. Within each orbit the distinct leading residues separate the conjugates, and within each repeated residue the paired values differ at valuation $c+N-1$ while the repetitions agree to higher precision. This proves (9). Absolute convergence at the indicated twists follows from weight 11, since the Hecke factor has absolute value 1. This finishes the theorem.

Strictly positive tests are possible with a degree bound depending on a given denominator. For instance suppose a normalized coordinate is in $\operatorname{Frac}(O[[T]])$ and has reduced denominator of distinguished degree at most $m$ after removing a power of the uniformizer. Any uncanceled pole in the open disc is defined over an extension of $\mathbb Q_p$ of degree at most $(p-1)m$, by Weierstrass preparation. A sequence approaching that pole in its field, avoiding the finite exceptional set, contradicts unit evaluations there. Once poles are excluded the coordinate belongs to $O[[T]][1/p]$. A negative uniformizer valuation would be visible at roots of unity of sufficiently high order, by factoring out its first coefficient of minimal valuation and using $v_p(\xi-1)\to0$ (equivalently by preparation). Thus it lies in $O[[T]]$. The full root tests then give $s-1\in p^r\pi O[[T]]$ by reduction first modulo $\pi$ and then successively modulo $p$, using the independent coefficient tensor as in [Theorem 1](determinants.md). The counterexamples exclude a uniform degree bound across these varying motives.

## Finite checks

The [matrix and finite-field checks](checks/degree.py) enumerate all 132 possible residual positions of $x_0$ in the eigenbasis of $h$ with conjugate basis vectors. They verify the three nonzero coordinates in the Vandermonde argument and both eigenvalue orders. The following examples for §4 are verified in polynomial bases. Here $a$ is the class of $X$ and the listed traces are for $u=0,\dots,5$, with the rest given by evenness.

| $d$ | $s$ | Defining polynomial over $\mathbb F_{11}$ | $\delta$ | Traces |
|---|---|---|---|---|
| 13 | 53 | $X^{13}+2X+4$ | $a$ | $4,9,3,4,6,10$ |
| 17 | 103 | $X^{17}+X+4$ | $a$ | $1,7,1,2,8,8$ |
| 19 | 191 | $X^{19}+X^5+3$ | $a+1$ | $5,2,2,3,4,5$ |

These checks concern the finite input to the existence argument. The ray class and Chebotarev steps give existence, without computing defining equations for the large auxiliary class fields.
