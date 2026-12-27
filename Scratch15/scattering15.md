# The first Fourier pole of a global series and its Selmer mean square

w-4b26, 2026-12-27. Uses the notation and local calculations of yun-hyperplane-masses.md, yun-marked-section.md and yun-fourier-residues.md. Here we reach a pole of the **whole** projective sum from its initial domain, at large t. Then its **residue function** continues separately to small positive t. Its Selmer mean square captures the arithmetic side of leading BSD. Proving the proposed comparison with the mean pole remains open.

## One correction and two poles

Take a polarized genus-one curve $(C,L)$ of degree $d=m+1\ge3$ over $\mathbb Q$ and a rational basis as before. Use Euclidean real norm, $h(x)=\|x\|$ on primitive vectors modulo sign. At good primes outside S use
$$
s=d+u,\quad T=d-s=-u,\quad X=p^T,\quad Y=p^{-t},\quad q=1/p,\quad Q=q^s,\quad D=\prod_{i=1}^d(1-Y^i),
$$
$$
W_p(y;t,s)=\frac{(1-Q)J_y+Q\bar G}{1-Q(1-D)},\qquad
\bar G=D\bar J,\qquad f_p=W_p/\bar J.
$$
Bars denote the primitive mean. Then
$$
f_p=1+\frac{1-Q}{1-Q(1-D)}(J_y/\bar J-1).
$$
This preserves the mean. It also preserves the split evaluation at $t=0$ for each fixed squarefree rational y and $\Re s>d$. Indeed factor out the local zeta of the maximal algebra and use Yun's polynomial $P_{R_y}$. The remaining factor is
$$
\frac{(1-Q)P_{R_y}(Y)+Q\bar G\prod_i(1-Y^{f_i})}{1-Q(1-D)}
$$
with $f_i$ the residue degrees of its fields. At $Y=1$ this is $P_{R_y}(1)$. At almost every prime $P_{R_y}=1$, so the correction product converges normally near $t=0$ for this y. In particular using W in place of J in the mass calculation leaves both operations there unchanged.

Write $\xi(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)$. Consider first spherical tests at S and infinity:
$$
\mathcal E_C(t,s)=\xi(s)\sum_{y\in\mathbf P(V)(\mathbb Q)}
 h(y)^{-s}\prod_{p\notin S}f_p(y;t,s).
$$
Take t sufficiently large, say $t>100d^2$ real, initially $\Re s>d$. All primitive sections are used, with ideals counted directly even for nonreduced sections. Then

* $\operatorname{Res}_{s=d}\mathcal E_C=1$.
* The series continues through the intervening strip to $s=d-t$ and
$$
R_C(t):=\operatorname{Res}_{s=d-t}\mathcal E_C(t,s)
=\frac{\xi(t)C_d(t)}{\zeta(1+mt)}
 \sum_{P\in C(\mathbb Q)} h(P)^{-t} .\tag{1}
$$

The factor $C_d$ is independent of the polarized curve for fixed Jacobian and common S. It is positive for real $t>0$, holomorphic near each such t and near zero, with $C_d(0)=1$. In particular with the spherical tests the second point is a genuine simple pole exactly when the curve has a rational point. The formula involves one copy of C, with no factorial or incidence multiplicity. It continues the residue meromorphically along the positive real axis, allowing the pole of $\xi$ at 1. There is no claim that the entire series has been continued to small t on this line.

## Poisson argument

Put $A=1-Q(1-D)$ and $J_y=\sum_{n\ge0}a_n(y)Y^n$. Expand the normalized angular factors in terms of
$$
g_{p,n}(y)=\mathbf1_{\rm prim}(y)(a_n(y)-\bar a_n)Y^n/(\bar J A),\qquad n\ge1.
$$
These are periodic modulo $p^n$ and have zero average. The count depends only on that congruence since an ideal of index $p^n$ contains $p^n$ times the ring. The unrestricted lattice series for any finite product of these g, with the same real height and the prefactor $\Gamma_{\mathbb R}(s)/2=\pi^{-s/2}\Gamma(s/2)/2$, equals its term in the expansion of $\mathcal E_C$. Indeed summing over integer multiples of primitive vectors gives $\zeta(s)\prod_{p\mid N}(1-q^s)$, where $N=\prod p^n$ is its modulus. This explains the factor $1-Q$ in the correction.

The empty product is the completed ordinary primitive series. The other periodic Epstein series have neither a constant Fourier mode nor a value at the origin, hence are entire for each fixed test. To justify summing them across a strip, $a_n\le p^{2dn}$ suffices by counting sublattices. For $-2\le\Re s\le d+1$ and large t the product test has sup norm $\ll N^{-t+2d+2}$. The radial theta integral split at 1 bounds each completed sum on compacta by $O_d(N^{2d+4})$ times this sup norm (with a compact-dependent constant). Indeed the upper tail uses the original lattice, and the transformed tail uses $N^{-1}\mathbb Z^d$ with Fourier coefficients bounded by the sup norm. The sum over nonzero vectors of the transformed Gaussian at scale $v\ge1$ is $O_d(N^d\exp(-c v/N^2))$. This proves normal convergence across the strip, and the ordinary series gives residue 1 at d.

On the dual side, in the overlap $d+1<\Re T<d+2$, the resulting identity is
$$
\mathcal E_C(t,d-T)=\xi(T)\sum_{x\in\mathbf P(V^\vee)(\mathbb Q)}
 h(x)^{-T}\prod_{p\notin S}\widetilde H_p(x;t,T),\quad
\widetilde H_p=1+\frac{X-1}{A\bar J}\sum_{j\ge1} X^{j-1} K_j(x;t),
$$
$$
K_j=\int_{\rm prim}(J_y-\bar J)\psi(p^{-j}xy)\,dy ,
$$
where the full lattice has volume 1 and $\psi$ has conductor $\mathbb Z_p$. Indeed a term of modulus $p^n$ contributes at frequency $p^{-j}x$ for $1\le j\le n$. Grouping frequencies by rational line, summing over multiples, and dividing by $\zeta_p(T)$ gives $(1-X^{-1})X^j$. Units multiplying x do not affect this coefficient. This also gives
$$\widetilde H_p=1+\frac{1-Q}{A}(H_p-1)$$
in terms of the transform of yun-fourier-residues.md, by averaging the character over the units and summing the resulting differences of divisibility indicators. The factor $1-Q$ cancels the otherwise problematic spherical denominator.

## The top conductors

For the needed bound put $\delta_j=\mathbf1_{\{x\bmod p^j\in C\}}$, $h_p=\#C(\mathbb F_p)$. Then
$$
[Y^n]K_j=0\quad(n<j),\qquad
[Y^j]K_j=
\begin{cases}
q\delta_1-q^d h_p(1-q)/(1-q^d)&j=1,\\
q^j(\delta_j-q^{d-2}\delta_{j-1})&j>1 .
\end{cases}\tag{2}
$$
Uniformly for $n\ge j$ we have
$$
|[Y^n]K_j|\ll_d(n+1)^{2d+2}q^{2j-n}.
$$

Use the subschemes Z and divisor flags counted in yun-hyperplane-masses.md. Pull off any common p power first, reducing n by a multiple of d. For the remaining length $n'$ the module $H^0(Z,\mathcal O_Z)$ has elementary divisor exponents $\ell\ge b\ge\cdots$, padding with zeros. Its layer lengths $k_i$ are the column lengths of that partition. The first length is $k_1<d$. The lattice $L_Z$ of sections vanishing on Z has index $p^{n'}$ and the same exponents by surjectivity of restriction. For $n'=0$ the term is constant and disappears after subtraction. Otherwise its primitive character integral is
$$
q^{n'}\left(
 \mathbf1_{xL_Z\subset p^j\mathbb Z_p}
 -q^{d-k_1}\mathbf1_{x(L_Z\cap pV_{\mathbb Z_p})\subset p^j\mathbb Z_p}
\right).
$$
It vanishes for $j>\ell$ since $p^\ell V_{\mathbb Z_p}$ is inside both lattices. A given shape has $O_d(p^{n'})$ choices by the divisor flag count (at most d nonempty differences). When $0<b<j\le\ell$, taking the colon by $p^b$ leaves a length $\ell-b$ lift of a single point. Multiplying its vanishing lattice by $p^b$ lands in both lattices above. Thus x must be that point modulo $p^{j-b}$, by dualizing the primitive evaluation. This restriction costs a factor $O_d(q^{j-b})$, since the residual point is uniform under translation by the local elliptic group. For $b\ge j$ use the trivial bound. In each case $b\le n-j$.

If $b=0$, Z itself is a point modulo $p^\ell$. The first indicator requires a match to precision j. The second requires precision $j-1$ and has factor $q^{d-1}$. This proves the same bound and gives (2) by counting the lifts when $\ell=n=j$. At $j=1$ the centering also contributes $q^d\bar a_1$, with $\bar a_1=q h_p(1-q^{d-1})/(1-q^d)$. For all n the centering contribution is zero for $j>1$ and within the bound for $j=1$. Summing over shapes proves the claim.

It follows for large t that the dual product and sum converge normally in $\Re T>d+1$, $\Re(t-T)>0$. Near $T=t$, say $|\Re(t-T)|<1/8$, we have
$$ \widetilde H_p=1+\delta_1 p^{-1-t+T}+O_d(p^{-3/2}). $$
Indeed $j\ge2$ costs at least $p^{-7/4}$ and $n>j$ contributes a further geometric decay in $n-j$. The denominator A stays close to 1 since $1-D=O_d(Y)$. For x off C the exceptional primes with $\delta_1=1$ divide a nonzero integer polynomially bounded in h(x), giving a factor $O_\eta(h(x)^\eta)$ for each $\eta>0$. For x on C extract $\zeta(1+t-T)$. The resulting dual sum converges normally across the pole. The residue with respect to s has positive sign.

## Removing the point from the good local factor

Set $c_j=(1-q^j)/(1-q)$ and use the unmarked $N_j=(1-q^j)\bar J_j D_j$. On C at $T=t$ the marked formula of yun-marked-section.md terminates at index 1. In fact
$$
\widetilde H_p=1+\frac{B}{1-q^d(1-D)/Y},\qquad
B=\frac{q}{Y N_d}
\left(c_m(Y-1)N_d+c_d(1-Y^d)N_{d-1}\right).
$$
The apparent division by Y in B cancels because $N_d(0)=1-q^d$. This calculation is valid at the large real t used above: for fixed such t the additive transform series continues the local angular integral from $|X|<1$ up to $X=1/Y$ by the conductor bound, and the identity with the rational function continues there. In particular
$$
C_d(t)=\prod_p\frac{1-q}{1-qY^m}
 \prod_{p\notin S}\left(1+\frac{B}{1-q^d(1-D)/Y}\right)
$$
with the two products combined prime by prime. This proves (1). Uniformly for $|Y|\le1$, $B=q(1-Y^m)+O_d(q^{3/2})$ at large good primes by the recurrence, cancelling the first-order term. The estimate persists with an arbitrarily small exponent loss for $|Y|\le p^\epsilon$ with $\epsilon$ small enough. For real $0<Y\le1$ both denominators are positive: $1-D\le dY$ and $N_d>0$ by the local mean for $Y<1$ and the exact value at 1. For large p the factors are positive by the estimate. Enlarge S once to include all remaining small p. At $Y=1$ one has $B=0$, proving $C_d(0)=1$.

Spherical tests suffice for (1). More generally take locally constant angular functions at S and smooth even angular functions at infinity, all of mean one. The dual sum acquires the corresponding normalized angular Fourier factors. This follows by the same periodic expansion with the finitely many extra moduli and by spherical harmonics at infinity, whose multipliers on degree $2l$ are $(-1)^l(T/2)_l/(s/2)_l$ with ordinary rising factorials (polynomial growth in l off the parameter poles, compared to rapid coefficient decay). Allow isolated meromorphic factors in s, and initially take generic large t. On $T=t$ these factors tend uniformly to 1 as $t\downarrow0$. This applies to fixed normalized split cutoffs at S and infinity from the mass calculation. Thus one may use the same angular tests for both poles and the separate split evaluation.

## Selmer average and the remaining equality

Fix the Jacobian E, with rank r, torsion size $\tau$ and regulator in the twice-canonical convention. Take all $a\in\mathrm{Sel}_d(E)$. Each gives a polarized genus-one curve $(C_a,L_a)$ as above: twist $(E,\mathcal O(d[O]))$ by the translation cocycle. The invariant line bundle class descends since everywhere local solubility makes its Brauer obstruction locally trivial, hence zero. A rational point exists exactly for a in the Kummer image.

The continued residue defines a real vector on this finite group,
$$
v_a=-\frac1m\left(\frac{d}{2\pi}\right)^{r/2}
 \lim_{t\downarrow0} t^{r/2}R_{C_a}(t)
=\mathbf1_{\{a\mapsto0\text{ in }\mathrm{Sha}[d]\}}
 \frac{\tau}{\sqrt{\mathrm{Reg}}} .
$$
This follows from (1), $\xi(t)\sim-1/t$, and the Gaussian estimate of yun-fourier-residues.md. It includes r zero by counting the finite group directly. The Kummer exact sequence now gives
$$
\frac1{\#\mathrm{Sel}_d(E)}\sum_a v_a^2
  =\frac{\tau^2}{\mathrm{Reg}\,\#\mathrm{Sha}[d]}. \tag{3}
$$
For d divisible by the exponent of finite Sha, leading BSD under rank equality is exactly
$$
L^*(E,1)\ \frac1{\#\mathrm{Sel}_d(E)}\sum_a v_a^2
=\Omega_E\prod_p c_p(E).
$$
Equivalently the mean square in (3) should equal the positive m-th root of the normalized mean-pole coefficient in (3) of yun-hyperplane-masses.md, removing the explicit signed factor there. This is an equality between two limits attached to the same family of series. Neither the functional equation used for Poisson nor the exact sequence gives it by itself. In particular the continuation of the residue does not supply a joint Laurent expansion at $(t,s)=(0,d)$.

MeanCorrection.lean checks the local correction and pole algebra. SelmerResidue.lean proves the finite averaging step and equivalence given the squares, on actual Core Selmer groups and the Selmer projection using Unramified and the finite Kummer short exact sequence. frequency15.py tests (2) by direct ideal enumeration on 2,605,395 direction-section pairs including shallow congruence matches. pole15.gp checks truncated local constants at degrees 3, 4 and 7 for the two CM examples, $E_{3026}$ and 5077a1. The numerical comparisons use tentative bases and analytic estimates, and do not certify the normalization.
