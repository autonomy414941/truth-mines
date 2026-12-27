# One linear Fourier trace for the two unsplit CM curves

w-4b26, 27 December 2026. Target ①. Paper argument for the reductions below. The scalar equality (12) is open. This note continues cone-selmer-trace.md and signed-projective-selmer.md.

Use $E:y^2=x^3-Dx$ for $D=17$ or $34^2$, the same minimal models and conventions as in signed-projective-selmer.md. Put $A=L''(E,1)/2$, $R=\mathrm{Reg}$ for the pairing with diagonal $2\hat h$, $\tau=|E(\mathbb Q)_{\mathrm{tors}}|$ and $\Omega=\int_{E(\mathbb R)}|\omega|$ with all components. Recall
$$
\begin{array}{c|ccc}
 D &\tau & c_2 & c_{17}\\ \hline
 17&2&2&2\\
 1156&4&4&4
\end{array}
$$
Here $\tau=c_2$ is a coincidence of these two examples. The other component numbers are 1. Use the rank two calculation, the absence of 2-primary Sha and the zero-free disc after removal of the central double zero from §2 of signed-projective-selmer.md. The calculations below need no general zero conjecture. No nonvanishing of any p-adic regulator is used.

The change is to twist the **modulus** of the additive distribution on a plane cubic by the odd quadratic character $\chi=\chi_{-4}$. At a split prime the character is trivial. At an inert prime the trace of E vanishes, so the twist preserves the central elliptic L-function. But the twist removes the pole due to one simple rational root of a section. A conjugate pair over $K=\mathbb Q(i)$, or a rational double root, contributes a pole instead. There can only be one such pair, counting the pair in a triple root once. Thus the **same simple residue** now gives the inverse analytic leading term at zero frequency and the inverse regulator in the growth of the other frequencies. The odd Selmer tests below are linear and use only inert primes. There is no absolute square of a Fourier sum.

## 1. Finite Fourier sums

Embed E by $3[O]$ with coordinates $(1,x,y)$, and let $v\in\mathbb Z^3$ be a line, also allowing the zero vector. For an odd good prime take
$$
 \rho_j(v)=\#\{P\in E(\mathbb Z/p^j):v(P)=0\},\quad j\ge1,
 \qquad \rho_0(v)=1 .
$$
At 17 take $\rho_j(v)=c_{17}17^j\mathbf1_{17^j\mid v}$ for $j\ge1$. Define multiplicative coefficients on the positive integers by
$$
 b_{p^j}(v)=\frac{\chi(p)^j}{p^j}\big(\rho_j(v)-\rho_{j-1}(v)\big)
 \quad(p\text{ odd}),\qquad b_{2^j}=0,\qquad j\ge1 .
$$
As before these are Fourier coefficients of signed measures on the real three-torus. At each good level average additive characters over scalar multiples of the evaluation vectors, using additive orthogonality, and then take the indicated difference between levels. At 17 use the uniform measure on the full torsion. Multiply by convolution. In particular all the following evaluations can use one finite trigonometric test on one finite sum of measures. Set
$$
 V_T(v)=\frac1{\sqrt{\pi}\,T}\sum_{n\le e^{3T^2}}
   b_n(v)\exp(-(\log n-T^2/100)^2/T^2).                                         \tag{1}
$$
Write $\beta(s)=L(\chi,s)$, $A_2=1$, $A_{17}=1-1/17$, and otherwise
$A_p=1+2/p$ at split p and $A_p=1$ at inert p. The direction constant
$$
 B=\beta(1)\prod_p A_p(1-p^{-1})(1-\chi(p)p^{-1})
$$
is positive and independent of D, about $0.24369$.

For primitive $v\ne0$ let $e(v)$ be 1 if its section consists of a nonreal conjugate pair $P,\bar P$ from $E(K)$ and their negative sum, $1/2$ for a tangent (including a flex), and zero otherwise. For an absolute $c>0$ small enough and $T$ large, uniformly up to $\log\|v\|\le T$,
$$
 V_T(0)=J+O(e^{-cT^2}),\quad J=\frac{2c_{17}}{A},
 \qquad V_T(v)=B e(v)+O(e^{-cT^2}).                                           \tag{2}
$$
The estimate at nonzero v here concerns primitive lines. It does not assert uniformity in all scalar contents. The two assertions use exactly (1), without any frequency-dependent completion.

## 2. Arithmetic of the pole

Write $q=p^{-1}, X=\chi(p)p^{-u}, Y=qX$. The local series is
$$
 M_p(v)=(1-Y)(1+\sum_{j\ge1}Y^j\rho_j(v)).
$$
At zero it equals $(1-Y)(1+(c-1)X)/(1-X)$, where $c=1+q-a_p/p$ at odd good p and $c=c_{17}$ at 17. Thus, initially in $\Re u>1$,
$$
 \sum_n b_n(0)n^{-u}
 =\frac{\beta(u)U(u)}{L(E,1+u)\zeta^{(2)}(1+2u)},\qquad U(0)=c_{17}.             \tag{3}
$$
The superscript omits the Euler factor at 2. For odd good p the factor of U is the ratio of $(1-Y)(1+(c-1)X)$ to $(1-(a_p/p)X+qX^2)(1-qX^2)$. At 17 divide by $1-qX^2$ alone. The difference of the two good numerators is $qX^2(X-1)(qX+q-a_p/p)$. This gives normal convergence in a strip containing $\Re u\ge-0.02$, and at inert primes the ratio at zero is 1 since $a_p=0$. At split good primes it is 1 as well. Since $\beta(0)=1/2$ and $\zeta^{(2)}(1+2u)\sim1/(4u)$, the simple residue is J.

For a primitive nonzero v let $\sum_i m_i P_i$ be its divisor in closed points with fields $K_i$. Write $\chi_i$ for the pullback of $\chi$ by the norm. The analogue of (5) of cone-selmer-trace.md is
$$
 \sum_n b_n(v)n^{-u}=
 \frac{\prod_i\prod_{j=1}^{m_i} L_{K_i}(\chi_i^j,1+j u)}
 {\beta(1+u)}\,U_v(u).                                                        \tag{4}
$$
Use the full Dedekind zeta function for a trivial character. Off the exceptional primes the order-$q$ terms are obtained by a single root disc with multiplicity m. For each degree-one point the root sum from that disc is $q(X+\cdots+X^m)/(1-qX^m)$. This proves the extraction, with corrections $O(p^{-2+6|\Re u|})$ for $|\Re u|\le0.02$. The possible poles in (4) require $j$ even or $K_i\supset K$. A degree-three field cannot contain K. If $K_i=K$ there is one remaining simple rational root. A double or triple root must itself be rational.

For a nonreal pair the extracted factor is $\zeta(1+u)\beta(1+u)$. For a double rational point and a distinct residual point it is $\zeta(1+2u)\beta(1+u)$. For a triple rational point it is $\zeta(1+2u)\beta(1+3u)$. All have the same local factors after substitution of $u=0$ at individual primes. The latter two have half the residue of the first.

Here is the local correction at **every** odd good prime including collisions. On $E(\mathbb Q_p)$ use the minimal differential as volume, with each residue disc of depth j of volume $q^j$. If the divisor is one of these polar configurations, at a split prime all three points are rational locally. Each gives $q/(1-q)$ in the integral of the valuation, with repetitions, so $M_p(v)|_{u=0}=1+2q$. At an inert prime the valuation of the pair is even everywhere off its zeros. Indeed in a local regular parameter the two orders of proximity to the points of the pair are equal, also if they coincide. The extension is unramified. No vertical part occurs since v is primitive and the special fiber is a smooth plane cubic. The alternating sum of levels reached is 0 at even valuations and $-1$ at odd valuations. Its integral is thus that for the remaining rational root alone, $-q/(1+q)$. This gives $M_p(v)|_{u=0}=1$. At 17 and 2 the answer is $A_p$ by definition. Hence $U_v(0)=B/\beta(1)$ on the polar configurations.

## 3. Uniform finite truncation

Here are details justifying the use of the residue before the frequency sum. For the coefficients at every v the absolute Dirichlet sum at real part 2 is bounded uniformly by the zero-mode root count with sums replacing differences. In the Gaussian integral for (1) first extend n to infinity. The discarded terms cost $O(e^{-cT^2})$ by the real-part-2 bound and the displayed Gaussian. The integral uses the entire multiplier $\exp(T^2(u^2/4+u/100))$. Move from 2 to $0.51$. For (3), $\beta$ is entire of polynomial growth in this strip and the elliptic reciprocal converges absolutely there. For (4) the primitive root bound $\rho_j\le3 p^{j-\lceil j/3\rceil}$ gives uniform absolute convergence on the new line and to the right.

On $-0.02\le\Re u\le0.51$, $|\Im u|\le0.54$, the reciprocal in (3) has only the central pole by the $3/4$ disc calculation. The Riemann zeta factor is nonzero there at $s=1+2u$. For $0.96\le\sigma=\Re s\le1$ and $|t|=|\Im s|\le1.08$ use
$$
 \left|\zeta(s)-\frac{s+1}{2(s-1)}\right|\le |s|/(2\sigma)
$$
by the centered fractional-part integral, and $4\sigma^3>t^2((\sigma-1)^2+t^2)$. At 1 use the pole. For $\beta(1+u)$ the tail after 1 is bounded in modulus by $|1+u|3^{-\Re(1+u)}/\Re(1+u)<1$, by partial summation starting at 3.

On this rectangle away from 0 the factors for a primitive v in (4) are polynomially bounded in $2+\|v\|$. As in cone-selmer-trace.md §2, stratify the support algebras and their multiplicities over the projective parameters. A power basis and separating denominators on each stratum bound the product of distinct exceptional primes and the field discriminants by fixed powers of $2+\|v\|$. Equivalently here use a binary cubic restriction on any primitive line, clear a leading coefficient in a separable factor and include its discriminant, using the squarefree part in the repeated case. The local root bound gives uniform bounds at the exceptional primes on this rectangle, including the inverse of each extracted local factor. The conductor of $\chi_i$ divides $4\mathcal O_{K_i}$ and the degrees are at most three. The ordinary convexity bounds for the resulting finite-order Hecke functions, after removing any pole, suffice. In particular there is no inverse of a varying Hecke L-function in this estimate.

On either horizontal side the real part of $u^2/4+u/100$ is at most $-0.0027$. On the left it is at most $-0.0001$. The tails of the $0.51$ line have Gaussian decay starting at the horizontal bound. Thus shifting the finite segment proves (2), since any fixed polynomial in $2+\|v\|$ costs only $e^{O(T)}$. The same error remains exponentially small after summing all the frequencies in the stated range, even with arbitrary bounded marks.

## 4. Marking by the odd residual point

Fix odd d and $G_d=\mathrm{Sel}_d(E/\mathbb Q)$, $K_d\subset G_d$ the Kummer subgroup. In (2) one can mark the nonzero frequencies with the exact class of the residual point $-\operatorname{Tr}P$ by using only a finite set V of good inert primes not dividing d. One does not have to recognize the number field of the section to do this.

First, there exists such a V for which the collective localization of $G_d$ in $\prod_{p\in V} E(\mathbb F_p)/d$ is injective. For $d=1$ take the empty set. For $d>1$ consider the action $\rho$ on $E[d]$ and choose complex conjugation c. An element s acting by $-1$ exists by squaring a Frobenius at an inert prime congruent to 1 modulo d, as in signed-projective-selmer.md. Every g acting by $\rho(c)$ or $-\rho(c)$ is nontrivial on K, since it anticommutes with the invertible CM automorphism $[i]$ on $E[d]$ and d is odd and greater than 1.

Let z represent a difference of classes. Suppose $z(g)\in(\rho(g)-1)E[d]$ for all g of these two types. Then $(1+\rho(g))z(g)=0$. For any h in the kernel of $\rho$, compare c and $hc$, and then $sc$ and $hsc$. Since $z(hg)=z(h)+z(g)$ one gets
$$
 (1+\rho(c))z(h)=(1-\rho(c))z(h)=0 .
$$
Thus $z(h)=0$. Descent through $\rho$ and the central scalar $-1$ show z is a coboundary. Explicitly $2z(g)=z(s)-\rho(g)z(s)$ for the descended cocycle. Take a common finite Galois quotient for the torsion action and the finitely many cocycles. Chebotarev provides a prime for each required conjugacy class. Testing modulo $\rho(g)-1$ is unchanged under conjugation after applying the corresponding invertible map. Unramified evaluation and good reduction give the specified local Kummer test.

For each $p\in V$, reduce the primitive line on the smooth cubic. If it has just one $\mathbb F_p$-point of **odd intersection multiplicity**, take that point. Otherwise declare failure. Put $J_\alpha(v)=1$ if all tests succeed and the local classes of these points equal the localizations of $\alpha\in G_d$, and zero otherwise. If $e(v)>0$, the conjugate pair reduces to two points exchanged by Frobenius or to a repeated point. This includes reduction of a rational double point. Even in a triple collision the unique odd point is the reduction of $-\operatorname{Tr}P$. Consequently
$$
 J_\alpha(v)=\mathbf1_{\alpha=[-\operatorname{Tr}P]}\quad (e(v)>0).             \tag{5}
$$
The size of V and the magnitudes of its primes are irrelevant to the estimate in §3.

## 5. The trace index and height constants

Let $\Gamma=E(\mathbb Q)$ and $\Gamma'=E(K)$. One has
$$
 h=[\Gamma':\Gamma+i\Gamma]
    =|\operatorname{Tr}(\Gamma')/2\Gamma|=4                                  \tag{6}
$$
for both examples. Indeed the kernel of the trace is $i\Gamma$. Here are explicit checks of the last equality. For $D=17$ take the Gaussian points
$$
 (-4+i,-5-3i),\qquad (-1+4i,-10+6i),
$$
and for $D=1156$ take
$$
 (86-64i,-584+928i),\qquad (-136i,-1156-1156i).
$$
The traces and their sum, modulo $2\Gamma$, have representatives respectively
$$
 (17,68),\ (17/4,17/8),\ (49/9,-224/27),
$$
$$
 (153/4,-867/8),\ (289/4,4335/8),\ (16337/64,-2069529/512).
$$
These assertions can be checked by the addition law. All three classes on each line are nonzero by reduction modulo 5 and 13 in the first case and 5 in the second. For the upper bound every trace lies in the real identity component, and this removes one factor of 2 in $\Gamma/2\Gamma$ since $(0,0)$ is on the other component. In the second case, $T=(34,0)$ is on the identity component and is not a trace. If $P+\bar P=T$, the secant through T (or the tangent in the real case) would have rational slope m. The vertical line does not work since its residual pair is $T,O$, which are distinct rational points. For a finite slope, putting $a=34$, the quadratic from the two remaining points has discriminant
$$
 \Delta=m^4-6am^2+a^2.
$$
This would have to be zero or minus a rational square. Since $v_2(m^2)$ and $v_2(a)$ are distinct, division by the square of the term of smaller valuation gives a 2-adic unit congruent to 1 modulo 4, impossible. The case $m=0$ gives the same exclusion. This proves (6).

The assembly map $(X,Y)\mapsto X+iY$ from $\Gamma^2$ has kernel of size $t_2=|\Gamma[2]|=c_2$, because the intersection of the fixed and anti-fixed groups is precisely the fixed 2-torsion. In the real vector space of the free part write $P=X+iY$ with X and Y in $\Gamma\otimes\mathbb R$. The canonical height is absolute here, so $i$ preserves it. The two summands are orthogonal by conjugation. For the line v of $P,\bar P,-\operatorname{Tr}P$ the height comparison is
$$
 \log\|v\|=2\hat h(P)+\hat h(\operatorname{Tr}P)+O_E(1)
     =3\langle X,X\rangle+\langle Y,Y\rangle+O_E(1).                          \tag{7}
$$
Indeed the hyperplane of sections containing O pulls back on the ordered triple of prescribed sum to the sum of the three origin divisors. The comparison with the corresponding Weil heights is bounded also on the diagonals. Equivalently use the map from the sum fiber of $E^3$ to $|3[O]|$ and the height machine. This calculation uses unscaled heights over K.

For the ball $\log\|v\|\le T$ the leading count of P, before dividing by conjugation, is
$$
 \frac{\pi^2}{6} T^2\,D_K,\qquad
 D_K=\frac h{t_2}\frac{\tau^2}{R}=\frac4{c_2}\frac{\tau^2}{R}.                 \tag{8}
$$
The four-dimensional unit ball has volume $\pi^2/2$. The square root of the determinant in (7) is $3R$. Count the h translates of the assembly image, divide by the kernel size and include the $\tau^2$ torsion choices. For a fixed mark in $K_d$ divide further by $d^2$. In each translate the mark prescribes one residue class for the two free coordinates of X since d is odd. There is no condition on Y. For $\alpha\notin K_d$ the count is zero. The relative error on a contributing translate is $O_E(d/\sqrt T)$ for $d\le\sqrt T$, uniformly in the mark. Indeed a fundamental box of diameter $O_E(d)$ changes the radius $\sqrt T$ by $O_E(d)$, absorbing the bounded change of squared radius in (7).

## 6. A single linear test

Let the sum below run over primitive nonzero v up to sign, $\log\|v\|\le T$. Define
$$
 M_{T,d}(\alpha)=\frac{12}{B\pi^2 T^2}\sum_v V_T(v)J_\alpha(v).
$$
Since the weight $e(v)$ counts exactly half the points P giving v, even for a tangent, (2), (5) and (8) yield
$$
 M_{T,d}(\alpha)=D_K\,\frac{\mathbf1_{\alpha\in K_d}}{d^2}
       +O_E\left(\frac{\mathbf1_{\alpha\in K_d}}{d\sqrt T}+e^{-c'T^2}\right)     \tag{9}
$$
for odd $d\le\sqrt T$ and some $c'>0$. Thus at each fixed d this has a limit as a convolution kernel, $D_K$ times the projection to functions pulled back from $\Sha[d]$. Importantly, a single entry suffices. Set
$$
 F(T,d)=\frac{d^4}{|G_d|}\,M_{T,d}(0).
$$
The Kummer sequence and (9) give the uniform statement
$$
 F(T,d)=\frac{D_K}{|\Sha[d]|}+O_E(d/\sqrt T).                                  \tag{10}
$$
By (2), (8), (10), for $d$ the odd part of $j!$ and $T=d^4$, as $j\to\infty$,
$$
 \lim\frac{F(T,d)}{V_T(0)}=
 \begin{cases}
 2A\tau^2/(R c_2 c_{17}|\Sha|)& \text{if Sha is finite},\\
 0&\text{otherwise}.
 \end{cases}                                                                  \tag{11}
$$
Indeed Sha is torsion and its 2-primary part is zero for these examples. The remaining target on this path is exactly
$$
 \boxed{\displaystyle F(T,d)-2\Omega\,V_T(0)\ \longrightarrow\ 0.}             \tag{12}
$$
This is a linear statistic of the single finite signed measure from (1). It would give both finiteness and the unsplit leading term. It is still necessary to control this statistic. The support of the nonzero coefficients imposes no evident constraint on the constant Fourier coefficient by itself.

## 7. A normalization check on all multiples

The primitive restriction in (9) matters. For the residue V of the full distribution and $e(v)>0$, write $V(nv)=B e(v) f(n)$ for positive n. The content rule of cone-selmer-trace.md gives $M_p(pv)=X M_p(v)+(1-Y)(1+(c-1)X)$, also for a nonprimitive argument. At a split prime $f(p^k)=1+k(1-q)c/A_p$. At an inert prime $f(p^{2j})=1,\ f(p^{2j+1})=-q^2$. At 2 all values are 1. Consequently
$$
 \sum_{n\ge1}f(n)n^{-w}=\zeta(w)\beta(w)\prod_{p\equiv1(4)}
 (1+((1-q)c/A_p-1)p^{-w})\prod_{p\equiv3(4)}(1-q^2p^{-w}).
$$
On extracting $1/(L(E,1+w)\zeta(1+w)\beta(1+w)\zeta^{(2)}(1+2w))$ from the two products the remainder converges normally near zero by Hasse. Its value at zero is $c_{17}\beta(1)/B$ by substitution, including the factor at 2. Since $\zeta(0)\beta(0)=-1/4$, the continued Dirichlet series at zero, multiplied by B, is exactly $-J/2$. Thus radial Mellin summation of all multiples puts the inverse analytic leading coefficient back on the geometric side as well. Cancelling it in a ratio loses precisely the absolute normalization in (12).

## Checks

* GaussianPair.lean proves the index formula and kernel description for the assembly map with two endomorphisms, and diagonalizes the native Core height expression given the two isometries. Inert.lean proves the cocycle projection argument and finite detection for the actual Selmer group given the two torsion actions. PairMass.lean checks alternating valuation cancellation, parity, local factors and the scalar comparison. CheckPair.lean lists their axiom dependencies. None of these files formalizes the analytic estimates, Chebotarev or the CM and height inputs.
* gaussnorm15.gp searches for the small norm representatives. gausspair15.gp forms conjugate lines and tangents using group addition over the Gaussian field and writes a sample in gauss15.txt. Run it in a fresh directory or truncate that output first. On the two indicated truncated lattices it checked 339,162 and 213,508 inputs with canonical quadratic cutoff 240. The maximum observed gaps in (7) were 2.110 and 5.290 after rounding upwards. The numerical lattice checks use bases saturated below 100, not a certificate of saturation.
* inertpair15.py uses the smaller sample with cutoff 80. Of 381,986 reductions of 34,726 lines, 50,286 involved collisions. The inert tests had 24,679 cases with more than one distinct rational point but always the correct unique odd point. Using the same criterion at split primes failed in 82,916 cases. The program also tests the two rational subgroups for $d=3,5,7,9,15,25$. This does not enumerate odd Sha.
* pairbulk15.cpp and pairbulk15.py directly sum four frequencies to $23,000,000$ with diagnostic Gaussians. With width 3 and center 8 the paired coefficients were about 0.24350 and 0.24307, compared with $B\simeq0.24369$. The zero coefficients were only about 0.747 and 1.116 compared with 0.834 and 1.253. These modest cutoffs and different centers are useful for detecting normalization errors. They give no precision test of (12).
