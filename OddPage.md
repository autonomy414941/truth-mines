# A joint exceptional-zero theorem for the third, fifth and seventh symmetric powers

26 December 2026

## 1. The statement

Let $P$ be any unitary cuspidal automorphic representation of $\mathrm{GL}_2$ over a number field $F$, of central character $w$. Exclude the dihedral, tetrahedral and octahedral types. In particular both nonholomorphic inputs and varying number fields are allowed. Write
$$
 A_j=w^{-\lfloor j/2\rfloor}\operatorname{Sym}^j P,\qquad 0\le j\le 8.
$$
Only for $j\le4$ do we presuppose automorphy. Write $\mathcal C$ for the analytic conductor including the discriminant as in [TZ, (2.1)]. All constants in this note are absolute and effective. For $L\ge1$ allow all unitary Hecke characters $\psi$ with
$$
                  \log(\mathcal C(P)\mathcal C(\psi))\le L.
$$
Read the statements at real $\sigma$ after absorbing height in the twisting character. Thus a zero or pole at $\sigma+it$ for $\chi$ is counted by the pair $(\chi|\cdot|^{it},\sigma)$. This identifies presentations differing only by a vertical translation.

**Theorem 1.** There is a $c>0$ such that in $\sigma\ge1-c/L$, simultaneously for the entire family and all $j=1,3,5,7$, the functions $L(\sigma,A_j\psi)$ are finite and nonzero with at most **one pair** $(\psi,\beta)$ excepted. At the exceptional pair $w\psi^2=1$, $\beta<1$, and the orders at $\beta$ must be one of the following. A positive order denotes a zero.

| Case | $A_1\psi$ | $A_3\psi$ | $A_5\psi$ | $A_7\psi$ |
|---|---:|---:|---:|---:|
| 5 | 0 | 1 | $-1$ | 0 |
| 7 | 0 | 0 | 1 | $-1$ |
| 9 | 0 | 0 | 0 | 1 |

In particular the number of exceptional **twists** and locations together is at most one. This is a Landau–Page statement across distinct powers, including poles of the meromorphic quotients. It does not assert that an exception occurs.

**Corollary 2.** For the fifth power the same single pair controls the twists by all cusps of ranks $1,2,3$, using $\log(\mathcal C(P)\mathcal C(T))\le L$ at the absorbed height and decreasing $c$ if needed. At an exceptional pair of type 5 or 7 the exceptional twist is just $T=\psi$, with the order in the column for $j=5$. In type 9 it is $T=A_2\psi$ with order $1$. No other twist is exceptional. This last formulation uses the off-diagonal theorem of *FifthTwists.md*. The proof of Theorem 1 is independent of that work.

Here is a quantitative distinction between the three cases, involving actual prime ideals. In the exceptional case put
$$
 R=P\psi,\qquad x_v=\operatorname{tr} R_v(\mathrm{Frob}_v),\qquad
 m\in\{5,7,9\},\qquad r=(m-1)/2,
$$
with unitary Satake normalization at good places. The determinant of $R$ is one, so $x_v$ is real, with no assumption $|x_v|\le2$. Define
$$
 \xi_a=2\cos(2\pi a/m),\qquad
 \mu_m=\frac{4}{m}\sum_{a=1}^{r}\sin^2(2\pi a/m)\,\delta_{\xi_a}.
 \tag{1}
$$

**Theorem 3.** Let $\eta$ be a finite order Hecke character of log conductor at most $L$, including $\eta=1$. For a real function $f$ bounded by one with Lipschitz constant at most one, put $u=1-\beta$ and choose $\delta>0$ with $e=\delta L+u/\delta$ sufficiently small. Then
$$
 \delta\sum_{v\notin S}\frac{\log q_v}{q_v^{1+\delta}}
            f(x_v)\Re\eta(v)
   = {\bf1}_{\eta=1}\int f\,d\mu_m + O(\sqrt e).
 \tag{2}
$$
Here $S$ deletes archimedean places, places over 2, and the ramification of $P,\psi,\eta$. Additional deletions of total log norm $\le L$ are harmless. In particular at $\delta=\sqrt{u/L}$ the error is $O((uL)^{1/4})$. For quadratic $\eta\ne1$ the two signs each carry half of the same distribution, to this error. For general finite abelian quotients the assertion concerns inversion-invariant tests. Formula (2) is an estimate for a logarithmic prime average, not a counting-density assertion.

There is also a simultaneous exclusion for nearby zeros of other Rankin products, stated in §5, and a limitation on proving more by positivity in §6.

## 2. Three targets

We use standard normalized Rankin products, [TZ, Proposition 1.1 and §3] for the low-rank zero-free inputs and the lifts through degree four. Put $X=A_2,\ H=A_3,\ C=A_4$. The four nontrivial lifts of degrees one through four in the symmetric power index are unitary cusps. Neither $P$ nor $H$ admits a nontrivial self-twist. For $H$ a self-twist has order dividing four, and a quadratic one would give the octahedral case. Likewise $X$ has no nontrivial self-twist, as that would be the tetrahedral case.

At the good places the identities for the three targets are
$$
 \begin{aligned}
 G_5&=L(H\psi),\\
 G_7&=L(C\times P\psi)=L(A_5\psi)L(A_3\psi),\\
 G_9&=L(C\times H\psi)=
        L(A_7\psi)L(A_5\psi)L(A_3\psi)L(A_1\psi).
 \end{aligned}                                                    \tag{3}
$$
We suppress $s$. The right sides are interpreted meromorphically by successive division. One may keep or omit all local factors in the theorem. For the local powers through seven use the uniform bound $7(7/64)<1$ on complementary exponents from [BB], also for the archimedean shifts in the direction of possible poles, and for the Rankin products use the fixed-rank gap below one as in [TZ, §2]. Algebraic identities of Euler factors at the good places thus imply identities of orders near one for the full functions. Log conductors of the Rankin products in this note are $O(L)$, by the fixed-rank conductor bounds of [TZ, (2.8) and Lemma 3.4]. The size of the field degree is also $O(L)$.

The function $L(A_1\psi)$ has no exceptional zero. For $w\psi^2\ne1$ the two cusps $P\psi,H\psi$ are non-self-dual. Thus $G_5,G_7,G_9$ have no exceptional zero by [TZ, Proposition 1.1(1),(8)], since $C$ is self-dual. None of the three has a pole. We can therefore concentrate on a zero $\beta$ of one $G_m$ with $w\psi^2=1$. The real number $\beta$ is strictly below one by nonvanishing on the one-line. Put $R=P\psi$ as above. Its symmetric powers through four are
$$
          \mathbf 1,\ R,\ X,\ H\psi,\ C.
$$
Denote these cusps by $B_i$, $0\le i\le4$, including the degree-one trivial character. Their traces at a good prime power $(v,k)$ are $U_i(x)$ where $x=\operatorname{tr} R_v(\mathrm{Frob}_v^k)$ and
$$
 U_0=1,\quad U_1=x,\quad U_{j+1}=xU_j-U_{j-1}.
$$
In particular the variable is the trace at the $k$th power, rather than $x_v^k$.

For $m=5,7,9$ respectively let $(i,j)=(0,3),(1,4),(3,4)$. Thus $G_m=L(B_i\times B_j)$. A small coincidence of consecutive tensor products drives the argument. In all three cases
$$
 U_{r-1}U_r=U_iU_j+\begin{cases}x&m=5,7,\\0&m=9.\end{cases}             \tag{4}
$$
This gives a second pair whose sum is forced to be small. Its sum polynomial has exactly the nodes in (1).

## 3. Quantitative saturation

Use the positive measure on good prime powers
$$
 E g=\delta\sum_{v\notin S}\sum_{k\ge1}
             \frac{\log q_v}{q_v^{k(1+\delta)}}g(v,k).
$$
For a trace $a$ of any Rankin function under consideration, with pole order $b$ at one and no displaced pole, the explicit formula at $1+\delta$ gives
$$
 \Re E a=b-\sum_\rho \Re \frac{\delta}{1+\delta-\rho}+O(\delta L).
 \tag{5}
$$
Here $\rho$ runs through the zeros of the completed function with the poles cleared. This form follows by taking the real logarithmic derivative of the order-one Hadamard product. The functional equation with conjugation cancels the real constant after centering at $1/2$. The conductor and gamma-derivative terms are $O(L)$ before multiplication by $\delta$, by Stirling's estimate and the fixed gap of the gamma shifts. The contribution of each omitted finite place is $O(\delta\log q_v)$ by the fixed gap of the local inverse roots. See the explicit formula in [TZ, §2]. Absolute convergence of the trace sums follows from the nonnegative logarithmic derivatives of diagonal Rankin products and Cauchy–Schwarz. The terms in the sum over zeros are nonnegative since $\Re\rho\le1$. All $B_i$ have trivial central character. The same formula applies to products with finite order character twists because a displaced pole would force a nonzero imaginary norm power to have finite order by central characters.

Consequently
$$
  E U_a^2\le1+O(e),\qquad E U_a U_b\le O(e)\quad(a\ne b),\qquad
  E U_i U_j\le-1+O(e).                                              \tag{6}
$$
The last inequality uses just the one zero $\beta$, which contributes $\delta/(\delta+u)$. The first holds also for $a=0$. By (4) and $Ex\le O(e)$ the last inequality also holds for $(r-1,r)$. Expanding squares and using positivity, we obtain
$$
 \begin{aligned}
   &E(U_i+U_j)^2\ll e,\qquad E F_m(x)^2\ll e,
                   &&F_m=U_{r-1}+U_r,\\
   &E U_b^2=1+O(e)
                   && (b=i,j,r-1,r).
 \end{aligned}                                                      \tag{7}
$$
For the second line use that the sum of two squared norms is at least minus twice the cross term, while each is at most $1+O(e)$. In particular no such target has two zeros counted with multiplicity in a disk $|1-s|\le c_1/L$ for sufficiently small absolute $c_1$: take $\delta=a/L$ for a sufficiently small fixed $a$, then $c_1\ll a$. Each of two such zeros would contribute at least $1/(1+c_1/a)^2$ to (5), contrary to Cauchy–Schwarz and the diagonal bounds. The same reasoning applies separately at every allowed twist. For the moment we use only (7).

We need the mass and the first $r-1$ moments. In case 5 the mass $E1=1+O(e)$ follows already from $(i,j)=(0,3)$. In case 7 use $U_2^2=1+U_2+U_4$ and in case 9 use
$$
                     U_3^2=1+U_2U_4.
$$
Each nonconstant term on these right sides has expectation $\le O(e)$ and the left side has expectation $1+O(e)$, giving $E1=1+O(e)$ in all cases. Also
$$
                         E U_b=O(\sqrt e)\quad(1\le b<r).             \tag{8}
$$
Indeed $E U_1^2=1+O(e)$ in cases 5 and 7 and $E U_2^2=1+O(e)$ in case 7. Equations (6)–(7) with (4) give $Ex=O(e)$ in both. In case 9 the identity for $U_3^2$ first gives $E U_2 U_4=O(e)$. From $E F_m=O(\sqrt e)$ and the separate upper bounds get $E U_3,E U_4=O(\sqrt e)$. From $E U_2 F_m=O(\sqrt e)$ get $E U_2 U_3=O(\sqrt e)$. By (4) for $m=7$ this last product is $xU_4+x$, both terms of expectation $\le O(e)$, giving the bound on $Ex$. Finally to bound $E U_2$ use
$$
       E U_1 F_9=E(xU_4)+E U_4+E U_2=O(\sqrt e),
$$
where each term is bounded above by $O(e)$. This proves (8) without appealing to any lower bound on a high-degree moment of the desired lift.

## 4. The distribution and uniqueness

Writing $x=2\cos\theta$ gives $U_j(x)=\sin((j+1)\theta)/\sin\theta$. Hence the monic polynomial $F_m$ of degree $r$ has exactly the $r$ distinct zeros $\xi_a$ in (1). This argument identifies a polynomial and places no restriction on the original trace variable. Let $z(x)$ be a nearest such zero, taking the smaller one in case of a tie. For any fixed polynomial $g$ of degree at most $r$ we have
$$
        |g(x)-g(z(x))|\ll_g |F_m(x)| \quad(x\in\mathbb R).
$$
Indeed the quotient stays bounded at each simple zero, between the zeros, and at infinity. In particular $E|x-z(x)|^2\ll e$. The positive masses of $z(x)$ therefore have the first $r$ Chebyshev moments $1,0,\ldots,0$ up to $O(\sqrt e)$ by (8) and Cauchy–Schwarz. The square evaluation matrix is invertible by interpolation. The exact weights giving these moments are those of (1), since the finite trigonometric sum gives
$$
 \int U_j\,d\mu_m={\bf1}_{j\equiv0\ (m)}
                         -{\bf1}_{j\equiv-2\ (m)}\quad(j\ge0).           \tag{9}
$$
To see this, double the half sum by reflection, include the zero node of the angle sum with its zero sine factor, and use $2\sin\theta\sin((j+1)\theta)=\cos(j\theta)-\cos((j+2)\theta)$. Thus each node has mass as claimed up to $O(\sqrt e)$.

For nontrivial finite order $\eta$ let $h(v,k)=\Re(\eta(v)^k)$. For each $0\le b<r$, both
$$
              E h U_b U_{r-1},\qquad E h U_b U_r
$$
are $\le O(e)$ by (5). Indeed distinct dimensions preclude a pole, and in the single equal-dimension case $B_{r-1}$ has no nontrivial self-twist, since $1\le r-1\le3$. Their sum is $O(\sqrt e)$ by (7) and Cauchy–Schwarz, so both are $O(\sqrt e)$ in absolute value. For $b<r$ the polynomial comparison above implies $E|U_b(x)-U_b(z(x))|^2\ll e$, likewise for $r-1$. Thus we may replace $x$ by $z(x)$ in the first product with error $O(\sqrt e)$, using Cauchy–Schwarz and the diagonal bound. The evaluation matrix of $U_b U_{r-1}$, $0\le b<r$, is invertible on the nodes. In fact $U_{r-1}(\xi_a)\ne0$ since $(r,m)=1$ and $m$ is odd. We have proved
$$
                 E h\,{\bf1}_{z(x)=\xi_a}=O(\sqrt e)
                    \qquad (\eta\ne1).                                \tag{10}
$$
The constants are numerical, since the only interpolation matrices have sizes at most four and fixed entries.

These estimates imply (2) first for prime powers, by the Lipschitz condition. To keep just primes, for bounded tests the discarded sum is
$$
       \ll\delta\sum_v(\log q_v)q_v^{-2}\ll\delta [F:\mathbb Q]\ll e,
$$
since over each rational prime the sum of residue degrees is at most $[F:\mathbb Q]$. This proves Theorem 3.

Suppose now there were two exceptional targets, possibly at different $\beta$, with $(m,\psi)$ and $(m',\psi')$. Use the same $S$ containing both sets of bad places and put $\eta=\psi'/\psi$, a character of order at most two. Its log conductor is $O(L)$, which only changes the constants above. The two real variables are $x$ and $\eta(v)^k x$. All deletions in this joint use cost $O(L)$ by the same conductor estimates. Take $\delta=a/L$ sufficiently small in units of $1/L$ and then $c$ sufficiently small in terms of $a$, so all errors are as small as desired. If $m\ne m'$, the two node sets are disjoint even up to sign: equality would require a common nonidentity root for coprime odd orders, and a negative pair would require an odd-order root equal to minus an odd-order root or its inverse. Both are impossible. Thus (7) would force mass $O(e+e')$ by a fixed positive separation, contradicting the mass estimate. If $m=m'$, there are no opposite nodes for the same reason. Hence $\eta(v)^k=-1$ has mass $O(e+e')$. A nontrivial quadratic character is impossible by (10), or directly by $E\eta\le O(e)$ from (5). We are left with the same character and case, and the disk bound following (7) ensures simplicity and uniqueness of the zero. The table follows by subtraction in (3).

For Corollary 2, *FifthTwists.md*, Theorem 1 and Corollary 2 cover all degree-two cusps and all degree-three cusps other than $X\psi$. In that last case $\psi$ has log conductor $O(L)$ since it occurs in the Rankin parameter of $X^\vee\times T$. The order for $A_5\times X\psi$ is that for $G_9$ minus the order for $A_1\psi$. This is the Clebsch–Gordan identity at good places and local factors again do not change the order. This proves the corollary.

## 5. A simultaneous disk consequence

Retain a target zero as in Theorem 1 and the associated $B_i$. For $0\le b\le d\le4$ and any finite order $\eta$ of log conductor at most $L$ consider
$$
                         L(s,B_b\times B_d\eta).
$$
**Theorem 4.** Shrinking $c$ if necessary, in $|s-1|\le c/L$ these functions have no zeros, with exactly the following qualifications.

* At $\eta=1$ there is a simple zero at $\beta$ on each of the edges in the table below, and no further zero on those edges.
* In case 5 no assertion is made for $(b,d)=(4,4)$, for any $\eta$.

| Case | edges $(b,d)$ |
|---|---|
| 5 | $(0,3),(1,2)$ |
| 7 | $(1,4),(2,3)$ |
| 9 | $(3,4)$ |

Poles at one are allowed. This includes the exclusion of a simultaneous exceptional zero of any finite order Hecke character of log conductor at most $L$, including the Dedekind zeta function.

**Proof.** We first check that $C$ also has no nontrivial self-twist. Such a character would have order five. By cyclic base change and automorphic induction for prime degree [AC] the base change $C_K$ to its degree-five field would then be a sum of five characters, whereas $X_K$ would be cuspidal by its degree. Self-duality makes the multiset of five characters invariant under inversion, hence one of them, say $\lambda$, is self-dual. Over $K$ use the good-parameter identity
$$
            X_K\otimes X_K=\mathbf1+X_K+C_K.
$$
If $\lambda=1$ this gives at least a double pole at one for $X_K\times X_K$, which has only a simple pole. If $\lambda$ is quadratic nontrivial, twisting gives a pole for $X_K\times X_K\lambda$, impossible by its degree-three central character test. All other factors are nonzero at one, including the incomplete ones. Thus the Rankin pole order for our pairs is exactly $\mathbf1_{b=d,\eta=1}$.

Take $\delta=a/L$ with $a$ small and $c$ much smaller as in §4. For a polynomial $g$ of degree at most eight, except that we use at most seven in case 5, we claim
$$
  E\,g(x)\Re(\eta(v)^k)
      ={\bf1}_{\eta=1}\int g\,d\mu_m+O_g(\sqrt e).                    \tag{11}
$$
On $|x|\le4$ the difference from $g(z(x))$ costs $O_g(\sqrt e)$. On $|x|>4$, the first square of (7) dominates a positive constant times $|x|^8$ for $m=7,9$ and $|x|^6$ for $m=5$. In case 5 use in addition $E |x|^8\ll1$ by $E U_4^2\le1+O(e)$ and the mass bound. Cauchy–Schwarz then gives $E{\bf1}_{|x|>4}|x|^7\ll\sqrt e$. This proves (11) by the node calculation. In particular we have not obtained the missing eighth moment in case 5 by taking a weak limit.

Use $g=U_bU_d$ in (11). For $\eta=1$ its integral is
$$
 \sum_{a=0}^{b}\big(
    {\bf1}_{d-b+2a\equiv0\ (m)}-
    {\bf1}_{d-b+2a\equiv-2\ (m)}
 \big).
$$
By inspection this is $\mathbf1_{b=d}$ minus the indicator of the displayed edges in the stated range. Thus the sum over zeros in (5) is the edge indicator for $\eta=1$, and zero otherwise, up to $O(\sqrt e)$. As after (7), a single zero in the specified disk contributes at least $1/(1+c/a)^2$. This proves all exclusions and multiplicity upper bounds. The actual zeros on the edges follow from (3)–(4) and nonvanishing for $B_1$ near one. The errors in the argument are absolute powers of $a,c/a$ times effective constants, so both constants can be chosen effectively.

## 6. What positivity alone permits

We isolate a limitation of the method. Consider just the good-parameter character algebra through the products of the five known cusps $B_0,\ldots,B_4$. Impose their exact polynomial identities, positivity of averaging on real Satake traces, the diagonal pole allowances and the constraint that each logarithmic average equals its pole allowance minus a nonnegative integer. These are the limiting conditions that a pole-versus-zero comparison using these Rankin products would have to violate. They permit all three exceptional patterns.

Indeed (1) supplies a positive probability law even on tempered traces. Formula (9) gives precisely the required Gram matrices on $U_0,\ldots,U_4$, namely the identity minus the symmetric adjacency matrices of §5 and, for $m=5$, with entry $(4,4)$ additionally changed to zero. Thus in this last example assign one near zero to the self Rankin product of $C$. Twisting by any finite list of finite order characters is compatible with the same example by taking independent uniform distribution on the dual of their generated group. Character factors then average to zero unless their product is trivial, so the pole allowances still suffice. This also respects the known nonexceptional second, fourth and sixth powers, whose averages in (9) vanish.

More precisely, write any real linear combination of the character products with or without these twists which is pointwise nonnegative on the indicated Satake and phase space. Its integral in this example is nonnegative. Thus its assigned weighted zero count cannot exceed its weighted pole order. This disproves the possibility of a strict excess for **all assignments consistent with these constraints** by any such linear combination. It does not construct an Euler product or show that the assignments are realizable by automorphic zeros. Among other limitations the method ignores information connecting different scales and the finer positions of the zeros. It leaves open absolute exclusion of each of the three cases.

*OddPageCheck.py* verifies the polynomial and finite-sum claims in exact arithmetic. The analytic assertions are paper proofs.

### References

* [AC] J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace formula*, cyclic base change and automorphic induction for general linear groups.
* [BB] V. Blomer and F. Brumley, [*On the Ramanujan conjecture over number fields*](https://arxiv.org/pdf/1003.0559v4), Theorem 1.
* [TZ] J. Thorner and S. Zhao, [*Landau–Siegel zeros of Rankin–Selberg L-functions*](https://arxiv.org/pdf/2601.04189v1), Proposition 1.1 and §§2–3. See also their Lemma 3.10 for the previously known implication from an exceptional cubic zero to a pole of the fifth power. The joint alternative, the quantitative prime laws and the disk exclusions are the points here.
