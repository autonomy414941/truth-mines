# The whole boundary or no localization
## Rigidity of the elliptic-surface integral at the central point

### 1. The question

There is a published proposal to obtain the central pole of an arithmetic surface from the part of the adelic boundary indexed by generators of its Picard group. For an elliptic curve of rank $r$ over $\mathbf Q$ this singles out the $r+1$ sections corresponding to zero and a basis modulo torsion, together with the extra components at reducible fibres. If the main polar term localized this way, one could try to evaluate it on this much smaller set of curves. The term in question contains the **inverse square of the leading Taylor coefficient** of the elliptic $L$-function.

We prove an obstruction to this method. For the two-dimensional theta formula with the prescribed outer quotient, **every convergent inner localization of the type below is a constant multiple of the original boundary kernel, already before integration**. In particular any such localization preserving its leading polar coefficient is identical to the full kernel. Even allowing signed combinations of faces, arbitrary weights depending jointly on all vertical residues and the horizontal zero pattern, and ordinary pointwise limits does not change this conclusion. There is also a direct counterexample to the proposed replacement of the inner integral, on a curve of rank two. Even the interpretation obtained by fixing vertical representatives either fails to be integrable or misses the pole entirely on this example.

Here are the sources, with section numbers in the linked copies.

* I. Fesenko, [Adelic approach to the zeta function of arithmetic schemes in dimension two](https://ivanfesenko.org/wp-content/uploads/2021/10/ada.pdf), Moscow Math. J. **8** (2008), §§5.4–5.5, 6.2–6.3, 9(a)–(b), especially p. 37 of the linked text. In §9(b) the explicit expectation is that the pole at $s=1$ is preserved on replacing the **inner** boundary integral by the one for the image of the product of the specified groups.
* I. Fesenko, [Analysis on arithmetic schemes. II](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf), J. K-Theory **5** (2010), §§36, 40–46, 48, 58. We use the author's updated text. Section 58, p. 89, proposes a main contribution from $\partial Q_0$, with a factor from principal divisors and a compact lift as well. The middle integration domain in the display there is unspecified. We analyze the quotient in the formula being localized (§§45–46), and also refinements with absolutely convergent integration along the fibres of a map to that quotient.
* See also the author's [problems on adelic geometry and analysis](https://ivanfesenko.org/wp-content/uploads/prad-1.html), P32. The expectations concerning the central point are proposals, separate from the theorems giving the original theta formula. Our result leaves the latter intact.

We work over $\mathbf Q$, in the setting of §40 of *Analysis II*. This suffices to test the proposed method for general number fields. The obstruction does not address a new zeta integral with a different character, a new outer measure supported on selected norm directions, or a regularization of a divergent integral. No conjecture on the order of vanishing or leading term is used.

### 2. The boundary problem in residue coordinates

We give details because the two different norms, the two copies of each curve, the measure on vertical units and the order of integration matter.

Take the standard $f$ of §40. Denote the horizontal coordinates by $1,\ldots,d$. There are two for each of the specified rational sections, so $d=2(r+1)$ in the proposal. We allow any $d\ge 2$. Write $x_i>0$ for the ordinary idele norm in that coordinate. For $\mathbf Q$ a representative with unit finite components exists. Summation over the diagonal rational residues in a horizontal slot then gives
$$
 U(x)=\sum_{a\in\mathbf Z}\exp(-\pi a^2 x^2),\quad
 T(x)=U(x)-1,\quad S(x)=x^{-1}T(1/x)=U(x)-x^{-1}.
 \tag{1}
$$
Indeed the integral conditions give $\mathbf Z$ and the centrally normalized Gaussian gives (1), equivalently the normalization yielding $\pi^{-s/4}\Gamma(s/4)\zeta(s/2)$ per slot in §40. The equality is ordinary Gaussian Poisson summation. A constant scaling of the lattice accompanied by the inverse scaling on the dual side just changes coordinates. Unit factors do not affect the sums. We use capital letters with subscript $H$ for products over all horizontal slots.

Let $v$ denote the vertical multiplicative variables before division by the principal residues, with ordinary norm $a=|v|$. Write $v^\vee=\nu_V^{-1}v^{-1}$ for the reciprocity involution from §40, so $|v^\vee|=a^{-1}$. The ordinary and the rescaled total norms, in the order used in §§36 and 42, are
$$
 |(x,v)|=a\prod_i x_i,\qquad n=\|(x,v)\|=a\left(\prod_i x_i\right)^{1/2}.
 \tag{2}
$$
The theta transformation uses the **first** norm. The outer variable $n$, Mellin weight $n^s$ and the norm-one quotient in §§45–46 use the **second**.

For a finite set $A$ of vertical fibres including the bad ones let $R_A$ be the product of the residue function fields, once per irreducible component and per copy. Write $\Gamma_A=R_A^\times$ for the product of their multiplicative groups. Put
$$
 f_A(v,\beta)= f_A(v\beta),\qquad
 Z_A(v)=d_A\sum_{\beta\in\Gamma_A} f_A(v,\beta),
 \tag{3}
$$
where $f_A$ on the right denotes the vertical test at residue level. We use $d_A=\prod_{p\in A,\ {\rm good}}(p-1)^{-2}$ in the §43 normalization. The same proof works with the adjusted finite bad-place constants in the other convention. The stable value of $Z_A$ is denoted by $Z$. At an unramified good fibre the admissible nonzero residues are two copies of the nonzero constants, exactly canceling its factor in $d_A$. The unrestricted sum **including zero** has no such normalization to one.

For $J\subseteq H$ put
$$
 P_J(x)=\prod_{i\notin J}T(x_i),\qquad
 D_J(x)=\prod_{i\in J}x_i^{-1}\prod_{i\notin J}S(x_i).
$$
Here $J$ records exactly the horizontal zero coordinates. At a finite stage the localized theta difference, with the sign of §46, is
$$
 F_A(x,v)=
 \sum_{J\subseteq H}\sum_{\beta\in R_A} w_A(J,\beta)
 \left[a^{-1}f_A(v^\vee,\beta)D_J(x)-f_A(v,\beta)P_J(x)\right].
 \tag{4}
$$
The vertical representatives in (4) have been restricted to the finite stage. We take stages containing their nonunit support and that of $\nu_V$. In particular $a$ is then unchanged. The complex weights include all normalization constants. A restriction of the actual boundary has $w_A(\varnothing,\beta)=0$ for $\beta\in\Gamma_A$. We will not even require this condition.

The full boundary has weight $d_A$ except for that excluded interior. Full Poisson summation cancels the two terms summed over **all** residues. Removing the interior gives the full kernel
$$
 F_{\rm full}(x,v)=Z(v)T_H(x)-a^{-1}Z(v^\vee) S_H(x).
 \tag{5}
$$
These are finite-stage identities followed by the stabilized limit of §44. We never separate a difference of divergent infinite products.

**What (4) includes.** A face, a union of faces, or a measure on boundary residues invariant under the horizontal principal group has this form. The orbits of $(\mathbf Q^\times)^d$ on $\mathbf Q^d$ are indexed by $J$. In particular the products in §9(b) and §58 contain the entire horizontal principal group. Taking a product with any subgroup, principal image or compact lift leaves the boundary invariant under this action. Restricting the given inner measure, or taking counting measure with a different normalization on these orbits, gives (4) whenever the integral is defined at residue level. The two terms must use the same inner measure. Dependence on the integration representative $v$ through the tests is retained, and no invariance of the weights under the **vertical** principal group is assumed.


### 3. Rigidity theorem

**Theorem.** Suppose (4) has a pointwise limit $F$ along the finite stages, with these properties.

1. It descends to the prescribed outer quotient $\mathcal T_1/T_0$ in the notation of §§42–46. In particular $F(x,v\gamma)=F(x,v)$ for $\gamma$ in any $\Gamma_A$ embedded with finite support. No descent at a finite stage is required.
2. For almost every $0<n<1$ the descended kernel is absolutely integrable on that norm slice with the outer quotient measure. It suffices to require this on any nonempty open interval of $n$.

Then for a constant $c$ independent of $x,v,n$,
$$
                         F=c F_{\rm full}.                      \tag{6}
$$
The limit may equally be taken pointwise on the indicated open interval with its algebraically determined horizontal extension, as explained below. All hypotheses concern the inner integral and its actual next integration, before the last Mellin integral. The conclusion continues to hold for pointwise limits of linear combinations of these finite-stage tests.

We record the elementary facts at the vertical places used in the proof. They explain why one must work with functions on the principal group, even at singular fibres.

* For fixed $v$, $f_A(v,\cdot)$ has finite support on $R_A$. On each component of the normalization the admissible functions have bounded poles at finitely many points and are regular away from them. Such functions form a finite-dimensional vector space over a finite field. Additional conditions at the nodes can couple branches and only cut this set down. This argument uses the diagonal function fields in §§26, 29, 31, 41, 43 and the compact open residue tests of §40.
* The test obeys $f_A(v\gamma,\beta)=f_A(v,\gamma\beta)$. In each component and copy $i$ choose one nonsingular closed point, away from all modifications. Let $g_i$ be an idele supported there with norm $q_i>1$, for instance an inverse uniformizer. For $m$ large, changing $v$ to $vg_i^m$ forces the $i$-th entry of any contributing $\beta$ to be zero. Indeed it imposes a zero of order at least $m-O(1)$ while total pole degree stays bounded. If that entry is zero the change has no effect. These assertions hold for simultaneous changes in any subset of the slots. In particular the same argument works with the two branches of a split node, without ever factoring the test through independent branch choices at the node.
* Each fixed vertical class can be thickened to a positive-measure cylinder of identical tests, norms and reciprocal tests, uniformly in the finite stages. At good fibres use the product of the local unit groups. The unramified quotient cylinder has measure one by the reciprocal normalization $d_p^{-1}$ in §43, since its principal stabilizer has order $(p-1)^2$. At exceptional places take a small enough open unit subgroup stabilizing the local lattices. At a split node one may use units congruent to one to a sufficiently high order on both branches, which preserve each of the two lattices in §40. In the prescription of §§37,43 use the corresponding open subgroup on the residue side of the identification of the two branch descriptions. These cylinders have positive finite Haar measure. Only translations supported at nonsingular points will be used. They preserve that measure. The translates by positive powers of a fixed product of the $g_i$ above are disjoint on the quotient by the vertical norm. These facts can also be read directly using the finite-set integration rule of §43 with just the zero section used to split off $n$. In horizontal logarithmic coordinates at fixed $n$ the remaining measure is a positive constant times Lebesgue measure on $\sum_i\log x_i=2\log(n/a)$, times compact factors. In particular one can fix all but two horizontal slots and integrate the remaining free logarithm.

#### 3.1. Horizontal uniqueness

Write $z=x^{-1}$. The functions $1,T,S$ are linearly independent, including on any nonempty open interval. They are real analytic. As $x\to\infty$, $T$ decreases faster than every power and $S=1-z+T$. As $x\to0$, $S$ decreases faster than every power and $T=z-1+S$. These statements follow directly from (1) by a geometric majorant. At fixed $v$, (4) lies in a fixed finite-dimensional space of functions of the horizontal variables. This space is closed for pointwise convergence, because the coefficients can be recovered from finitely many evaluations in any open box. Thus every identity of linear subspaces used below passes to the limit. In particular convergence and descent on any open range of the total norm give convergence and descent of the extensions to all positive horizontal arguments. The reciprocity of the finite-stage expression also passes to this extension.

Fix two slots and freeze the rest. Use $T_i=T(x_i)$ and likewise $S_i,U_i$. The possible functions of these two variables are spanned by
$$
 T_1T_2,\quad S_1S_2,\quad T_1,\quad T_2,\quad 1,\quad
 S_1 U_2,\quad U_1 S_2.                                         \tag{7}
$$
Indeed the primal factors come from $\{1,T\}$ and the reciprocal ones from $\{z,S\}$. Use $z=U-S$ and $U=1+T$ to expand. Denote the seven coefficients, in that order, by $b,e,b_1,b_2,d_0,f,g$.

Take $x_1=X$, $x_2=h/X$, and let $X\to\infty$. The expression is
$$
                 (b_2+f)X/h+d_0-b_2-f/h+o(1).
$$
In particular the constant term of $S_1U_2$ is $-1/h$. Absolute integrability in $dX/X$ forces both displayed coefficients to vanish. For almost every fixed choice of the other slots this holds for almost every $h$ in an open interval, by (2), Fubini and the cylinder observation above. Thus $b_2=f=d_0=0$. Interchanging the two slots gives $b_1=g=0$. The identities extend to every choice of the remaining variables by continuity. Varying $h$ is essential here.

Applying this to every pair leaves just two products. Indeed in the tensor basis formed by $1,T,S$, every two slots of an occupying word must both be $T$ or both be $S$. Consequently
$$
                    F(x,v)=B(v)T_H(x)-C(v)S_H(x).              \tag{8}
$$
Uniqueness implies vertical descent of both coefficients. Since $F(1/x,v^\vee)=-a(\prod x_i)F(x,v)$, we have $C(v)=a^{-1}B(v^\vee)$. Here the equality uses $|\nu_V|=1$ and the change of variables in (1), with $1/x$ taken coordinatewise.

There is an important additional conclusion. The functional on one slot taking $T$ to $1$, $S$ to $0$, and $1$ to $-1$ kills **both** $U$ and $z$. Its tensor power takes (8) to $B(v)$ and kills every reciprocal summand of (4). It is a finite combination of evaluation maps on this finite-dimensional space. Thus
$$
 B(v)=\lim_A \sum_{\beta\in R_A} u_A(\beta) f_A(v,\beta),
 \qquad u_A(\beta)=-\sum_J (-1)^{|J|} w_A(J,\beta).              \tag{9}
$$
This is true even when the original sums on individual strata have no limit.


#### 3.2. Decay along vertical translates

For any nonempty set $I$ among finitely many vertical slots put $g_I=\prod_{i\in I}g_i$. We claim
$$
                       B(vg_I^m)\longrightarrow 0.              \tag{10}
$$
To see this, put $v_m=vg_I^m$, $a_m=|v_m|$. In (8) take $x_2=y/a_m^2$ and let $x_1$ vary freely. Fix all other $x_j$ for the moment. For almost every $(y,x_1,(x_j)_{j\ge3})$ with $(yx_1\prod_{j\ge3}x_j)^{1/2}$ in the given interval, the values of $F$ at these arguments tend to zero. Indeed on almost every fixed norm slice the sum of their absolute values is integrable in the free logarithms, by the disjoint equal-measure cylinders at $v_m$. Changing from $n$ to $y$ and using Fubini gives the assertion, without assuming a joint integrable bound in $n$.

Now fix a good choice of $y$ and of the remaining slots. Choose two $x_1$ from the resulting full-measure set so the rows $(T(x_1),S(x_1))$ are independent. This is possible since $T/S$ is nonconstant on every open interval. Inverting this fixed matrix proves $B(v_m)T(y/a_m^2)\to0$, since the other fixed factors are strictly positive. But $T(y/a_m^2)\to\infty$. This proves (10) even for complex weights with no bound or sign. It avoids any growth assumption on the competing coefficient $C$.

#### 3.3. Vertical uniqueness by finite exchange

Fix a finite set $L$ covering all exceptional fibres and the supports of two representatives $v,w$. All unlisted components can be taken to be units, which do not affect the tests. Set $\Gamma=\Gamma_L$ and $\phi_v(\gamma)=f_L(v,\gamma)$. We prove
$$
                 B(v)\sum_{\gamma\in\Gamma}\phi_w(\gamma)
                =B(w)\sum_{\gamma\in\Gamma}\phi_v(\gamma).      \tag{11}
$$
Only finite sums occur in (11). On a larger stage $A\supseteq L$ sum out the tail first in (9). This leaves coefficients $u_{A,L}$ on $R_L$ independent of the representative on $L$. These coefficients need not converge.

Let $\Delta_m=\prod_i (1-R_{g_i^m})$ on functions of the representative, with $R_tB(v)=B(vt)$. The product is over the component slots of $L$, including both copies. For any fixed $v$, and all large $m$ independently of $A$, the difference at that finite stage is
$$
                \sum_{\beta\in\Gamma} u_{A,L}(\beta)\phi_v(\beta).
$$
A zero coordinate is killed by its difference. On all-nonzero residues every term with a nonempty shift vanishes by the bounded-pole argument. This applies simultaneously at any fixed finite list of translates. For fixed $m$ the differences converge to $\Delta_m B(v)$, by (9).

Multiply the difference at $v\gamma$ by $\phi_w(\gamma^{-1})$ and sum over $\gamma$. For $m$ large enough for the two finite lists of translates involved, the result is symmetric in $v,w$ already at the finite stage. Indeed
$$
 \sum_{\gamma,\beta\in\Gamma} u_{A,L}(\beta)
       \phi_v(\gamma\beta)\phi_w(\gamma^{-1})
 =
 \sum_{\gamma,\beta\in\Gamma} u_{A,L}(\beta)
       \phi_w(\gamma\beta)\phi_v(\gamma^{-1}),
$$
by $\gamma\mapsto(\gamma\beta)^{-1}$ for each $\beta$. Both double sums have finite support. Take the limit in $A$. The differences of $B$ are invariant under $\Gamma$, so this gives (11) with $B$ replaced by $\Delta_m B$. Finally $\Delta_m B\to B$ by (10), including for the simultaneous shifts. This proves (11).

Multiplying by $d_L$ and using the tail normalization gives $B(v)Z(w)=B(w)Z(v)$. Some $w$ has $Z(w)>0$, since a sufficiently small scaling at the finitely many exceptional positions places the unit residue inside the test, and at the remaining places one uses the constant residues. Equivalently this follows from the positive unramified integral in §40. Thus $B=cZ$ with a **single** $c$. The reciprocity in (8) gives (6). $\square$

The proof used no factorization of the localization weights across primes, no uniform tail estimate on them, no multiplicative independence of prime norms, and no interchange of a limit with an infinite principal-group sum. In particular it covers attempts to reweight the terms by a globally correlated condition coming from the principal-divisor map.

#### 3.4. Changes of the quotient

If the outer quotient is refined by replacing $T_0$ by a subgroup, the following precise version remains valid. Suppose integration first along the fibres over $\mathcal T_1/T_0$ is justified by absolute convergence and the resulting integral is the limit of finite sums of translates by elements of $T_0$, with coefficients independent of the point of the base. This includes quotient Haar measures with counting fibres and the usual absolutely integrable averages, with the same Haar measure on every fibre. The averaged function lies in the pointwise closure used above. Indeed a vertical principal translate changes $\beta$ to $\gamma\beta$ in the primal terms and to $\gamma^{-1}\beta$ in the reciprocal terms. **These are different changes**, so to retain common weights one uses inversion invariance of the fibre measure, as for Haar measure. With finite symmetric sums the two sets of weights then agree exactly. Horizontal principal translates leave each horizontal orbit sum unchanged. Approximation for any finite list of base points suffices. Hence the averaged kernel is again a scalar multiple of (5). No assertion is made for a regularized disintegration or for different fibre measures in the two terms.


### 4. A direct test of the proposed inner replacement

Consider
$$
                 E:\quad y^2+y=x^3+x^2-2x\qquad(389\mathrm{a}1).
$$
The discriminant is $389$, $c_4=112$. Modulo $389$ the cubic for $(2y+1)^2$ factors as $4(x+90)^2(x+210)$, and $120=148^2\bmod389$. Hence the only bad fibre is split $I_1$ and there are **no** extra components in §9. The rank is two (for example [LMFDB 389.a1](https://www.lmfdb.org/EllipticCurve/Q/389/a/1), or the independent argument in the [descent calculation](https://github.com/tomato414941/truth-mines/blob/2e86dcb78d666d1eee6e8d7af85a1b31ca6931ab/certificates/relative-bsd-389/descent.md)). The pole comparison itself does not need the numerical rank, and works for every rank with this reduction pattern.

The first calculation (§40) and the Hasse-zeta factorization (§48) give, up to a factor regular and nonzero at $1$,
$$
 \left[\pi^{-s/4}\Gamma(s/4)\zeta(s/2)\right]^d
 \left[\frac{\zeta(s)\zeta(s-1)}{L(E,s)}\right]^2.               \tag{12}
$$
The terms removed in passing to the second boundary integral are entire (§45). For $c_\rho=\lim_{s\to1}L(E,s)/(s-1)^\rho\ne0$, (12) has pole order $2+2\rho$ and coefficient
$$
        \frac{\left[\pi^{-1/4}\Gamma(1/4)\zeta(1/2)\right]^d}
             {4 c_\rho^2}.
$$
Here $\zeta(1/2)\ne0$ by the alternating series and $\zeta(0)=-1/2$. In particular the full boundary has a nonzero principal part. At rank two the pole is of order six.

#### 4.1. Literal embedding and representative dependence

In the product specified in §9(b) only the $r+1$ horizontal curves remain. Embedding this subgroup by identity outside the selected factors freezes $\beta_V=1$. On its boundary one sums over the horizontal tuples with at least one zero. Up to a common constant the resulting kernel is
$$
  (Q-P)U_H+P T_H-Q S_H,\quad
              P=f_V(v),\qquad Q=a^{-1} f_V(v^\vee).             \tag{13}
$$
If the full-stage factors $d_A$ instead send a point restriction to zero, there is already no pole. Formula (13) also treats the nonvanishing intrinsic counting normalization.

At the good prime $5$ take the first vertical slot integral with positive valuation at the origin and a unit elsewhere, and the second slot a unit. Use the regular invariant differential at this fibre, so the reciprocal test there is the integral test. Then the primal test of $1$ is one and the reciprocal is zero. The other fibres can be chosen with nonzero primal test. Multiply the first slot by a principal function with a pole away from the origin. The primal test is now zero. The reciprocal remains zero by degree, since the ordinary norm of this slot is $1/5$. The quotient point is unchanged. Thus (13) does not even descend. If a different differential is used, one can equally take an unmodified good fibre with unit conductor. This argument uses a nonconstant function in the residue function field, not a rational point of finite order.

Even if one **chooses** vertical representatives independently of the horizontal variables as in a product of local sections, the restricted integral cannot supply the pole. Indeed on almost every such vertical representative horizontal integrability forces $P=Q$ by (13) and the mixed pair limit of §3.1. The vertical test in §40 is a constant times a characteristic function, so wherever the surviving weight is nonzero this forces $a=1$. The weight is independent of the horizontal variables. Its total mass must be finite by absolute integrability, since $T_H-S_H$ is nonzero on an open set of small horizontal arguments. We are left with a constant times
$$
 \int_{\prod x_i<1} (T_H-S_H)(x)
                 \left(\prod x_i\right)^{s/2}\prod_i d^\times x_i. \tag{14}
$$
On $\Re s>2$ this equals the first bracket in (12) to the power $d$, up to entire terms. In fact the integral of $T_H$ over the full orthant factors by the ordinary Gaussian Mellin formula. Its tail on $\prod x_i\ge1$ is entire by domination on each compact set by a larger real exponent $>2$. Inversion sends the $S_H$ integral to just such a tail with $s$ replaced by $2-s$. Consequently (14) is regular at $s=1$. The horizontal variable is $s/2$ in the boundary integral. Substituting $s$ would change the outer character.

#### 4.2. Allowing the other units does not repair the replacement

One may instead allow all vertical **units of the residue rings**, so that only the vanishing positions are required to be horizontal. This does give a quotient function. Now (13) holds with
$$
                      P=Z(v),\qquad Q=a^{-1} Z(v^\vee).
$$
At the same effective degree-one divisor of the good fibre the primal unit sum is positive and the reciprocal unit sum is zero by degree. Hence it is not integrable. On the horizontal direction $x_1=X,\ x_2=h/X$ with other arguments fixed the absolute value grows like a positive multiple of $X$. The class has a positive-measure cylinder, and $\int^\infty X\,dX/X=\infty$. Thus the alternative in which one sums all omitted units fails at the **next integration**, prior to Mellin transformation.

#### 4.3. No finite list of allowed vanishing slots suffices

There is a sharper conclusion when the boundary weight in (4) has support only on patterns with **at least one zero in a fixed finite list** of slots, and some good slot outside the list is required to stay nonzero. This includes arbitrary signed boundary weights for which **all** zeros must be among the designated sections and finitely many vertical components.

Choose the required nonzero slot of a good fibre and give it a sufficiently small norm. Its reciprocal test on nonzero functions vanishes by degree. The finite-stage difference is then purely primal, on every class obtained by varying the slots in the finite list. Thus (8) has $C=0$ there and $B$ is the limit of the negative primal coefficient of the empty horizontal zero pattern, by linear independence of the products $P_J$. Every such summand has a zero among the listed **vertical** slots. Apply $\Delta_m$ in just those slots. It kills the sum identically for every $m$. If the list has no vertical slots, the sum was already empty. Passing to the limit and using (10) shows $B=0$ there. There is such a class with $Z>0$, by using an effective divisor at the good slot and the same choices elsewhere as at the end of §3.3. Thus $c=0$ and the whole kernel vanishes.

This finite support qualification matters for general moving weights. For instance one could put the only zero at a new unramified good slot at each stage, take units everywhere else, and multiply the weight by minus the corresponding $p-1$ on top of $d_A$. This reproduces the original difference (5) in the limit, since $f_p(0)=1$ and the omitted unit sum contributes $p-1$ per slot. The escaping zero has no arithmetic content. The rigidity theorem still applies. Treating a limit of weights as the weight of the limiting kernel would give a false strengthening.

### 5. Scope and checks

On the example the leading polar term is nonzero, so any localization preserving it in the setting of §3 has $c=1$. Restriction to generators or any other finite collection of curves either fails to define the proposed integral or gives zero under the hypotheses of §4.3. Section 4.1 treats also the literal fixed-representative reading. If additional principal or compact factors from the later sketch restore convergence with the full leading term, the kernel must already agree with the unlocalized one pointwise. These conclusions rule out the proposed extraction of the central pole by inner boundary restriction. They give no contradiction to the predicted order or coefficient of the original integral. In particular they do not compute $c_\rho$ from a regulator.

The accompanying tests use exact horizontal face elimination and modular rank checks, Gaussian estimates on six slots, finite abelian group exchange with signed data, and vertical zero extraction over finite configurations. The degree-one test at 5 uses $\dim L(O)=\dim L(0)=1,\ \dim L(-O)=0$ on a genus-one curve. Tests of the leading divergent coefficients alone leave an extra direction for two slots. Keeping the constant coefficients at two distinct products removes it, as in §3.1. No numerical estimate serves as a proof of convergence or of a pole.

