# The fifth symmetric power twisted by cusps of rank two and three

26 December 2026

## 1. A logarithmic region without exceptional zeros

Let $P$ be a unitary $\mathrm{GL}_2$ cusp over an arbitrary number field $F$, outside the dihedral, tetrahedral and octahedral cases. Put $w=\omega_P$ and write
$$
    X=\operatorname{Ad}P,\qquad H=w^{-1}\operatorname{Sym}^3P,\qquad
    C=w^{-2}\operatorname{Sym}^4P,\qquad V=w^{-2}\operatorname{Sym}^5P.
$$
The first three are unitary cusps. The last is a system of local parameters. Write $*$ for the known tensor transfers of degrees $2$ by $2$ and $2$ by $3$. Use $\mathcal C$ for analytic conductor including the discriminant, as in [TZ, (2.1)]. The letters $X,H,C$ will also denote the corresponding trace polynomials when the meaning is clear.

**Theorem 1.** Let $T$ be a unitary cusp of degree two or three. Suppose

* in degree two, $T$ is not a character twist of $P$,
* in degree three, $T$ is not a character twist of $X$.

Set $B=P*T$. There is an absolute effectively computable $c>0$ such that
$$
 L(s,C\times B),\qquad L(s,H\times T),\qquad L(s,V\times T)
 \tag{1}
$$
are holomorphic and nonvanishing for
$$
 \Re s\ \ge\ 1-\frac{c}{\log(\mathcal C(P)\mathcal C(T|\det|^{i\Im s}))}.
 \tag{2}
$$
The products may be taken with all local factors, including the archimedean factors. No possible real exceptional zero is allowed. The twists include non-essentially-self-dual $\mathrm{GL}_3$ cusps. There is no algebraicity assumption.

**Corollary 2.** The assertion for $L(s,V\times T)$ holds for **every** unitary cuspidal twist $T$ of degree two. For $T=P\chi$ use the sixth-power theorem in §4 below, since $V\otimes P\chi$ is the sum of the normalized sixth and fourth powers twisted by $w\chi$. Here $\chi$ has logarithmic conductor bounded by a constant times the sum of those for $T,P$, also after a norm twist of $T$, since $\chi$ occurs in $T\otimes P^\vee$.

**Corollary 3.** If $w$ is not a square in the group of unitary Hecke characters, $L(s,V\times T)$ is holomorphic and nonvanishing in (2) for **all** unitary cuspidal twists of ranks one through three. In general the only possible exclusions at height $t$ are
$$
     T|\det|^{it}=\psi\quad\hbox{or}\quad T|\det|^{it}=X\psi,
                  \qquad w\psi^2=1.
$$
The constants may be decreased uniformly. This is proved in §9.

Clebsch–Gordan gives the basic identity outside a finite set $S$:
$$
     L^S(s,V\times T)\ L^S(s,H\times T)=L^S(s,C\times B).
     \tag{3}
$$
This gives meromorphic continuation. The challenge is the possible exceptional zeros on either side, including zeros of the denominator which would give poles. Neither (2) nor its reflection settles holomorphy in the intervening strip. We do not prove the general fifth-power transfer.

**Comparison.** The principal reference is Thorner–Zhao [TZ]. Their Theorem 1.3(1b) treats a symmetric cube times an adjoint in the distinct case. In (2) of that theorem a symmetric-cube coincidence is excluded. Their Theorem 1.3(1c) concerns the fourth power times a binary cusp, and (3) treats a fourth power times a second power with exclusions. The numerators here have degrees 20 and 30 with a *tensor* cusp as the second argument. We use the real-zero method in a different way. Proximity of a zero forces the two traces to sum to zero in a limiting positive measure. Short polynomial relations then prohibit the support of that measure. At one step a further higher moment is apparently missing. Substituting the trace relation makes that moment a lower Rankin correlation, with only two possible values. We give separate contradictions for both. We do not assume a transfer in dimensions two by four or estimates for its conductor.

## 2. Inputs, components and normalizations

In addition to classical local Langlands and Rankin–Selberg theory we use the following results. The assertions about conductors are logarithmic, with absolute implied constants throughout.

* For a binary cusp $Q$ write $Y_Q=\operatorname{Ad}Q$, $D_Q=\omega_Q^{-2}\operatorname{Sym}^4Q$ and $H_Q=\omega_Q^{-1}\operatorname{Sym}^3Q$. We use Gelbart–Jacquet, Kim–Shahidi and Kim as in [TZ, Lemma 3.2], with conductor bounds as in [TZ, §2, Lemma 3.4]. At a good place if $y$ is the trace after scaling the determinant to one, the traces of $Y_Q,D_Q$ are
  $$
       Y=y^2-1,\qquad D=y^4-3y^2+1=Y^2-Y-1.
  $$
  These traces are real and $Y\ge-1$ even off the tempered locus, by unitarity. For $Q$ non-dihedral the possibilities for $D_Q$ are a cusp, $Y_Q+\mu+\bar\mu$ in the tetrahedral case ($\mu$ a cubic self-twist of $Y_Q$), or $Y_Q\eta+\nu$ in the octahedral case ($\eta$ quadratic nontrivial and $\nu$ a dihedral binary cusp). Sums of automorphic representations denote isobaric sums. In the tetrahedral case $H_Q=Q\mu+Q\bar\mu$.
* The tensor $B$ is cuspidal by Ramakrishnan and Kim–Shahidi with the Ramakrishnan–Wang criterion. In rank three this uses that $P$ is not dihedral and $T$ is not a twist of $X$. We use the usual conductor bound for this tensor, justified below. For a unitary cusp $T$ of degree three we use the isobaric adjoint lift of total degree eight [GST], with the compatibility of [Ta] at bad places.
* We use the standard zero-free region without exceptional zero for a self-dual cusp times a non-self-dual cusp, and for the standard functions of cusps of degrees two and three [TZ, Proposition 1.1]. In particular a logarithmic derivative of any of these standard functions, scaled as in §3, has limit zero. We use the same fact for non-real characters. We explain the small coincidences of self-twists below. One may equivalently invoke [TZ, Theorem 1.7] there.

For every Rankin product we use, at a finite place the real exponent on any local inverse root is bounded above by $1-\epsilon_0$ for some absolute $\epsilon_0>0$. Here we take a common small $\epsilon_0$ for finitely many bounded ranks, using the generic unitary bounds of Luo–Rudnick–Sarnak and their ramified versions as in [TZ, (2.2),(2.4)]. Likewise the real parts of the gamma shifts are at least $-1+\epsilon_0$. For $V\times T$ use $5(7/64)+(1/2-1/10)$ for rank three and $6(7/64)$ for rank two by Blomer–Brumley [BB] and the rank-three unitary bound. These numbers are strictly below one. All identities of good Euler products used to transfer zero orders on a real interval just left of one are therefore unaffected by adjoining the omitted factors. Throughout we may enlarge $S$ by the ramified places of the finite list in the proof, the dyadic places, and the archimedean places.

Here are details on the uniformity of the costs in the proof. Logarithmic conductors of twists, duals and fixed-rank Rankin products are bounded by the sum of those of the inputs up to an absolute factor, by [TZ, (2.8)]. A central character costs at most a constant times the same logarithm. The binary-by-binary tensor and binary-by-ternary tensor used here have the Rankin local parameters. Here we use Ramakrishnan, Theorem M and Kim–Shahidi, Theorem A, with local Langlands normalization. In particular $\log\mathcal C(B)\ll\log(\mathcal C(P)\mathcal C(T))$. The logarithmic cost of each constituent of an isobaric sum of unitary cusps is bounded by that of the sum.

We will encounter a self-dual ternary cusp $Y_Q$ of determinant one, given originally without $Q$. The existence of a non-dihedral $Q$ follows from adjoint descent [R]. We need bounds only for $Y_Q$ and $D_Q$ and their constituents, with no dependence on a choice of $Q$. Indeed
$$
      \mathbf 1+\operatorname{Ad}(Y_Q)
                   =\mathbf 1+Y_Q+D_Q
$$
by the good parameters and isobaric uniqueness. By [GST] and [Ta, Theorem B] the left side has the Rankin local parameters of $Y_Q\times Y_Q$ everywhere. Thus all needed logarithmic costs are $O(\log\mathcal C(Y_Q))$. The quadratic $\eta$ above is the central character of the displayed rank-three summand. This also controls the costs of $\eta$ and the cubic characters in the alternative decomposition. The proof of the sixth-power assertion in §4 will be phrased in precisely these conductor variables.

## 3. Positive limiting averages at a putative zero

We spell out the analytic device, including its effective meaning. It can be used on a sequence of fields of unbounded discriminant and degree. Absorb any imaginary part into $T$ from the beginning. All asserted real intervals have width a constant times $1/L$, with
$$
       L=\log(\mathcal C(P)\mathcal C(T)).
$$
Consider a bounded list of standard and Rankin functions of bounded degrees and log conductors $O(L)$. We use only lists in which the only possible pole of each function on the one-line is at one itself. For $\delta>0$ use the positive finite measure on good prime powers
$$
  {\cal E}_\delta f=\delta\sum_{v\notin S}\sum_{k\ge1}
         \frac{\log q_v}{q_v^{k(1+\delta)}} f(v,k),
 \tag{4}
$$
where $q_v=Nv$. At $(v,k)$ every trace is the trace of the **$k$th power** of its Satake matrix. Thus a product of traces is the trace of the tensor, and duality is complex conjugation. The set of deleted finite places has $\sum_{v\in S_f}\log q_v=O(L)$, by the conductor bounds. Their contribution to a scaled log derivative is $O(\delta L)$ by the fixed exponent gap. The absolute convergence of the trace sums for each $\delta>0$ follows by the nonnegative diagonal Rankin log series and Cauchy–Schwarz.

**Real-zero lemma.** Suppose the target Rankin function has a real zero $\beta<1$ with $(1-\beta)L\to0$. There are scales $\delta$ with $\delta L\to0$, $(1-\beta)/\delta\to0$, such that, along a subsequence, the following rules hold for the limit $E$ of the real parts of (4) on the specified traces.

1. On the trace of any function in the list the value is its pole order at one **minus a nonnegative integer**. The integer is positive for the target, and zero in a standard zero-free region without exceptional zero.
2. The total mass, using the Dedekind zeta function, is zero or one. For each unitary cusp in the list the mean square of its trace is at most one. With distinct cusps the real inner product of the two traces is at most zero, when the corresponding Rankin function has no displaced pole.
3. In particular, if a pair of distinct cusps has a real Rankin zero as above, taking the second trace contragredient, both squared norms tend to one and the mean square of their sum tends to zero. Every third cusp distinct from the two has real inner product zero with **each**, provided the two cross-products obey the pole condition. In fact their real inner products are nonpositive and sum to zero.

**Proof.** For any one of these functions $G$, with pole order $r$ at one and associated trace $a$, the real logarithmic derivative at $1+\delta$ satisfies
$$
 \Re {\cal E}_\delta a
       = r-\sum_\rho \Re\frac{\delta}{1+\delta-\rho}+O(\delta L).
 \tag{5}
$$
Use the zeros of the completed entire function with the poles at zero and one cleared when necessary. The formula follows by logarithmic differentiation of the order-one Hadamard product, using the functional equation with conjugation to cancel the real constant, and Stirling's bound for the gamma derivatives in this interval. The gamma shifts have the fixed gap above, and the log discriminant and archimedean sums are included in $O(L)$. This is the usual explicit formula behind [TZ, Lemma 2.3]. No zero lies to the right of one.

For $\delta_0=1/L$ (or a fixed small multiple) the sum over zeros in (5) is bounded by an absolute constant. Indeed (5) first bounds the positive diagonal moments from above, then Cauchy–Schwarz bounds the real parts for the other pairs from below. Hence the disk $|1-\rho|\le\delta_0$ contains only boundedly many zeros altogether. Outside the disk the contribution for $\delta\le\delta_0$ is $O(\delta/\delta_0)$ since $|1+\delta_0-\rho|\le2|1+\delta-\rho|$ there and the real parts of $1+\delta-\rho$ decrease with $\delta$.

For a prescribed small $\varepsilon>0$, take more candidate scales than the bound on the number of zeros, decreasing from $\varepsilon^2\delta_0$ by successive factors $\varepsilon^3$. One annulus
$$
       \varepsilon\delta\le |1-\rho|\le\delta/\varepsilon
$$
is empty for the full list. At this scale the terms from the inner disk are $1+O(\varepsilon)$ each and those from the rest of the original disk are $O(\varepsilon)$ each. The target zero is in every candidate inner disk if $(1-\beta)L$ is sufficiently small in terms of $\varepsilon$. Letting $\varepsilon$ decrease and fixing the finite list of multiplicities by extraction proves the first rule. The others follow by positivity, Cauchy–Schwarz and expansion of a square. When an isobaric expression occurs we use its individual factors. If a function has a real zero-free interval and a possible complex zero very close to the real axis, the use of rule 1 with integer zero requires a zero-free **region**. All such invocations below have that width also at nearby heights, or use the conjugate-pair observation in the next paragraph.

For a self-dual function the zeros in the inner disk off the real axis occur in conjugate pairs. In particular if the possible integer is at most one, a standard real zero-free interval already suffices. For non-real characters and other non-self-dual standard functions we use the usual full region. This proves the lemma.


**Use of limiting measures.** We pass to subsequences of the pushforwards of (4) on the real trace variables below, retaining the notation $E$. For a binary trace $x$ scaled to determinant one set
$$
 X=x^2-1,\qquad H=x^3-2x,\qquad C=x^4-3x^2+1.
$$
A bounded second moment of $C$ bounds the eighth moment of $x$. In the non-dihedral binary case we have the same bound for $y$, since $D_Q$ is a sum of at most three cusps. In the ternary case the variable will be $Y=Y_Q$, with bounded fourth moment since $Y^2=1+Y+D$. These facts give tightness of the finite measures. All monomials of weighted degree strictly less than one, using weight $1/8$ for $x,y$ and $1/4$ for $Y$, are uniformly integrable by Hölder. Their limits are the integrals against the limiting measure. In particular the square of $xy$ or $xY$ is uniformly integrable. Thus if its integral tends to one the limiting mass is nonzero and by the lemma is exactly one. If $C$ sums with $xy$ or $xY$ to zero in mean square, the squares of $C$ are uniformly integrable along that sequence too. This follows from $C^2\le 2(C+b)^2+2b^2$ for the other trace $b$ and the convergence of the first integral to zero. Hence in this case all $x$-moments through degree eight pass to the limit. We will use the equalities of polynomials obtained from a vanishing mean square **on the limiting measure**. We never multiply an error in mean square by an unbounded variable without a separate moment bound.

For clarity, the resulting contradiction arguments are effective. Here is one precise way to see this even without optimizing constants. Fix the finite list of moments used in any one of the cases below. Impose the rules (5) with error at most $e$, with a bounded integer count per function, taking count zero for known zero-free regions and at least one for the target. For a nonpositive off-diagonal term it is enough to impose the upper bound $e$. For an upper bound on a diagonal use $1+e$. Include total mass, the stated polynomial identities, all scalar inequalities actually used and the bounded eighth or fourth moments. The variables for any character of order dividing $m$ lie among the complex $m$th roots of unity, and arbitrary bounded phases can instead be placed on the unit circle. Conjugations are polynomial in real coordinates. Additional traces, if needed, can be included with their second-moment bounds and linear relations. We only need a fixed finite number of such coordinates.

This is a finite system of polynomial conditions on the moments of a positive measure on a semialgebraic set. We may test it using at most one plus the number of moments many atoms. Indeed the integral of an integrable finite-dimensional vector divided by the total mass is in the convex hull of its values. It lies in the closed convex hull by separation, and if on a relative supporting hyperplane almost all the values lie in that hyperplane, so reduce dimension until in the relative interior. Then use Carathéodory's theorem. Zero mass is immediate. The nonexistence of a sequence as $e\downarrow0$ proved below thus yields a terminating search over positive rational $e$ by real closed field decision, with the finitely many integral choices enumerated. It is enough here to use the polynomial conditions on $x,y$ or $x,Y$ and any finite-order characters explicitly used in the argument. Rule 3 also follows with error $O(\sqrt e)$ directly by Cauchy–Schwarz. Alternatively include these inequalities with a new variable bounding $\sqrt e$. The conductor and zero-count bounds in (5) are effective. The annulus selection therefore converts such an $e$ into an effective width in (2). There is no use of an ineffective lower bound for a real character $L$-value.

## 4. A sixth-power fact and two consequences

We need the following fact with a bound in terms of the *output* cusps. If $Y=Y_Q$ and $D=D_Q$ are both cuspidal, then $L(s,D\times Y)$ has no exceptional real zero with width $c/\log(\mathcal C(Y)\mathcal C(D))$. This is the untwisted step of the companion SixthZeros.md. We include the short proof.

At good places $D\otimes Y=D\oplus\bigwedge^2 D$ by Clebsch–Gordan. Hence with the dyadic and bad places omitted,
$$
 L^S(s,D\times Y)L^S(s,D,\operatorname{Sym}^2)=L^S(s,D)L^S(s,D\times D).
 \tag{6}
$$
By Takeda [Tk, Theorem 7.1] the second factor on the left is holomorphic at every real $0<\beta<1$. A zero of the first sufficiently near one forces a zero of $L(s,D)$ or of $L(s,D\times D)$. In the first case apply [TZ, Lemmas 2.2–2.3] to the self Rankin product of $D+Y+\mathbf1$. The pole order is three and there are at least four zeros by symmetry. In the second case use $D+Y$, obtaining at least three zeros against two. All omitted Rankin factors are harmless by §2. For complex zeros in the disk used in §3 observe that $D\times Y$ is self-dual, and two conjugate zeros close to one would already give four zeros in the self product of $D+Y$. Equivalently its negative inner product in rule 1 has absolute value at most one.

For the twisted statement used in Corollary 2, replace $Y$ by $Y\chi$ in (6), twisting the symmetric square and the standard factor and the second $D$ in the last factor also by $\chi$. If $Y\chi$ is non-self-dual use [TZ, Proposition 1.1(8)]. Otherwise $\chi^6=1$ by determinants. The two auxiliary sums are now $D+Y\bar\chi+\bar\chi$ and $D+Y\bar\chi+D\bar\chi$, keeping just one copy of $D$ when it repeats. The two degree-five entries cannot differ by a nontrivial imaginary norm twist as $\chi$ has finite order. The same counts apply and imaginary parts are absorbed in the character. Finally the desired product for $T=P\chi$ equals $L^S(s,C\times Xw\chi)/L^S(s,Xw\chi)$ away from the bad places. The denominator has the standard zero-free region. This proves Corollary 2 in the additional case.

**Self-twists.** We record a useful immediate test. If a real Rankin zero would force two cusp traces $a,b$ to have norm one and $a=-b$ by §3, then a nontrivial finite-order self-twist of one cusp must also be a self-twist of the other. Indeed if $b\eta=b$ on good parameters, the same is true in the limiting norm for $a$. The real inner product of $a$ with $a\eta$ then tends to one, impossible by rule 2 unless the cusps coincide. For the stated effective use, a self-twist has controlled conductor since it is detected by the corresponding twist of the diagonal Rankin product. More explicitly for a cusp $J\simeq J\eta$, the character $\eta$ is a subrepresentation of the local parameter of $J\times\widetilde J$ at each place by the local isomorphism. The conductor bound follows by additivity. In applying this argument to a product with a zero inside the disk one may also use it for a non-real zero whenever the count of rule 1 is positive. This proves exactly the self-twist exclusions needed here.

**The ternary trace cannot have square one.** Suppose $Y=Y_Q$ for a non-dihedral $Q$, with the moment bounds of §3. Assume that a self-dual cusp trace $a$ of odd degree three or five and a cusp trace $b$ of degree six have mean square one and $a+b$ tends to zero in mean square. Assume also that the squares of $a$ are uniformly integrable and total limiting mass is one. Then $Y^2=1$ almost everywhere in the limiting measure is impossible. We use $E Y=0$ by the standard degree-three result. The relation would give $D=-Y$ and $E YD=-1$ by the fourth-moment bound on $Y$.

* If $D_Q$ is cuspidal this contradicts the zero-free result from (6).
* In the tetrahedral case $E YD=E Y^2+2 E Y=1$ by the cubic self-twist.
* In the octahedral case $E YD=E \eta Y^2+E Y\nu=E\eta$. Indeed $E Y\nu=0$ by the self-twist test since $\nu$ has a quadratic self-twist and $Y_Q$ cannot. The traces here are real, since the rank-two summand is self-dual by uniqueness. Thus $E\eta=-1$, so $\eta=-1$ almost everywhere. Then $E\eta |a|^2=-1$ by uniform integrability. This is impossible by rule 3 applied to the additional cusp with trace $a\eta$, which is distinct by the odd degree of the cusp and has degree different from six. The character is of bounded cost by §2.

These arguments require only the fourth moment of $Y$ to be bounded, with no equality for that moment.

## 5. Reduction to real variables

Put $T$ in the normalization obtained after absorbing the imaginary part of $s$. In treating $L(s,C\times B)$ take $A=C$. For a zero of $L(s,H\times T)$ take $A=X$. In the second case at good places
$$
        L^S(s,X\times B)=L^S(s,H\times T)L^S(s,B)
        \tag{7}
$$
because $X\otimes P=H\oplus P$. Hence either putative real zero $\beta$ in (1) gives a real zero of $L(s,A\times B)$. Here $A$ is self-dual of odd degree, distinct in degree from $B$. If $B$ is not self-dual use [TZ, Proposition 1.1(8)]. Assume from now on it is self-dual.

**Degree two.** Write $Q=T$ and $u=\omega_Q$. The self-duality gives $B=B(wu)^{-1}$. Any nontrivial such self-twist has order dividing four and yields a quadratic self-twist, impossible by §4 for a near zero with $A$. The same test excludes dihedral $Q$. Thus $wu=1$. At each good prime power choose inverse square roots of the two determinants when scaling to determinant one, and let $x,y$ be the resulting real traces. Sign choices are simultaneous. In particular the trace of $B$ is $xy$, that of $H\times Q$ is $(x^3-2x)y$ and that of $H\times H_Q$ is $(x^3-2x)(y^3-2y)$. These have genuine automorphic Rankin interpretations with no global square root. Sign-invariant expressions alone will be used.

**Degree three.** We need cancellation for the tensor with the fixed $P$. We prove it in §8. Since
$$
             P*T=P*(w^{-1}\widetilde T),
$$
it yields $T=w^{-1}\widetilde T$. Write $d=\omega_T$, so $w^3 d^2=1$. With $\lambda=wd$ we have $w\lambda^2=1$ and $d\lambda^{-3}=1$. Replace $(P,T)$ by $(P\lambda,T/\lambda)$. This preserves all three products in (1), since $X,C$ are twist invariant and $H,V$ acquire the twist $\lambda$. All costs are controlled. Now the new $P$ has trivial central character and $T$ is self-dual of determinant one, hence $T=Y_Q$ for a non-dihedral $Q$. We write $x$ for the real trace of $P$ and $Y$ for that of $T$. The trace of $B$ is $xY$.

For the rest of the proof take a sequence of putative zeros with $(1-\beta)L\to0$ in either case and use the scales of §3. The functions used are just the standard and pairwise Rankin functions giving the finitely many moments explicitly used. All cusps in the ternary case are self-dual or have finite-order central character. In the binary case the only uncentered odd traces occur in pairs with opposite norm twists, as specified above, or are paired with their duals. More explicitly the determinants of $H$ and $H_Q$ are $w^2,w^{-2}$. In the tetrahedral case the summands $Q\mu^{\pm1}$ have the same norm part as $Q$. This checks the absence of displaced poles. For equal-rank products whose exact isomorphism varies, pass to a subsequence fixing the finitely many yes/no possibilities.


## 6. The smaller product

Write $z=y$ in the binary case and $z=Y$ in the ternary case. If the target is $L(s,H\times T)$, the trace of (7) gives
$$
                   X=-xz
$$
almost everywhere, by §3. The norm of $xz$ is one, so the total limiting mass is one. Also $E z^2\le 1$ by the diagonal Rankin bound on $T$, and $E H^2\le1$ by the diagonal bound on $H$ (in the binary normalization $H^2$ is the squared absolute value of its trace). The original zero of $L(s,H\times T)$ gives $E Hz\le-1$, hence $H=-z$. Now
$$
            C=xH-X=0,\qquad H^2=1+XC=1.
$$
Consequently $z^2=1$. In the ternary case this contradicts §4 with $a=X,b=xY$. In the binary case $Y=y^2-1$ is zero almost everywhere. Yet
$$
          E Y^2=E(1+Y+D)=1.
          \tag{8}
$$
Indeed $Y$ has zero mean by the standard result on degree three. When $D_Q$ is cuspidal its standard function has no exceptional zero by [TZ, Theorem 1.5], or by (5) of SixthZeros.md. In the noncuspidal cases its constituents are of degree two or three or non-real characters, so also have zero mean. The eighth moment bound on $y$ justifies (8) on the limiting measure. This proves the smaller-product assertion.

## 7. The larger product

Here the zero would imply
$$
                 C=-xz,\qquad E C^2=E(xz)^2=1.
                 \tag{9}
$$
As in §3 the mass is one and all $x$-moments through degree eight pass to the limiting measure. From the standard theorem for $X$ and rule 3 with $\mathbf1$ and $X$ we get
$$
        E X=E C=E CX=0.
$$
Thus
$$
        E x^2=1,\qquad E x^4=2,\qquad E x^6=5,\qquad E x^8=14.
        \tag{10}
$$
For example $CX=x^6-4x^4+4x^2-1$, and $C^2=x^8-6x^6+11x^4-6x^2+1$. Also $E X^2=E H^2=1$, the latter by $H^2=1+XC$. By rule 3, $E CY=0$ whenever $Y$ is the partner adjoint. These uses of rule 3 are legitimate also at degrees four and six of $B$, since the additional cusps so far have degrees one and three.

### 7.1. Binary twists

Use $h=y^3-2y$ and $Y=y^2-1$. First
$$
   E xy=0,\qquad E Hy=0,\qquad E xh=0.
$$
Indeed $xy=-C$, $Hy=(X-1)xy$, $xh=(Y-1)xy$. We have $E XHy=-1$, since $XH=xC+x$. Put $m=E Hh$. The moment for the following nonnegative square can now be calculated **without an octic transfer**:
$$
\begin{split}
     E(Hy+X)^2
       &= E(1+XC)(1+Y)+1-2\\
       &= E XCY\\
       &= -E (H+x)(h+y)=-m .
\end{split}                                                           \tag{11}
$$
This computation is entirely within the limiting measure. The particular mixed moment on the second line becomes integrable by substitution of (9) into it. Its replacement has degree six, and no uniform integrability of a potentially escaping eighth-degree mixed moment is presumed.

If $H_Q$ is cuspidal, $m$ is an integer by the real-zero lemma for $H\times H_Q$. It has absolute value at most one by Cauchy–Schwarz. If $Q$ is tetrahedral, the two Rankin terms for $H\times Q\mu$ and $H\times Q\bar\mu$ have conjugate traces at every good prime power and give equal real contributions. Thus $m$ is even. Its absolute value is at most $\sqrt2$, since $E h^2\le2$ by the two distinct cuspidal summands and rule 2. In either case
$$
                     m\in\{0,-1\}.
$$

If $m=0$, we have $Hy=-X$. From (9),
$$
       (X-1)C=X,\qquad C^2-x^2=(x^2-1)((X-1)C-X)=0 .
$$
Since $x=0$ is incompatible with (9), we obtain $y^2=1$, contradicting (8).

If $m=-1$, then $H_Q$ is cuspidal and $h=-H$ almost everywhere. Substitute $y=-C/x$ into $H+h=0$ and clear $x^3$. For $u=x^2$ this yields
$$
        (u^2-4u+1)(u^4-5u^3+9u^2-7u+1)=0 .
        \tag{12}
$$
There are just four real possibilities, one in each of
$$
 (180,181)/1000,\quad (267,268)/1000,\quad
 (2380,2381)/1000,\quad (3732,3733)/1000 .
$$
For the quadratic this follows by direct substitution. For the quartic its second derivative $12u^2-30u+18$ only changes sign at $1,3/2$. Its first derivative at $1$ is zero and at $3/2$ is negative. Consequently it is decreasing until its unique minimum beyond $3/2$ (with a stationary point at $1$), then increasing. Substitution at the indicated endpoints proves the claim.

Set
$$
       g(u)=\prod_{a\in\{181,268,2380,3732\}}(u-a/1000).
$$
On the four intervals its modulus is at most $4^3/1000$. But (10) gives
$$
                     E g(u)=2159990879/3125000000> 2/3 .
$$
This is the required contradiction.

### 7.2. Ternary twists

Here $P$ has trivial central character and $x,H$ themselves give traces of cusps. We first establish
$$
     E x=E H=E x^3=E x^5=E x^7=0.
     \tag{13}
$$
We have $E x=0$ by the standard result on degree two and $E Cx=E CH=0$ by rule 3, as the degrees are $2,4$ and $B$ now has degree six. The integer $E H$ is either $0$ or $-1$ by its norm and the real-zero lemma. If it is $-1$ then $H=-1$, so $C=-x-X$. Since $E Cx=0$, this gives $E xX=-1$, hence $x+X=0$ by (10), forcing $C=0$. This contradicts (9). Therefore $E H=0$, and expanding $E Cx=E CH=0$ successively gives (13).

We have $E xY=E HY=0$ by (9), $E C=E CX=0$ and $HY=(X-1)xY$. Also $E xY^2=-E CY=0$. Since $XH=xC+x$, we have $E XHY=-1$. A further application of (9) gives
$$
\begin{split}
       E (H+X)^2(Y+1)
          &= 2+2 E HX+ E H^2Y + E X^2Y +2E HXY\\
          &= E H^2Y = E XCY\\
          &=-E (H+x)Y^2=-E HD,
\end{split}                                                           \tag{14}
$$
where $E HX=0$ by (13), $X^2=1+X+C$ and $H^2=1+XC$. For the middle step $E XY=0$ is needed. Here is a check independent of any estimate for the unknown higher moments. We have $E Y=0$ and $E CY=0$. From (9) and $x^2=X+1$,
$$
       E XY=E x^2Y-EY=-E x C=0 .
$$
Thus only the standard function for $Y$ is needed. Integrability in (14) follows as before by substitution, or by Hölder using $E x^8$ and $E Y^4$ finite.

If $D_Q$ is cuspidal, $E HD$ is an integer of absolute value at most one by the real-zero lemma and the diagonal bounds. If $Q$ is tetrahedral, $E HY=0$ and the two conjugate terms of $E H(\mu+\bar\mu)$ are equal in real part and individually zero. For the latter one can use the non-self-dual standard result for $H\mu$ since $H$ has no nontrivial self-twist. Equivalently the sum is even and bounded by $\sqrt2$. If $Q$ is octahedral, use $D_Q=Y_Q\eta+\nu$. Then $E H\nu=0$ by the self-twist test since $\nu$ has a quadratic self-twist and $H$ has none. Furthermore
$$
        E HY\eta= -E C X\eta + E C\eta=0
$$
by rule 3 with $X\eta$ and $\eta$. It follows from (14) in all cases that $E HD$ is $0$ or $-1$.

If it is zero, $Y\ge-1$ shows that either $Y=-1$ or $H+X=0$ almost everywhere. But
$$
              C+x=(x-1)(H+X).
$$
In the latter case $C=-x$, so $Y=1$ by (9) and $x\ne0$. We have obtained $Y^2=1$ almost everywhere, excluded in §4 with $a=C,b=xY$.

If $E HD=-1$, the partner $D_Q$ is cuspidal, with $E D^2\le 1$, so $D=-H$ by Cauchy–Schwarz. Here the upper bound for the limiting integral follows also by lower semicontinuity if the fourth powers of $Y$ are not uniformly integrable. Substituting $Y=-C/x$ in $D+H=0$ gives
$$
  (x^2-x-1) f(x)=0,\qquad f(x)=x^6+x^5-4x^4-x^3+6x^2-1 .
  \tag{15}
$$
We have $f(x)>0$ for $x\ge1/2$. Indeed the ascending coefficients of $f(1+t)$ are $(2,4,4,13,16,7,1)$, and those of $64(1+t)^6 f((1/2+t)/(1+t))$ are $(11,186,776,1432,1344,640,128)$, covering both intervals by $t\ge0$. Hence on the real support specified by (15),
$$
             (1/2-x)(x^2-x-1)^2(5+3x)^2 \ge 0.
$$
Its mean, using just (10) and (13), is $-3$. This final contradiction proves the larger-product assertion and hence (1) by (3).


## 8. Cancellation in the ternary reduction

We include the short cancellation argument to specify exactly which fibre result is needed. Let $T,T'$ be unitary ternary cusps with
$$
                       P*T=P*T'
$$
cuspidal. We prove $T=T'$. This section uses a fixed representation and the usual Rankin pole limits as the real argument tends to one, **without** a uniform zero-free claim. For clarity write $M$ for (4) with $\delta\to0^+$ and a fixed omitted set. The trace pairing of two unitary isobaric sums, with the second trace conjugated, then tends to their multiplicity pairing. This follows by the pole and nonvanishing theorems at one and logarithmic differentiation. All local arguments are applied to powers as well.

Write $t,t'$ for the two ternary traces, $a=|t|^2,a'=|t'|^2$, $r=|t_P|^2=1+X$. These variables use the original, possibly unnormalized $P$. Equality of determinants says that $\xi=\omega_{T'}/\omega_T$ has square one. At a given good prime power let $z$ be the ratio of the two eigenvalues of $P$. In the signed difference $m$ of the two ternary root multisets, equality of the tensor multisets says
$$
                  m(b)+m(b/z)=0
$$
at every nonzero complex $b$. A nonzero difference therefore has an alternating orbit of even length at most six. Wherever the value of $\xi$ is $-1$ the order of $z$ is $2,4$ or $6$, so $r=2+z+z^{-1}$ is $0,2$ or $3$. Consequently
$$
               (1-\xi)\,r(r-2)(r-3)
                     =(1-\xi)(1-X-C+XC)=0.
$$
If $\xi$ is nontrivial the limiting mean here is one by the distinct degrees and cuspidality of $X,C$, a contradiction. The determinants agree.

Let $Z$ be the locus $r=0$. The traces $t,t'$ agree off $Z$. By [GST] write $a=1+t_{\operatorname{Ad} T}$ and similarly for $a'$. We have
$$
 M a=M ra=1,\qquad M r^2a=2+[C,\operatorname{Ad}T],
$$
where the bracket counts exact occurrences. Indeed the second norm is that of the cuspidal tensor and $r^2=2+3X+C$. If the bracket is zero,
$$
   \limsup_{\delta\to0^+}{\cal E}_\delta(1_Z a)
        \le M(1-r/2)^2a=1/2 .
$$
If the bracket is positive, at each point of $Z$ the roots of $C$ are $1,1,1,-1,-1$. Thus among the nine ternary ratios at least four equal one and at least two equal minus one. There is a repeated root and the triple is a common unitary scalar times $1,1,-1$, by the determinant. In particular $a=1$ there, and
$$
  \limsup_{\delta\to0^+}{\cal E}_\delta(1_Z a)
       \le M(1-X+C)^2/9=1/3.
$$
Both bounds apply in the same way to $a'$.

If $T\ne T'$ the limiting mean of $1_Z|t-t'|^2$ is two. By the parallelogram identity the mean of $1_Z|t+t'|^2$ tends to zero. On $Z$ the two binary eigenvalues are opposites, so the ternary triples have the same multisets of squares. Match them with signs. At any discrepancy of traces exactly two signs are negative, by determinant equality. The unchanged root has modulus one. Indeed, if a triple is non-tempered its unique largest and smallest roots are reciprocal conjugates by unitarity and must change by the same sign. Thus $|t+t'|=2$ at every discrepancy. The indicator of the discrepancy set has mean tending to zero. But the fourth moments of $t,t'$ are bounded, by the diagonal Rankin theorem on $1+\operatorname{Ad}T$ and $1+\operatorname{Ad}T'$. Cauchy–Schwarz forces the mean of $|t-t'|^2$ to tend to zero, a contradiction. This proves the cancellation used in §5.

## 9. Verification and remaining twists

FifthTwistsCheck.py checks the polynomial reductions, endpoint isolations, rational averages and the low-rank character identities symbolically. The analytic proof is independent of the script.

For orientation, the two families left over by Theorem 1 on the low-rank converse side have particularly short descriptions. At good parameters, for an arbitrary unitary character $\psi$,
$$
 \begin{split}
   L^S(s,V\psi)&= L^S(s,C\times P\psi)/L^S(s,H\psi),\\
   L^S(s,V\times X\psi)&=L^S(s,C\times H\psi)/L^S(s,P\psi).
 \end{split}                                                            \tag{16}
$$
The second identity follows by decomposing both sides into the normalized odd powers with weights $7,5,3$ after cancellation of the binary factor. To prove Corollary 3 absorb height into the twist. The cusps $P$ and $H$ have no nontrivial self-twist, by the exclusions on $P$ (every nontrivial self-twist of a degree-four cusp gives one of order two). Their duals are their twists by $w^{-1}$. Thus if $w\psi^2\ne1$, both $P\psi$ and $H\psi$ are non-self-dual. Apply [TZ, Proposition 1.1(8)] to the two numerators and the standard non-self-dual result to the denominators. The character in a twist $T=X\psi$ has controlled conductor since it occurs in $X^\vee\times T$, just as in Corollary 2. This proves the corollary. No assertion here excludes every exceptional zero or pole of (16) in the self-dual case. Even a positive solution of that last zero-free problem would leave the interior of the strip, growth conditions and local hypotheses of a global converse theorem to check.

### References

* [TZ] J. Thorner and S. Zhao, [*Landau–Siegel zeros of Rankin–Selberg L-functions*](https://arxiv.org/pdf/2601.04189v1), Proposition 1.1, Theorems 1.3, 1.5 and 1.7, §§2–3 and Remark 13.2. Their §3 records the binary lift inputs of Gelbart–Jacquet, Kim, and Kim–Shahidi.
* [Tk] S. Takeda, [*On a certain metaplectic Eisenstein series and the twisted symmetric square L-function*](https://arxiv.org/pdf/1506.04791), Theorem 7.1.
* [R] D. Ramakrishnan, *Modularity of the Rankin–Selberg L-series, and multiplicity one for SL(2)*, Theorem M and §4, and *An exercise concerning the selfdual cusp forms on GL(3)*, Theorem A.
* H. Kim and F. Shahidi, [*Functorial products for GL2 × GL3 and the symmetric cube for GL2*](https://arxiv.org/pdf/math/0409607), Theorems A and B. D. Ramakrishnan and S. Wang, [*A cuspidality criterion for the functorial product on GL(2) × GL(3), with a cohomological application*](https://arxiv.org/pdf/math/0310163), Theorem A.
* [BB] V. Blomer and F. Brumley, [*On the Ramanujan conjecture over number fields*](https://arxiv.org/pdf/1003.0559v4), Theorem 1.
* [GST] W. T. Gan, S. W. Shin and Y. Takanashi, [arXiv:2612.41383v1](https://arxiv.org/pdf/2612.41383v1), Theorem 3.8, Proposition 3.9 and Corollary 3.11. [Ta] Y. Takanashi, [arXiv:2612.41393v1](https://arxiv.org/pdf/2612.41393v1), Theorem B.
