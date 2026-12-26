# Non-self-dual GL(3) beyond the fourth moment in progressions

This is a proposed paper proof. The transfer used below is **potential** symmetric-power automorphy over CM fields followed by the Rankin–Selberg theory of pairs of cusps and, for one boundary weight, the recent weak adjoint theorem. The symmetric powers here are of a three-dimensional representation. We deal with a range of moments depending explicitly on the infinity type. In particular this gives sixth and higher moments for actual nonmonomial, non-essentially-self-dual cusps, with simultaneous Chebotarev restrictions and a positive level of distribution. We make no claim of a full Sato–Tate theorem for these cusps. Theorems (1) and (16) concern growing rational norm progressions and growing ray class moduli respectively.

## 1. Results

Let $F$ be an imaginary CM field. Let $\pi$ be a regular algebraic polarizable cuspidal representation of $\mathrm{GL}_3(\mathbb A_F)$ in the sense of [B] below. At a good finite place write $g_v$ for its **unitarized** Satake class in $\mathrm U(3)$ and $x_v=|\operatorname{tr} g_v|^2$. We use the real power of the norm making the central character unitary. Write $\Omega$ for that unitary central character. Use the arithmetic normalization of [B] for the compatible system $r$ before unitarization. Make the following exclusions and weight hypothesis.

* There is no cubic extension $L/F$, normal or not, and algebraic Hecke character of $L$ whose induced system agrees with $r$ at almost all good places. One sufficient local test is a nonzero monodromy operator at a single finite place.
* Write the three labeled Hodge–Tate numbers in increasing order as $A,A+h,A+h+l$ at each embedding. The positive gaps $h,l$ may depend on the embedding. Set
  $$
  m=\min_{\tau}\frac{h_\tau+l_\tau}{\gcd(h_\tau,l_\tau)}-1 .
  $$
  Assume $m\ge 3$. In particular the weights at no embedding are in arithmetic progression, so $\pi$ is not essentially self-dual.

Take any fixed finite Galois extension $D/F$ with $D$ CM, including $D=F$. Let $f$ be any complex class function on $G=\operatorname{Gal}(D/F)$. Use **arithmetic** Frobenius for the finite Galois condition and write $f_v=f(\mathrm{Frob}_v)$. For $q\ge1$ and $b\in(\mathbb Z/q)^\times$ put
$$
 \Gamma_q=\operatorname{Gal}(D F(\zeta_q)/F),\qquad
 \Delta_f(q,b)=\frac{1}{|\Gamma_q|}\sum_{\substack{\gamma\in\Gamma_q\\\gamma(\zeta_q)=\zeta_q^b}} f(\gamma|_D).
$$
This convention handles all intersections with cyclotomic extensions. Omit a fixed finite set of bad places, including places ramified in $D$. Any fixed enlargement is allowed.

Write $\chi_{a,b'}$ for the irreducible character of $\mathrm{SU}(3)$ with highest weight $a\varpi_1+b'\varpi_2$, using the standard and dual standard fundamental weights. For $a\equiv b'\pmod 3$ it gives a function on $\mathrm{PU}(3)$, evaluated by dividing $g$ by any cube root of its determinant. Define the space $\mathcal V_m$ by taking the complex span of those projective characters for which either

1. $0\le a,b'\le m$, or
2. up to interchanging labels, $a=m+1$ and $b'\in\{0,1\}$.

For $P\in\mathcal V_m$ let $\langle P\rangle$ be its Haar mean for probability measure on $\mathrm{PU}(3)$.

**Theorem A.** There is a $\theta>0$ depending on the fixed data, including the field $D$, such that for every $A_0>0$
$$
 \sum_{q\le X^\theta}\ \max_{(b,q)=1}\ \sup_{2\le Y\le X}
 \left|
 \sum_{\substack{Nv\le Y\\ Nv\equiv b\ (q)}}
 f_v P(g_v)\log Nv-Y\,\Delta_f(q,b)\langle P\rangle
 \right|\ll_{A_0} X(\log X)^{-A_0}.                                      \tag{1}
$$
The estimate for each $q\le(\log X)^B$ holds with any $B$ and any log saving. Constants can be ineffective. The finite set of fields needed for $\theta$ is specified in the proof.

**Corollary B.** In (1) take $P(g)=|\operatorname{tr} g|^{2j}$ for every $0\le j\le k$, where $k\ge3$ and
$$
                 \lfloor3k/2\rfloor-1\le m.                               \tag{2}
$$
Then
$$
 \langle P\rangle=c_j=\sum_{\lambda\vdash j,\ \ell(\lambda)\le3}(f^\lambda)^2,
$$
where $f^\lambda$ counts standard Young tableaux. The first constants from $j=0$ are $1,1,2,6,23,103,513$. The sixth absolute moment needs only $m\ge3$, the eighth $m\ge5$. For standard ideal coefficients $a_\pi$ in unitary normalization, away from the fixed omitted places,
$$
 \sum_{N\mathfrak a\le X}|a_\pi(\mathfrak a)|^{2j}
       \sim C_{\pi,j} X(\log X)^{c_j-1},\qquad C_{\pi,j}>0 .             \tag{3}
$$
Here $j\ge1$. We also give bounds on the support of the trace distribution inside each nonempty Chebotarev and fixed progression condition, and examples over every imaginary CM field.

### Scope

Regularity of the needed symmetric powers has an exact integer cutoff. For a *fixed* infinity type that cutoff is finite. Merely iterating the potential automorphy theorem does not bypass it. The means do not require a symmetric-cube lift over $F$, a general automorphic product theorem, an Artin holomorphy conjecture, GRH, or a Ramanujan hypothesis. No claim is made for arbitrary nonalgebraic Maass forms at order six. For the fourth moment in that setting see the separate note on triality and absolute separation.

## 2. Monodromy and simultaneous automorphy

The external inputs for this step are [B] Barnet-Lamb–Gee–Geraghty–Taylor, [arXiv:1010.2561v4](https://arxiv.org/pdf/1010.2561v4), Theorem 2.1.1, Lemma 2.2.2 and §5, and [P] Patrikis–Taylor, [arXiv:1307.1640v1](https://arxiv.org/pdf/1307.1640v1), Theorems 1.7 and 2.1 and the discussion preceding Theorem 1.7. Use the pure compatible system $r$ of [B], [P], with its totally odd polarization of multiplier $\mu$. At good places the roots have a common absolute value dictated by the weight. Dividing out this real size gives precisely $g_v$, by the determinant. In particular the unitarized representation is tempered at all good places.

**Connected monodromy at one prime.** Choose a single coefficient prime $\lambda$ for which $r_\lambda$ is irreducible by [P, Theorem 1.7]. Work over the algebraic closure. Its Zariski closure $J$ is reductive, since the unipotent radical fixes a nonzero subspace and that subspace is $J$-stable. The restriction to $J^\circ$ is semisimple with isotypic pieces permuted transitively and equal multiplicities. In dimension three the reducible possibilities are scalar action and three distinct permuted lines. Scalar action after a finite extension contradicts regularity of the restricted labeled weights. In the second case the inverse image of a line stabilizer is $G_L$ for a cubic extension $L/F$, and $r_\lambda$ is induced from the character on that line. This character is de Rham at all places over the residue characteristic and unramified outside a finite set. By one-dimensional class field theory it is the $\lambda$-adic realization of an algebraic Hecke character. Indeed it is locally algebraic on units at the places above the residue characteristic, and removing those algebraic powers on an open unit subgroup gives the usual algebraic infinity type, trivial on the corresponding finite-index subgroup of global units. The remaining extension to ideles involves only a finite ray class quotient and choices of roots of algebraic values. Equality of good Frobenius polynomials at the chosen coefficient embedding now contradicts the first exclusion. An induced character has zero logarithm of unipotent inertia at all places of different residue characteristic, as seen after passage to the normal closure. This proves the stated local test by [B] and compatibility, choosing the coefficient prime away from the test place.

If $J^\circ$ acts irreducibly then its connected center acts by scalars. The semisimple derived group acts irreducibly, and is either $\mathrm{SL}_3$ or of type $A_1$ in the symmetric square. Indeed there is only one acting simple factor by primality of three, and the only simple Lie algebras of dimension at most eight are $\mathfrak{sl}_2,\mathfrak{sl}_3$. In the $A_1$ case the restriction to a finite extension preserves a nondegenerate symmetric form up to a character. This character is de Rham, being a constituent of the tensor square. Equality of the labeled weights with their negatives translated by the character weight forces the middle weight to be the midpoint. This is excluded. Thus $(J^\circ)^{\rm der}=\mathrm{SL}_3$. Consequently every $\operatorname{Sym}^i r_\lambda$ is irreducible on **every** subgroup of finite index. We need this conclusion at just one prime.

**Weights.** Two distinct monomials of a common degree $i$ in the three weights give the same Hodge–Tate number precisely when the difference of the exponent vectors is a nonzero integral multiple of
$$
                (l,-h-l,h)/\gcd(h,l).
$$
The least possible degree is $(h+l)/\gcd(h,l)$, attained by the positive and negative parts of this vector. Thus each system $\operatorname{Sym}^i r$, $1\le i\le m$, is regular, pure and weakly compatible. Semisimplicity follows from reductivity at each prime. The polarization on the tensor power restricts nondegenerately to the symmetric summand by the self-adjoint averaging idempotent. Its conjugate pairing is symmetric. Take multiplier
$\mu^i\delta_{F/F^+}^{\,i-1}$, which has the required restriction and takes value $-1$ at every real complex conjugation. This checks total oddness also for even $i$.

**Fields and identifications.** Apply [P, Theorem 2.1] simultaneously to these systems restricted to $D$, with base field $F$ and trivial avoidance over $D$. In the notation of their theorem the pair $(F,F_0)$ there is our $(D,F)$, their finite list consists of our symmetric powers, and their $F^{\rm(avoid)}$ is $D$. They remain polarized since $D=D^+F$. It gives a finite CM $E\supset D$, Galois over $F$, on which they are automorphic. The decompositions allowed in that theorem are singletons by irreducibility at our chosen prime, also after any necessary coefficient extension. We may use a common chosen complex embedding of the coefficient field, by conjugation of regular algebraic cusps in the arithmetic normalization (Clozel’s Theorem 3.13, as used in [B, §5]). In this normalization conjugating the coefficient embedding also conjugates the algebraic polarization character. At good places the identity of the two dual systems with their algebraic Tate twist is preserved under conjugation, and strong multiplicity one gives the polarization of the conjugate cusp. The sign on $-1$ at infinity is rational and constant over the permuted embeddings. In particular the characters below are computed with one fixed complex embedding for the original system and all its symmetric powers.

For every soluble subgroup $H$ of $\operatorname{Gal}(E/F)$ put $K=E^H$. This is CM since it contains $F$ and lies in a CM field. By [B, Lemma 2.2.2] with its $(M,F)$ equal to $(E,K)$, applied at the chosen prime, with the preceding strong irreducibility and restricted polarization, there are cusps over $K$ giving these systems on restriction to $K$. Denote their unitarizations by $\Pi_i$ of degrees $d_i=\binom{i+2}{2}$. Put $\Pi_0=1$. At $w|v$ of relative degree $e$, away from a fixed finite set, their Satake classes are
$$
                  \operatorname{Sym}^i(g_v^e).                            \tag{4}
$$
Indeed the real normalization divides the arithmetic roots by their common modulus, even when $d_i$ is even. $\Omega_K=\Omega\circ N_{K/F}$ gives the determinant of $g_v^e$. The unitarized central characters are trivial on the positive scalars at infinity by algebraicity. There is no nontrivial finite-order self-twist of $\Pi_i$. Such a twist would give an isomorphism of the arithmetic Galois representations by Chebotarev, and the intertwiner would be scalar by Schur's lemma on the kernel of the character. This includes $i=0$.

Finally use [G] Gan–Shin–Takanashi, [arXiv:2612.41383v1](https://arxiv.org/pdf/2612.41383v1), Corollary 3.11 on $\Pi_1$ over $K$. It gives an isobaric sum $\mathcal A$ of unitary cusps of total degree eight with good parameter $\operatorname{Ad}(g_v^e)$ on the trace-zero endomorphisms. Each summand is tempered outside a fixed finite set since its roots are a submultiset of those eight unit roots. No cuspidality or classification of the summands is needed. This very recent preprint is an external input only for the character $(m+1,1)$ and its dual.

## 3. Characters as two-factor prime sums

Use $a,b$ temporarily for Dynkin labels. Write $h_i(g)=\operatorname{tr}\operatorname{Sym}^i g$, $h_{-1}=0$, and $z=\det g$. The Pieri rule gives
$$
 \chi_{a,b}(g)=z^{(b-a)/3}
       \big(h_a(g)\overline{h_b(g)}-h_{a-1}(g)\overline{h_{b-1}(g)}\big). \tag{5}
$$
Indeed on determinant one the first tensor product has the distinct constituents $(a-t,b-t)$ for $0\le t\le\min(a,b)$. Every term of (5) inside the square is thus a Rankin–Selberg prime coefficient over $K$, twisting the first factor by the indicated power of $\Omega_K$. When $a\ne b$ the ranks are unequal in each nonzero term. When $a=b\ge1$ both terms have equal ranks within the product, with opposite signs in (5). For $(0,0)$ just the trivial term remains.

There are two further identities, used only when the exponent of $z$ is integral.
$$
 \begin{aligned}
 z^{-(m+1)/3}h_m h_1
  &=\chi_{m+1,0}+\chi_{m-1,1},\\
 z^{-m/3}h_m\operatorname{tr}\operatorname{Ad}
  &=\chi_{m+1,1}+\chi_{m-1,2}+\chi_{m,0}+\chi_{m-2,1}.
 \end{aligned}                                                         \tag{6}
$$
For the second identity multiply $(m,0)$ successively by the standard and its dual and subtract $(m,0)$ once. In both lines all terms except the first on the right are inside the square. The first left side uses degrees $d_m,3$ and the second $d_m$ against each constituent degree of $\mathcal A$. Since $d_m\ge10$, no equality of degrees is possible. Conjugation gives the other two cases. This is the saving of one step in symmetric-power regularity at the edge of (2).

More precisely each prime sum over $K$ obtained this way is a linear combination of prime sums for
$$
                 L(s,(\Sigma\otimes\eta)\times\Sigma'),                  \tag{7}
$$
with $\Sigma,\Sigma'$ fixed unitary cusps, including possible characters and absorbing fixed determinant powers, and $\eta$ any varying finite character. The prime coefficient is the product of the two standard prime coefficients times $\eta(w)$. For each product the only possible pole on $\Re s=1$ is at 1, simple, and occurs exactly for a diagonal term and $\eta=1$. Indeed unequal degrees rule out any imaginary norm twist, and on the diagonal the central characters of a representation and itself twisted by $\eta|\det|^{it}$ force $t=0$ on positive scalars. Use the self-twist check of §2. Hence the signed pole count for a character is zero unless the character and $\eta$ are both trivial, in which case it is 1. We use the standard Rankin–Selberg pole, functional equation and finite order theorems of Jacquet–Piatetski-Shapiro–Shalika and subsequent standard analytic theory, also recalled in [T] below.

## 4. Artin weights and the small-conductor estimate

Inflate $f$ to $\operatorname{Gal}(E/F)$ and use Brauer induction to express it as a finite linear combination of $\operatorname{Ind}_H^{\operatorname{Gal}(E/F)}\xi$ for soluble $H$ and linear finite-order $\xi$. For example elementary subgroups in Brauer induction are soluble. Write $\xi_K$ for the finite Hecke character with values $\xi(\mathrm{Frob}_w)$ on unramified prime ideals, fixing the reciprocity convention accordingly. No Artin $L$-function continuation is needed.

Let $\psi$ be a Dirichlet character, extended by zero on nonunits, and $\psi_K$ its norm pullback. Outside a fixed finite set the prime sum with weight $f_v P(g_v)\psi(Nv)$ and logarithm is the corresponding linear combination of prime sums (7), with $\eta=\xi_K\psi_K$ and the factors in §§2–3, up to $O(\sqrt Y\log^2(2Y))$ for relative degrees bigger than one. Indeed the fixed cosets for an arithmetic Frobenius are precisely the degree-one primes over $v$ and the diagonal contributions to the induced trace are their values of $\xi$. At these primes (4) gives the original matrix. Higher relative degrees have $Nv\le\sqrt Y$ and all good coefficients are bounded. Primes over rational divisors of the modulus are always deleted on both sides, including where a norm pullback becomes unramified. We can enlarge the fixed bad set to remove whole rational primes and all discriminants of fields used.

The resulting pole coefficient is
$$
 \langle P\rangle\,\frac{1}{|\Gamma_q|}
       \sum_{\gamma\in\Gamma_q} f(\gamma|_D)\psi(\gamma|_{\mathbb Q(\zeta_q)}).  \tag{8}
$$
Here the cyclotomic component is viewed as a residue class. To see this, work on $\operatorname{Gal}(EF(\zeta_q)/F)$. Inflating an induction amounts to inducing from the full preimage of $H$. The mean after multiplication by the cyclotomic character is, by Frobenius reciprocity, 1 or 0 according as $\xi_K\psi_K$ is trivial or not. Pushing down to $\Gamma_q$ gives (8). There is no disjointness hypothesis.

We use [T] Thorner, [arXiv:2608.12257v1](https://arxiv.org/pdf/2608.12257v1), (3.3), Theorem 3.2 and the following remark on prime coefficients. Only the first member of the pair in (7) varies. Its analytic conductor is bounded by a fixed power of $2q$ since we twist by a character induced by the norm modulo $q$ and a fixed character. The archimedean types are fixed on each CM field. A constituent of $\mathcal A$ need not have trivial positive real central character. Both [T, (3.1)] and the prime-coefficient remark after Theorem 3.2 explicitly retain $t_\pi,t_{\pi'}$, the shifts in $\pi=\pi^*[it_\pi]$ and $\pi'=\pi'^*[it_{\pi'}]$. In our use of $\mathcal A$ the other degree is $d_m\ge10>8$ and hence the normalized pole indicator vanishes. Equivalently one can restore each fixed imaginary shift by partial summation, losing at most one logarithm. To apply [T], equality of the normalized product with its contragredient is case (1), the unequal case with both factors non-self-dual after normalization is case (2), and the remaining unequal case with exactly one self-dual factor is (3.3). When both normalized factors are self-dual the product equals its contragredient. Choose the small parameter in that theorem depending on $B$ and the desired saving. For every $A_0,B>0$, uniformly for $q\le(\log X)^B$ and $2\le Y\le X$, each prime sum equals $Y$ times its pole coefficient up to $O_{A_0,B}(X(\log X)^{-A_0})$. For $Y< X^{1/2}$ use the trivial bound on good primes. For fixed omitted places ramified values are harmless by the local unitary bounds, or use the log-derivative form with the deletion estimate below. For varying deleted primes outside the fixed set the good roots have modulus one. This proves the Siegel–Walfisz assertion by character orthogonality.

## 5. A level of distribution for the fixed Rankin–Selberg pieces

Here are details of the averaging argument. In a piece (7) absorb $\xi_K$ into the first fixed cusp. Let $n_1,n_2$ be the two degrees and put
$$
              d=[K:\mathbb Q] n_1 n_2.
$$
We prove the averaged assertion for this piece for any
$$
              0<\theta<\min(1/2,\,2/d).                                 \tag{9}
$$
Thus it suffices in (1) to take $\theta<2/([E:\mathbb Q]d_m^2)$, or use the maximum of the actual degrees $d$ in the proof. No effective bound on the potential automorphy extension is intended.

**The fixed bad factors.** Enlarge the rational set $S$ to include the ramified primes of $K$, of both representations and all the fixed bad primes. Group ideals by rational norm. For the incomplete fixed product let $\lambda(n)$ be the Dirichlet coefficients, $\nu$ their Dirichlet inverse, and $c(n)$ the coefficients of its negative logarithmic derivative. Then
$$
 |\lambda(n)|,|\nu(n)|\le \tau_d(n),\qquad |c(n)|\le d\Lambda(n),\qquad
 c=\nu*(\lambda\log).
$$
Here $\tau_d$ is the ordinary ordered divisor function. Indeed each factor in $p^{-fs}$ of residue degree $f$ splits into $f$ factors of modulus one in $p^{-s}$, and the total number at $p$ is at most $d$. We use the standard estimates $\sum_{n\le Z}\tau_a(n)^2\ll_a Z(\log(2Z))^{a^2-1}$, following for example from $\tau_a^2\le\tau_{a^2}$ prime by prime.

For primitive $\psi$ of conductor $r$, let $L_\psi(s)$ be the full twisted Rankin–Selberg product and $L_\psi^S(s)$ its deletion at $S$. Then
$$
                   L_\psi^S(s)=\sum_n\lambda(n)\psi(n)n^{-s}
                 \quad(\Re s>1).
$$
At $p\mid r$ outside $S$, local norm on units for an unramified extension is onto, so the twisted unramified tensor has no inertia invariants. At $p\in S$ the full local coefficients at $p^a$ are $O((1+a)^d p^{a\beta})$ uniformly in the twists for some fixed $\beta<1/2$, and the same is true of the dual. To check this stronger bound at the **fixed** primes, one factor is always a unitarized regular algebraic polarized cusp or a character, and is tempered everywhere. At finite places use purity and full local compatibility in [B, Theorem 2.1.1], choosing an auxiliary coefficient characteristic when necessary. At infinity use algebraicity and generic unitarity (the nontrivial Speh blocks in the unitary classification are nongeneric, cf. [B, Lemma 2.2.3]). For the other factor the generic unitary exponents lie strictly between $-1/2$ and $1/2$. Tensoring Weil–Deligne parameters and taking inertia invariants and monodromy kernels gives the asserted bound, including at places where twisting restores invariants. Equivalently, tensor products of tempered parameters are tempered and the only extra real shifts are those of the second factor. The same argument gives archimedean gamma shifts of real part $>-1/2$. Thus deleting the fixed factors costs a bounded multiplier on $\Re s=1/2$. On log derivatives their total contribution through $Y$ is $O((1+Y^{\max(0,\beta)})\log^2(2Y))$, adequate for §4. At good rational primes dividing an imprimitive modulus the cost of deleting prime powers through $2X$ is $O(\log(2q)\log(2X))$.

The arithmetic conductor $C_\psi$ including the field discriminant satisfies $C_\psi\ll r^d$. For a local Artin parameter with monodromy, twisting by a character of conductor exponent $a$ increases the conductor by at most its dimension times $a$. This follows from the ramification filtration formula including the tame codimension of inertia invariants in the monodromy kernel. For the pullback of a character at $p$ one can use $a\le e_w\,\mathrm{ord}_p r$, since principal units of depth $e_w\,\mathrm{ord}_p r$ have norms congruent to 1 modulo $p^{\mathrm{ord}_p r}$ for positive exponent. The assertion for exponent zero is immediate. The gamma factors do not vary, since $K$ is CM. For sufficiently large primitive conductor the full twisted product is entire. Indeed by §3 a pole would force a prescribed finite character on restriction to $G_K$. Any two such Dirichlet characters differ by one trivial on $G_K$, of which there are only finitely many (take the fixed normal closure of $K$). The same reasoning shows that in the imprimitive reduction below the pole coefficient depends only on the inducing primitive character.

### 5.1. A mean bound on the critical line

For $R$ sufficiently large and every $\epsilon>0$ we have
$$
 \sum_{R<r\le2R}\frac1{\varphi(r)}\sum_{\psi\bmod r}^{*}
 |L_\psi^S(1/2+it)|
 \ll_\epsilon R^\epsilon (R+R^{d/4})(3+|t|)^{C_d},                       \tag{10}
$$
where a star indicates primitive characters and $C_d$ can be any sufficiently large fixed constant depending on the degree. We give the argument to track the conductor exponent and allow ramification in $r$.

Write $T=3+|t|$, $N=(RT)^{d/2}$, $s=1/2+it$. Use the integral
$$
           \frac{1}{2\pi i}\int_{(2)} L_\psi(s+w) N^w e^{w^2}\frac{dw}{w}.
$$
Shift to $\Re w=-2$ and take the residue at zero. On the new line apply the functional equation [T, §4, (4.6)] to $L_\psi(s+w)$. The dual series at $1-s-w$ is multiplied by a root number, $C_\psi^{-it-w}$ and the ratio of the dual gamma factor at $1-s-w$ to the original one at $s+w$. Entirety, finite order and vertical strip bounds from the functional equation justify the shifts with Gaussian decay. On $\Re w=-u$, $u>0$, the gamma ratio is $O_u((T+|\Im w|)^{du})$ by Stirling and the strict shift bound above, with no poles on these lines or between them. Hence the dual multiplier including $N^w$ is $\ll_u N^u(1+|\Im w|)^{du}$.

Split either absolutely converging series on its initial line into dyadic blocks $M\le n<2M$. On each finite block move the line to $\Re w=u$ for the original piece, to $-u$ for the dual piece. The combined weight excluding the central factor $n^{-1/2}$ then costs $O_u((N/M)^u)$ after integrating the Gaussian, with the oscillations in $n$ kept inside the character sum. To see precisely the estimate on that sum, write $n=ab$ with $a$ supported on $S$ and $(b,\prod_{p\in S}p)=1$. The coefficients in $b$ are fixed up to $\psi(b)$ or its conjugate. For fixed $a$ the weighted mean of their sum over $b\asymp M/a$, including $b^{-1/2}$ and the phase and the bounded normalized power $(ab/M)^{-u}$, is
$$
              \ll (R+\sqrt{M/a})(\log(2M))^{O_d(1)}.
$$
Indeed use Cauchy–Schwarz and the multiplicative large sieve with weight $r/\varphi(r)$. The first Cauchy factor is $O(\sqrt R)$ in weight $1/\varphi(r)$ and the second receives $1/\sqrt R$ from switching to the large sieve weight. This is uniform in the phase $b^{i y}$. The sum of the suprema of the absolute local coefficients in $a$ times $a^{-1/2}$ converges by the fixed-prime bound. All other factors depending on $\psi$ are bounded outside the inner sum after taking absolute values. We obtain
$$
         \ll_u (N/M)^u(R+\sqrt M)(\log(2M))^{O_d(1)}
$$
per block. Choose $u$ arbitrarily small and positive for $M\le N$, and $u=2$ for $M>N$. Summation, slightly reducing the small exponent, gives (10) first for the full product and hence after deletion. This argument does not require the conductor to be the same throughout a dyadic interval.

### 5.2. Splitting the logarithmic derivative

Put $Q=X^\theta$, $\theta$ as in (9), and let $\Delta=X^{-\delta}$ with a small fixed $\delta>0$ to be chosen below. Use a decreasing smooth cutoff $W$ equal to 1 up to 1 and 0 past $1+\Delta$, with $j$-th derivatives $O_j(\Delta^{-j})$. Apply it as $W(n/Y)$, $2\le Y\le X$. The cost of smoothing the **original congruence sums** for $c(n)$, summed over $q\le Q$ with the maxima, is
$$
         \ll \log(2X)\sum_{q\le Q}(\Delta X/q+1)
         \ll \Delta X\log^2(2X)+Q\log(2X).                               \tag{11}
$$
This uses only $|c(n)|\le d\log(2X)$ in the short interval. We pay this error in each progression before the expansion in characters. For the smoothed main term use the integral $Y\int_0^\infty W(t)\,dt$ in place of $Y$. The analogous error is $O(\Delta X\log(2Q))$ since only a bounded number of primitive characters can contribute poles and $\sum_{q\le Q}1/\varphi(q)\ll\log(2Q)$.

Expand in Dirichlet characters, reduce to primitive conductors and apply the triangle inequality. For each primitive character of conductor $r$ its weight is at most
$$
               \sum_{r\mid q,\ q\le Q}\frac1{\varphi(q)}
                     \ll\frac{\log(2Q)}{\varphi(r)}.
$$
Imprimitive deletion costs $O(Q\log^2(2X))$ in total as above. Conductors $r\le(\log X)^B$ are disposed of by §4 with arbitrarily strong saving, using partial summation and the smoothed main term. Here one adds back powers of prime ideals to pass to $c(n)$, at cost $O(\sqrt X\log^2(2X))$ per character by the good-root bound. In the remaining dyadic ranges $R<r\le 2R$, truncated if necessary, we only have to bound
$$
 \sum_{r}\frac1{\varphi(r)}\sum_\psi^*
       \sup_{2\le Y\le X}\left|\sum_n c(n)\psi(n)W(n/Y)\right|.            \tag{12}
$$
Take $U=V=X^\eta$ with $\eta>0$ small. A subscript on an arithmetic function denotes restriction of its support. The following Vaughan identity is exact:
$$
 c=\nu_{\le U}*(\lambda\log)+c_{\le V}
       -\nu_{\le U}*\lambda*c_{\le V}
       +(\nu_{>U}*\lambda)*c_{>V}.                                      \tag{13}
$$
This follows by writing $\lambda\log=\lambda*c$ in the long part and using $\nu*\lambda=1_{\{1\}}$. The term $c_{\le V}$ costs $O(R V\log(2X))$.

For the first and third terms use Mellin inversion on the $\lambda$ variable alone. For a product $a$ of the short variables, the cutoff is $W(an/Y)$, possibly multiplied by $\log n$. Its Mellin transform on $\Re s=1/2$ and the transform with the logarithm are bounded by
$$
  \ll_J (Y/a)^{1/2}\log(2X)\Delta^{-J}(1+|t|)^{-J}.
$$
Indeed with $\Re s>0$, $J\ge1$ and $t=\Im s$,
$$
 (Y/a)^s\widehat W(s)
   =(Y/a)^s\frac{(-1)^J}{s(s+1)\cdots(s+J-1)}
                      \int_1^{1+\Delta} W^{(J)}(x)x^{s+J-1}\,dx .
$$
Here the integrations by parts start on $(0,\infty)$, so no boundary term arises at 1. Differentiate this last formula for the logarithm. On the line in question the logarithmic derivatives of the displayed denominator are bounded, $\log x$ in the integral is bounded, and $\log(Y/a)=O(\log(2X))$. Shift from absolute convergence to $1/2$ using entirety in these conductor ranges. Taking suprema by absolute integration and using (10) with $J>C_d+2$ shows that the two terms together cost at most
$$
  \ll_\epsilon X^{1/2+\eta+\epsilon}\Delta^{-J}
                         R^\epsilon (R+R^{d/4}).                          \tag{14}
$$
Here the sum of the absolute short coefficients divided by $\sqrt a$ is $\ll (UV)^{1/2}(\log(2X))^{O_d(1)}$. In (9) we have $\theta\max(1,d/4)<1/2$. Choose first $\epsilon,\eta$ and then $\delta$ sufficiently small that (14) and the short term are power saving.

For the last term in (13), split the two variables into dyadic intervals of lengths comparable to $M,N$ with $M,N\gg X^\eta$ and $MN\ll X$. The coefficients have squared sums $\ll M(\log(2X))^{O_d(1)}$ and $\ll N(\log(2X))^{O_d(1)}$, since $|\nu_{>U}*\lambda|\le\tau_{2d}$. Separate the variables by Mellin inversion on $\Re s=1/\log(2X)$. On this line the $L^1$ norm in the imaginary variable of the Mellin transform of $W$ is $O(\log(2X))$. Indeed integrating once gives $O(1/|s|)$, and twice gives $O(\Delta^{-1}/(|s||s+1|))$. This takes the maximum over $Y$ at logarithmic cost. Cauchy–Schwarz and the multiplicative large sieve for the two polynomials give, up to fixed powers of $\log(2X)$,
$$
 \frac{\sqrt{MN(M+R^2)(N+R^2)}}{R}
       \ll X/R+X^{1-\eta/2}+R\sqrt X .                                   \tag{15}
$$
With $R\gg(\log X)^B$, choose $B$ sufficiently large after the target saving. Equations (11)–(15), including dyadic summation and the imprimitive weights, give the required arbitrary log saving. Removing the prime ideal powers again costs $O(Q\sqrt X\log^2(2X))$ and the same bound suffices for the relative-degree errors of §4. Orthogonality on the cyclotomic coordinate of (8) gives exactly $\Delta_f(q,b)$, completing (1).

## 6. Consequences and attainable examples

**From characters to powers.** The tensor $(V\otimes V^\vee)^{\otimes j}$ of the standard three-space has trivial center and highest weight $(j,j)$. Subtracting nonnegative combinations of the two simple roots gives
$$
 a\equiv b\pmod3,\qquad 2a+b\le3j,\quad a+2b\le3j
$$
for every constituent. If (2) holds, the only possibilities outside the square, up to duality, have $a=m+1=\lfloor3k/2\rfloor$ and $b=0$ or 1, according to parity. Therefore the moment belongs to $\mathcal V_m$. Its constant is the dimension of the commutant on $V^{\otimes j}$. The scalar circle makes no difference to this commutant, so Schur–Weyl duality for $\mathrm U(3)$ gives exactly $c_j$.

For (3) group ideals by rational norm and let $b(n)$ be the resulting sum of the nonnegative weights over norm $n$. This is multiplicative with $b(p^a)\ll (a+1)^{C_{F,j}}$ from the good-root bound and fixed field degree. With $f=1,q=1$, (1) gives
$\sum_{p\le X} b(p)\log p=c_jX+O_A(X(\log X)^{-A})$ for all $A$, since higher residue degrees are negligible. Apply Wirsing's mean-value theorem for nonnegative multiplicative functions ($b(p^a)$ is uniformly $\ll (3/2)^a$). The constant is
$$
 \frac{1}{\Gamma(c_j)}\prod_p(1-1/p)^{c_j}
                      \left(1+\sum_{a\ge1}b(p^a)/p^a\right).
$$
The product converges in prime order to a positive number by partial summation of the prime estimate and absolute convergence for the higher powers.

**Conditional support and approximation.** Fix an indicator $f$ of any union of conjugacy classes, and fixed $q,b$ with $\Delta_f(q,b)>0$. Take relative densities among the resulting primes, counting primes up to norm $X$. By (1) and partial summation their limiting means on $\mathcal V_m$ are the Haar means. At order six the Rayleigh quotient for $x=|\operatorname{tr}|^2$ acting on linear polynomials in $x$ has Gram and multiplication forms
$$
              \begin{pmatrix}1&1\\1&2\end{pmatrix},
              \quad\begin{pmatrix}1&2\\2&6\end{pmatrix}.
$$
Its extreme values are $2\pm\sqrt2$. Testing $(x-u)|a+bx|^2$ on maximizing and minimizing vectors shows that for every $\epsilon>0$ the sets
$x_v>2+\sqrt2-\epsilon$ and $x_v<2-\sqrt2+\epsilon$ each have positive relative lower density. The test has strictly signed mean and is uniformly bounded.

There are also absolute constants $C,c>0$ such that for every $k$ in (2) and **every** conjugacy class in $\mathrm{PU}(3)$ the primes with class within $C/k$ of it have relative lower density at least $c k^{-8}$. Use the bi-invariant metric
$$
        d(g,h)=\sqrt{9-|\operatorname{tr}(gh^{-1})|^2}
            =2^{-1/2}\|\operatorname{Ad}(g)-\operatorname{Ad}(h)\|_{\rm HS}
$$
on the projective group, using the adjoint representation on the trace-zero matrices with its unitary metric. Distance to a class is the minimum over conjugates. Furthermore for every Lipschitz class function $\Phi$ the limsup of the absolute difference of its conditional prime average and its Haar mean is $\ll\mathrm{Lip}(\Phi)/k$.

Here are the details. Put $r=1+\lfloor(k-1)/6\rfloor$, $\cos t=2|\operatorname{tr} g|^2/9-1$ with $0\le t\le\pi$, and
$$
                 W_r(g)=\left(\frac{\sin(rt/2)}{r\sin(t/2)}\right)^{12}.
$$
Extend by continuity. This is a polynomial in $|\operatorname{tr}|^2$ of degree $6(r-1)\le k-1$, by the Fejér kernel identity. It is between zero and $\min(1,(\pi/(rt))^{12})$ and bounded below by a positive constant for $t\le1/r$. Since $d(g,1)=3\sin(t/2)$, balls $t\le u$ for small $u$ have Haar measure comparable to $u^8$ by smoothness of the faithful adjoint embedding of the eight-dimensional group. Dyadic summation gives
$$
         \int W_r\asymp r^{-8},\qquad \int d(g,1)^2 W_r(g)\,dg\ll r^{-10}.
$$
For large absolute $C_1$, $(C_1/r^2-d(g,1)^2)W_r(g)$ has mean $\gg r^{-10}$, is bounded above by $C_1/r^2$ and is nonpositive outside the ball of radius $\sqrt{C_1}/r$. Translate this test to the target element and average over conjugation. The result is still in $\mathcal V_m$, since for an irreducible character conjugacy averaging of $\chi(guhu^{-1})$ gives $\chi(g)\chi(h)/\chi(1)$. Its mean is unchanged and it is nonpositive off the specified neighborhood of the class. This proves the density assertion. Finally convolution of $\Phi$ with $W_r/\int W_r$ belongs to $\mathcal V_m$ by the same character computation, has the same Haar mean, and differs uniformly from $\Phi$ by $O(\mathrm{Lip}(\Phi)/r)$ by Cauchy–Schwarz. This proves the approximation assertion. In particular traces of modulus at least $3-O(k^{-2})$ occur with positive lower density, by taking the identity class.

**Examples over prescribed fields.** Fix $F$ and any desired $k$. Take integers $h,l\ge2$ with $(h+l)/\gcd(h,l)$ large enough for (2), for instance consecutive large integers. For the sharp sixth-moment case prescribe $(h,l)=(2,6)$ at every embedding up to reversal. The minimum in §1 is then $8/2-1=3$. At all real places of $F^+$ prescribe a regular algebraic coefficient for the quasi-split unitary group in three variables, so the infinitesimal character of its dual has successive gaps $h,l$ (up to order). This is possible since in decreasing coordinates the shifts by $\rho=(1,0,-1)$ add one to each successive gap. At the conjugate embedding the gaps reverse. This group has discrete series at infinity and its center is compact there, so the split-center hypothesis in [S] holds.

At two different finite places split in $F$, prescribe the orbits under unitary unramified twist of respectively a Steinberg representation and a supercuspidal representation of $\mathrm{GL}_3$. Include every finite place ramified in $F/F^+$ and every ramified place of the group in the prescribed finite set, using there any positive-measure relatively compact Plancherel-regular set, for instance a tempered Bernstein component. These are allowed sets by [S] Shin, [Automorphic Plancherel density theorem](https://math.berkeley.edu/~swshin/Plancherel.pdf), Example 5.6. Theorem **5.7** there, leaving an auxiliary finite place for the level, gives a cuspidal representation cohomological for the specified coefficient and with those local conditions. We do not use Theorem 5.13. The group is unramified outside that set and the auxiliary and infinite places. Since $h,l\ge2$, the highest weight after removing $\rho$ is regular. The cohomological representations here are discrete series by the regular-coefficient case of Vogan–Zuckerman, as used in [S, Lemma 2.7].

Apply Mok's quasi-split classification [arXiv:1206.0882v5](https://arxiv.org/pdf/1206.0882v5), §§2.4–2.5, Theorem 2.5.2 with the trivial base-change character. At a split place the packet is the singleton for the ordinary localized general linear parameter. A supercuspidal constituent there rules out any proper sum and any Arthur block of length greater than one, since either would give a subquotient of proper parabolic induction. Consequently the global parameter is a single conjugate-self-dual cuspidal representation of $\mathrm{GL}_3/F$. It is polarized in [B]'s convention with character $\chi=\delta_{F/F^+}$, whose pullback by the norm is trivial and whose value at every real $-1$ is $-1=(-1)^3$. The corresponding multiplier is $\epsilon_\lambda^{-2}\delta_{F/F^+}$ and is totally odd. At infinity local base change of the discrete series parameter restricts to the three integral weights of the infinitesimal character on $\mathbb C^\times$, giving regular algebraicity with the chosen gaps. At the other split place the lift is an unramified twist of Steinberg. Its nonzero monodromy rules out all cubic inductions by §2. Varying the prescribed Steinberg place outside any previously produced finite collection of ramification sets gives infinitely many distinct examples even up to Hecke twist, since a twist of a spherical parameter still has zero monodromy.

## 7. An extension of the splitting condition

**Corollary C.** Theorem A, Corollary B and the support estimates still hold with $D$ replaced throughout the statements by $DL$, where $L/F$ is any fixed finite Galois extension with nilpotent group. No CM or disjointness condition on $L$ is necessary. In particular one may simultaneously specify any fixed ray classes of ideals of $F$. In the bound for $\theta$ one can replace $[E:\mathbb Q]$ by $[EL:\mathbb Q]$.

**Proof.** Keep the same CM automorphy field $E$ and expand the inflated class function on $\operatorname{Gal}(EL/F)$ using inductions of linear characters from **cyclic** subgroups $H$. Complex coefficients suffice. Indeed any class function orthogonal to their span has zero restriction to every cyclic subgroup by Frobenius reciprocity. Put $K=(EL)^H$, $K_0=K\cap E$. The restriction of $H$ to $E$ is cyclic with fixed field $K_0$. Thus §2 gives all the $\Pi_i$ over $K_0$. Moreover
$$
 \operatorname{Gal}(EL/K_0)
   \hookrightarrow \operatorname{Gal}(E/K_0)\times\operatorname{Gal}(L/F)
$$
is nilpotent. Each subgroup in a finite nilpotent group is subnormal with a refinement of the chain to prime cyclic quotients, by the normalizer condition. It follows that $K/K_0$ is a tower of cyclic extensions of prime degree, even though it need not itself be normal.

Take successive cyclic base change of each $\Pi_i$ by Arthur–Clozel. At every step the base changes stay cuspidal. Indeed a failure at the next step would require a nontrivial cyclic self-twist at the current step. By equality of good parameters with the restrictions of the original symmetric-power systems this is excluded by the same Schur argument as in §2. One uses the common real normalization at each step, cancelling it before the Galois comparison. No Galois association theorem over $K$ is required. Full cyclic local base change preserves temperedness, and $K$ is totally imaginary. Apply [G] on $\Pi_1$ over $K$ itself. This supplies every input of §§3–5, since the archimedean twists from rational Dirichlet characters are trivial at complex places. The proof of (8) now uses $EL$ and $DL$ in place of $E$ and $D$. This proves the extension.

## 8. Dependencies and limits

* In the square of §1 only [B], [P], the usual automorphic analytic theory and [T] for log savings are needed. For the extra $(m+1,0)$ the ordinary Pieri product suffices. For $(m+1,1)$ the only additional transfer is [G, Corollary 3.11]. The proof of pure sixth moments at $m=3$ uses this last input. For $m\ge\lfloor3k/2\rfloor$ the entire $2k$-th moment lies in the square and avoids [G], including the sixth for $m\ge4$ and the eighth for $m\ge6$. The eighth already avoids [G] at $m=5$ by the $(m+1,0)$ identity. [G] and [T] are recent preprints. Statements depending on them use their theorems as written.
* The size of the modulus in (1) concerns progressions of the **rational norm**. The fixed splitting condition is independent of the growing modulus, and no assertion of a uniform exponent over fields or weights is made.
* The least degree of a weight collision in §2 is an exact obstruction to applying the regular potential automorphy theorem directly to the next symmetric power. It is no obstruction to the truth of functoriality. The proof produces neither arbitrary nonregular lifts nor a uniform higher-moment theorem for arbitrary unitary GL(3).

## 9. Growing ray class moduli

There is a second form of (1), with a level governed by **relative** degrees. For an integral modulus $\mathfrak q$ of $F$, put
$$
 h(\mathfrak q)=|\mathrm{Cl}_{\mathfrak q}(F)|,\qquad
 \phi_F(\mathfrak q)=|(\mathcal O_F/\mathfrak q)^\times|.
$$
There are no real places. Replace $F(\zeta_q)$ in the definition of $\Delta_f$ by the ray class field $F_{\mathfrak q}$ and the cyclotomic residue condition by restriction to the Artin element of a ray class $b$, with the arithmetic convention. Call the resulting number $\Delta_f(\mathfrak q,b)$. As before one may include the nilpotent extension of §7.

**Corollary D.** For every $A_0>0$,
$$
 \sum_{N\mathfrak q\le X^\theta}
 \frac{h(\mathfrak q)}{\phi_F(\mathfrak q)}
 \max_{b\in\mathrm{Cl}_{\mathfrak q}(F)}\ \sup_{2\le Y\le X}
 \left|\sum_{\substack{Nv\le Y\\[v]_{\mathfrak q}=b}}
      f_v P(g_v)\log Nv-Y\Delta_f(\mathfrak q,b)\langle P\rangle\right|
       \ll_{A_0} X(\log X)^{-A_0}.                                       \tag{16}
$$
Here $\theta$ may be any positive number less than $\min(1/2,2/\max d')$, with $d'=[K:F]n_1n_2$ for the pieces used. This includes the powers of Corollary B.

**Proof.** We give the changes to §§4–5, including a short-interval issue caused by units.

1. Use primitive ray characters of $F$ pulled back by $N_{K/F}$. Use the Artin map sending an unramified prime ideal to arithmetic Frobenius, so the summands in the orthogonality formula are $\overline{\psi(b)}\psi([v]_{\mathfrak q})$. At $w|v$ of relative degree one the pullback takes value $\psi([v]_{\mathfrak q})$, with the same Frobenius convention as $\xi_K$. The pole argument is identical on the ray class compositum. The possible primitive characters giving a pole for a fixed piece are still finite since any two differ by a character trivial on $G_K$. The small-conductor argument uses [T] with the same fixed second term. In the conductor bound at $w|\mathfrak p$ use $e(w/\mathfrak p)$ and sum the local residue degrees over $\mathfrak p$. This gives $C_\psi\ll(N\mathfrak r)^{d'}$ for conductor $\mathfrak r$. The gamma factors still have degree $d$ over $\mathbb Q$.
2. Group the coefficients by **ideal norm to $F$**. All convolution identities are now on ideals of $F$. The local splitting and good bounds are the same with $\tau_{d'}$ on ideals, and $|c(\mathfrak a)|\le d'\Lambda_F(\mathfrak a)$. The needed squared divisor sums follow by the local inequality used above and $\#\{\mathfrak a:N\mathfrak a\le X\}\ll_F X$. The bad factors are supported on a fixed finite set of primes of $F$ and have the same summability. In both large sieve applications use Huxley's number field large sieve, in the form of [J] Jiang–Lü–Thorner–Wang, [arXiv:2104.02711v2](https://arxiv.org/pdf/2104.02711v2), Lemma 6.1, with weights $N\mathfrak r/\phi_F(\mathfrak r)$ for primitive characters. The trivial weighted count in a dyadic interval of norms is $O_F(R)$ in weights $1/\phi_F(\mathfrak r)$ since $h/\phi_F\le h_F$. The character expansion in (16) gives exactly weight $1/\phi_F(\mathfrak q)$ before the primitive reduction. The reduction costs $O_F(\log(2Q))$ as before by $\sum_{N\mathfrak q\le Q}1/\phi_F(\mathfrak q)\ll_F\log(2Q)$, obtained by expanding $N\mathfrak q/\phi_F(\mathfrak q)$ as a divisor sum on squarefree divisors. Thus (10) uses $N=R^{d'/2}T^{d/2}$ and $R^{d'/4}$ instead of $R^{d/4}$. The contours are unchanged and (14) and (15) give the asserted range.
3. To justify the replacement for (11), let $s=[F:\mathbb Q]$ and $u(\mathfrak q)$ be the size of the unit image modulo $\mathfrak q$. The ray class exact sequence gives $h/\phi_F=h_F/u$. For an ordinary class of ideals choose one fixed integral ideal $\mathfrak b$ in the inverse class. An ideal $\mathfrak a$ in the given ray class gives $\mathfrak a\mathfrak b=(\alpha)$, with $\alpha\in\mathfrak b$. In the range $Y<N\mathfrak a\le(1+\Delta)Y$, choose a generator with all archimedean absolute values comparable to $Y^{1/s}$, by Dirichlet's unit theorem. Relative to any one reference generator $\alpha_0$ in the ray class, all these lie in at most $u(\mathfrak q)$ cosets of $\mathfrak q\mathfrak b$, represented by the unit multiples of $\alpha_0$. Indeed the principal ratio of the two ideals has a generator congruent to one locally at the modulus, and at each prime there the reference generator has exactly the valuation of $\mathfrak b$. No coprimality of $\mathfrak b$ and $\mathfrak q$ is necessary.

   In the Minkowski embedding distinct points of a coset are separated by $\gg_F (N\mathfrak q)^{1/s}$ by the norm bound on nonzero differences. Packing balls of a small fixed fraction of this radius gives, per coset,
   $$
        \ll_F \Delta Y/N\mathfrak q+
                (Y/N\mathfrak q)^{1-1/s}+1
   $$
   possible generators. Indeed for $Y\ll_F N\mathfrak q$ the whole box gives $O_F(1)$. Otherwise rescale by $Y^{1/s}$. In a fixed box bounded away from each coordinate zero the absolute norm has nonvanishing gradient, so the thickened shell has volume $\ll_F\Delta+(N\mathfrak q/Y)^{1/s}$ in rescaled coordinates. Divide by the ball volume. The explicit unit factor cancels the one in $h/\phi_F$. The total error replacing (11) is therefore
   $$
         \ll_F (\Delta X\log(2Q)+ X^{1-1/s}Q^{1/s}+ Q)\log(2X).
   $$
   This is power saving. All prime power and relative-degree errors are as in §5 because $h/\phi_F$ is bounded. This proves (16).

### External comparison

The target is finite projective Sato–Tate for a fixed non-self-dual rank-three system in prime progressions, including the first moment beyond the adjoint fourth moment. The symmetric-power method for rank two in Boxer–Calegari–Gee–Newton–Thorne [arXiv:2309.15880v3](https://arxiv.org/pdf/2309.15880v3), §7.2, Theorem 7.2.3, has no direct all-degree analogue for rank three because of the collision in §2. [P, Theorem 2.1] concerns potential automorphy of regular systems. The $A_2$ boundary identities, the joint splitting and the estimates for varying moduli are further steps. Our analytic argument adapts the Vaughan and large-sieve method in [J, Theorem 1.1 and §§3,6–7], which treats single self-dual standard cusps without quadratic self-twist and does not require Ramanujan. Humphries–Thorner [arXiv:2103.05634v2](https://arxiv.org/pdf/2103.05634v2), Theorem 2.5 and Remark 2.6, treat logarithmic coefficients of diagonal Rankin–Selberg products. Neither input by itself treats the projective characters, whose signed expressions involve unequal-degree pairs and the adjoint boundary. We impose stronger local conditions coming from purity to obtain (9) and (16). We do not claim a new general large sieve or the first positive level for diagonal Rankin–Selberg products.


For the fixed splitting aspect compare Wong's [Theorem 1.1](https://www-math.nsysu.edu.tw/~pjwong/stuff/CST.pdf) for pairs of Hilbert modular forms and Goel's [Corollary H](https://hexagonmath.org/pdf/2612.02881v1) on joint laws for elliptic curves with profinite Chebotarev data. For growing moduli, Wong's [Bombieri–Vinogradov theorems for modular forms and applications](https://www-math.nsysu.edu.tw/~pjwong/stuff/BVMF.pdf), Theorem 5, gives a general degree-dependent level for rational-prime sums under (i)–(iv). In particular (iii) requires that only the untwisted function can have a pole at 1 and (iv) requires a standard logarithmic zero-free region with a Siegel bound for possible real exceptions. In our setting nontrivial norm twists can give poles, handled by the intersection average (8). We use prime estimates for unequal-rank pairs with one input fixed, including the non-self-dual cases of [T], and obtain a ray level governed by relative degrees.

## 10. Reproducibility

The companion HigherMomentsCheck.py gives independent finite checks with integer arithmetic of the least weight collision, the two boundary identities, the moment constants by a separate three-row hook-length sum, and the character support up to $j=35$. It also tests sample local divisor inequalities. The latter follow in general by mapping pairs of weak compositions of $i$ into $d$ parts injectively to $d$-by-$d$ arrays of sum $i$, by taking the row and column sums as the prescribed compositions and filling greedily. No finite check is used as a proof of an infinite assertion.
