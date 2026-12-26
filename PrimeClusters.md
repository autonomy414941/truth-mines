# Bounded clusters for complex GL(3) traces without Ramanujan

Proposed paper proof. We consider a fixed cusp as the prime varies, with no algebraicity or archimedean restriction. The problem with applying a prime-gap sieve directly to a moment is that the trace need not be bounded. A signed test with negative fourth-order term avoids this, provided one can control its distribution in variable progressions even after inserting divisor weights. The required mixed and fourth moments use recent triality results and a zero-density argument.

## 1. Statement

Let $F$ be **any** number field, $\pi$ a unitary cuspidal representation of $\mathrm{GL}_3(\mathbb A_F)$, and $a_\pi(v)$ its standard unramified prime coefficient in unitary normalization. Fix any narrow ray class $\mathcal C$ of $F$. Omit any fixed finite set of places containing the bad ones.

**Theorem 1.** Suppose $\pi$ is neither essentially self-dual nor automorphically induced from a Hecke character of a cubic extension (normal or not). Fix any $z\in\mathbb C$ with $|z|=1$, and $0\le t<1/2$. Then for every integer $m\ge1$ there is $H<\infty$ such that infinitely many intervals of length $H$ contain at least $m$ distinct **rational primes** $p$, each with a prime $v$ of $F$ satisfying
$$
 Nv=p,\qquad v\in\mathcal C,\qquad \Re(z a_\pi(v))>t.                       \tag{1}
$$
The set of such rational primes has positive lower density among the primes. We can simultaneously insist on
$$
                 |a_\pi(v)|< 8(1+4h)/(1-2t)
$$
where $h$ is the size of the narrow ray class group in question. The theorem also applies to a prescribed unitary Hecke rotation of the coefficients, by applying it to that twist of $\pi$. There is no tempering hypothesis, including at the primes being counted.

**Theorem 2.** Let $\pi,\tau$ be any two unitary cusps on $\mathrm{GL}_3/F$ that are not Hecke twists of each other. For $\rho=\pi,\tau$ let $H_\rho$ be the subgroup of characters of the prescribed narrow ray group which fix $\rho$ under twisting. Put
$$
     s(\mathcal C)=\sum_{\rho=\pi,\tau}
          |H_\rho|\,1_{\{\chi(\mathcal C)=1\ \forall\chi\in H_\rho\}} .
$$
If $s(\mathcal C)>0$, in the same conclusion about clusters and positive lower density one may prescribe
$$
 Nv=p,\qquad v\in\mathcal C,\qquad |a_\pi(v)-a_\tau(v)|>u                  \tag{2}
$$
for any $0\le u<\sqrt{s(\mathcal C)}$. In particular $s=2$ for the trivial modulus over $\mathbb Q$, or if both groups are trivial. There is no self-duality exclusion. If $s(\mathcal C)=0$, both traces vanish identically at good primes in the class, so no positive distance is possible.

Theorem 4 extends (1) to nilpotent splitting conditions. Theorem 5 gives a nonsolvable variant over nonreal icosahedral extensions at the four nonidentity classes with a smaller explicit threshold. The quantitative input below gives a Bombieri–Vinogradov theorem, with every level $\theta<1/98$ in narrow ray classes of the original field, for the **pure and mixed fourth moments** of any two such cusps, in growing narrow ray classes and separately in progressions of rational norms, including the exceptional diagonal terms. This part does not assume twist inequivalence. The main terms are specified in §4. The phase threshold in Theorem 1 arises from a cubic mixed moment. A second moment alone would give substantially less information about direction.

### External comparison

[Walji, Theorem 1.6(a)](https://arxiv.org/pdf/1812.11232) gives discrepancy density at least $1/28$ for distinct rank-three cusps under weak adjoint automorphy, now available from [GST]. Theorem 2 here treats a prescribed positive *distance*, the effect of the ray class, and bounded clusters. [Chiriac–Jorza, Theorem 3.4](https://arxiv.org/pdf/1802.05684) study signed linear combinations under their goodness hypotheses and §4 uses Ramanujan for distribution questions. Our directional statement gives the whole range $t<1/2$ with ray conditions and needs no pointwise Ramanujan bound.

Thorner, [arXiv:1401.6677](https://arxiv.org/abs/1401.6677), proves bounded gaps in Chebotarev sets. His [multidimensional equidistribution theorem](https://arxiv.org/abs/1509.04378) uses a large sieve for Hecke characters. [Chentouf–Cossaboom–Goldberg–Miller](https://arxiv.org/abs/2308.06632) give bounded gaps for joint Sato–Tate intervals for two twist-inequivalent holomorphic non-CM newforms with trivial nebentypus. These results do not supply a finite Galois condition expressing (1) or a bounded trace for nonalgebraic GL(3). On the analytic side, Jiang–Lü–Thorner–Wang [arXiv:2104.02711v2](https://arxiv.org/pdf/2104.02711v2), Theorem 1.1, concern standard coefficients of self-dual cusps without quadratic self-twist. [Humphries–Thorner](https://arxiv.org/pdf/2103.05634v2) prove a level for diagonal logarithmic coefficients in Theorem 2.5. We adapt their zero-density method, allowing unequal ranks, the full finite pole spectrum, arbitrary moduli and signed prime tests, using the newer small-conductor and prime-power estimates below. No priority for a positive level in the diagonal case or for the general sieve method is claimed.

## 2. A distribution lemma with two ranks

Let $K/B$ be a fixed extension of number fields, including equality. Write $N$ for absolute ideal norms and $N_{K/B}$ for ideal or idele norms to $B$. For integral $\mathfrak q$ of $B$, let $h_B(\mathfrak q)$ be the narrow ray class number and $\phi_B(\mathfrak q)=|(\mathcal O_B/\mathfrak q)^\times|$. For $B=\mathbb Q$ these are both $\varphi(q)$. Write $\tau_j$ for the $j$-fold divisor function on ideals. All $j$ below are fixed positive integers.

Let $\sigma,\sigma'$ be fixed unitary cusps over $K$ of ranks at most $M$, allowing rank one. Normalize first to have central characters trivial on the diagonally embedded positive reals. Let $\mathcal E$ be the set of primitive finite-order Hecke characters $\chi$ of $B$ for which
$$
                    \sigma\otimes (\chi\circ N_{K/B})\simeq (\sigma')^\vee.
$$
Their finite conductors are denoted $\mathfrak f_\chi$, with all real places allowed in the modulus. Define
$$
 C(\mathfrak q,b)=\frac{1}{h_B(\mathfrak q)}
        \sum_{\substack{\chi\in\mathcal E\\ \mathfrak f_\chi\mid\mathfrak q}}
                 \overline{\chi(b)}.                                      \tag{3}
$$
Finite characters are identified with their values on ideals. This is a finite sum with a bound independent of $\mathfrak q$. Indeed finite self-twists of a fixed cusp are finite in number. By central characters their orders divide its rank, and at an unramified finite place a ramified twist cannot preserve the unramified parameter. At a fixed bad place there are finitely many local characters of bounded order by the structure of local units, and bounded conductor globally gives finitely many finite characters. The kernel of norm pullback on finite characters is finite by class field theory, using the normal closure of $K/B$. The same proof gives bounded multiplicity of the twists in any family indexed by primitive $\chi$.

**Lemma 3.** For every $A>0$ and fixed $j$, if
$$
             0<\theta<\frac{2}{4+3M^2[K:B]},                     \tag{4}
$$
then
$$
 \sum_{N\mathfrak q\le X^\theta}
 \frac{h_B(\mathfrak q)\tau_j(\mathfrak q)}{\phi_B(\mathfrak q)}
 \max_{b\in\mathrm{Cl}^+_{\mathfrak q}(B)}\sup_{2\le Y\le X}
 \left|\sum_{\substack{Nw\le Y\\ [N_{K/B}w]_{\mathfrak q}=b}}
    a_\sigma(w)a_{\sigma'}(w)\log Nw - C(\mathfrak q,b)Y\right|
 \ll_{A,j} X(\log X)^{-A}.                                              \tag{5}
$$
Here $w$ runs over good prime ideals of $K$ and the implied constant may depend ineffectively on the fixed data. If the two cusps are twisted back by $|\det|^{it_1}$ and $|\det|^{it_2}$, replace $Y$ in the main term by $Y^{1-i(t_1+t_2)}/(1-i(t_1+t_2))$. In particular no normalization is required when there are no poles even up to imaginary twist, or when the shifts cancel. This last assertion follows by partial summation of the normalized estimate, allowing one extra logarithm and a bounded endpoint term times $|C(\mathfrak q,b)|$.

### Sources and exponents

* [PT] Pascadi–Thorner, [arXiv:2508.14888v3](https://arxiv.org/pdf/2508.14888v3), Theorem 1.3, second estimate. For a family $\mathcal S$ of distinct normalized twists of rank $n\le M$ with analytic conductor at most $Q$, and the other cusp fixed of rank $n'\le M$, the total number of zeros with $\beta\ge1-u$, $|\gamma|\le T$ is bounded by
  $$
        \ll_\epsilon \left(|\mathcal S|^4 Q^{2n+n'}
                     T^{[K:\mathbb Q] n(n+n')+4}\right)^{u/(1+2u)+\epsilon}.
  $$
  We absorb the factors involving the discriminant and fixed cusp in the constant and use only $0\le u\le1$, $T\ge1$. We do not use the conditional log-free version.

* [T] Thorner, [arXiv:2608.12257v1](https://arxiv.org/pdf/2608.12257v1), (3.3), Theorem 3.2 and the prime-coefficient remark, (4.5), Lemmas 4.2 and 4.7. In particular for fixed ranks $\le M$, with $\delta=1/(M^2+1)$, the exponents of local Rankin–Selberg roots are at most $1-2\delta$ and real parts of gamma shifts are at least $-1+2\delta$. For the sum over prime powers of exponent at least two we use the absolute bound $O_\epsilon(X^{1-\delta+\epsilon})$ from [T, Lemma 4.2] for the fixed pair, based on Jiang, [arXiv:2507.20653v2](https://arxiv.org/pdf/2507.20653v2), Theorem 8.1. Only fixed-pair bounds are needed away from the finite sets deleted below. These recent preprints are taken as external results in the indicated versions.

## 3. Proof of Lemma 3

Write $\chi_K=\chi\circ N_{K/B}$ and $L_\chi(s)=L_K(s,(\sigma\otimes\chi_K)\times\sigma')$. We first prove the estimate for decreasing smooth weights $W(Nw/Y)$, where $W$ is 1 up to 1, zero past $1+\Delta$, and has $i$-th derivative $O_i(\Delta^{-i})$, $\Delta=(\log X)^{-L}$ with arbitrary fixed $L>0$. Replace $Y$ in the main term by $Y\widehat W(1)$, for the Mellin transform $\widehat W$. We allow $1\le Y\le 2X$ in this step, with $X$ large. The smoothing may be chosen once for each $X$.

**Orthogonality.** The pole on the one-line for the normalized pair occurs simply at 1 exactly for $\chi\in\mathcal E$, by the Rankin–Selberg pole theorem. Imaginary shifts are excluded by the normalization. The ray class expansion thus gives (3), with the pole depending only on the primitive character inducing the twist. Imprimitive deletion of the primes dividing the modulus, or deletion of a fixed bad set, costs
$$
        O(X^{1-2\delta}\log^2(2X))
$$
per character for moduli of norm $\le X^\theta$, using the local bounds of [T] also when a twist restores invariants. The same bound works for prime powers there, since a modulus has $O(\log X)$ prime divisors and the sum of $\log Nw$ over powers of a given prime is $O(\log(2X))$. Outside the bad places and primes over the conductor the terms of exponent $\ge2$ of the negative log derivative are the fixed prime-power terms times a phase. Their absolute sum is $\ll X^{1-\delta+\epsilon}$ as above. All these errors are admissible even multiplied by $O_\epsilon(X^{\theta+\epsilon})$, since $h_B/\phi_B$ is bounded and (4) is strictly less than $\delta$.

The weight of each primitive character of conductor $\mathfrak r$ in the expansion, after absolute values, is at most
$$
 \sum_{\mathfrak r\mid\mathfrak q,\ N\mathfrak q\le X^\theta}
       \frac{\tau_j(\mathfrak q)}{\phi_B(\mathfrak q)}
       \ll_{B,j} \frac{\tau_j(\mathfrak r)}{\phi_B(\mathfrak r)}
                        (\log(2X))^{O_j(1)} .                            \tag{6}
$$
Use submultiplicativity of $\tau_j$, supermultiplicativity of $\phi_B$ and the Euler product majorant. The last polylogarithm follows by summing $\tau_j/\phi_B$ at prime powers and using the prime ideal harmonic bound. The weighted number of inducing primitive characters with $N\mathfrak r\le Z$ in weight $\tau_j(\mathfrak r)/\phi_B(\mathfrak r)$ is $O_{B,j}(Z(\log(2Z))^{O_j(1)})$.

**Small conductors.** If $N\mathfrak r\le(\log X)^D$, for any fixed $D$, apply [T, (3.3), Theorem 3.2] to the varying first cusp with the second fixed. Its analytic conductor is $\ll (N\mathfrak r)^{n[K:B]}$ for $n=\deg\sigma$. Indeed a unit in $1+\mathfrak p_w^{ef}$ for an extension of ramification index $e$ maps under the norm to $1+\mathfrak p_v^f$ for $f\ge1$, by the determinant of multiplication on the integral lattice. This includes wild ramification. Unramified characters remain unramified. Summing with residue degrees gives the norm exponent $[K:B]$. For a degree-$n$ Weil–Deligne parameter $(V,N)$ and local character of conductor $a>0$, its twisted Swan term increases by at most $n(a-1)$ by the upper ramification filtration. The remaining term is the codimension of $(\ker N)^I$ for the twisted action, at most $n$. Unramified twists cost nothing. Thus the local increase is at most $na$, including monodromy. The archimedean choices are finite. When the normalized product equals its contragredient use case (1). When unequal, use case (2) for two non-self-dual factors or (3.3) for exactly one. Two self-dual factors give equality. Thus, taking the small parameter in [T] sufficiently small, the error is $O_{D,A'}(X(\log X)^{-A'})$ per twist for every $A'$. One can use partial summation for the smooth weight, trivially estimating $Y<X^{1/3}$ by the local coefficient bounds and the count of ideals. Equation (6) absorbs the cost for any fixed $D$.

**Large conductors.** For $R<N\mathfrak r\le 2R$, $R\gg(\log X)^D$, no twisted product has a pole for $X$ large. The number of twists is $\ll_B R^2$, counting repetitions, and repetitions have bounded multiplicity. Put
$$
             \alpha=8+3M^2[K:B],\qquad u_0=2/(\alpha-4).
$$
By [PT, Theorem 1.3] and the trivial unit-strip zero count, for $T\ge1$, $0\le u\le1$, the total number of zeros with $\Re\rho\ge1-u$, $|\Im\rho|\le T$ over these twists is
$$
                    \ll_\epsilon R^{b(u)+\epsilon} T^{C},\qquad b(u)=\min\{2,\alpha u/(1+2u)\},           \tag{7}
$$
where $C$ is fixed depending on the fields and degrees. In the exponent of $R$ the 8 comes from the fourth power of the size of the family. The other term uses $n(2n+n')[K:B]\le3M^2[K:B]$. We reduced the source epsilon as necessary. The trivial exponent 2 comes from $O(R^2)$ characters and the logarithmic zero count on each unit height interval.

For clarity the smoothed explicit formula we need, for each conductor in this range, is
$$
 \left|\sum_{\mathfrak a}\Lambda_{\chi}(\mathfrak a)W(N\mathfrak a/Y)\right|
 \ll_J \Delta^{-J}
 \left(X^{1-\delta}\log(2X)
      +\sum_{\rho:\ \beta\ge1-3\delta/2}
                 \frac{X^\beta}{(1+|\gamma|)^J}\right),                  \tag{8}
$$
where $\Lambda_\chi$ denotes the coefficients of $-L_\chi'/L_\chi$, $\rho=\beta+i\gamma$ ranges over nontrivial zeros with multiplicity, and $J>C+3$ is fixed. Start Mellin inversion at 2. In the strip $1-3\delta/2\le\Re s\le2$ we have $|\widehat W(s)|\ll_J\Delta^{-J}(1+|\Im s|)^{-J}$ by integration by parts. The bottom real part is at least $1/4$, and there are no trivial zeros there by [T, (4.5)]. Shift to a vertical line of real part in $[1-3\delta/2,1-\delta]$. To justify the error, [T, Lemma 4.7] bounds the logarithmic derivative by a constant times $\log(2X(3+|\Im s|))$ plus the sum of $|s-\rho|^{-1}$ for nearby zeros. There are $O(\log(2X(3+|t|)))$ zeros at heights within 1 of $t$. After integration in both real and imaginary coordinates on each unit strip the local pole terms cost this same order, since $1/|s|$ is locally integrable in two dimensions. Pull $|Y^s|\le(2X)^{1-\delta}$ out before this averaging. Thus a vertical line exists with the asserted weighted integral bound, avoiding zeros and valid for every $Y$ in the supremum. One can take horizontal sides tending to infinity at heights avoiding zero ordinates by a sufficiently small multiple of $1/\log(2X(3+|t|))$, by the same zero count. Their integrals tend to zero. This proves (8) without a lower bound on the distance of every zero from a prescribed line.

We use the $R^{-1}$ from orthogonality when selecting the level, rather than requiring a bounded zero sum before that weight. By (4) we have $\theta<u_0$. The continuous function $b(u)-u/\theta$ has maximum strictly below 1 on $[0,1]$. Indeed for $\theta=u_0$ it is strictly increasing up to $u_0$, since the left derivative there is
$$
 \frac{\alpha}{(1+2u_0)^2}-1/u_0
                   =\frac{(\alpha-4)(\alpha-8)}{2\alpha}>0 ,
$$
and strictly decreasing thereafter, with maximum $2-1=1$. Taking $\theta$ smaller gives the strict assertion, including $u=0$. Take $\theta<\theta_1<u_0$ and $\xi>0$ with $b(u)-u/\theta_1\le1-\xi$. Since $R\le X^\theta$,
$$
 \log(2X)\int_0^1 R^{b(u)} X^{-u}\,du
    \le R^{1-\xi}\log(2X)\int_0^1 X^{-(1-\theta/\theta_1)u}\,du
    \ll_\theta R^{1-\xi}.
$$
Thus (7) by partial summation bounds the zero sum in (8) through height $T$ before its height weight by $O_\epsilon(XR^{1-\xi+\epsilon}T^C)$. Summation over dyadic heights converges. Since $\tau_j(\mathfrak r)/\phi_B(\mathfrak r)\ll_\epsilon R^{-1+\epsilon}$, (6)–(8) bound a dyadic range by
$$
       \ll (\log(2X))^{O_{j,J,L}(1)}
             \big( X R^{-\xi+2\epsilon}
                         + X^{1-\delta} R^{1+\epsilon}\big).
$$

Choose $\epsilon<\xi/4$ small by (4), then choose $D$ sufficiently large in terms of the target log saving and the fixed smoothing. This completes the smoothed estimate.

**Returning to sharp prime sums.** First use the argument for each diagonal $\sigma\times\sigma^\vee$, $\sigma'\times(\sigma')^\vee$. At good primes the coefficients are nonnegative. The cutoffs at $Y/(1+\Delta)$ and $Y$ sandwich the sharp sum. The discrepancy of the two main terms is $O(\Delta X/h_B(\mathfrak q))$ by (3). This proves the sharp diagonal estimates, since the total cost of this discrepancy is $O(\Delta X(\log(2X))^{O_j(1)})$. Take $L$ large for the desired saving before choosing $D$. For a mixed pair the difference from its smoothed sum is supported on $Y<Nw\le(1+\Delta)Y$. Use
$$
       2|a_\sigma(w)a_{\sigma'}(w)|
            \le |a_\sigma(w)|^2+|a_{\sigma'}(w)|^2
$$
and the just proved sharp diagonal estimates on that interval with $2X$ in place of $X$. The same discrepancy bound applies. This proves (5), with no eighth-moment input.

## 4. Triality and the mixed third and fourth prime moments

Use the following external theorems in the stated versions.

1. Gan–Shin–Takanashi [arXiv:2612.41383v1](https://arxiv.org/pdf/2612.41383v1), abbreviated [GST], Corollary 3.11, gives $B_\pi=\operatorname{Ad}(\pi)$ as an isobaric sum of unitary cusps of total degree 8, with the adjoint Satake class at almost all places. Thus with $D_\pi=1\boxplus B_\pi$ and $a=a_\pi(w)$,
   $$
             x=|a|^2=a_{D_\pi}(w).
   $$
   This uses unitarity, so the trace of the dual standard parameter is $\bar a$ even at a nontempered place.
2. Outside cyclic cubic induction the summands of $B_\pi$ are distinct and of orthogonal type, by Takanashi [arXiv:2612.41393v1](https://arxiv.org/pdf/2612.41393v1), Theorem 6.1. In the cyclic case use Gan [arXiv:2512.08307v3](https://arxiv.org/pdf/2512.08307v3), Theorem 8.2, to see that every summand still has central character trivial on positive scalars. Indeed the constituents other than finite characters are given by the inductions of ratios of conjugates of a Hecke character. Their determinants are trivial on positive scalars by the determinant of induction, since each ratio is, and the permutation sign is finite. In the invariant-ratio case each character descending such a ratio is itself trivial on positive scalars by surjectivity of the norm on that subgroup.
3. In Theorem 1 the degrees of $B_\pi$ are either 8 alone or $4+4$ by Gan, Theorem 10.1. To check the construction hypothesis in that theorem, [GST, proof of Corollary 3.11] restricts to an $\mathrm{SL}_3$ constituent, then Corollary 3.10 uses the triality lift of Theorem 3.8 followed by the standard transfer of Proposition 3.9. This is Gan's sequence (1.1). The proof of [GST, Corollary 3.11] removes all real shifts on the blocks. In particular this use of Gan's criterion does not assume a local discrete series place or his deferred Proposition 7.6. We require no full statement of local compatibility of the adjoint at bad places.

   There is also a way to check exactly which part of Gan's argument uses the intermediate group. A component of the triality space in [GST] can involve an inner form. For the orthogonal, distinct summands use Takanashi, Theorem 6.1, explicitly for the weak lift of [GST]. In Gan §10, p. 42, the deduction of orthogonal type is where the split-group assertion occurs. The absence of constituents of degrees one through three uses his Theorems 8.2, 8.4, 9.2 on the adjoint parameters. This leaves only degrees 8 or $4+4$. After this, (10.2) is a good-place representation identity. Comparing (10.3) with the two exterior-square Rankin products uses only Kim's transfer from degree four, and Lemma 10.4 concerns just two cusps of degree four. The remaining argument on pp. 44–45 uses cyclic base change of the degree-three and degree-four cusps, Theorem 8.4 over the quadratic extension, induction and the Asai identities to give the nontrivial common quadratic central character used in §8. No split intermediate group, discrete-series place or conditional stabilization result enters those steps. Thus the required conclusions survive directly with the stated [GST] and Takanashi inputs.

Let $K=F$ and use either $B=F$ or $B=\mathbb Q$. Write $[\Sigma,\Sigma']$ for the number of matching pairs of cuspidal constituents with multiplicity, using exact isomorphism. Then (5), with $M=8$, holds with prime coefficient
$$
                    |a_\pi(w)|^2|a_\tau(w)|^2
$$
for *any* unitary $\pi,\tau$ on $\mathrm{GL}_3/F$, including $\pi=\tau$, and with main term coefficient
$$
 \frac1{h_B(\mathfrak q)}
   \sum_{\chi\bmod\mathfrak q}\overline{\chi(b)}
                   [D_\pi\otimes\chi_F,D_\tau].                           \tag{9}
$$
Indeed apply Lemma 3 to the constituents of $D_\pi$ against the duals of the constituents of $D_\tau$. The second trace is real. By step 2 there are no imaginary shifts. Only characters induced from a fixed finite set can contribute. With $B=\mathbb Q$ the same conclusion with the corresponding pair count holds after twisting the first factor by any fixed finite character of $F$. Thus we can insert a fixed narrow ray class condition of $F$ simultaneously with the growing rational modulus. The argument handles $x$ itself by pairing with the trivial character.

In Theorem 1, let $y=\Re(za)$. For primes in a particular ray class $\mathcal C$ of $F$ we denote by $\mathbb E$ the conditional coefficient of the main term, so a sum with $\log Nw$ up to $Y$ has main term $(Y/h)\mathbb E$. We claim
$$
  \mathbb E1=1,\qquad \mathbb Ey=0,\quad \mathbb Ex=1,\quad
  \mathbb Ey^2=1/2,\quad\mathbb E(yx)=0,\quad
               0\le\mathbb Ex^2\le1+4h .                               \tag{10}
$$
All the underlying terms have the distribution (5) also in rational progressions with the fixed ray restriction. Indeed expand the restriction by its finite characters. For $y$ the factors have degrees 3 and 1, and for $yx$ the factors have degrees 3 and each of $1,4$ or $1,8$. Hence no term has a pole even up to imaginary twist. For $x$ only the trivial character contributes by the absence of degree one in $B_\pi$. The $a^2$ and $\bar a^2$ terms of $y^2$ have no pole by non-essential-self-duality, leaving $x/2$. For $x^2$ apply (9), counting at most four ordered pairs between the positive-degree adjoint blocks for each character, and the trivial block only once. This proves (10) with the full variable-modulus assertion, including the case of a nontrivial imaginary twist of the original cusp.

For Theorem 2 put $x'=|a_\tau|^2$. In any given narrow ray class the main coefficient of $|a_\pi-a_\tau|^2$ is the sum of the two main coefficients of $x,x'$ because the mixed pair has no pole even up to a Hecke twist. Each of these two coefficients is the sum of $\overline{\chi(\mathcal C)}$ over the group of self-twists among the ray characters, by (3). By finite character orthogonality their sum is exactly $s(\mathcal C)$, including the zero case. In that case for each cusp some self-twist has value different from 1 on the class and forces its trace to vanish. The fourth moment $\mathbb E(x^2+(x')^2)$, with $x'$ denoting the second squared modulus, is at most $162h$ by (9) since $D_\rho$ has at most nine constituents with multiplicity. These terms again satisfy (5) for rational progressions with the fixed ray restriction.

## 5. Signed tests

For Theorem 1 put
$$
 \varepsilon=\frac{1-2t}{2(1+4h)},\qquad
 P(a)=(y-t)|1+za|^2-\varepsilon x^2 .                                   \tag{11}
$$
Then (10) gives
$$
              \mathbb E P=1-2t-\varepsilon\mathbb Ex^2
                              \ge(1-2t)/2>0 .
$$
The test is nonpositive for $y\le t$. Writing $r=|a|$, for $r\ge1$ it is at most $4r^3-\varepsilon r^4$, and for $r\le1$ at most 4. Thus $P\le27\varepsilon^{-3}$ everywhere and positivity forces $r<4/\varepsilon$. This is a one-sided bound uniform even at nontempered primes. The cubic term $yx$ is what permits the threshold arbitrarily close to $1/2$.

For Theorem 2, in the allowed cases choose
$$
 \varepsilon'=\frac{s(\mathcal C)-u^2}{324h},\qquad
 P(a,a')=|a-a'|^2-u^2-\varepsilon'(x^2+(x')^2).
$$
Its mean is at least $(s(\mathcal C)-u^2)/2>0$ by §4. It is bounded above on the whole complex plane in each variable jointly, since $|a-a'|^2\le 2x+2x'$, and it is nonpositive if the distance is $\le u$.

In either case form the possibly signed sequence on rational integers
$$
 A(n)=\sum_{\substack{Nv=n\\v\in\mathcal C}}P(v)\log Nv .
$$
It is supported on prime powers, and there is a constant $U_0>0$ with $A(n)\le U_0\log n$ for $n\ge2$, since at most $[F:\mathbb Q]$ primes have a given norm. Positive values at rational primes imply the desired condition for some prime above them. Its ordinary main term is $\mu Y$, $\mu=\mathbb E P/h>0$. Since the total **positive** contribution on proper prime powers is $O(\sqrt Y\log^2(2Y))$, we already obtain positive lower prime density by the prime number theorem. Negative values on proper powers cause no problem for this lower bound.

By §4, for every fixed $j,A_0$ and some $0<\theta<1/2$ the sequence satisfies
$$
 \sum_{q\le X^\theta}\tau_j(q)\max_{(b,q)=1}\sup_{2\le Y\le X}
 \left|\sum_{\substack{n\le Y\\ n\equiv b\ (q)}} A(n)-M(q,b)Y\right|
      \ll_{A_0,j} X(\log X)^{-A_0}.                                      \tag{12}
$$
There is a **fixed** integer $B_0\ge1$ divisible by the conductors of all possible rational primitive pole characters in these expansions. For every multiple $q$ of $B_0$,
$$
  M(q,b)=\frac{\varphi(B_0)}{\varphi(q)}M(B_0,b\bmod B_0).
$$
Indeed (3) is a finite Fourier sum divided by $\varphi(q)$. No imaginary twist pole occurs in the tests of §4. Summing $M(B_0,b)$ over the units gives $\mu$ by orthogonality. These coefficients are real by (12), so fix a unit $b_0$ with $\kappa=\varphi(B_0)M(B_0,b_0)>0$.

## 6. A signed-weight prime cluster argument

We spell out the sieve comparison because (12) does not bound the negative part of $A$ pointwise and because of proper powers of rational primes. Use Maynard, [arXiv:1311.4600v3](https://arxiv.org/pdf/1311.4600v3), Propositions 4.1 and 4.3, with its weights $\lambda_{\mathbf d}$ and notation $I_k,J_k^{(i)}$. Fix a large $k$ and take the admissible tuple $h_i=i B_0\prod_{p\le k}p$, $1\le i\le k$. Set $W=\prod_{p\le\log\log\log N}p$ and $W'=\operatorname{lcm}(W,B_0)$. For $N$ sufficiently large they have the same prime factors, and $W'/W$ is fixed. Choose $\nu\bmod W'$ equal to $b_0$ modulo $B_0$ and avoiding $-h_i$ at every prime divisor of $W'$. This is possible by the tuple construction and admissibility. Take $R=N^{\theta/2-\eta}$ for fixed $0<\eta<\theta/2$. The weights of Maynard, Proposition 4.1, are supported on tuples with squarefree product $\le R$ coprime to $W$, and $\lambda_{\max}\ll(\log N)^{O_k(1)}$ by his (5.9). They are the same for $W'$.

Sum over $N\le n<2N$, $n\equiv\nu\bmod W'$, and put
$$
 w(n)=\left(\sum_{d_j\mid n+h_j\ (\forall j)}\lambda_{\mathbf d}\right)^2,\qquad
 w_i(n)=\left(\sum_{\substack{d_j\mid n+h_j\ (\forall j)\\ d_i=1}}
                         \lambda_{\mathbf d}\right)^2 .
$$
Both are $\ll_{\epsilon,k}N^\epsilon$ by the divisor bound. They agree if $n+h_i$ is prime. Write $S_1=\sum_n w(n)$ and $S_2=\sum_{i,n}1_{\mathbb P}(n+h_i)w_i(n)$. We have
$$
     S_1\sim \frac{\varphi(W)^k N(\log R)^k}{W^k W'} I_k,\qquad
     \frac{S_2}{S_1}\sim \frac{\log R}{\log N}\frac{\sum_i J_k^{(i)}}{I_k}. \tag{13}
$$
Here choose a smooth function as in Maynard with all displayed integrals positive. We justify the change $W\mapsto W'$ and the weighted evaluation together.

Expand the square in $w_i$. For a pair $\mathbf d,\mathbf e$, put $r_j=[d_j,e_j]$ (least common multiple). Unless the $r_j$ are pairwise coprime the system of congruences is incompatible, since all prime factors of the fixed nonzero differences of shifts divide $W$ for large $N$. For compatible tuples, $r_i=1$ and $n+h_i$ is constrained to a single **unit** class modulo $q=W'\prod_j r_j$, reducing to $b_0$ modulo $B_0$. This uses again that primes of the differences divide $W$. We have $W'=(\log\log N)^{O(1)}\ll N^\eta$, so $q\le W'R^2\le(3N)^\theta$. The number of pairs giving this $q$ is at most $\tau_{3k}(q)$, since outside $W$ each prime chooses one index and one of three nonempty inclusion patterns. Thus (12) for $X=3N$, with an arbitrarily large log saving, evaluates $\sum_n A(n+h_i)w_i(n)$ by the expanded main terms $\kappa N/\varphi(q)$, with total error $O_{A_1}(N(\log N)^{-A_1})$ for any fixed $A_1$. Endpoint conventions can use $N$ integral and the two integer endpoints shifted by one.

The identical expansion for $\log(n+h_i)1_{\mathbb P}(n+h_i)$ gives $N/\varphi(q)$ instead, with the same error by Lemma 3 for two trivial characters over $\mathbb Q$. With $W$ and the projection of $\nu$ in place of $W',\nu$, the prime main terms are larger by $\varphi(W')/\varphi(W)=W'/W$. For $S_1$ expansion gives the same scaling by counting integers with modulus $W'\prod_j r_j$, with total rounding error $\ll R^2(\log N)^{O_k(1)}$ from the number of tuples and the coefficient bound. This proves (13) by Maynard's ordinary prime and integer estimates, since $\log(n+h_i)=(1+o(1))\log N$ on this interval and the ordinary prime weights are nonnegative. In particular $S_1\gg N(\log N)^{k-1}$ since $W'$ and $(W/\varphi(W))^k$ together cost $o(\log N)$. This makes a proper-power error $O_{\epsilon,k}(N^{1/2+\epsilon}\log^2(3N))$ negligible. The same comparison proves
$$
       \sum_{i,n} A(n+h_i)w_i(n)=(\kappa+o(1))(\log N) S_2 .              \tag{14}
$$

By Maynard, Proposition 4.3, $\sum_i J_k^{(i)}/I_k$ can be made arbitrarily large. Smooth functions suffice by $L^2$ approximation on the simplex, since each integration in one coordinate is bounded to $L^2$ of the remaining variables. Choose $k$ and the function so the limiting ratio in (13) times $\kappa$ is greater than $m U_0$. If every $n$ in the given range and progression had fewer than $m$ successful prime shifts then its prime contribution in (14) would be at most $(m-1)U_0\log(3N) w(n)$. Here equality of $w_i$ with $w$ is used only at prime shifts. All other terms together contribute at most $O_{\epsilon,k}(N^{1/2+\epsilon}\log^2(3N))$ from above, by counting the proper powers and using the **upper** bound on $A$ and the nonnegative $w_i$. This contradicts (13)–(14) for large $N$. The shifts are fixed, so $H=h_k-h_1$ suffices. The use of $d_i=1$ before expanding is essential to this comparison in the presence of higher residue degrees.

## 7. Nonabelian splitting conditions

**Theorem 4.** In Theorem 1, one may simultaneously prescribe any nonempty union of conjugacy classes in a fixed finite nilpotent Galois extension $L/F$, provided the condition is compatible with the prescribed ray class. Equivalently specify a nonempty union of conjugacy classes $\mathcal D$ of the compositum with the narrow ray class field. Write $\delta_0$ for its group density. The bound on the modulus of the trace in Theorem 1 can then be replaced by $24/(\delta_0(1-2t))$. No disjointness, algebraicity or restriction at infinity is needed.

**Proof.** Replace $L$ by the compositum, which still has nilpotent Galois group $G$ since it embeds in the direct product. We first show that $\pi_L$ is cuspidal. We use cyclic base change and its cuspidality criterion (Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Chapter III, §§4–5). At a step of prime degree $\ell$, a cuspidal block either remains cuspidal or splits into $\ell$ conjugate cusps of equal degree, the latter case requiring a nontrivial self-twist by a character of the extension. Successive base changes of an isobaric sum are taken on its summands. Any two towers giving the same final field give equal isobaric base changes by agreement at almost all primes and strong multiplicity one.

Write $G=G_3\times G_{3'}$ for the direct product of its Sylow 3-subgroup and its other Sylow subgroups. First pass to $L^{G_{3'}}$ along cyclic cubic steps. The blocks of $B_\pi$ start with degrees 4 or 8. They cannot split at these steps. At almost all primes of the intermediate field the trace of $1\boxplus\mathrm{BC}(B_\pi)$ is the squared modulus of the trace of the base change of $\pi$, by powering the original Satake parameters. At the level of parameters this is the identity of the corresponding endomorphism spaces. The pole at 1 of the Rankin–Selberg product of the latter base change with its dual therefore has order one, since the former isobaric sum contains just one trivial character. Equivalently apply [T] to both prime sums and compare their linear main terms. This forces cuspidality: the order for an isobaric sum of unitary cusps is its sum of squared multiplicities. There are no unaccounted imaginary shifts in this comparison. All blocks originating in $B_\pi$ have central character trivial on positive scalars, and any split blocks in a base change have identical central exponents on this subgroup by conjugacy, so inherit the exponent of the parent. In the rest of the tower every step has degree prime to three, so the rank-three cusp cannot split. This proves the assertion for $L$.

For each cyclic subgroup $H\subset G$, let $K=L^H$. Since every subgroup of a finite nilpotent group is subnormal, $K/F$ is a tower of cyclic prime-degree extensions and $L/K$ is cyclic. The base change $\pi_K$ must be cuspidal since further base change to $L$ is. It has no self-twist by a nontrivial character of $H$, since this would already split it over the cyclic extension cut out by that character. All blocks of $\mathrm{BC}_{K/F}(B_\pi)$ have degrees powers of two, by the same splitting rule. This is the weak adjoint lift of $\pi_K$ by its good parameters. Hence $\pi_K$ is not essentially self-dual. Indeed every essentially self-dual rank-three cusp is a twist of a self-dual one (use the determinant to take a square root of the multiplier). A self-dual rank-three cusp $\rho$ has quadratic or trivial central character $\omega_\rho$. Twist once more by $\omega_\rho$ to make the central character trivial. Now $\rho\otimes\omega_\rho$ is an adjoint of a non-dihedral rank-two cusp by [Ramakrishnan, Theorem A](https://math.uchicago.edu/~fcale/papers/Ramakrishnan.pdf). The identity (9.1) of Gan, by the Gelbart–Jacquet and Kim transfers, includes this **twisted** rank-three cusp in its adjoint. The latter adjoint is unchanged by all these twists, contradicting the powers of two. This implication of (9.1) also holds for monomial self-dual cusps, whether or not the other degree-five term is cuspidal.

Expand $1_{\mathcal D}$ as a complex linear combination of inductions of linear characters $\xi$ from cyclic subgroups $H$ of $G$. This follows by testing orthogonality on cyclic groups, which together contain every element. At a prime $v$ of $F$ the fixed cosets in the induced trace are precisely the primes $w$ of $K$ of relative degree one, contributing $\xi(\mathrm{Frob}_w)$. For each such induction evaluate the prime sums of $1,y,x,y^2,yx,x^2$ over $K$, with the finite character $\xi$ from class field theory, and use (5) with base $B=\mathbb Q$ for rational progressions. This is valid for the base changed adjoint blocks even if they now have degree one. Their central real exponents are zero as already explained. No degree-one adjoint block can be a character of $H$, including the trivial one, since it would become trivial over $L$ and give a second trivial constituent in the endomorphism lift there. This contradicts cuspidality of $\pi_L$. Thus even complete splitting into characters causes no additional pole in the $x$ test. The exponent (4) can be decreased to work over all the finitely many fields.

Here the removal of primes of relative degree greater than one requires care, since a uniform bound on the Satake traces is unavailable. At relative degree $e\ge2$ the coefficient over $K$ before the unitary finite twist is obtained by taking the $e$-th powers of the parameters over $F$. In each of the original one- or two-factor expressions this is exactly the prime-power logarithmic coefficient at $v^e$ divided by $\log Nv$, for the fixed pair over $F$. The extra factor $e$ in $\log Nw$ and the number of primes above $v$ are bounded. Consequently [T, Lemma 4.2] on the **original** fields bounds the total absolute deletion by $O_\epsilon(X^{1-1/65+\epsilon})$ per progression uniformly in the endpoints. This remains admissible in (12) since $\theta<1/65$. This argument also works for the conjugate terms. All finitely many omitted places can be deleted at the outset.

For the unmodulated means over $K$ after twisting by $\xi$, the contribution of $x$ is 1 for $\xi=1$ and zero otherwise by the self-twist check. The $a^2$ term vanishes by non-essential-self-duality and $yx$ by the absence of rank three among the adjoint blocks. Hence the first five means in (10) persist on conditioning on $\mathcal D$, by Frobenius reciprocity. The last satisfies $\mathbb E_{\mathcal D}x^2\le 3/\delta_0$ by positivity and the unrestricted mean $1+[B_\pi,B_\pi]\le3$. The fourth moment still has a finite Fourier main term over rational moduli by the preceding calculation. Now use (11) with $\varepsilon=\delta_0(1-2t)/6$ and repeat §§5–6. This proves Theorem 4.

## 8. A nonsolvable application and cancellation of a tensor factor

Let $E/\mathbb Q$ be a Galois $A_5$ extension which is not totally real. Work over $F=\mathbb Q$, or over any tower of cyclic extensions of $\mathbb Q$, replacing $E$ by the compositum with $F$. Write $D_2,D_3,D_5,D_{5'}$ for the individual nonidentity classes, indicated by order. Their densities are $1/4,1/3,1/5,1/5$. In this section use a prime restriction to one such class **in place of** the ray class condition.

**Theorem 5.** For every $\pi$ as in Theorem 1, on each of these four individual classes the positive density and bounded cluster assertions of (1) hold with $t=1/16$. For two such cusps $\pi,\tau$ that are not Hecke twists of each other, the corresponding assertion of (2) holds there for every $u<\sqrt{8/5}$ with $u\ge0$. For either order-five class one can take any $u<\sqrt2$. In particular for the latter classes this distinguishes forms at primes inert in the nonnormal quintic field $E^{A_4}$, separately in each half of that set.

The algebraic ingredient is a cancellation theorem. Let $P,P'$ denote the two matched binary icosahedral cusps constructed just below. For **any** two unitary cusps $T,U$ satisfying the exclusions of Theorem 1,
$$
 P\boxtimes T\simeq P\boxtimes U\ \Longrightarrow\ T\simeq U,\qquad
 P\boxtimes T\not\simeq P'\boxtimes U.                                  \tag{15}
$$
The first implication also holds for $P'$. It includes arbitrary unitary twists of $T,U$ in the hypotheses. Here the product is the known rank-six transfer. This settles the possible double fiber for these cusps by a direct moment argument. It also gives exact single-class orthogonality on each order-five class, without local temperedness of $T$ or $U$.

### 8.1. The finite characters

Lift the projective representation cutting out $E/\mathbb Q$ to a finite two-dimensional complex representation $r$ by Tate's lifting theorem (as in Serre, *Modular forms of weight one and Galois representations*, §6). Conjugate into a scalar multiple of the binary icosahedral group in $\mathrm{SU}(2)$. On an element $s h$ with scalar $s$ and binary part $h$, define $r'$ by replacing $h$ with the other binary two-dimensional representation evaluated on $h$. It is obtained by the Galois conjugation interchanging the two golden-ratio traces. Both send the central involution to $-1$, so this is well defined and the determinants agree. Complex conjugation has nontrivial projective image and order two, so both are odd. By the odd two-dimensional Artin theorem over $\mathbb Q$ (Khare–Wintenberger, [Serre's modularity conjecture I](https://www.math.ucla.edu/~shekhar/papers/results.pdf), Theorem 10.1(ii) and the weight-one consequence) the matches $P,P'$ are automorphic. They remain cuspidal under the specified towers, since the perfect projective group stays $A_5$ at each cyclic step. In fact if $\operatorname{Gal}(E F_i/F_i)=A_5$, then $E F_i\cap F_{i+1}=F_i$ because this intersection is a cyclic subextension over $F_i$ and $A_5$ has no nontrivial cyclic quotient. Induction works even if the whole tower is not Galois over $\mathbb Q$. A self-twist cutting out a prime cyclic step would contradict the irreducibility of the restricted finite representation by Chebotarev. In particular neither cusp is dihedral.

Let $X_1,X_2$ be the traces of $r,r'$. For the character table of $A_5$ we need the following identities:
$$
 \begin{aligned}
 |X_1|^2&=1+\chi_3,\qquad |X_2|^2=1+\chi_{3'},\\
 X_1\overline{X_2}&=\chi_4,\qquad
 \chi_5=\operatorname{tr}(\operatorname{Sym}^4 r\otimes\det(r)^{-2}).
 \end{aligned}                                                        \tag{16}
$$
Indeed the two adjoint traces at the five classes in order $1,2,3,5,5'$ are $(3,-1,0,\phi,1-\phi)$ and its conjugate, $\phi=(1+\sqrt5)/2$. The other two rows are $(4,0,1,-1,-1)$ and $(5,1,-1,0,0)$. These follow by lifting rotations to reciprocal eigenvalue pairs. They have norm one and together with the trivial row are orthogonal, giving the full list. In particular the two traces $X_i$ vanish exactly on $D_2$ and have distinct, nonzero absolute values on $D_5$.

All five rows have cuspidal automorphic realizations: the trivial character, Gelbart–Jacquet adjoints, the rank-four product $P\boxtimes(P')^\vee$ (Ramakrishnan), and Kim's symmetric fourth transfer with the determinant correction. Alternatively the cuspidality once automorphy is known follows for these finite matches by irreducibility. To see it directly, every isobaric cuspidal summand must have unitary central character since all its good parameters have roots of modulus one. The prime mean of the squared absolute trace is 1 by Chebotarev and character orthogonality. It is at least the sum of squared multiplicities by the Rankin prime mean, taking the logarithmic average to discard any imaginary shifts. Hence there is just one summand. For the last row one may also apply Kim–Shahidi's symmetric fourth cuspidality criterion since $A_5$ is not solvable. Each of these cusps has finite central character, in fact trivial since $A_5$ is perfect.

### 8.2. Exact traces and cancellation

Use $\langle\cdot\rangle$ here for the coefficient of $Y$ in prime sums with weight $\log Nv$. For any class function $f$ let $\bar f_G$ be its group mean. If $a=a_T$, $x=|a|^2$, then
$$
       \langle f\rangle=\bar f_G,\qquad
       \langle f a\rangle=0,\qquad
       \langle f x\rangle=\bar f_G .                                     \tag{17}
$$
In each assertion (12) holds with the pole terms for the corresponding products. Indeed expand $f$ in (16). The degree-three Artin rows cannot match $T$ even up to a twist since they are self-dual. For $B_T$ the only possible degree match is between a degree-four block and $\chi_4$, impossible since the former has nontrivial quadratic determinant by Gan, Theorem 10.1(ii), and the latter has trivial determinant. Central characters are trivial on positive scalars, so imaginary twists cannot rescue this match. With auxiliary rational Dirichlet twists there may be additional finite terms, precisely those allowed by (3). This suffices for (12).

The Kim–Shahidi products of $P$ or $P'$ with $T,U$ are unitary cusps by Ramakrishnan–Wang, [arXiv:math/0310163](https://arxiv.org/pdf/math/0310163), Theorem A, because a twist of an adjoint is excluded. If $P\boxtimes T=P\boxtimes U$, the prime traces $a_T,a_U$ agree off $D_2$ at every good place. If $T\ne U$, the logarithmic mean of their squared distance is 2 by Rankin–Selberg, whereas by (17)
$$
   \limsup_{Y\to\infty}\frac{1}{\log\log Y}
           \sum_{\substack{Nv\le Y\\v\in D_2}}
                     \frac{|a_T(v)-a_U(v)|^2}{Nv}
         \le 2(1/4+1/4)=1 .
$$
Here a nonzero imaginary norm twist contributes zero to the logarithmic mean by partial summation of (5). This proves cancellation. A crossed equality would give
$|X_1|^2|a_T|^2=|X_2|^2|a_U|^2$ on $D_5$, impossible by the two distinct constants and (17). This proves (15).

Consequently for every $g$ in the span of $1,\chi_3,\chi_{3'},\chi_4$, and $T,U$ as above with $T,U$ either identical or not Hecke twists of each other,
$$
           \langle g a_T\overline{a_U}\rangle
                      =\bar g_G\,1_{\{T=U\}} .                            \tag{18}
$$
By (16) this is just the prime mean for the ordinary, equal-auxiliary and crossed-auxiliary Rankin pairs, using (15). The same pairs give (12), with no nonzero imaginary twist poles, since (15) applies also after twisting one input by any character. In particular use $U=T^\vee$ to obtain $\langle g a_T^2\rangle=0$. For example the $|X_1|^2 a_T^2$ product uses $(P\boxtimes T)\times(P^\vee\boxtimes T)$, and $X_1\overline{X_2}a_T^2$ uses $(P\boxtimes T)\times((P')^\vee\boxtimes T)$. A pole after a rational ray twist and imaginary shift would give an equality in (15) with $U$ a character twist of $T^\vee$. The uncrossed case would force essential self-duality and the crossed case is excluded by (15) itself. The indicators of the two order-five classes individually are in this span since $\chi_5$ vanishes there.

### 8.3. Removing the missing row by an inequality

Write $f=1_{D}$ for one of the four nonidentity classes and $e=1_{\{1\}}$. Put
$$
 g=\begin{cases}
          f-3e & D=D_2,\\
          f+4e & D=D_3,\\
          f & D=D_5\text{ or }D_{5'},
     \end{cases}
 \qquad r=(g-f)_+,\qquad d=\bar f_G.
$$
Each $g$ is orthogonal to $\chi_5$ by the sizes of the classes and (16). For $y=\Re(za_T)$ let $V=g y^2-rx$. Then $V\le f y^2$ pointwise since $0\le y^2\le x$. By (17)–(18) its mean is $\bar g_G/2-\bar r_G$, which is $2d/5$ for orders two and three and $d/2$ for order five. Moreover (12) applies to $V$. The inequality avoids any assumption on the unavailable triple product for $\chi_5 a_T^2$.

Set $b=1/5$, $t=1/16$, $\varepsilon=4b^3/27$. Use as signed test
$$
                 f(y-t-bt^2)+bV-\varepsilon x^2.                        \tag{19}
$$
It is bounded above and cannot be positive outside $D$. Within $D$ it is nonpositive when $0\le y\le t$. For $y<0$ use $y+b y^2-\varepsilon y^4\le0$, since the maximum on $s\ge0$ of $bs-\varepsilon s^3$ is 1. Its mean is at least
$$
                 b\langle V\rangle-d(t+bt^2)-3\varepsilon>0.
$$
For the two smaller orders use $d\ge1/4$ and $\langle V\rangle=2d/5$, giving the lower bound $(2/25-1/16-1/1280)/4-12/3375$. For order five use $d=1/5$ and $\langle V\rangle=d/2$. All terms satisfy (12).

For the distance test put $a'=a_U$ and $x'=|a'|^2$. Now $V'=g|a_T-a'|^2-2r(x+x')\le f|a_T-a'|^2$, and its mean is $2\bar g_G-4\bar r_G$ by (17)–(18). This equals $8d/5$ for orders two and three and $2d$ for order five. Use
$$
                   V'-u^2 f-\varepsilon'(x^2+(x')^2)
$$
with $\varepsilon'>0$ sufficiently small by the asserted strict inequalities on $u$. This is bounded above with positive mean and positive only at successful primes. Both tests can now be summed over $Nv=n$ with $\log Nv$ and used in §§5–6. This proves Theorem 5.

Every real class function orthogonal to $\chi_5$ that is positive at the identity and nonpositive elsewhere has strictly negative mean. In fact if the value at identity is $c>0$ then orthogonality gives $15g(2)=-5c+20g(3)\le-5c$ and the mean is at most $-4c/60$. This is a constraint on this particular linear projector. It does not preclude distribution on the split class.
