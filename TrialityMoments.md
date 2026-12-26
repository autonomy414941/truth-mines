# Triality, pure fourth moments and absolute separation from Hecke inductions

Paper proof for checking. This updates the GL(3) input to AS-21 in the project README. The key newly available external theorem is the weak adjoint transfer of Gan–Shin–Takanashi. No symmetric square transfer of GL(3), Ramanujan conjecture, general automorphic induction or converse conjecture is assumed. The implications for moments and absolute correlations are the subject of this note. We do not claim priority for the adjoint lift or for routine Rankin–Selberg consequences.

## 1. Statements

Let F be a number field. For a unitary cusp pi on GL(3)/F write a_pi for its standard ideal coefficients in unitary normalization, x_pi(v)=|a_pi(v)|^2, q_v=Nv, and B_pi=Ad(pi). Denote the multiplicity pairing of two isobaric sums of unitary cusps by [ , ], counting *exact* isomorphisms, so [B,C]=sum_sigma m_B(sigma)m_C(sigma). The whole B_pi is self-dual by the unramified ratio multiset and isobaric strong multiplicity one, even when there are repetitions or individually non-self-dual constituents. All Euler products, prime sums and ideal sums may omit any fixed finite set S containing the bad places. Put

    r(pi,tau) = [B_pi,B_tau],                 D_pi = 1 boxplus B_pi.

**Theorem 1.** For any two such cusps, including the same one,

    sum_{q_v<=Y} x_pi(v) x_tau(v) log q_v  = (1+r(pi,tau)) Y + o(Y),
    sum_{q_v<=Y} x_pi(v) x_tau(v) / q_v    = (1+r(pi,tau)) log log Y + O(1),
    sum_{Na<=Y} |a_pi(a) a_tau(a)|^2       ~ c(pi,tau,S) Y (log Y)^r(pi,tau)

with c(pi,tau,S)>0. The last line is over integral ideals. For two cusps with cuspidal adjoint transfers the integer r is 1 exactly for twists of each other or of each other's dual, and 0 otherwise. In particular the pure fourth prime constant in the cuspidal-adjoint case is 2. It is 3 for the exceptional 4+4 case of Gan, Theorem 10.1(ii). The same constant 3 occurs for nonmonomial essentially self-dual pi.

**Theorem 2.** Let L/F be *any* extension of degree d>=2 and let A be the irreducible Weil induction to F of a unitary Hecke character of L. Denote by a_A its standard coefficients, defined by the Weil L-factors. Initially omit the bad places on both sides, with restoration by §6 using those factors and the Godement–Jacquet ones for pi. For any unitary cuspidal pi on GL(3)/F which is neither essentially self-dual nor automorphically induced from a cubic field,

    sum_{Na<=Y} |a_A(a) a_pi(a)|  <<  Y (log Y)^(-eta)                   (1)

with eta>0. This includes transcendental pi, nonnormal L/F, and infinite-order inducing characters. One may take

    eta = (sqrt(M4)-sqrt(2))^2 / (8 d^2)

when B_pi is cuspidal. Here M4 is the compact fourth trace moment of A and is at least 3. In particular the single choice eta = (sqrt(3)-sqrt(2))^2/(8 d^2) works in both the cuspidal and exceptional adjoint cases. For the exceptional adjoint case one can take eta=1/(4(d+3)^2) if d differs from 3, and eta=1/32 for d=3. The implied constant may depend on the fields, representations and omitted set. More generally this estimate applies to any irreducible Artin A of dimension d with M4>2 in the cuspidal-adjoint case. The proof gives explicit exponents also in the exceptional case. If d differs from 3, (1) also holds for every cubic automorphic induction pi with eta=1/(2(d+3)^2). For d=3 that extension would be false in general by taking the same induction twice.

For the principal application take a nonnormal quintic field over F with an irreducible induction as above. No assumption about oddness, the normal closure, or automorphy of a binary icosahedral representation is needed for (1). The estimate gives an absolute saving at the edge of convergence in the remaining non-essentially-self-dual nonmonomial GL(3) twist problem. It does not give continuation of the twisted Euler product into the critical strip.

## 2. External inputs and the norm-twist issue

We use the following sources in these precise versions.

* [Gan–Shin–Takanashi, arXiv:2612.41383v1](https://arxiv.org/pdf/2612.41383v1), Theorem 3.8, Proposition 3.9 and Corollary 3.11. Every GL(3) cusp has a weak adjoint lift to an isobaric sum of unitary cusps on GL(8). The discrete-series condition from [Gan, arXiv:2512.08307v3](https://arxiv.org/pdf/2512.08307v3), Theorem 7.2, has been removed. We use the theorem of the new paper directly, without assuming the deferred Proposition 7.6 of the earlier one.
* Gan, Theorems 1.3, 8.2, 8.4, 9.2, 10.1, with [Takanashi, arXiv:2612.41393v1](https://arxiv.org/pdf/2612.41393v1), Theorem 6.1. Outside cyclic cubic induction the constituents are distinct, self-dual and orthogonal. There is no trivial summand in any case. This last assertion also follows from the simple pole of L(s,pi x dual(pi)) and its unramified identity with zeta_F(s)L(s,B_pi). Outside all cubic inductions and essentially self-dual twists, either B_pi is cuspidal, or it has shape 4+4 and pi becomes a cubic monomial representation after a quadratic base change. For the twist classification in Theorem 1 only, use Takanashi, Theorem B. We detail the bridge to Gan's standing hypothesis before Theorem 10.1. GST Corollary 3.11 restricts to a constituent on SL(3), then uses Corollary 3.10, whose proof takes the triality lift of Theorem 3.8 to an inner form G_z and then Proposition 3.9 for the standard transfer. This is the composite in Gan (1.1). In the last paragraph of GST Corollary 3.11 (p. 38), the product of the moduli on each unitary cuspidal block at a place arbitrarily close to tempered forces every real shift to be zero. Thus there are no shifted Speh strings. Takanashi Theorem 6.1 explicitly asserts distinctness and orthogonal type outside cyclic cubic induction, invoking Gan Theorem 1.3, and Gan Theorem 10.1(ii) gives the two nontrivial quadratic determinants and the cubic inductions over their common quadratic field. All these recent preprints are external inputs subject to revision.

**Prior art.** The two prime assertions of Theorem 1 are also immediate, with stronger remainders, by [Jiang, arXiv:2507.20653v2](https://arxiv.org/pdf/2507.20653v2), Theorems 8.4 and 8.6, applied constituent by constituent using the following norm-twist check. [Walji, arXiv:1812.11232v3](https://arxiv.org/pdf/1812.11232v3), §4.1, already exploits the conditional adjoint fourth-moment pole in measuring the set of unequal eigenvalues. We include the elementary prime-power argument specific to these lifts so that no general Hypothesis H theorem enters the proof. The additional question addressed by Theorem 2 is absolute-value correlation with arbitrary Hecke inductions, including matching fourth moments in the exceptional case. Unequal traces alone allow identical absolute values.
* We use the standard Rankin–Selberg pole and nonvanishing theorems for unitary cusps (Jacquet–Shalika, Jacquet–Piatetski-Shapiro–Shalika and the nonvanishing theorem on the one-line), Luo–Rudnick–Sarnak, and the Wiener–Ikehara and Ikehara–Delange Tauberian theorems. We use partial L-functions. At omitted finite places local factors do not alter poles or nonvanishing on Re(s)=1, by the strict bounds below 1/2 on the real exponents in the generic unitary classification at finite places.

In products D_pi x dual(D_tau) there are no poles on Re(s)=1 away from 1. Indeed every constituent has central character trivial on the canonical positive real subgroup of the idele class group (use common positive scalars at infinity). For self-dual constituents this is immediate. In the cyclic cubic case Gan, Theorem 8.2 writes the additional constituents as finite characters and inductions of ratios of Galois conjugates of a Hecke character. These ratios are trivial on the positive scalar subgroup. Their inductions have the same property by the determinant formula, since the permutation sign has finite order. Thus an imaginary norm twist between any two constituents has exponent zero. This check is useful for the *sharp* prime and ideal assertions, where extra poles would matter.

## 3. Prime extraction and the ideal fourth moment

At a good place write R_pi for the largest modulus among the three Satake roots. The roots form a reciprocal-conjugate multiset. If R_pi>1 they are u R_pi, u/R_pi and w, with |u|=|w|=1. Hence

    R_pi <= 1+sqrt(x_pi),       max root modulus of D_pi = R_pi^2.

The latter formula follows since D_pi has as roots all nine ratios. Luo–Rudnick–Sarnak applied separately to constituents of B_pi gives R_pi^2 <= q_v^(1/2-1/65). This step uses only the weak lift. Set rho_v = R_pi^2 R_tau^2 <= q_v^(1-2/65). For any epsilon>0,

    sum_v rho_v / q_v^(1+epsilon) < infinity.                            (2)

Indeed rho_v << (1+x_pi)(1+x_tau). The sum for x_pi^2 converges here by the nonnegative diagonal Rankin logarithm of D_pi, whose first term is x_pi^2. Likewise for tau, so use Cauchy. In particular for some delta>0 and sigma>=1-delta,

    sum_v (log q_v) sum_{k>=2} rho_v^k / q_v^(k sigma) < infinity.        (3)

Use rho_v^2 <= q_v^(1-2/65) rho_v and take delta<1/65. The conclusion remains valid with any fixed polynomial in k. This avoids assuming a general higher-prime-power hypothesis for degree eight.

Let Z(s)=L^S(s,D_pi x dual(D_tau)). It has pole order 1+r at 1 and is holomorphic and nonzero elsewhere on that line. Its logarithm has nonnegative coefficients since the traces of every k-th power on D_pi and D_tau are the absolute squares of the corresponding power traces on the original forms. The first term at v is x_pi x_tau. Apply Wiener–Ikehara to -Z'/Z and remove the higher powers by (3). This proves the sharp prime assertion. For the harmonic assertion one uses the expansion of log Z(1+s) at s=0. For nonnegative coefficients b_v with F(s)=sum b_v q_v^(-1-s)=c log(1/s)+O(1), the cost of replacing F(1/log Y) by the sharp harmonic cutoff is O(F(s)-F(2s))=O(1) at that s. Indeed for q_v<=Y the error weight 1-q_v^(-s) is bounded by e times q_v^(-s)(1-q_v^(-s)), and for larger q_v use 1-q_v^(-s)>=1-e^(-1). This proves the second assertion.

For the ideal sum compare its Dirichlet series to Z(s). At each place the constant and linear terms agree. The remaining coefficients in the local series are bounded by binom(k+2,2)^4 rho_v^k, by the complete symmetric polynomial formula. Multiplication by the reciprocal local Rankin polynomial consequently leaves 1+O(rho_v^2 q_v^(-2 sigma)) on the same strip. The product H(s) of these ratios converges normally there by (3). Every local ratio at 1 is positive, so H(1)>0. Ikehara–Delange applied to Z(s)H(s) proves the last claim with

    c(pi,tau,S) = H(1) lim_{s->1} (s-1)^(1+r) Z(s) / r! .

In particular no fourth power of a ramified coefficient has been used. The basic harmonic second moment sum x_pi/q_v = log log Y + O(1) follows by the identical argument for pi x dual(pi), or from the simple pole with the higher-power bound for R_pi^2. Its log-weighted prime sum is asymptotic to Y.

## 4. The compact law

Use the shorthand E for Haar expectation on the compact image closure of A, and put t_v=|a_A(v)|. In an induced basis the matrices are monomial with entries of modulus one where nonzero. For any fixed integer k>=1,

    sum_{q_v<=Y} t_v^(2k) / q_v = M_{2k} log log Y + O(1),
    M_{2k} = E |tr A|^(2k).

Here is a direct justification that also handles infinite-order characters. In tensor products of copies of A and its dual the tensor basis is permuted up to scalars. Each orbit gives an induction of a unitary character of the stabilizer, which is the Weil group of a finite extension. For a tensor product with a finite permutation representation the same is true. The incomplete L-function is a product of unitary Hecke L-functions by induction, and its pole order at 1 is the dimension of invariant vectors by Frobenius reciprocity and Hecke nonvanishing. The higher terms of its logarithm converge absolutely at 1. Since all traces are bounded, the harmonic cutoff follows by absolute comparison of the cutoff error with that for the prime-ideal sum of 1. For finite-image A the same facts follow directly from Chebotarev and Brauer induction. In all cases M2=1 by irreducibility.

For an induction, M4 is the dimension of the commuting algebra on End(A). The scalar matrices, the traceless diagonal matrices and the off-diagonal matrices are nonzero orthogonal invariant subspaces. Thus M4>=3. This uses irreducibility for M2, with no double-transitivity requirement. The tensor proof also gives the following exact mean for two unitary monomial representations V,W over one field, with no irreducibility hypothesis. Write t,u for their absolute traces. Then

    sum (t^2-u^2)^2/q_v = ||End(V)-End(W)||^2 log log Y + O(1),

where the sum is over good primes of norm at most Y and the right side uses the character norm on the compact joint image. Indeed expand the square using tensors and duals, as above. This squared norm is a nonnegative integer. If the dimensions differ it is at least one, since the virtual character is nonzero already at the identity. Restriction of a monomial representation to a finite extension is still monomial, by the same basis and orbit decomposition.

## 5. Absolute separation

For a nonnegative local quantity b_v put

    E_Y b = (log log Y)^(-1) sum_{q_v<=Y} b_v/q_v.

Write u_v=|a_pi(v)|. In the cuspidal-adjoint case E_Y u^4 tends to 2 by Theorem 1. Pointwise,

    t^2 <= u^2 + 2d |t-u|,

using t<=d when t>u. The triangle inequality in the corresponding weighted L^2 norm gives

    liminf E_Y (t-u)^2 >= (sqrt(M4)-sqrt(2))^2/(4d^2).

For use with the exact exponent in Theorem 2, E_Y t^4=M4+O(1/log log Y) and E_Y u^4=2+O(1/log log Y). The inequality thus has the same lower bound with error O(1/log log Y). Since E_Y t^2 and E_Y u^2 are both 1+O(1/log log Y), polarization gives

    sum_{q_v<=Y} t_v u_v / q_v <= (1-eta) log log Y + O(1).              (4)

For a finite-image A with M4>2 the identical calculation proves (4).

It remains to deal with B_pi of type 4+4. By Gan's theorem pi becomes a cubic induction over a quadratic extension K/F. Its unramified roots over K have modulus one. At every good prime of F outside a further finite set, raising the roots to the relative residue degree recovers those over K, so u_v<=3. If pi itself is a cubic induction, the same bound holds directly. For the 4+4 case and d different from 3 apply the tensor identity of §4 over K with V the restriction of A and W the cubic Weil induction realizing pi_K at almost all places. Inert primes above F contribute O(1) to the sum over K, since their norms are squares and both traces are bounded. Each split prime of F occurs twice with the original traces, by degree-one restriction and split local base change. Consequently

    sum_(q_v<=Y) (t_v^2-u_v^2)^2/q_v >= (1/2) log log Y + O(1).

Using t_v+u_v<=d+3 and polarization proves (4) with eta=1/(4(d+3)^2). If pi itself is a cubic induction, apply §4 directly over F and double this exponent. This comparison also works when the restricted induction over K becomes reducible.

For d=2,3 in the 4+4 case (the d=2 argument is an alternative), let P be the character of the complement of constants in the degree-d permutation action associated with L/F. Its irreducible constituents are nontrivial Hecke characters or the standard representation of S_3, which is the induction of a character from its cyclic subgroup of index two. Thus P is realized automorphically in degrees at most two by class field theory and quadratic automorphic induction. We have

    E_Y (t^2 P) = [End(A),P] + O(1/log log Y) >= 1 + O(1/log log Y),
    E_Y (u^2 P) = O(1/log log Y).

The first assertion uses the diagonal matrices and the tensor calculation in §4, with the constant permutation summand subtracted. For the second use the Rankin product of D_pi with P. No constituent matches. Higher powers converge absolutely at 1 since P has bounded roots and the maximum root modulus on D_pi is <=q_v^(1/2-1/65). The sharp harmonic cutoff error is bounded by a constant times that for u^2, already treated in §3. By Cauchy, |P|<=d-1 and E_Y(t+u)^2<=4+O(1/log log Y) give (4) with eta=1/(8(d-1)^2). In particular the d=3 exponent is 1/32. The same small-degree argument works against a nonmonomial essentially self-dual pi whenever its adjoint has the 3+5 decomposition into cusps, as neither constituent pairs with P. This finishes the prime estimates.

## 6. Transfer to integral ideals

Put f(a)=|a_A(a)a_pi(a)|, with the finitely many bad Euler factors omitted. The nonnegative function f is multiplicative. We have

    sum_{q_v^j<=T} j (log q_v) f(v^j) << T.

For j=1 use Cauchy, t_v<=d and the second-moment prime theorem of §3. For j>=2 use the convergence of sum j (log q_v) f(v^j)/q_v^j, since

    f(v^j) <= binom(j+d-1,d-1) binom(j+2,2) q_v^(j(1/4-1/130)).

The Euler product bound and (4) give sum_{Na<=Y} f(a)/Na << (log Y)^(1-eta). For the unweighted sum expand log Na as the sum of j log q_v over exact prime powers v^j dividing a. Multiplicativity followed by dropping the remaining coprimality condition gives

    sum_{Na<=Y} f(a) log Na
       <= sum_{Nb<=Y} f(b) sum_{q_v^j<=Y/Nb} j (log q_v) f(v^j)
       << Y (log Y)^(1-eta).

Divide on Na>sqrt(Y) by (log Y)/2 and use the harmonic bound times sqrt(Y) on the rest. This proves (1). Finitely many omitted factors can also be restored whenever their absolute product series converges slightly to the left of 1, by convolution, as it does for unitary Weil induction against a generic unitary local component.

## 7. Boundary of the estimate

The prime fourth moment 2 for GL(3) is sufficient against a bounded comparison law of strictly *larger* fourth moment. It does not on its own prove a saving against the constant 1. The following exact obstruction is useful for the arbitrary-vector question of GL3Critical.md. Let R>2 be real, put a mass 1/((R-1)^2+1) at X=R and the remaining mass at X=1-1/(R-1). Then E X=1, E X^2=2, but E(sqrt(X)-1)^2 tends to zero. Both magnitudes can occur at the level of individual unitary unramified GL(3) parameters. For 0<=sqrt(X)<=1 use roots 1, exp(i theta), exp(-i theta) with 1+2 cos(theta)=sqrt(X). For sqrt(X)>1 use roots -1,r,r^(-1) with r+r^(-1)=1+sqrt(X), and twist by a unit scalar if desired. The exponent of r can be made strictly smaller than 1/4-1/130 by taking the residue size sufficiently large for each R. This is a moment countermodel, not an automorphic construction. Thus passing from a prescribed bounded induction to unrestricted comparison with 1 would require another argument.
