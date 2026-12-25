# Power-free and squarefree values of separable polynomials at prime arguments

Let $F \in \mathbb{Z}[X]$ be separable over $\mathbb{Q}$ (of arbitrary degree, irreducible or
reducible, with arbitrary nonzero content), and let $k \ge 2$. For any positive integer $m$, let

$$
\rho_F^*(m) = \#\{0 \le u < m : \gcd(u, m) = 1 \text{ and } m \mid F(u)\}.
$$

[`TruthMines.Results.PrimePolynomialPowerFree.prime_power_free`](Solution.lean) proves unconditionally that the Euler
product

$$
c_{F,k}^* = \prod_p \left(1 - \frac{\rho_F^*(p^k)}{\varphi(p^k)}\right)
$$

converges and gives the limiting prime density of $k$-th-power-free values of $F(p)$ over primes
$p \le N$:

$$
\#\{p \le N \text{ prime} : F(p) \ne 0 \text{ and } \ell^k \nmid F(p)\text{ for every prime }\ell\}
= c_{F,k}^* \, \pi(N) + o_{F,k}(\pi(N))
= c_{F,k}^* \, \frac{N}{\log N} + o_{F,k}\!\left(\frac{N}{\log N}\right)
$$

(formalized via the normalized limits of the count divided by $\pi(N)$ and by $N / \log N$; when
$c_{F,k}^* > 0$, this gives asymptotic equivalence to $c_{F,k}^* \, \pi(N) \sim c_{F,k}^* \, N / \log N$).

For $k = 2$, [`prime_squarefree_values`](Solution.lean) states the squarefree density limit directly
in terms of Mathlib's `Squarefree (F.eval (p : ℤ))` predicate, and
[`prime_squarefree_dichotomy`](Solution.lean) records the accompanying local-to-global positivity
criterion:

- If $c_{F,2}^* = 0$, at most one prime $p$ satisfies `Squarefree (F(p))` (attained for instance by
  $F(X) = X^2 - 1$, where $F(2) = 3$ is squarefree while $4 \mid F(p)$ for every odd prime $p$, so
  the count is eventually $1 = o(\pi(N))$);
- $c_{F,2}^* > 0$ holds if and only if infinitely many primes $p$ make $F(p)$ squarefree, if and
  only if at least two distinct primes do so, and if and only if for every prime $\ell$ there exists
  $n$ coprime to $\ell$ with $\ell^2 \nmid F(n)$.

## Simultaneous families in arithmetic progressions

More generally, let $\mathcal{F} \subset \mathbb{Z}[X]$ be any finite set of $\mathbb{Q}$-separable
integer polynomials, $k \ge 2$, and $a \bmod q$ ($q \ge 1$, $\gcd(a, q) = 1$) any coprime residue
class. For each prime $\ell$, let $U_\ell(k, q, a)$ denote the fiber of units modulo
$\ell^{\max(v_\ell(q), k)}$ reducing to $a \bmod \ell^{v_\ell(q)}$, and let
$\omega_{\mathcal{F}, k, q, a}(\ell)$ be the fraction of $u \in U_\ell(k, q, a)$ for which
$\ell^k \mid F(u)$ for some $F \in \mathcal{F}$.

- [`family_progression_power_free`](Solution.lean) proves unconditionally that the normalized ratios
  converge to $c_{\mathcal{F}, k, q, a}$:
  $$
  \#\{p \le N \text{ prime} : p \equiv a \pmod q,\ \forall F \in \mathcal{F},\ |F(p)|\text{ is }k\text{-free}\}
  = c_{\mathcal{F}, k, q, a} \, \pi(N) + o(\pi(N))
  = c_{\mathcal{F}, k, q, a} \, \frac{N}{\log N} + o\!\left(\frac{N}{\log N}\right),
  $$
  where
  $$
  c_{\mathcal{F}, k, q, a} = \frac{1}{\varphi(q)} \prod_\ell \bigl(1 - \omega_{\mathcal{F}, k, q, a}(\ell)\bigr)
  $$
  (so the count is asymptotic to $c_{\mathcal{F}, k, q, a} \, \pi(N) \sim c_{\mathcal{F}, k, q, a} \, N / \log N$
  whenever $c_{\mathcal{F}, k, q, a} > 0$).
- [`family_progression_positivity_dichotomy`](Solution.lean) proves the local-to-global positivity
  equivalence ($c_{\mathcal{F}, k, q, a} > 0$ $\iff$ infinitely many such primes exist $\iff$ at
  least two such primes exist $\iff$ for every prime $\ell$ there exists $n \equiv a \pmod q$ with
  $\gcd(n, \ell) = 1$ such that $\ell^k \nmid |F(n)|$ for every $F \in \mathcal{F}$) together with
  the `Subsingleton` bound when $c_{\mathcal{F}, k, q, a} = 0$.

## Context and prior literature

- **Helfgott** (*Square-free values of $f(p)$, $f$ cubic*, *Acta Math.* **213** (2014), 107–135)
  established the prime-argument squarefree density limit unconditionally for irreducible cubics
  ($\deg F = 3$); for general exponents, **Uchiyama** (1971) treated $k \ge d$, **Reuss** (2015)
  proved $k = d - 1$ for all $d \ge 3$, and **Lapkova and Xiao** (2019) covered $k \ge (3d + 1)/4$.
- **Pastén** ([*The ABC conjecture, arithmetic progressions of primes and squarefree values of
  polynomials at prime arguments*](https://people.math.harvard.edu/~hpasten/preprints/SqfPrimIJNT.pdf#page=2),
  *Int. J. Number Theory* **11** (2015), 721–737, Theorem 1.1 and Corollary 1.2) proved the
  arbitrary-degree prime-argument squarefree density limit over all primes ($q = 1$) and an
  effective finite local positivity test **conditionally** on the number-field $abc$ conjecture for
  each root field $\mathbb{Q}(\alpha)$ (using Tao–Ziegler theorems on long arithmetic progressions
  of primes inside the proof to bound the large-prime error set).
- **Tomar** ([*Power-free values of polynomials below the three-quarters barrier, at integers and at
  primes*](https://aixiv.online/abs/2612.03518), aiXiv `2612.03518v3`, Dec 2026; also archived at
  Zenodo `10.5281/zenodo.25079446` / Hexagon `2612.01221`, Theorems 1.2, 1.5, 1.6 and Corollaries
  1.3–1.4) obtained prime-argument $k$-free density limits **conditionally** on the correctness of
  the unrefereed OpenAI quartic determinant-method manuscript
  ([Family 020](https://github.com/openai/math/blob/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/manuscript.pdf),
  denoted "Hypothesis H" in Tomar's paper, distinct from Schinzel's Hypothesis H) for irreducible
  polynomials in the ranges $k \ge \max(2, d - 2)$ ($d \ge 2$, including $k = 2$ for quartics),
  $k \ge k_0(d)$ for $8 \le d \le 58$ (with $k_0(d) = \lfloor d/2 \rfloor + 3$ for $28 \le d \le 58$),
  $k \ge \lceil 0.62 d \rceil$ for all $d \ge 8$, and $k \ge (4 - 2\sqrt{3} + o(1))d$ as
  $d \to \infty$, as well as simultaneous prime-argument $k$-free densities when every irreducible
  factor has degree $\le k + 2$. This still leaves $k = 2$ open for general irreducible polynomials
  of degree $d \ge 5$ even under that hypothesis.
- **Relationship to repository machinery**: [`PolynomialPowerFree`](../../PolynomialPowerFree/README.md)
  in this repository treated integer arguments $0 \le n < N$ using the unconditional Belyi–`abc`
  divisor-excess moment bound `PowerFree.power_divisors`
  ([`BelyiDivisors.lean`](../../Core/NumberTheory/PowerFree/BelyiDivisors.lean), resting on
  [`SignedTriples.lean`](../../Core/NumberTheory/AbcCounting/SignedTriples.lean)), which is proved in
  Lean in this repository rather than taken from the published literature. The present package
  reuses that in-repo bound for the supercritical prime-divisor tail ($\ell > N^{1/(3k)}$) and
  supplies the new prime-argument and arithmetic-progression transfer (Prime Number Theorem in
  arithmetic progressions, exact $\ell$-adic CRT unit fibers across all valuation regimes of $q$,
  and Selberg $\Lambda^2$ Brun–Titchmarsh medium-prime control) to cover prime arguments for all
  degrees $d$ and all exponents $k \ge 2$.

## Proof architecture

1. **Prime Number Theorem in Arithmetic Progressions**
   ([`PrimeCounting.lean`](../../Core/NumberTheory/Arith/Prime/PrimeCounting.lean)): extends the
   shared Fourier–Tauberian Wiener–Ikehara proof (`PIT.Tauberian.tendsto_of_slowDecrease`) from the
   modulus-$1$ series to Mathlib's `LFunctionResidueClassAux a` for every invertible residue class
   $a \in (\mathbb{Z}/q\mathbb{Z})^\times$, yielding $\pi(N; Q, S) / \pi(N) \to \#S / \varphi(Q)$
   for any finite subset $S \subseteq (\mathbb{Z}/Q\mathbb{Z})^\times$.
2. **Unified $\ell$-adic unit fibers and Chinese-remainder factorization**
   ([`LocalDensity.lean`](LocalDensity.lean)): for each sieved prime $\ell \in s$, works at the
   prime-power local modulus $M_\ell = \ell^{\max(v_\ell(q), k)}$, proving
   $\#U_\ell(k, q, a) = \varphi(M_\ell)/\varphi(q_\ell)$ uniformly across all three valuation
   regimes ($v_\ell(q) = 0$, $1 \le v_\ell(q) \le k$, and $v_\ell(q) > k$). For primes
   $\ell \in P_q \setminus s$ dividing $q$ outside the sieve set $s$, the local factor in
   `crtModulus k q s` is $q_\ell = \ell^{v_\ell(q)}$ (`factorMod`), imposing only the progression
   congruence $u \equiv a \pmod{q_\ell}$. Over the resulting combined modulus
   $$
   Q_s = \left(\prod_{\ell \in s} \ell^{\max(v_\ell(q), k)}\right)
         \left(\prod_{\ell \in P_q \setminus s} \ell^{v_\ell(q)}\right),
   $$
   Chinese-remainder factorization identifies the admissible unit set $S_s \subseteq (\mathbb{Z}/Q_s\mathbb{Z})^\times$
   and yields the exact totient ratio
   $\#S_s / \varphi(Q_s) = \varphi(q)^{-1} \prod_{\ell \in s} (1 - \omega_{\mathcal{F}, k, q, a}(\ell))$.
3. **Three-regime prime-divisor tail control** ([`TailBounds.lean`](TailBounds.lean)):
   - *Small primes and roots*: $p \le \lfloor N^{1/(3k)} \rfloor^k$ contributes $\le N^{1/3} = o(\pi(N))$,
     and zeros $F(p) = 0$ contribute $\le \deg F = o(\pi(N))$.
   - *Medium prime powers* ($\ell \notin s$, $\ell \le N^{1/(3k)}$, $p > \ell^k$): each root
     $r \bmod \ell^k$ of $F$ places $p = \ell^k m + r$ into a single linear form, where the
     cutoff-$z$ Selberg $\Lambda^2$ Brun–Titchmarsh bound
     ([`SelbergLinearForms.lean`](../../Core/NumberTheory/Sieve/SelbergLinearForms.lean)) at
     $z = \lfloor N^{1/4} \rfloor$ gives main term $\le 8 (N/\log N) \sum_{\ell \notin s} \rho_F(\ell^k)/\ell^k$
     and sieve remainder $\le 2 N^{1/2} \sum_{\ell \le N^{1/(3k)}} \rho_F(\ell^k) \ll N^{3/4} = o(\pi(N))$
     via `PowerFree.prefix_of_weighted`.
   - *Large prime powers* ($\ell > N^{1/(3k)}$, $F(p) \ne 0$): forgetting primality of $p$ and
     applying the in-repo Belyi–`abc` divisor-excess moment bound `PowerFree.power_divisors`
     ([`BelyiDivisors.lean`](../../Core/NumberTheory/PowerFree/BelyiDivisors.lean)) with weight
     $\ell^{k-1} \ge N^{(k-1)/(3k)} \ge N^{1/6}$ at exponent $\varepsilon = 1/12$ bounds the entire
     large-prime tail by $O_{F,k}(N^{11/12}) = o(\pi(N))$.
