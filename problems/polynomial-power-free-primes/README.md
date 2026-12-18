# Power-Free and Squarefree Values of Separable Polynomials at Prime Arguments

## Problem Statement

Let $k \ge 2$ be an integer, let $q \ge 1$ and $a \in (\mathbb{Z}/q\mathbb{Z})^\times$, and let $\mathcal{F} \subset \mathbb{Z}[X]$ be a nonempty finite family of polynomials separable over $\mathbb{Q}$ (of arbitrary degrees, irreducible or reducible, and arbitrary nonzero contents). Does the set of primes $p \le N$ with $p \equiv a \pmod q$ for which $F(p)$ is $k$-th-power-free (in particular, squarefree when $k = 2$) for every $F \in \mathcal{F}$ satisfy the predicted Euler-product asymptotic

$$\#\{p \le N : p\text{ prime},\ p \equiv a \pmod q,\ \forall F \in \mathcal{F},\ F(p)\text{ is }k\text{-free}\} = c_{\mathcal{F}, k}^*(q, a)\,\pi(N) + o(\pi(N)),$$

where, with $g_\ell = \gcd(q, \ell^k)$,

$$c_{\mathcal{F}, k}^*(q, a) = \frac{1}{\varphi(q)} \prod_{\ell\text{ prime}} \left(1 - \frac{\#\bigl\{u \in (\mathbb{Z}/\ell^k\mathbb{Z})^\times : u \equiv a \pmod{g_\ell},\ \exists F \in \mathcal{F},\ \ell^k \mid F(u)\bigr\}}{\varphi(\ell^k) / \varphi(g_\ell)}\right)?$$

For a single polynomial $F \in \mathbb{Z}[X]$ at modulus $q = 1$ and $k = 2$, this is the classical conjecture of Erdős (1953), Hooley, Helfgott (2014), and Pasten (2015) on squarefree values of $F(p)$ at prime arguments, previously proved unconditionally only when every irreducible factor of $F$ has degree at most $3$ (Helfgott, *Acta Math.* 213 (2014), 107–135), and conditionally on the number-field $abc$ conjecture by Pasten (*Int. J. Number Theory* 11 (2015), 721–737).

## Proof Strategy

1. **Prime Number Theorem in Arithmetic Progressions**: Extend the Fourier–Tauberian von Mangoldt analysis in `Core/NumberTheory/Arith/Prime/PrimeCounting.lean` from modulus $1$ to any invertible residue class $a \in (\mathbb{Z}/Q\mathbb{Z})^\times$ via `LFunctionResidueClassAux`, obtaining $\pi(N; Q, a) / \pi(N) \to 1 / \varphi(Q)$.
2. **Small Primes ($\ell \le Y$)**: Combine the progression condition $p \equiv a \pmod q$ with the local $k$-power avoidance conditions modulo $\prod_{\ell \le Y} \ell^k$ via the Chinese Remainder Theorem on unit fibers over $a \bmod g_\ell$, extracting the truncated Euler product times $\pi(N) / \varphi(q)$.
3. **Medium Primes ($Y < \ell \le N^{1/(3k)}$)**: Bound $\pi(N; \ell^k, u)$ uniformly via the Selberg $\Lambda^2$ Brun–Titchmarsh inequality `linearFormsPrimeCount_one_le_of_cutoff` (`Core/NumberTheory/Sieve/SelbergLinearForms.lean`) and sum over $\ell > Y$ using `PowerFree.frequencies` (`\sum_m \rho_F(m^k) / m^k < \infty`).
4. **Large Primes ($\ell > N^{1/(3k)}$)**: Bound the total integer count $\sum_{\ell > N^{1/(3k)}} \#\{n < N : F(n) \ne 0,\ \ell^k \mid F(n)\}$ with a uniform power saving $O_{F, \varepsilon}(N^{1 - (k-1)/(3k) + \varepsilon})$ directly from the Belyi pullback and `abc` signed-triple moment engine `PowerFree.power_divisors` (`Core/NumberTheory/PowerFree/BelyiDivisors.lean`).
5. **Sharp Positivity & At-Most-One-Prime Dichotomy**: Prove absolute convergence of the Euler product and equivalence between $c_{\mathcal{F}, k}^*(q, a) > 0$, infinitude of admissible primes, existence of **at least two** admissible primes, and absence of local unit-fiber exhaustion at every prime $\ell$.
