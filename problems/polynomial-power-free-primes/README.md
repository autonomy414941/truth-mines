# Power-Free and Squarefree Values of Separable Polynomials at Prime Arguments

Status: solved

## Problem Statement

Let $k \ge 2$ be an integer, let $q \ge 1$ and $a \in (\mathbb{Z}/q\mathbb{Z})^\times$, and let $\mathcal{F} \subset \mathbb{Z}[X]$ be a finite family of polynomials separable over $\mathbb{Q}$ (of arbitrary degrees, irreducible or reducible, and arbitrary nonzero contents). Does the set of primes $p \le N$ with $p \equiv a \pmod q$ for which $|F(p)|$ is $k$-th-power-free (in particular, squarefree when $k = 2$) for every $F \in \mathcal{F}$ satisfy the predicted Euler-product asymptotic

$$\#\{p \le N : p\text{ prime},\ p \equiv a \pmod q,\ \forall F \in \mathcal{F},\ |F(p)|\text{ is }k\text{-free}\} = c_{\mathcal{F}, k, q, a}\,\pi(N) + o(\pi(N)),$$

where $c_{\mathcal{F}, k, q, a} = \varphi(q)^{-1} \prod_{\ell} (1 - \omega_{\mathcal{F}, k, q, a}(\ell))$ over the local invertible fibers modulo $\ell^{\max(v_\ell(q), k)}$?

For a single polynomial $F \in \mathbb{Z}[X]$ at modulus $q = 1$ and $k = 2$, this is the classical conjecture of Erdős, Hooley, Helfgott (*Acta Math.* **213** (2014), 107–135; proved unconditionally for $\deg F = 3$), and Pastén (*Int. J. Number Theory* **11** (2015), 721–737; proved conditionally on the number-field $abc$ conjecture).

## Progress & Verified Results (`Lean`)

- **Solved and merged into `main` in PR `#843` (`a984883032`)** (`TruthMines/PrimePolynomialPowerFree/` + shared PNT in arithmetic progressions in `TruthMines/Core/NumberTheory/Arith/Prime/PrimeCounting.lean`):
  - `PrimePolynomialPowerFree.family_progression_power_free` (`Lean`, pure kernel verification, standard 3 axioms `[propext, Classical.choice, Quot.sound]`): unconditional universal normalized limits $\to c_{\mathcal{F}, k, q, a}$ against both $\pi(N)$ and $N / \log N$ (yielding $\sim c_{\mathcal{F}, k, q, a} \pi(N) \sim c_{\mathcal{F}, k, q, a} N / \log N$ whenever $c_{\mathcal{F}, k, q, a} > 0$, and $o(\pi(N))$ when $c_{\mathcal{F}, k, q, a} = 0$) for arbitrary finite families $\mathcal{F}$ of $\mathbb{Q}$-separable integer polynomials, every $k \ge 2$, and every coprime progression $p \equiv a \pmod q$.
  - `PrimePolynomialPowerFree.family_progression_positivity_dichotomy` (`Lean`): 4-way local-to-global positivity equivalence and sharp `Subsingleton` bound ($\le 1$ prime) when $c_{\mathcal{F}, k, q, a} = 0$.
  - `PrimePolynomialPowerFree.prime_power_free`, `PrimePolynomialPowerFree.prime_squarefree_values`, and `PrimePolynomialPowerFree.prime_squarefree_dichotomy` (`Lean`): modulus-$1$ single-polynomial theorems in terms of `singlePrimeDensity F k` and Mathlib's `Squarefree (F.eval (p : ℤ))`.
