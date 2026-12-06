# Statements

`E` is an elliptic curve over `Q`, `N ≥ 11` its conductor, `Δ_E` its minimal discriminant and
`h(E)` its Faltings height over `Q` (not the stable height). `ω(N)` is the number of
primes dividing `N`, `ψ(N) = N ∏_{p ∣ N} (1 + 1/p)`, `d` is the divisor function and `log`
is the natural logarithm. `δ = δ_{1,N}` is the modular degree of the optimal curve in the
isogeny class of `E`. `ℓ_1 < ℓ_2 < …` are the primes not dividing `N`. Proofs are in
`proof.md`.

## Background

Szpiro's conjecture asks for `log |Δ_E| ≤ (6 + ε) log N + O_ε(1)`. Unconditional bounds
are exponentially weaker. The best one for general `E` before this work is Pasten,
arXiv:2609.17390v1 (for special families, such as Frey curves, far better bounds are known):
`h(E) ≪ M φ(D) log ℓ` for every prime `ℓ ∤ N` and every factorization `N = DM` with
`gcd(D, M) = 1` and `D` squarefree with an even number of prime factors. It gives
`h(E) ≪ N log log N` for all `E`, and `h(E) ≪_S N` for `E` semistable outside a finite set
`S`. In all these bounds `log |Δ_E| ≤ 12 h(E) + 16`.

## Results

Let `f` be the newform of `E`, let `W ≅ (Z/2)^{ω(N)}` be the group of Atkin–Lehner
involutions of `X_0(N)`, and let `W' ⊂ W` be the subgroup that fixes `f`. Its order is
`2^{ω(N)}` or `2^{ω(N)−1}`. The Hecke eigen-systems `χ` of level `N` (for the `T_n` with
`gcd(n, N) = 1`) come in Galois classes `c`; `η(c)` is the congruence modulus of `c` with
the system of `f`, as in Pasten's paper on Shimura curves.

**Theorem 1 (the modular degree and the quotient curve).** Let `C'` be the set of classes
`c`, other than the class of `f`, whose eigenspaces contain a non-zero form fixed by `W'`.
Then

```
δ  divides  |W'| · ∏_{c ∈ C'} η(c),
Σ_{c ∈ C'} #c ≤ g(X_0(N)/W') − 1 ≤ (g(X_0(N)) − 1)/|W'| < ψ(N)/(6 · 2^{ω(N)}).
```

Without `W'` this is Pasten's spectral bound, where the product runs over all classes
other than that of `f`. The systems in them number at most `g(X_0(N)) − 1 < ψ(N)/12`,
and about `N/12` for squarefree `N`.

A variant (Remark 3.2 of `proof.md`): `δ` divides `|W| · ∏ η(c)` over the classes, other
than that of `f`, that occur among the forms on which `W` acts with the same signs as on
`f`. It is proved and checked by the program. The dimension of that space of forms is
not estimated here, so the theorems below do not use the variant.

**Lemma 4.2 (joint multiplicity).** Let `ℓ_1 < … < ℓ_r` be primes not dividing `N` and
`a_1, …, a_r` real numbers. Fix a basis of `S_2(Γ_0(N))` of simultaneous eigenvectors of
the `T_n` with `gcd(n, N) = 1`. The number `M` of basis vectors whose
`T_{ℓ_i}`-eigenvalue is `a_i` for all `i` satisfies, for every integer
`K ≥ 1` with `ℓ_r^{r(K−1)} ≤ N^{1/3}`,

```
M ≤ (ψ(N)/12) (8/K)^r + 4^{r+1} C_0 N^{2/3} (1 + log N)^2 d(N),
```

where `C_0` is the absolute constant of the trace estimate (4.1) of `proof.md`, due to
Serre and to Conrey, Duke and Farmer, for Hecke operators `T_n` with `gcd(n, N) = 1`.

**Theorem 2.** For every `r ≥ 1`, with `n' = Σ_{c ∈ C'} #c` and `M_r` the number of
Lemma 4.2 for `ℓ_1, …, ℓ_r` and the eigenvalues of `f`,

```
log δ ≤ ω(N) log 2 + n' log(4√ℓ_r) + min{n', M_r} (log N + 4 log N/log log N).
```

**Theorem 3.** For every `ε > 0` there is `N_ε` such that every `E` with `N ≥ N_ε` has

```
h(E) ≤ (1/12 + ε) (ψ(N)/2^{ω(N)}) Λ(N),
Λ(N) = log(4√ℓ_4(N))  if 2^{ω(N)} ≤ (log N)^2,      Λ(N) = log N  otherwise.
```

**Corollary 4.** There is an absolute constant `C` with

```
h(E) ≤ C N (3/4)^{ω(N)} log(ω(N) + 2)      for every elliptic curve E over Q.
```

Hence `h(E) ≪ N` and `log |Δ_E| ≪ N` for all `E` over `Q`, without the factor
`log log N` and without a semistability condition, and `h(E) = o(N)`,
`log |Δ_E| = o(N)` along every sequence of curves with `ω(N) → ∞`.

Compared with Pasten's bound `M φ(D) log ℓ`, which is at least `φ(N) log 2` for every
choice of `D`, `M` and `ℓ`: Corollary 4 gives
`h(E) ≤ C_2 (15/16)^{ω(N)} log(ω(N) + 2) φ(N)`, which is `o(φ(N))` when `ω(N) → ∞`.
Pasten's bound is already `o(N)` along some sequences, with a saving of at most
`O(log log N)`.

**Corollary 5 (few primes).** For `ω(N) ≤ k` and `N` large in terms of `ε` and `k`,
`h(E) ≤ (1/12 + ε)(ψ(N)/2^{ω(N)}) log(4√ℓ_4(N))`, with `ℓ_4(N)` at most the `(k+4)`-th
prime. This has the order `N` of Pasten's bound. When `|W'| = 1` we claim no better
constant. For bounded `ω(N)` Pasten's bound may be the smaller one; his constant is not
stated, so we do not compare.

## What is not proved

- No bound `o(N)` for all curves: for prime power conductors the order `N` remains. When
  `|W'| = 1` the quotient curve saves nothing.
- No power saving `N^{1−δ}` and no subexponential bound.
- Nothing for Shimura curves (`D > 1`) and nothing new for Frey curves.
- The constants `C`, `C_0` and `N_ε` are not computed.

## Status

The proofs use cited statements that we did not re-prove. All of them use the set-up of
Pasten's paper on Shimura curves (Section 1 of `proof.md`). Theorems 2 and 3 and
Corollaries 4 and 5 use three further statements from that paper, (1.1) to (1.3), and
the bound `2√ℓ` for Hecke eigenvalues at a prime `ℓ`. Lemma
4.2 uses the trace estimate of Serre and of Conrey, Duke and Farmer, which we read as
quoted in Petrow's paper and not at its source. Theorem 3 and Corollaries 4 and 5 need
only a weaker trace bound, and Theorem 1.1 of Petrow's paper, which we read at its source,
gives one (`proof.md`, Remark 6.2). See `literature-notes.md`. The argument has not been
checked by a specialist. The machine referee reads are listed in `README.md`.
