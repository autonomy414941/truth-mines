# Statements

Throughout, `a < b` are coprime positive integers, `c = a + b`, `R = rad(abc)`,
`W = log R`, and `ω` counts distinct prime factors. `log` is the natural logarithm.

## A. The audit

**Target.** H. Pasten, arXiv:2612.02284v1, Theorem 1.1: `log log c ≪ log R / log log R`.

**Result.** The proof is correct after seven local repairs, given the bound
`∏_{p ∣ abc} v_p(abc) ≪ R³` that the paper cites from Pasten, "Shimura curves and the abc
conjecture". The repairs and the ledger are in `audit.md`. No statement of Zhang's
preprint and no linear form in logarithms is used in the proof.

## B. Explicit forms

Proofs are in `proof.md`. Notation: `c_m = 3.1 (m+1) 2^m`, `ρ_m = 5/2 + 3/m`.

**Theorem 1 (parametric inequality).** Let `z ≠ 1` be rational with
`|z| = ∏_k α_k^{e_k}`, distinct primes `α_k` (at least one), non-zero integers `e_k`, and
put `A = max |e_k|`, `h_z = Σ |e_k| log α_k`, `W_z = Σ log α_k`. Let `Q_0 ≥ 2` be an
integer coprime to all `α_k`, and let `d ≥ 8192` be an integer with
`z ≡ 1 (mod Q_0^d)`. Let `m ≥ 2`, `μ ≥ 1` and
`1 ≤ J ≤ A/4` be integers, `L = #{k : 2μJ|e_k| ≥ A}` and
`Λ = log(66000 m⁶ (1 + A/d) log d)`. Then every real `G` with
`0 < G ≤ min{log Q_0, log J − L log μ − Λ}` satisfies

```
G/2 ≤ 2 ρ_m h_z/((m+1) d) + ((m+2)/(m+1)) W_z/μ + (log Q_0 − G)/(m+1) + c_m.
```

**Theorem 2 (every triple, no outside input).** Let `n ∈ {b, c}`, `Π = abc/n`,
`W_n = log rad(n)`, `W' = log rad(Π)`, `ω' = ω(Π)`. For integers `m ≥ 23` and `μ ≥ 1` and
a real `D_0 ≥ 8192` put `θ = (22 + 24/m)/(m+1)`, `θ' = θ D_0/(D_0 − 1)`,
`T = 2((m+2)/(m+1)) W'/μ + 2c_m`, `X_0 = (W_n + 1 + T)/(1 − θ)` and

```
B = ω' log μ + θ' X_0 + T + log(16 W') + log(12 D_0 m⁶ X_0).
```

Then `log log c ≤ B + log(2B)`.

**Corollary 3.** If `log log R ≥ 47` and `m = ⌊log log R⌋`, then

```
log log c ≤ ω(abc) log m + 25 (log R)/m ≤ (2 log log log R + 26) (log R)/(log log R).
```

Theorems 1 and 2 and Corollary 3 use neither the product of valuations nor the prime
number theorem nor linear forms in logarithms.

**Theorem 4 (with the product of valuations).** Suppose
`∏_{p ∣ abc} v_p(abc) ≤ K_0 R^{κ_0}` with `K_0 ≥ 1`. With the notation of Theorem 2, for
integers `m ≥ 23`, `μ ≥ 1` and reals `D_0 ≥ 8192` and `0 < η < 1/2`,

```
log log c ≤ log(2W') + B_3/(1 − 2η) + sqrt((κ_0 W + log K_0) log μ / (η (1 − 2η))),
B_3 = log(8μ) + log(12 D_0 m⁶ X_0) + θ' X_0 + T + log(1/η) + log(1 + log(2W')).
```

**Corollary 5 (the constant of Theorem 1.1).** If the product bound holds for all triples
with fixed `κ_0` and `K_0`, then for every `ε > 0` and all large `R`

```
log log c ≤ (22 log 2 + ε) min{log rad(b), log rad(c)}/log log R + ε (log R)/(log log R).
```

In particular `limsup (log log c)(log log R)/(log R) ≤ 11 log 2 < 7.63`. The threshold for
`R` depends on `ε`, `κ_0` and `K_0`. The constant `K_ε` of the cited theorem is not given
explicitly there, so this threshold is not explicit.

## C. What is not claimed

- Corollary 3 is weaker than Theorem 1.1 of the paper by the factor `log log log R`. Its
  point is that it needs no outside input and that every constant is explicit.
- The threshold `log log R ≥ 47` means `R ≥ exp(e^47)`. The bound of Corollary 3 is below
  `(1/3) log R` only when `log log R` exceeds about `106`.
- The denominator `log log R` is not improved. `proof.md`, Section 9 records where it
  comes from in this bookkeeping and which three points are open. It does not prove that
  the method cannot do better.
- Number fields and equations with more than three terms were not attempted.
