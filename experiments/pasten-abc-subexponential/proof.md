# Explicit forms of Pasten's determinant argument

This file proves the statements of `statement.md`. It uses two results of
arXiv:2612.02284v1 (called "the paper") as they stand: Lemma 2.1 (injectivity) and the
construction in the proof of Lemma 3.1. `audit.md` records our check of both. Everything
else is proved here. Sections 1 to 6 use no other outside result. Sections 7 and 8 use the
bound for the product of valuations, which is stated there as a hypothesis.

## Conventions

- `log` is the natural logarithm, `‖x‖` is the distance from a real `x` to the nearest
  integer, and `e(x) = exp(2πix)`.
- For an integer `Q ≥ 2`, a rational number is a *Q-unit* if its reduced numerator and
  denominator are coprime to `Q`. For rationals `x, y` whose denominators are coprime to
  `Q`, the congruence `x ≡ y (mod Q^k)` means that `Q^k` divides the numerator of
  `x − y`. Such an `x` has a residue class modulo `Q`.
- For a finite set `S` and `ψ: S → Q`, not identically zero, `h_S(ψ) = log max_s |x_s|`,
  where `(x_s)` are coprime integers proportional to `(ψ(s))`. So `h_S(ψ) ≥ 0`.
- `m ≥ 2` is an integer, `q` is a prime, `v_0, …, v_{m−1}` are integers with
  `v_i ≡ i (mod m)`, `D = (m+1)q`, `K = D + q`,
  `V = {(x, y) ∈ Z × Z^m_{≥0} : |y| ≤ K, 0 ≤ mqx + v·y < K}`, and `S = V ∪ (V + (1, 0))`.
- `c_m = 3.1 (m+1) 2^m` and `ρ_m = 5/2 + 3/m`.

## 1. Lemma H: the height inequality with a constant

**Lemma H.** Suppose `|v_i| ≤ mq/2` for all `i`. Let `Q ≥ 2` be an integer, and let
`z, w_0, …, w_{m−1}` be rational Q-units with `z ≠ 1` and `z ≡ 1 (mod Q^q)`. Let `t ≥ 0`
be real, and let `ρ_*, ρ_0, …, ρ_{m−1}` be positive integers, coprime to `Q` and at most
`e^t`, with `ρ_i w_i ≡ ρ_* (mod Q)`. Then `ψ(x, y) = z^x w^y` satisfies

```
(log Q − t)/2  ≤  h_S(ψ)/D + t/(m+1) + c_m.
```

This is Lemma 3.1 of the paper with `O(m 2^m)` replaced by `c_m`, and with `t = 0`
allowed.

*Proof.* If `t > log Q` the left side is negative and the right side is not, so let
`t ≤ log Q`. Put `n = x + ⌈K/2⌉`.

*Sizes on S.* On `V`, `x + v·y/(mq)` lies in `[0, K/(mq)) = [0, 1 + 2/m)`. So on `S` it
lies in `[0, 2 + 2/m)`. Since `|v·y| ≤ (mq/2)|y|`, this gives `−|y|/2 ≤ x < 3 + |y|/2`.
Hence `n ≥ 0` and `n + |y| ≤ 2K + 4`.

*The matrix.* Let `(b_s)` be the coprime integers proportional to `(ψ(s))`. As in the
paper, the rows are

```
A_{r,ν}(s) = C(n, r) C(y, ν)                      for qr + |ν| < D,
C_β(s)     = b_s C(y, β) ρ_*^{K−|y|} ρ^{y−β}      for |β| < D/2  (zero unless y ≥ β),
```

with one column for each `s = (x, y) ∈ S`. Let `N_0` and `N_1` be the numbers of rows of
the two kinds and `N = N_0 + N_1`. The paper shows two facts, and both arguments hold for
`t ≥ 0` without change:

1. The `N` rows are linearly independent. So some `N × N` minor `Δ` is not zero.
2. `Q^E` divides `Δ`, where `E = Σ_β (D − |β|)`.

*Entries.* `0 ≤ A_{r,ν}(s) ≤ 2^{n+|y|} ≤ 2^{2K+4}`. Also `|b_s| ≤ e^{h_S(ψ)}`,
`C(y, β) ≤ 2^K`, and the correction factors contribute at most `e^{t(K−|β|)}`, so
`|C_β(s)| ≤ 2^K exp(h_S(ψ) + t(K − |β|))`.

*Counts.* Write `ν = 2β + η` with `η ∈ {0,1}^m`. Then `|β| < D/2`, and `r` takes at most
`m + 1` values, so `N_0 ≤ (m+1) 2^m N_1`. Also `N ≤ (m+2) C(D+m−1, m) ≤ (m+2) 2^{D+m−1}`.
Since `D ≥ 2(m+1)`, this gives `log N ≤ (1.5 D − 2) log 2 + log(m+2) ≤ 1.28 D`, because
`log((m+2)/4) ≤ 0.48 (m+1)`.

*Hadamard.* Each row of the minor has Euclidean norm at most `√N` times its largest
entry. So

```
E log Q ≤ log|Δ| ≤ (N/2) log N + N_0 (2K+4) log 2 + N_1 (h_S(ψ) + K log 2) + t Σ_β (K − |β|).
```

Write `K − |β| = (D − |β|) + q` and use `D − |β| > D/2` and `log Q − t ≥ 0`:

```
N_1 (D/2)(log Q − t) ≤ N_1 h_S(ψ) + N_1 q t + (N/2) log N + N_0 (2K+4) log 2 + N_1 K log 2.
```

Divide by `N_1 D`. Then `q/D = 1/(m+1)`, `(log N)/(2D) ≤ 0.64`, `(2K+4)/D ≤ 10/3` and
`K/D ≤ 4/3`. The terms without `h_S(ψ)` and `t` are at most

```
0.64 ((m+1) 2^m + 1) + (10/3)(log 2)(m+1) 2^m + (4/3) log 2  ≤  2.9505 (m+1) 2^m + 1.5643  ≤  c_m,
```

because `(m+1) 2^m ≥ 12`. ∎

`verify_height_determinant.py` builds this matrix for six explicit data sets, one of them
with `t = 0`, and confirms
independence, the divisibility and the Hadamard line with an exact minor.
`verify_explicit_bounds.py` evaluates the last bracket with exact row counts for
`m = 2, …, 12` and eleven primes `q`.

## 2. Lemma F: points in arcs

**Lemma F.** Let `A ≥ 1` be an integer and let `𝒥` be a set of `N ≥ 1` integers that are
distinct modulo `A`. Let `0 < ξ ≤ 1/2` and `L = ⌈1/(2ξ²)⌉`. Call an integer `r` *bad* if
there is a real `γ` with `‖rj/A − γ‖ ≥ ξ` for every `j ∈ 𝒥`. Then every set of `X`
consecutive integers contains fewer than `8 L³ (X + A)/N` bad integers.

*Proof.* Let `F(θ) = Σ_{|b|<L} (1 − |b|/L) e(bθ) = (1/L)(sin πLθ / sin πθ)²`. Then
`F ≥ 0`, and `|sin πθ| ≥ 2‖θ‖` gives `F(θ) ≤ 1/(4L‖θ‖²)`. Put
`S_b(r) = Σ_{j∈𝒥} e(brj/A)`. For every `γ`,

```
Σ_{j∈𝒥} F(rj/A − γ) = N + Σ_{0<|b|<L} (1 − |b|/L) e(−bγ) S_b(r).
```

Let `r` be bad with witness `γ`. The left side is at most `N/(4Lξ²) ≤ N/2`. So
`N/2 ≤ 2 Σ_{b=1}^{L−1} |S_b(r)|`, and by Cauchy–Schwarz

```
Σ_{b=1}^{L−1} |S_b(r)|² ≥ N² / (16 (L − 1)).
```

On the other hand `S_b(r)` depends only on `r` modulo `A`, and

```
Σ_{r mod A} |S_b(r)|² = A · #{(j, k) ∈ 𝒥² : b(j − k) ≡ 0 (mod A)} ≤ A N gcd(A, b) ≤ A N b.
```

Split `X` consecutive integers into `⌈X/A⌉` blocks of at most `A` consecutive integers.
In each block the residues modulo `A` are distinct, so the sum of `|S_b(r)|²` over a
block is at most `A N b`. The sum over all of them is at most `(X + A) N b`. Summing over `1 ≤ b < L`, the number of
bad integers among them is at most

```
(X + A) N (L(L−1)/2) · 16 (L−1) / N² = 8 L (L−1)² (X + A)/N < 8 L³ (X + A)/N.  ∎
```

For `ξ = 1/(4m)` we have `L = 8m²` and `8L³ = 4096 m⁶`. The paper's Lemma 4.1 has `ξ^{-3}`
where this lemma has `ξ^{-6}`. The paper gets the better exponent from the Erdős–Turán
inequality. Below, this count enters only through `Λ`, which is a logarithm, so the
weaker exponent costs `3 log m` there, up to an additive constant.

## 3. Lemma P: primes between d/2 and d

**Lemma P.** For every integer `d ≥ 8192` there are at least `(d − 1)/(8 log d)` primes
in `(d/2, d]`.

*Proof.* Let `n ≥ 4096` and `B = C(2n, n)`. Then `B ≥ 4^n/(2n+1)`. For a prime `p`,
`v_p(B) = Σ_k (⌊2n/p^k⌋ − 2⌊n/p^k⌋)`, and each term is 0 or 1. So `p^{v_p(B)} ≤ 2n`, and
`v_p(B) ≤ 1` if `p > √(2n)`. If `2n/3 < p ≤ n` then `v_p(B) = 0`. The product of all
primes up to `x` is at most `4^x`: this follows by induction from the fact that the
product of the primes in `(k+1, 2k+1]` divides `C(2k+1, k) ≤ 4^k`. Hence

```
4^n/(2n+1) ≤ B ≤ (2n)^{√(2n)} · 4^{2n/3} · (2n)^{π(2n) − π(n)},
```

and so `(π(2n) − π(n)) log(2n) ≥ (2 log 2/3) n − √(2n) log(2n) − log(2n+1)`. The right
side minus `n/4` is about `44.2` at `n = 4096`, and its derivative is at least
`0.2120 − (log(2n) + 2)/√(2n) − 2/(2n+1) > 0.09` for `n ≥ 4096`. So
`π(2n) − π(n) ≥ n/(4 log 2n)` for `n ≥ 4096`.

Take `n = ⌊d/2⌋`. Every prime in `(n, 2n]` lies in `(d/2, d]`, `n ≥ (d−1)/2` and
`2n ≤ d`. ∎

`verify_explicit_bounds.py` confirms both inequalities with a sieve up to `d = 400000`.

## 4. Theorem 1: the parametric inequality

**Theorem 1.** Let `z ≠ 1` be a rational number with `|z| = ∏_k α_k^{e_k}`, where the
`α_k` are distinct primes, there is at least one of them, and the `e_k` are non-zero
integers. Put

```
A = max_k |e_k|,   h_z = Σ_k |e_k| log α_k,   W_z = Σ_k log α_k.
```

Let `Q_0 ≥ 2` be an integer coprime to every `α_k`, and let `d ≥ 8192` be an integer with
`z ≡ 1 (mod Q_0^d)`. Let `m ≥ 2`, `μ ≥ 1` and `J` be integers with `1 ≤ J ≤ A/4`, and put

```
L = #{k : 2μJ|e_k| ≥ A},   Λ = log(66000 m⁶ (1 + A/d) log d).
```

Then every real `G` with `0 < G ≤ min{log Q_0, log J − L log μ − Λ}` satisfies

```
G/2  ≤  2 ρ_m h_z / ((m+1) d) + ((m+2)/(m+1)) W_z/μ + (log Q_0 − G)/(m+1) + c_m.
```

The proof follows Section 5 of the paper with four changes. The index `j` runs up to a
free `J`. The boxes have side `1/μ` with `μ` independent of `m`. The loss `G` is free.
Lemma F and Lemma P replace the Erdős–Turán inequality and the prime number theorem.

*Proof.* Call `k` *small* if `2μJ|e_k| < A` and *large* otherwise. Write
`α^f = ∏_k α_k^{f_k}`.

*Step 1: rounding.* For `1 ≤ j ≤ J` let `f_k(j)` be an integer nearest to `j e_k/A`, and
`p_k(j) = f_k(j) − j e_k/A ∈ [−1/2, 1/2]`. If `k` is small then `|j e_k/A| < 1/(2μ) ≤ 1/2`,
so `f_k(j) = 0` and `p_k(j)` lies in the open interval `(−1/(2μ), 1/(2μ))`. Cover
`[−1/2, 1/2]` by `μ` closed intervals of length `1/μ`, and assign to each large `k` and
each `j` the first of them that contains `p_k(j)`. This sorts the indices `j` into at
most `μ^L` boxes.

*Step 2: residues.* Let `M = ⌊Q_0 e^{−G}⌋`. Since `0 < G ≤ log Q_0`, we have
`1 ≤ M < Q_0` and `M ≥ Q_0 e^{−G}/2`. Sort the `JM` pairs `(j, ρ)` with `1 ≤ j ≤ J` and
`1 ≤ ρ ≤ M` by the box of `j` and by the residue of `ρ α^{f(j)}` modulo `Q_0`. There are
at most `Q_0 μ^L` classes, so one class holds

```
N ≥ JM / (Q_0 μ^L) ≥ J e^{−G} / (2 μ^L) ≥ e^Λ/2 = 33000 m⁶ (1 + A/d) log d
```

pairs. Two pairs of a class with the same `j` have `ρ ≡ ρ' (mod Q_0)`, so `ρ = ρ'`.
Hence the class gives a set `𝒥` of `N` distinct indices in `[1, J]`, each with its `ρ_j`.
They are distinct modulo `A` because `J < A`.

*Step 3: the modulus.* Let `u` be the common residue. Since `α^{f(j)}` is a `Q_0`-unit,
`gcd(ρ_j, Q_0) = gcd(u, Q_0) =: g` for every `j ∈ 𝒥`. Put `Q = Q_0/g` and replace `ρ_j` by
`ρ_j/g`. The new `ρ_j` are positive integers coprime to `Q`, and the products
`ρ_j α^{f(j)}` are congruent modulo `Q` to the Q-unit `u/g`. Since `g ≤ M ≤ Q_0 e^{−G}`,
we get `Q ≥ e^G > 1`, so `Q ≥ 2`. With `t = log Q − G ≥ 0` we have `ρ_j ≤ M/g ≤ e^t`.

*Step 4: the prime.* Apply Lemma F to `𝒥` with `ξ = 1/(4m)`. The interval `(d/2, d]`
holds at most `(d+1)/2` integers, so fewer than `4096 m⁶ ((d+1)/2 + A)/N` of them are bad.
For `d ≥ 8192`, `((d+1)/2 + A)/(d−1) ≤ 1.0002 (1 + A/d)`. With the lower bound for `N`,
the number of bad integers is less than `(d−1)/(8 log d)`. By Lemma P there is a prime
`q ∈ (d/2, d]` that is not bad.

*Step 5: the points.* Fix `j_* ∈ 𝒥`. For `0 ≤ i < m`, since `q` is not bad, there is
`j_i ∈ 𝒥` with `‖q j_i/A − q j_*/A − i/m‖ < 1/(4m)`. Put `λ_i = (j_i − j_*)/A`. Then
`qλ_i = i/m + n_i + ε_i` with an integer `n_i` and `|ε_i| < 1/(4m)`. Put `v_i = i + m n_i`.
Then

```
v_i ≡ i (mod m),   |λ_i − v_i/(mq)| < 1/(4mq),   |v_i| < mq|λ_i| + 1/4 ≤ mq/4 + 1/4 ≤ mq/2,
```

because `|λ_i| < J/A ≤ 1/4`.

*Step 6: Lemma H.* Put `w_i = α^{f(j_i) − f(j_*)}` and `ψ(x, y) = z^x w^y`. The `w_i` and
`z` are Q-units, `z ≠ 1`, and `z ≡ 1 (mod Q^q)` because `Q` divides `Q_0` and `q ≤ d`.
Step 3 gives `ρ_{j_i} w_i ≡ ρ_{j_*} (mod Q)`. Lemma H with `log Q − t = G` gives

```
G/2 ≤ h_S(ψ)/D + t/(m+1) + c_m,   and   t ≤ log Q_0 − G.
```

*Step 7: the height.* Let `δ_{ik} = p_k(j_i) − p_k(j_*)`. Since
`f_k(j_i) − f_k(j_*) = λ_i e_k + δ_{ik}`, the exponent of `α_k` in `|ψ(x, y)|` is

```
n_k = e_k (x + λ·y) + Σ_i y_i δ_{ik}.
```

On `S`, `x + v·y/(mq)` lies in `[0, 2 + 2/m)`, and
`|λ·y − v·y/(mq)| ≤ K/(4mq) = (m+2)/(4m)`. So the range of `x + λ·y` on `S` (its maximum
minus its minimum) is at most `2 + 2/m + (m+2)/(2m) = ρ_m`.

For each `k`, all `p_k(j)` with `j ∈ 𝒥` lie in one interval of length at most `1/μ`: the
central interval if `k` is small, the common box if `k` is large. So `0` and all `δ_{ik}`
lie in one interval `I_k` of length at most `1/μ`. For `y ≥ 0` with `|y| ≤ K`,

```
(1/K) Σ_i y_i δ_{ik} = Σ_i (y_i/K) δ_{ik} + (1 − |y|/K) · 0  ∈  I_k,
```

so the range of `Σ_i y_i δ_{ik}` on `S` is at most `K/μ`.

Multiplying `ψ` by `∏_k α_k^{−min_S n_k}` gives integers. Therefore

```
h_S(ψ) ≤ Σ_k range_S(n_k) log α_k ≤ ρ_m h_z + (K/μ) W_z.
```

Divide by `D = (m+1)q`, use `K/D = (m+2)/(m+1)` and `1/q < 2/d`, and insert into Step 6. ∎

## 5. Theorem 2: every triple, without outside input

Let `a < b` be coprime positive integers and `c = a + b`. Put `H = log c`,
`R = rad(abc)` and `W = log R`. Choose `n ∈ {b, c}` and put

```
Π = abc/n,   W_n = log rad(n),   W' = log rad(Π),   ω' = ω(Π),
```

where `ω` counts distinct prime factors. So `W_n + W' = W`. For integers `m ≥ 23` and
`μ ≥ 1` and a real `D_0 ≥ 8192` put

```
θ  = (22 + 24/m)/(m+1)  (< 1),        θ' = θ D_0/(D_0 − 1),
T  = 2 ((m+2)/(m+1)) W'/μ + 2 c_m,     X_0 = (W_n + 1 + T)/(1 − θ).
```

**Theorem 2.** For every such triple, every `n ∈ {b, c}` and all `m`, `μ`, `D_0` as
above, put

```
B = ω' log μ + θ' X_0 + T + log(16 W') + log(12 D_0 m⁶ X_0).
```

Then `log log c ≤ B + log(2B)`. The parameter `D_0` is there to remove the
rounding factor in the limit of Corollary 5. It changes the bound through `θ'` and the
last logarithm. With `D_0 = 8192` the last term is `log(98304 m⁶ X_0)`.

*Proof.* If `n = c` let `z = −a/b`, and if `n = b` let `z = c/a`. Then `z − 1` is `−c/b`
or `b/a`. So `z ≠ 1`, the primes `α_k` of `|z|` are the primes of `Π`, they are coprime to
`n`, and `h_z = log Π < 2H`. Let `A` be the largest exponent of a prime in `Π`. Three
facts:

- (i) `A ≤ H/log 2`, because `p^A ≤ c`.
- (ii) `H ≤ A W' + log 2 ≤ 2AW'`. Indeed `Π` is divisible by `b > c/2` or by `c`, and
  that factor is at most `rad(Π)^A`. The second inequality holds because `W' ≥ log 2`.
- (iii) `log n > H − log 2`.

*Claim.* Suppose `H ≥ D_0 X_0`, and let `J` be an integer with `1 ≤ J ≤ A/4` and
`L = #{k : 2μJ|e_k| ≥ A}`. Then

```
log J ≤ L log μ + log(95300 m⁶ X_0) + log log H + θ' X_0 + T.        (★)
```

To prove the claim, put `d = ⌊H/X_0⌋ ≥ 8192` and `X = H/d`. Since `H/X_0 ≥ D_0` and
`d > H/X_0 − 1`, we get `X_0 ≤ X ≤ X_0 D_0/(D_0 − 1)`. Let
`Q_0 = ∏_{p | n} p^{⌊v_p(n)/d⌋}`. Then `Q_0^d` divides `n`, which is the numerator of
`z − 1` up to sign, and by (iii)

```
X − 1 − W_n < (log n)/d − W_n ≤ log Q_0 ≤ X.
```

Put `U = θX + T` and `G_1 = log J − L log μ − Λ`, with `Λ` as in Theorem 1. Since
`X ≥ X_0`, we have `X(1 − θ) ≥ W_n + 1 + T`, that is `X − 1 − W_n ≥ U`. So
`log Q_0 > U > 0`. In particular `Q_0 ≥ 2`, and `z ≡ 1 (mod Q_0^d)`. Suppose `G_1 > U`. Then
`G = min{log Q_0, G_1} > U`, and Theorem 1 gives

```
G/2 ≤ 2ρ_m h_z/((m+1) d) + ((m+2)/(m+1)) W'/μ + (log Q_0 − G)/(m+1) + c_m
    < (4ρ_m + 1) X/(m+1) + T/2 = U/2,
```

because `h_z < 2H = 2dX`, `log Q_0 − G ≤ X` and `4ρ_m + 1 = 11 + 12/m`. This contradicts
`G > U`. So `G_1 ≤ U ≤ θ' X_0 + T`. Finally, by (i), `A/d ≤ X/log 2 ≤ 1.4429 X_0`, and
`X_0 ≥ 2c_m > 10⁹`, and `log d ≤ log H`. So `Λ ≤ log(95300 m⁶ X_0) + log log H`. This
proves (★).

*Conclusion.* Put `y = log H`. If `H < D_0 X_0` then `y < log(D_0 X_0) ≤ B`. If
`A ≤ 3` then by (ii) `y ≤ log(4W') ≤ B`. Otherwise take `J = ⌊A/4⌋ ≥ A/8`. Then
`L ≤ ω'`, and (ii) gives `y ≤ log(16 W') + log J`. With (★) and `95300 ≤ 12 D_0` this is
`y ≤ B + log y`. If
`y > 2B` then `y < y/2 + log y`, which is false for every `y > 0`. So `y ≤ 2B`, and then
`y ≤ B + log(2B)`. The same bound holds in the first two cases. ∎

## 6. Corollary 3

**Corollary 3.** If `log log R ≥ 47`, then with `m = ⌊log log R⌋`

```
log log c  ≤  ω(abc) log m + 25 (log R)/m  ≤  (2 log log log R + 26) (log R)/(log log R).
```

*Proof.* Take for `n` the one of `b, c` with the smaller radical, so `W_n ≤ W/2 ≤ W' ≤ W`,
and take `μ = m` and `D_0 = 8192`. Write `B = ω' log m + B_0` and `Φ' = θ'/(1 − θ)`. Then
`θ'X_0 + T = Φ'(W_n + 1) + (1 + Φ')T`.

*The number of primes.* `R` is a product of `ω = ω(abc)` distinct primes, so
`R ≥ ω! ≥ (ω/e)^ω` and `W ≥ ω(log ω − 1)`. The function `x(log x − 1)` increases for `x ≥ 1`. If `ω > 2W/log W` and `log W ≥ 3`,
then `ω(log ω − 1)` exceeds `(2W/log W)(log W − log log W − 0.307) ≥ W`. So
`ω ≤ 2W/log W ≤ 2W/m`.

*The logarithm.* `B_0 ≥ T ≥ 2W'/m ≥ W/m`, so
`log(2B) ≤ log(2B_0) + ω' log m / B_0 ≤ log(2B_0) + 2 log m`.

*The main terms.* For `m ≥ 47` one has `θ ≤ 0.469`, `Φ' ≤ 41.52/m` and `Φ' ≤ 0.8833`.
Since `W ≥ e^m`:

- `Φ'(W_n + 1) ≤ 20.76 W/m + 0.89`.
- `(1 + Φ') · 2((m+2)/(m+1)) W'/m ≤ 3.8452 W/m`.
- `(1 + Φ') · 2c_m ≤ 11.68 (m+1) 2^m ≤ 0.0144 W/m`, because `m(m+1)(2/e)^m` decreases
  for `m ≥ 47`.
- `X_0 ≤ 4.2 W` and `B_0 ≤ W`, so the remaining terms
  `log(16W') + log(98304 m⁶ X_0) + log(2B_0) + 2 log m + 0.89` are at most
  `3 log W + 8 log m + 18`, which is less than `10^{-10} W/m`.

The sum is at most `24.62 W/m`. Theorem 2 gives the first inequality. For the second,
`ω ≤ 2W/log W`, `log m ≤ log log log R` and `W/m ≤ (47/46) W/log W`. ∎

`verify_explicit_bounds.py` evaluates `B_0 + log(2B_0) + 2 log m` from the formula of
Theorem 2 at `W = e^m` for `m = 47, …, 600`, with `W_n` and `W'` replaced by their upper
bounds `W/2` and `W`. The largest value is `24.616 W/m`, at `m = 47`. At `m = 46` the
same evaluation exceeds `25 W/m`. So this proof needs `m ≥ 47`. We do not claim that the
inequality fails below this threshold. The sweep stops at `m = 600`; the proof above
covers every `m ≥ 47`.

## 7. Theorem 4: with the product of valuations

**Hypothesis (P).** For the triple `(a, b, c)` there are real numbers `κ_0 > 0` and
`K_0 ≥ 1` with `∏_{p | abc} v_p(abc) ≤ K_0 R^{κ_0}`.

Pasten ("Shimura curves and the abc conjecture") proves that for every `ε > 0` this holds
for all triples with `κ_0 = 8/3 + ε` and a constant `K_0 = K_ε`. The paper under audit
uses it with `κ_0 = 3`. We did not check that proof.

**Theorem 4.** Assume (P). With the notation of Section 5, for integers `m ≥ 23`,
`μ ≥ 1` and reals `D_0 ≥ 8192` and `0 < η < 1/2`:

```
log log c ≤ log(2W') + B_3/(1 − 2η) + sqrt( (κ_0 W + log K_0) log μ / (η (1 − 2η)) ),
B_3 = log(8μ) + log(12 D_0 m⁶ X_0) + θ' X_0 + T + log(1/η) + log(1 + log(2W')).
```

*Proof.* Put `y = log A` and `Y = κ_0 W + log K_0`. First the two easy cases. If
`H < D_0 X_0` then by (i) `y < log(1.4427 D_0 X_0) ≤ B_3`. If `A^{1−η} < 4μ` then
`y < log(4μ)/(1 − η) ≤ B_3/(1 − 2η)`.

Otherwise put `J = ⌊A^{1−η}/(4μ)⌋`. Then `A^{1−η}/(8μ) ≤ J ≤ A/4`. Every `k` counted in
`L` has `|e_k| ≥ A/(2μJ) ≥ 2A^η`. The product of all `|e_k|` is at most
`∏_{p | abc} v_p(abc)`, so `A^{ηL} ≤ K_0 R^{κ_0}`, that is `L ≤ Y/(ηy)`. By (ii),
`log H ≤ y + s` with `s = log(2W') > 0`, and

```
log log H ≤ log(1 + y) + log(1 + s) ≤ ηy + log(1/η) + log(1 + s).
```

With `log J ≥ (1 − η)y − log(8μ)` and `95300 ≤ 12 D_0`, the claim (★) gives

```
(1 − 2η) y ≤ B_3 + Y log μ / (η y).
```

This is a quadratic inequality in `y`. It gives
`y ≤ B_3/(1 − 2η) + sqrt(Y log μ/(η(1 − 2η)))`. In all cases `log H ≤ y + log(2W')`. ∎

## 8. Corollary 5: the constant in Theorem 1.1 of the paper

**Corollary 5.** Suppose (P) holds for all triples with the same `κ_0` and `K_0`. Then
for every `ε > 0` there is `R_ε`, depending only on `ε`, `κ_0` and `K_0`, such that every
triple `a < b`, `c = a + b` with `R ≥ R_ε` satisfies

```
log log c ≤ (22 log 2 + ε) · min{log rad(b), log rad(c)} / log log R + ε (log R)/(log log R).
```

Here `b` is the larger summand; the bound is not symmetric in `a` and `b`. Since
`min{log rad(b), log rad(c)} ≤ (log R)/2`, this gives

```
limsup (log log c)(log log R)/(log R) ≤ 11 log 2 < 7.63.
```

*Proof.* Take `n` with the smaller radical, `m = ⌊log₂ W − 3 log₂ log W⌋`, `μ = m²`,
`D_0 = W` and a fixed `η`. For large `R` these are admissible: `m ≥ 23` and `W ≥ 8192`.
Then `m = (1 + o(1)) log W/log 2` and `2^m ≤ W/(log W)³`, so
`c_m = O(W/(log W)²)` and `T = O(W/(log W)²)`. Also `θ' = θ W/(W − 1)`, so
`Φ' = θ'/(1 − θ) = (22 + o(1))/m`. With a fixed `D_0` the factor `D_0/(D_0 − 1)` would
remain in the limit; this is why `D_0` grows with `W`. Hence
`θ'X_0 + T = Φ'(W_n + 1) + (1 + Φ')T = (22 log 2 + o(1)) W_n/log W + O(W/(log W)²)`.
The other terms of `B_3` are `O(log W)`, including `log(12 D_0 m⁶ X_0)`, and the square
root is
`O(sqrt(W log log W))` for fixed `η`, `κ_0` and `K_0`. Theorem 4 gives

```
log log c ≤ (22 log 2 + o(1)) W_n / ((1 − 2η) log W) + O(W/(log W)²).
```

Choose `η` with `22 log 2/(1 − 2η) ≤ 22 log 2 + ε/2`. ∎

*Comparison with the paper's choices.* The paper states no value for its constant. It
takes `d = ⌊H/(2W)⌋`, so `H/d ≈ 2W`, and `m = ⌊log W⌋`. With these choices the main
terms of the same bookkeeping are `G/2 ≤ (35 + o(1)) W/m`. Its `G` is
`min{(log A)/4, (log Q_0)/2}`. The second branch has `G ≥ W/2` and is impossible for
large `m`. The first branch gives `log A ≤ (2 · 35 · 4 + o(1)) W/log W`, that is the
constant `280`. This number is our reading of the main terms of the paper's argument. We
did not write out its lower order terms (the number of boxes and the size of the class)
with the paper's choices, so `280` is not a statement proved in this note.

Here the proof of the claim (★) gives `G/2 < (11 + 12/m) X/(m + 1) + T/2` with `X` about
`X_0` and `m ≈ log₂ W`. It bounds `G_1 = log J − L log μ − Λ`, and `log J` is
`(1 − η) log A` up to `log(8μ)`. The result is
`log A ≤ (22 log 2/(1 − 2η) + o(1)) W_n/log W` for fixed `η`, plus terms of lower order
than `W/log W`. The choices differ as follows.

| quantity | paper | here |
| --- | --- | --- |
| bound for the range of `x + λ·y` | 4 | `5/2 + 3/m` |
| `H/d` | about `2 log R` | about `X_0 = (W_n + 1 + T)/(1 − θ)` |
| side of the boxes | `1/m` | `1/m²` |
| loss `G` | `min{(log A)/4, (log Q_0)/2}` | `min{log Q_0, log J − L log μ − Λ}` with `log J ≈ (1 − η) log A` |
| `m` | `⌊log W⌋` | `⌊log₂ W − 3 log₂ log W⌋` |
| modulus term `n` | `c` | the one of `b, c` with the smaller radical |

In units of `(H/d)/(m + 1)` the paper's terms are `16` for the height of `z^x`, `1/2` for
the boxes and `1` for the correction factors, in total `17.5`. With `H/d ≈ 2W` this is
`35 W/(m + 1)`. Here the terms are `4ρ_m = 10 + 12/m` for the height, `1` for the
correction factors and a term of lower order for the boxes, in total about `11`, and
`H/d` is about `X_0`.

The table in the output of `verify_explicit_bounds.py` is an illustration and not part of
a proof. It shows the leading terms of the bound of Theorem 4 divided by `W/log W` for
the chosen inputs `W_n = W' = W/2`, `η = 0.001`, `κ_0 = 3`, `K_0 = 1`, `D_0 = W` at six
values of `log W` from `10³` to `10¹⁰`. The six values fall from 7.94 to 7.640. The limit
for this `η` is `11 log 2/0.998 = 7.640`.

## 9. Where the denominator comes from

In the case `H ≥ D_0 X_0`, for every integer `J` with `1 ≤ J ≤ A/4`, the inequality
`G_1 ≤ U ≤ θ'X_0 + T` from the proof of the claim (★) and
`θ'X_0 + T = Φ'(W_n + 1) + (1 + Φ')T` give

```
log J − L log μ − Λ  ≤  Φ' (W_n + 1) + (1 + Φ') (2((m+2)/(m+1)) W'/μ + 2c_m),
```

where `Φ' = θ'/(1 − θ)` is `(22 + o(1))/m` when `m` and `D_0` grow. Three terms compete.

1. `Φ' W_n` falls with `m` for fixed `W_n`. The number 22 is `2(4ρ_m + 1)` in the limit:
   `4ρ_m` comes from the height of `z^x`, and `1` from the size of the correction factors.
   Both are divided by `D/q = m + 1`.
2. `2c_m = 6.2 (m+1) 2^m` grows with `m`. Most of it is the cost of the `N_0` rows
   `A_{r,ν}` in Hadamard's inequality, spread over the `N_1` rows `C_β`. A better count
   of rows cannot remove the factor `2^m`: the rows with `r = 0` alone give

   ```
   N_0/N_1 ≥ C(D−1+m, m)/C(⌈D/2⌉−1+m, m) = ∏_{i=1}^{m} (D−1+i)/(⌈D/2⌉−1+i) ≥ 2^m (1 + 1/q)^{−m},
   ```

   because each factor is at least `2(D−1+i)/(D−1+2i)` and `i/(D−1+i) < 1/q`. So
   `N_0/N_1 ≥ 2^m/e` when `q ≥ m`. (`verify_explicit_bounds.py` finds
   `N_0/N_1 ≥ 1.55 · 2^m` for `m ≤ 12` and the sampled primes `q ≥ 1009`.)
3. `L log μ + 2(1 + Φ')((m+2)/(m+1)) W'/μ` is the cost of the boxes. With (P), the `J` of
   Theorem 4 and `μ = m²`, the proof of Theorem 4 turns `L log μ` into the square root
   term, and the part with `W'/μ` stays in `T` and has order `W/(log W)²`. Both are of
   lower order than `W/log W` in Corollary 5. Without (P), `L ≤ ω'`, and with `μ = m`
   this term gives the triple logarithm of Corollary 3.

When `W_n` is of the size of `W`, terms 1 and 2 of this upper bound balance at
`m ≈ log₂ W`, which gives `W/log W`. When `W_n` is smaller, term 1 is smaller. This is a
statement about this upper bound. It is not a proof that the construction cannot do
better. Three points are open, and none of them is part of the verified chain.

- *The cut.* The rows `C_β` use `|β| < D/2`. With `|β| < ϑD` for a fixed `0 < ϑ < 1`, the
  gain per row would be at least `(1 − ϑ) D`, and `N_0/N_1` would be about `ϑ^{−m}` when `q` is large compared with `m`. The
  same bookkeeping would then allow `m ≈ log W / log(1/ϑ)` and give a main term about
  `11 W_n log(1/ϑ) / ((1 − ϑ) log W)`, which tends to `11 W_n/log W` as `ϑ → 1`. That
  would change the constant by the factor `2 log 2 ≈ 1.39` and leave the denominator
  `log W`. We did not prove Lemma H for this cut.
- *The prime.* If `q` is taken in `((1 − δ)d, d]` for a fixed `0 < δ < 1`, the factor `4ρ_m`
  becomes `2ρ_m/(1 − δ)`, and the constant 22 becomes `10/(1 − δ) + 2` in the limit, which
  tends to 12 as `δ → 0`. This needs enough primes in such intervals. The prime number
  theorem gives them for large `d`, without an explicit threshold, and `Λ` would change
  by `log(1/δ)`. We did not carry this out.
- *Hadamard.* In the six data sets of `verify_height_determinant.py`, `log|Δ|` is
  between about 7 % and 40 % of the Hadamard bound; the program prints both numbers. Those data
  sets have `m = 2`, so they say nothing about the growth in `m`. How fast the minors
  really grow with `m` is one question that a proof of a better denominator by this
  construction would have to answer. We do not know the answer.

Number fields and equations with more than three terms were not attempted. Theorem 1 is
stated for an arbitrary rational `z`, so it applies to any equation that supplies all
the hypotheses listed in its statement in Section 4.
