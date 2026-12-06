# Proofs

Notation is that of `statement.md`. "GF–P" is arXiv:2503.10443v2 and "Wilms" is
arXiv:1605.00847v3; `literature-notes.md` says where each cited statement stands in the
source.

## 1. Conventions and cited facts

We write `h = ĥ(j(P))` when `P` is fixed, and `log N𝔭` for the logarithm of the norm of a
prime `𝔭` of `O_K`.

**(C1) Arakelov intersection** (GF–P, Sections 3.4–3.5). On the regular arithmetic surface
`𝒳` there is a symmetric bilinear pairing `(D.E)` of Arakelov divisors. For different
points `P, Q ∈ X(K)`, with `D_P`, `D_Q` their closures,

```
(D_P . D_Q) = Σ_𝔭 [D_P . D_Q]_𝔭 log N𝔭 − Σ_{v : K → C} γ_v(P, Q),
```

where `[D_P . D_Q]_𝔭 ≥ 0` is the sum of the local intersection multiplicities above `𝔭`.
The pairing of a fibral divisor above `𝔭` with a divisor is the geometric intersection
number times `log N𝔭`, and the pairing is negative semidefinite on fibral divisors.

**(C2) Adjunction** (GF–P, Theorem 3.1). `(D_P . D_P) + (D_P . ω̂) = 0` for `P ∈ X(K)`.

**(C3)** (GF–P, Theorem 3.2, after Sun). `(ω̂ . ω̂) ≥ 0`, since `g ≥ 2` and `𝒳` is minimal.

**(C4) Heights as intersection numbers** (GF–P, Section 5.1, proof of Theorem 1.2, which first drops
the assumption `P ≠ Q`). For every `P ∈ X(K)` there is a fibral Arakelov divisor `Ψ_P`
such that for all `P, Q ∈ X(K)`

```
(I1)  ĥ(j(P)) = 4g(g−1)(D_P . ω̂) − (ω̂ . ω̂) + Ψ_P^2,
(I2)  ⟨j(P), j(Q)⟩ = 2(g−1)((D_P + D_Q) . ω̂) − 4(g−1)^2 (D_P . D_Q) − (ω̂ . ω̂) + (Ψ_P . Ψ_Q),
```

and `−φ ≤ Ψ_P^2 ≤ 0`, `|(Ψ_P . Ψ_Q)| ≤ φ`. Here `(I1)` is `(I2)` for `Q = P` together with
(C2).

**(C5) Green functions** (Wilms, Section 2.2; GF–P, Sections 2.1–2.2). Let `Y` be a compact
Riemann surface of genus `g ≥ 1`. On holomorphic forms put `(α, β) = (i/2)∫_Y α ∧ conj(β)`,
let `(α_k)` be an orthonormal basis and `μ = (i/2g) Σ_k α_k ∧ conj(α_k)`; `∫_Y μ = 1`. The
Arakelov–Green function `G : Y × Y → R_{≥0}` is the unique function with: `G^2` is smooth
on `Y × Y`; `G(P, Q) > 0` for `P ≠ Q`, and `G(·, Q)` has a simple zero at `Q`;
`∂_P ∂̄_P log G(P, Q)^2 = 2πi μ(P)` for `P ≠ Q`; `∫_Y log G(P, Q) μ(P) = 0`. It is
symmetric. We write `γ = log G` and `dd^c = (i/2π) ∂∂̄`, so that `dd^c log|z|^2 = δ_0`.
In this notation, for fixed `Q`,

```
(G)   dd^c_P log G(P, Q)^2 = δ_Q − μ      as currents on Y.
```

Hence for every smooth real function `w` on `Y` and every `P ∈ Y`

```
(R)   w(P) = ∫_Y w μ + ∫_Y log G(P, Q)^2 dd^c w(Q).
```

**(C6) The diagonal** (Wilms, Section 2.2, the formula for `h_Δ`, where Arakelov is cited).
`‖1‖(P_1, P_2) = G(P_1, P_2)` is a hermitian metric on `O(Δ)` over `Y × Y`, with curvature
form

```
h_Δ = p_1^*μ + p_2^*μ − (i/2) Σ_k ( p_1^*α_k ∧ conj(p_2^*α_k) + p_2^*α_k ∧ conj(p_1^*α_k) ).
```

"Curvature form" is taken in the convention of the third property in (C5): the curvature
form of `O(Q)` with `‖1‖ = G(·, Q)` is `μ`. So `dd^c log G^2 = −h_Δ` on `Y × Y` off the
diagonal. Since `G` is a smooth metric on `O(Δ)`, near a point of the diagonal
`G(P_1, P_2)^2 = |z(P_1) − z(P_2)|^2 e^{ρ(P_1, P_2)}` with `z` a local coordinate and `ρ`
smooth.

**(C7) Upper bound** (Wilms, Corollary 1.5; GF–P, Theorem 2.3).
`sup γ < (1/(24g)) max{6, g+1} δ(Y) + (3g/4) log g + 4`. Also `sup γ ≥ 0`, because
`∫ γ(P, Q) μ(P) = 0`.

**(C8) Isometries.** Each `σ ∈ Aut_K(X)` acts on `J` by a group automorphism with
`ĥ(σz) = ĥ(z)`. Indeed every `τ ∈ Aut_K(X)` maps the image `W_{g−1}` of the symmetric power
in `Pic^{g−1}` to itself. A symmetric theta divisor is `Θ = W_{g−1} − η` with `2η = ω`, and
`τ(Θ) = W_{g−1} − τ(η)` is its translate by the point `η − τ(η)`, which is killed by `2`.
By the theorem of the square `2τ(Θ)` is linearly equivalent to `2Θ`. For `τ = σ^{-1}` this
says that the pull-back of `2Θ` by `σ` is linearly equivalent to `2Θ`, and `ĥ` depends only
on the class of `2Θ`; so `ĥ(σz) = ĥ(z)`. (For points `j(P)` this is GF–P, Lemma 5.1.)
Consequently `⟨σz, σw⟩ = ⟨z, w⟩`.

**(C9) Extension to the model** (GF–P, Section 3.2). The minimal regular model `(𝒳, π, i)`
of `X` is unique up to isomorphism of integral models. For `σ ∈ Aut_K(X)` the triple
`(𝒳, π, i ∘ σ)` is again a minimal regular model, so there is an automorphism of `𝒳` over
`O_K` that restricts to `σ` on the generic fibre. We denote it by `σ` as well. It maps
`D_Q` to `D_{σQ}`.

## 2. Proof of Lemma 1

Fix an embedding `K → C` and put `Y = X(C)`. Let `U(σ) = (σ^{-1})^*` on `H^1(Y, C)`; this
is a representation of `H`, defined over `Q`.

*The character.* For `σ ≠ 1`, Proposition 4 gives `∫_Y ν_σ = 2 − F_σ`; its proof in
Section 5 does not use Lemma 1. By the definition of
`ν_σ`, `∫_Y ν_σ = Σ_k ((α_k, σ^*α_k) + (σ^*α_k, α_k))`, which is twice the real part of the
trace of `σ^*` on `H^0(Y, Ω^1)`. By the Hodge decomposition this is the trace of `σ^*` on
`H^1(Y, C)`. Since `F_σ = F_{σ^{-1}}`, `tr U(σ) = 2 − F_σ = χ(σ)`, and `tr U(1) = 2g`. The
number of fixed points on `Y` is the number over an algebraic closure of `K`.

*Positivity and rank.* Choose a hermitian inner product on `H^1(Y, C)` for which `U` is
unitary, and on `End(H^1(Y, C))` put `(M, N) = tr(M^* N)/(2g)`. Then

```
(U(σ), U(τ)) = tr(U(σ)^{-1} U(τ))/(2g) = χ(σ^{-1}τ)/(2g) = A(σ, τ).
```

So `A` is the Gram matrix of the vectors `U(σ)`. It is positive semidefinite, its diagonal
entries are `1`, and its rank is the dimension of the span of the `U(σ)`, that is, of the
image of `C[H]` in `End(H^1(Y, C))`. As `U` is defined over `Q`, this is the dimension over
`Q` of the image of `Q[H]` in `End(H^1(Y, Q))`. The algebra `End(J) ⊗ Q` acts faithfully on
`H_1(Y, Q)`, the dual of `H^1(Y, Q)`; the kernel of `Q[H]` on the dual is the image of the
kernel under `σ ↦ σ^{-1}`. So the rank is `dim_Q Λ_H`. For `σ ≠ τ`,
`A(σ, τ) = (2 − F)/(2g) ≤ 1/g` with `F = F_{σ^{-1}τ} ≥ 0`.

*Eigenvalues.* For an irreducible character `χ_ρ` of degree `d_ρ`, right multiplication by
the central idempotent `(d_ρ/n) Σ_σ χ_ρ(σ^{-1}) σ` on `C[H]` has the matrix
`(d_ρ/n) χ_ρ(σ^{-1}τ)` in the basis `H`. So `(χ_ρ(σ^{-1}τ)) = (n/d_ρ) P_ρ`, with `P_ρ` the
orthogonal projector onto a space of dimension `d_ρ^2`, and the `P_ρ` are mutually
orthogonal. With `χ = Σ_ρ m_ρ χ_ρ` we get `A = Σ_ρ (n m_ρ/(2g d_ρ)) P_ρ`. So the nonzero
eigenvalues of `A`, with multiplicity, are the numbers `n m_ρ/(2g d_ρ)` for the `ρ` with
`m_ρ > 0`, each taken `d_ρ^2` times.

*The sum under `(G0)`.* `Σ_σ χ(σ) = n dim H^1(Y, C)^H = 2n · genus(X/H) = 0`, so
`Σ_{σ ≠ 1} κ_σ = (0 − 2g)/(2g) = −1`.

## 3. Proof of Theorem 2

By Lemma 1, `A` is a real positive semidefinite matrix of rank `R_H` with unit diagonal
and all other entries at most `1/g < 1`. Such a matrix is the Gram matrix of vectors
`u_σ` in `R^{R_H}`. So there are `n` different unit vectors in `R^{R_H}` whose pairwise
angles are at least `arccos(1/g)`.

Let `r ≥ 2` and suppose `r ≥ R_H`. Embedding `R^{R_H}` in `R^r` we get a set `U` of `n`
different unit vectors in `R^r` with smallest angle at least `arccos(1/g)`. So
`θ(r, n) ≥ arccos(1/g)`, that is `τ(g, r, n) = cos θ(r, n) − 1/g ≤ 0`.

Let `r = 1`. If `R_H ≤ 1`, every `U(σ)` is a multiple `c_σ` of the identity. Then `c_σ` is a
root of unity, and `c_σ = χ(σ)/(2g)` is rational, so `c_σ = ±1`; and `U` is injective,
because `χ(σ) ≤ 2 < 2g` for `σ ≠ 1`. Hence `n ≤ 2`. So `n ≥ 3` gives `R_H ≥ 2 > r`.

*Independence modulo constants.* Let `σ_1, …, σ_m ∈ H` have linearly independent images
in `End(J) ⊗ Q`, and suppose `Σ n_i σ_i ∘ j` is constant for integers `n_i`. Then
`Σ n_i σ_i` kills every `j(P) − j(Q) = 2(g−1)[Q − P]` with `P, Q` points of `X` over an
algebraic closure `K̄`. These classes generate `2(g−1) J(K̄)`, which is `J(K̄)`. So
`Σ n_i σ_i = 0` in `End(J)`, and all `n_i = 0`.

## 4. Proof of Proposition 3 (finite places)

Let `𝔭` be a prime, `π` a uniformiser of the local ring `O_{K,𝔭}`, `R` the completion of
`O_{K,𝔭}`, `v` the valuation and `k` the residue field. Let `p` be the point where `D_P` meets the fibre of
`𝒳` above `𝔭`. It is a `k`-rational point.

*The local ring.* Let `O` be the local ring of `𝒳` at `p`. It is regular of dimension `2`.
The section `D_P` gives a surjection `O → O_{K,𝔭}` whose kernel is a prime of height `1`,
hence principal, generated by some `t`. As `O/(t)` is a discrete valuation ring with
uniformiser the image of `π`, the maximal ideal of `O` is `(π, t)`. The completion of `O`
is then a quotient of `R[[t]]`, and it has dimension `2`, like the domain `R[[t]]`; so it
is `R[[t]]`, with `D_P` given by `t = 0`. A section through `p` is given by `t = α`
with `α` in the maximal ideal of `R`, and two different sections `t = α`, `t = β` have
local intersection number the length of `R[[t]]/(t − α, t − β)`, which is `v(α − β)`.

*If `σ(p) ≠ p`.* Then `D_{σP}` meets the fibre at `σ(p) ≠ p`, so `[D_P . D_{σP}]_𝔭 = 0`
(the only possible common point of the two sections above `𝔭` is `p`). For a fixed point
`x`, `σ` maps `D_x` to itself, so `D_x` meets the fibre at a point fixed by `σ`, which is
not `p`. So all terms on the right are `0` as well.

*If `σ(p) = p`.* Then `σ` induces an automorphism `σ^#` of the `R`-algebra `R[[t]]`. Let
`Φ(t) = σ^#(t)` and `Γ(t) = Φ(t) − t`. The section of `σP` is the section of `P` followed
by `σ`, so it is given by `t = Φ(0)`. Hence `[D_P . D_{σP}]_𝔭 = v(Φ(0)) = v(Γ(0))`, and
`Γ(0) ≠ 0` because `σP ≠ P`.

Let `x_1, …, x_q` be the fixed points of `σ` whose sections pass through `p`, given by
`t = α_i`. The `α_i` are pairwise different and different from `0`. The restriction of
`σ` to `D_{x_i}` is an automorphism of `Spec O_K` over `O_K`, hence the identity. So the
homomorphism `ε_i : R[[t]] → R`, `t ↦ α_i`, satisfies `ε_i ∘ σ^# = ε_i`, which gives
`Φ(α_i) = α_i`, that is `Γ(α_i) = 0`.

A power series `Γ ∈ R[[t]]` with `Γ(α) = 0`, `α` in the maximal ideal, is divisible by
`t − α`: write `Γ = Σ a_k t^k`; then
`Γ(t) = Γ(t) − Γ(α) = (t − α) Σ_k a_k (t^{k−1} + α t^{k−2} + … + α^{k−1})`, and the last
sum converges in `R[[t]]`. If `β ≠ α` is another root, the quotient vanishes at `β`,
since `R` is a domain. By induction `Γ(t) = Γ_1(t) Π_i (t − α_i)` with `Γ_1 ∈ R[[t]]`.
Putting `t = 0`,

```
[D_P . D_{σP}]_𝔭 = v(Γ(0)) = Σ_i v(α_i) + v(Γ_1(0)) ≥ Σ_i v(α_i) = Σ_i [D_P . D_{x_i}]_𝔭.
```

Fixed points whose sections do not pass through `p` contribute `0`. ∎

*Remark 4.1.* The difference of the two sides is `v(Γ_1(0))`. It can be positive. If `σ` is
the identity on the component of the fibre through `p`, then `π` divides `Γ`; it divides
no `t − α_i`, so it divides `Γ_1`, and the difference is at least `1`.

## 5. Proof of Proposition 4 (complex places)

Let `x_1, …, x_F` be the fixed points of `σ` and define, for `P` not fixed,

```
2 u(P) = Σ_i log G(P, x_i)^2 − log G(P, σP)^2.
```

*`u` is smooth.* Away from the fixed points both terms are smooth, by (C5). Near `x_i`
take a coordinate `z` centred at `x_i`. If `z ∘ σ = z + c z^k + …` with `k ≥ 2` and
`c ≠ 0`, then `z ∘ σ^m = z + m c z^k + …` for all `m`, which contradicts the finite order
of `σ`; and `z ∘ σ = z` near `x_i` would give `σ = 1`. So `z ∘ σ − z` has a simple zero at
`x_i`. By (C6), `log G(P, σP)^2 = log|z(P) − z(σP)|^2 + ρ(P, σP)`, which differs from
`log|z(P)|^2` by a smooth function; so does `log G(P, x_i)^2`. Hence `u` extends to a
smooth function on `Y`.

*Its Laplacian.* The map `(1, σ) : Y → Y × Y` is holomorphic and sends the complement of
the fixed points to the complement of the diagonal. By (C6),
`dd^c log G(P, σP)^2 = −(1, σ)^* h_Δ` there. Now `σ^*μ = μ`, because `(σ^*α_k)` is again an
orthonormal basis. So `(1, σ)^* h_Δ = 2μ − ν_σ` with
`ν_σ = (i/2) Σ_k (α_k ∧ conj(σ^*α_k) + σ^*α_k ∧ conj(α_k))`. With (G),

```
dd^c (2u) = −F μ + 2μ − ν_σ = (2 − F) μ − ν_σ
```

away from the fixed points, hence on `Y`, both sides being smooth.

*Mass and size of `ν_σ`.* Integrating, `∫_Y dd^c(2u) = 0` gives `∫_Y ν_σ = 2 − F`. For
`(1,0)`-forms `a, b` at a point, `(i/2)(a ∓ b) ∧ conj(a ∓ b) ≥ 0` gives
`±(i/2)(a ∧ conj(b) + b ∧ conj(a)) ≤ (i/2)(a ∧ conj(a) + b ∧ conj(b))`. Summing over
`a = α_k`, `b = σ^*α_k` we get `−2gμ ≤ ν_σ ≤ 2gμ`.

*The formula.* Apply (R) to `w = 2u`. Since `∫_Y γ(P, Q) μ(Q) = 0`,

```
u(P) = ∫_Y u μ − ∫_Y γ(P, Q) ν_σ(Q),        ∫_Y u μ = − ∫_Y γ(Q, σQ) μ(Q).
```

*The bound.* Let `S = sup γ ≥ 0`. First, `∫_Y γ(Q, σQ) μ(Q) ≤ S`. Second, `γ − S ≤ 0` and
`ν_σ ≥ −2gμ` give `(γ(P, Q) − S) ν_σ(Q) ≤ 2g (S − γ(P, Q)) μ(Q)`, so

```
∫_Y γ(P, Q) ν_σ(Q) = ∫_Y (γ(P, Q) − S) ν_σ(Q) + S (2 − F) ≤ 2g S + (2 − F) S.
```

Together, `u(P) ≥ −S − (2g + 2 − F) S = −(2g + 3 − F) S`. If `F = 0` then
`u(P) = −γ(P, σP) ≥ −S` directly. ∎

## 6. Proof of Theorem 5

Let `x_1, …, x_F` be the fixed points of `σ`, all in `X(K)`, and let `σP ≠ P`; then `P`
is none of the `x_i`. Put

```
E = (D_P . D_{σP}) − Σ_i (D_P . D_{x_i}).
```

*The identity.* Apply (I2) to the pair `(P, σP)` and to the pairs `(P, x_i)`, and
subtract the sum of the latter from the former:

```
⟨j(P), σ j(P)⟩ − ⟨j(P), s_σ⟩
   = 2(g−1)(1 − F)(D_P . ω̂) + 2(g−1)(D_{σP} . ω̂) − 2(g−1) Σ_i (D_{x_i} . ω̂)
     − 4(g−1)^2 E + (F − 1)(ω̂ . ω̂) + (Ψ_P . Ψ_{σP}) − Σ_i (Ψ_P . Ψ_{x_i}).
```

By (I1), `2(g−1)(D_Q . ω̂) = (ĥ(j(Q)) + (ω̂ . ω̂) − Ψ_Q^2)/(2g)` for `Q ∈ X(K)`, and
`ĥ(j(σP)) = h` by (C8). Substituting, the terms in `h` add up to `(2 − F) h/(2g) = κ_σ h`
and the terms in `(ω̂ . ω̂)` to `(F − 1)(1 − 1/g)(ω̂ . ω̂)`. So

```
(6.1)  R_σ(P) = − 4(g−1)^2 E + (F − 1)(1 − 1/g)(ω̂ . ω̂)
               − (1/2g) Σ_i ĥ(j(x_i)) + (1/2g) Σ_i Ψ_{x_i}^2
               + ((F − 1)/(2g)) Ψ_P^2 − (1/2g) Ψ_{σP}^2 + (Ψ_P . Ψ_{σP}) − Σ_i (Ψ_P . Ψ_{x_i}).
```

*The term `E`.* By (C1),

```
E = Σ_𝔭 ( [D_P . D_{σP}]_𝔭 − Σ_i [D_P . D_{x_i}]_𝔭 ) log N𝔭 + Σ_v u_{σ,v}(P),
```

with `u_{σ,v}` the function of Proposition 4 on `X_v`. The first sum is `≥ 0` by
Proposition 3 and (C9). The second is `≥ −a(F) S_∞` by Proposition 4. So
`−4(g−1)^2 E ≤ 4(g−1)^2 a(F) S_∞`.

*The other terms.* By (C3), `(F − 1)(1 − 1/g)(ω̂ . ω̂) ≤ max(F − 1, 0)(1 − 1/g)(ω̂ . ω̂)`.
The two sums over `i` in the second line of (6.1) are `≤ 0`. By (C4),
`((F − 1)/(2g)) Ψ_P^2 − (1/2g) Ψ_{σP}^2 ≤ φ/g`, `(Ψ_P . Ψ_{σP}) ≤ φ` and
`−Σ_i (Ψ_P . Ψ_{x_i}) ≤ F φ`. Adding up, `R_σ(P) ≤ C_σ`. This is the first inequality.

*Two sides under `(G0)`.* Let `x = j(P)`. The quotient map `q : X → X/H` satisfies
`q^* q_* = Σ_{σ ∈ H} σ` on divisors, and `Pic^0` of a curve of genus `0` is trivial; so
`Σ_{σ ∈ H} σ` is `0` on `J`. Hence `Σ_{σ ≠ 1} ⟨x, σx⟩ = ⟨x, −x⟩ = −h`. By Lemma 1,
`Σ_{σ ≠ 1} κ_σ = −1`. The point `s_H = Σ_{σ ≠ 1} s_σ` satisfies `τ(s_H) = s_H` for all
`τ ∈ H`, since `τ(s_σ) = s_{τστ^{-1}}`; so `n s_H = Σ_τ τ(s_H) = 0`, and
`⟨x, s_H⟩ = 0`. Therefore `Σ_{σ ≠ 1} R_σ(P) = −h + h − 0 = 0`. As `P` has trivial
stabiliser and all fixed points are rational, `R_τ(P) ≤ C_τ` for every `τ ≠ 1`. So
`R_σ(P) = −Σ_{τ ≠ 1, σ} R_τ(P) ≥ −Σ_{τ ≠ 1, σ} C_τ`. Every `C_τ` is `≥ 0`: `F_τ ≤ 2g + 2`
because `2 − F_τ = ∫ ν_τ ≥ −2g` (Proposition 4), so `a(F_τ) ≥ 1`; and `S_∞ ≥ 0`,
`(ω̂ . ω̂) ≥ 0`, `φ ≥ 0` by (C7), (C3), (C4). Hence
`Σ_{σ ≠ 1} |R_σ(P)| = 2 Σ_{σ ≠ 1} max(R_σ(P), 0) ≤ 2 C_H`. ∎

*Remark 6.1 (the case `F_σ = 0`).* Then `s_σ = 0` and `κ_σ = 1/g`, and the first
inequality reads `⟨j(P), j(σP)⟩ ≤ h/g + 4(g−1)^2 S_∞ + (1 + 1/g) φ`. This is what the
proof of Theorem 1.2 of GF–P gives for the pair `(P, σP)` before `γ` is bounded by (C7).

*Remark 6.2 (`s_σ` is often torsion).* `σ` fixes each `j(x_i)`, so `σ(s_σ) = s_σ`. If
`X/⟨σ⟩` has genus `0` and `σ` has order `m`, then `Σ_{k<m} σ^k = 0` on `J` as above, so
`m s_σ = 0`. In general `m s_σ` lies in the image of the Jacobian of `X/⟨σ⟩`.

## 7. Proof of Theorem 6 and Corollary 7

Let `P ∈ X(K_0)` have trivial stabiliser, `x = j(P)` and `h = ĥ(x)`. For `w ∈ R^H` put
`w·x = Σ_σ w_σ σ(x)` in `J(K_0) ⊗ R`, on which `ĥ` is a positive definite quadratic form.
Let `G_P = (⟨σx, τx⟩)` be the Gram matrix of the orbit. Then `w^T G_P w = ĥ(w·x)`.

By (C8), `⟨σx, τx⟩ = ⟨x, σ^{-1}τ x⟩`. So `G_P = h A + L + N`, where for `σ ≠ τ` and
`ρ = σ^{-1}τ` we put `L(σ, τ) = ⟨x, s_ρ⟩` and `N(σ, τ) = R_ρ(P)`, and `L`, `N` vanish on the
diagonal. Indeed `A(σ, σ) = 1` and `A(σ, τ) = κ_ρ`. The matrices `L` and `N` are symmetric,
because `s_{ρ^{-1}} = s_ρ`, `κ_{ρ^{-1}} = κ_ρ` and `⟨x, ρ^{-1}x⟩ = ⟨x, ρx⟩`. The operator
norm of a symmetric matrix is at most its largest absolute row sum. Each row of `N`
contains every `R_ρ(P)`, `ρ ≠ 1`, once; so `‖N‖ ≤ 2 C_H` by Theorem 5. Likewise
`‖L‖ ≤ Σ_{ρ ≠ 1} |⟨x, s_ρ⟩| ≤ h^{1/2} B_H` by the Cauchy–Schwarz inequality.

Identify `R^H` with `R[H]`; then `w·x` is the action of `w ∈ R[H]` on `x`. For
`w ∈ V_e = e R[H]` we have `w = e w`, so `w·x = e·(w·x)` lies in `e (J(K_0) ⊗ R)`, a space
of dimension `r_e`. As
`dim V_e = R_e > r_e`, the linear map `w ↦ w·x` on `V_e` has a kernel; let `w` be a unit
vector in it. Then `w^T G_P w = 0`. The matrix `A` commutes with right multiplication by
`e` (both are right multiplications by central elements), so it maps `V_e` to itself, and
`w^T A w ≥ λ_e`. Hence

```
0 = h w^T A w + w^T L w + w^T N w ≥ λ_e h − h^{1/2} B_H − 2 C_H.
```

With `y = h^{1/2}` this is `λ_e y^2 ≤ B_H y + 2 C_H`, so
`y ≤ (B_H + (B_H^2 + 8 λ_e C_H)^{1/2})/(2 λ_e)` and
`h ≤ (2 B_H^2 + 2(B_H^2 + 8 λ_e C_H))/(4 λ_e^2) = (B_H^2 + 4 λ_e C_H)/λ_e^2`.

If `e` is the primitive central idempotent of a `Q`-irreducible representation, then
`V_e ⊗ C` is the sum of the images of the `P_ρ` over its complex constituents `ρ`; these
are conjugate under the Galois group, and `m_ρ`, `d_ρ` are constant on the orbit because
`H^1` is defined over `Q`. So `A` is the scalar `n m/(2g d)` on `V_e` by Lemma 1. ∎

*Corollary 7.* Let `e` be the sum of the primitive central idempotents of `Q[H]` on whose
spaces `A` is not zero; `e ≠ 0` because `tr A = n`. Then `V_e` is the image of `A`,
`R_e = R_H`, `λ_e` is the smallest positive eigenvalue of `A`, and `r_e ≤ rk J(K_0)`. Apply
Theorem 6. ∎

*Remark 7.1 (relation to Manin and Demjanenko).* If `λ_e > 0`, then `e Q[H]` maps
injectively to `End(J) ⊗ Q`. Indeed every complex irreducible constituent `ρ` of `e` has
`m_ρ > 0`, so `e Q[H]` acts faithfully on `H^1(Y, Q)`; by Section 2 the
kernel of `Q[H] → End(J) ⊗ Q` is the image of the kernel on `H^1` under `σ ↦ σ^{-1}`; and
this map sends the simple component of `ρ` to that of its dual, which has the same
multiplicity in `H^1` because `χ` is real. Let `M` be a positive integer with `Me ∈ Z[H]`, and let
`σ_1, …, σ_m` be elements of `H` such that the `e σ_i` form a basis of `e Q[H]`; then
`m = R_e`. The morphisms `(Me) σ_i j` from `X` to the abelian variety `(Me) J` are
linearly independent modulo constants, by the argument of Section 3. The rank of the
group `((Me)J)(K_0)` of `K_0`-points of `(Me)J` is `r_e`: as `e^2 = e`, we have
`(Me) b = M b` for `b` in `(Me)J`, so `((Me)J)(K_0) ⊗ Q = e (J(K_0) ⊗ Q)`. So `r_e < R_e`
is the hypothesis `m > rank` of the theorem of Manin and Demjanenko.

## 8. The classical form of the orbit law (Proposition 8)

**Proposition 8.** Let `σ ≠ 1` in `H`. With absolute heights on `J` over an algebraic
closure `K̄`, there is a constant `c(X, σ)` such that

```
| ⟨j(P), σ j(P)⟩ − κ_σ ĥ(j(P)) − ⟨j(P), s_σ⟩ | ≤ c(X, σ)      for all P ∈ X(K̄).
```

This is the classical computation, and it is not used in the proofs of Theorems 2, 5
and 6. It is the statement that `verify_orbit_height_law.py` tests, on points over
varying quadratic fields. We sketch the proof from the Weil height machine; the two
facts it uses are textbook facts that we did not re-read at a source in this work.

*Sketch.* Let `κ = ω/(2g − 2)` in `Pic(X) ⊗ Q` and `j_κ(P) = [P − κ]`, so that
`j = −(2g − 2) j_κ` in `J(K̄) ⊗ Q`. Write `h_c` for a Weil height of a divisor class `c`.

(W1) Mumford's formula: on `X × X`,
`⟨j_κ(P), j_κ(Q)⟩ = h_κ(P) + h_κ(Q) − h_Δ(P, Q) + O(1)`, where `h_Δ` is a height for the
diagonal. On the diagonal it gives `ĥ(j_κ(P)) = 2g h_κ(P) + O(1)`, because the diagonal
restricted to itself is `−ω`.

(W2) Functoriality and additivity: for a morphism `f`, `h_c ∘ f = h_{f^*c} + O(1)`, and
`h_{c + c'} = h_c + h_{c'} + O(1)`; heights of classes in `Pic ⊗ Q` are defined by
linearity.

The morphism `(1, σ) : X → X × X` pulls the diagonal back to the divisor `Fix(σ)`, which
is reduced, because the derivative of `σ` at a fixed point is not `1` (Section 5). So
`h_Δ(P, σP) = h_{Fix(σ)}(P) + O(1) = Σ_x h_x(P) + O(1)`, and `h_κ(σP) = h_κ(P) + O(1)`
because `σ^*ω = ω`. For a point `x`, the morphism `P ↦ (P, x)` pulls the diagonal back to
`(x)`, so (W1) with `Q = x` gives `h_x(P) = h_κ(P) − ⟨j_κ(P), j_κ(x)⟩ + O(1)`. Summing over
the fixed points,

```
⟨j_κ(P), j_κ(σP)⟩ = (2 − F_σ) h_κ(P) + ⟨j_κ(P), Σ_x j_κ(x)⟩ + O(1)
                 = ((2 − F_σ)/(2g)) ĥ(j_κ(P)) + ⟨j_κ(P), Σ_x j_κ(x)⟩ + O(1).
```

Multiplying by `(2g − 2)^2` gives the claim. The identities (I1), (I2) of Section 1 are
the Arakelov form of (W1): `(D_P . ω̂)` is a height for `ω` and `(D_P . D_Q)` a height for
the diagonal. ∎

Consequently, for real numbers `w_σ`, `ĥ(Σ_σ w_σ σ j(P)) = (w^T A w) ĥ(j(P))` up to
`O(ĥ(j(P))^{1/2} + 1)`. This positive semidefinite form is the one on which the method of
Manin and Demjanenko rests, for the morphisms `σ ∘ j`.

## 9. The plane quartics (Proposition 9)

Let `f_t = x^4 + y^4 + z^4 + t(x^2y^2 + y^2z^2 + z^2x^2)` define a smooth quartic `X_t`,
of genus `3`, and let `H` be the 24 signed permutation matrices of determinant `1`. They
preserve `f_t`. No element other than the identity is a scalar, so `H` embeds in the
projective linear group. The fixed points of a projective linear map other than the
identity lie on a line and a point, or on three points, and `X_t` is not contained in a
line; so `H` acts faithfully on `X_t`.

*The character.* The holomorphic forms on `X_t` are the residues
`ω_ℓ = Res(ℓ Ω/f_t)` with `ℓ` a linear form and
`Ω = x dy∧dz − y dx∧dz + z dx∧dy`. For `σ ∈ H`, `σ^*Ω = det(σ) Ω = Ω` and
`σ^*f_t = f_t`, so `σ^*ω_ℓ = ω_{ℓ∘σ}`. The trace of `σ^*` on `H^0(Ω^1)` is therefore
`tr(σ)`, which is real, and `χ(σ) = 2 tr(σ)`. By Lemma 1, `F_σ = 2 − 2 tr(σ)`;
`verify_orbit_characters.py` confirms this by counting the fixed points of all 23
elements modulo three primes.

*Consequences.* The representation of `H` on `R^3` is absolutely irreducible and not
trivial. So `Σ_σ tr(σ) = 0`, which is `(G0)` by Lemma 1, and `H^1` is twice this
representation: `m = 2`, `d = 3`, so the only nonzero eigenvalue of `A` is
`24·2/(6·3) = 8/3`, with multiplicity `9`. Thus `R_H = 9`, and `Λ_H` is the algebra of
`3 × 3` matrices over `Q`. It lies in `End_K(J) ⊗ Q`. Its three diagonal idempotents cut
`J(X_t)`, up to isogeny over `K`, into three abelian varieties that the cyclic
permutation matrices in `H` exchange; as `g = 3`, each is an elliptic curve. Hence
`J(X_t)` is isogenous over `K` to the cube of an elliptic curve, and its rank over `K` is
a multiple of `3`.

*`τ(3, 3, 24) > 0`.* Let `U` be 24 different unit vectors in `R^3` with smallest angle
`β`. The open caps of angular radius `β/2` around them are disjoint, and each has area
`2π(1 − cos(β/2))`. So `24 · 2π(1 − cos(β/2)) ≤ 4π`, that is `cos(β/2) ≥ 11/12` and
`cos β ≥ 2(11/12)^2 − 1 = 49/72`. Hence `cos θ(3, 24) ≥ 49/72 > 1/3`.

*`τ(3, 6, 24) ≤ 0`.* Let `S` be the `16 × 16` matrix indexed by the words of even weight in
`{0,1}^5`, with `S(u, u) = 0`, `S(u, v) = −1` if `u` and `v` differ in four places and
`S(u, v) = 1` otherwise, that is, if they differ in two places. These words form a group
`W` of order 16 under addition modulo 2, and `S(u, v) = f(u + v)` with `f(0) = 0`,
`f = 1` on the 10 words of weight 2 and `f = −1` on the 5 words of weight 4. So the
eigenvectors of `S` are the characters `w ↦ (−1)^{a·w}` of `W`, where `a` runs over
`{0,1}^5` modulo the word `11111`, and the eigenvalue is `Σ_w f(w)(−1)^{a·w}`. For `a = 0`
it is `10 − 5 = 5`. For `a` of weight 1 the words of weight 2 give `6 − 4 = 2` and those
of weight 4 give `−(1 − 4) = 3`, in all `5`. For `a` of weight 2 the words of weight 2 give
`3 − 6 + 1 = −2` and those of weight 4 give `−(3 − 2) = −1`, in all `−3`. These are all 16
classes of `a`. So `S` has the eigenvalue `5` six times and `−3` ten times, and `1 + S/3`
has the eigenvalue `8/3` six times and `0` ten times. (`verify_orbit_characters.py`
confirms this: `(S − 5)(S + 3) = 0`, `tr S = 0`, and `1 + S/3` has rank `6`.) So `1 + S/3` is
positive semidefinite of rank `6`, with unit diagonal and other entries `±1/3`: it is the
Gram matrix of 16 unit vectors in `R^6`.
With their negatives these are 32 different unit vectors with pairwise inner products at
most `1/3`. Any 24 of them show `θ(6, 24) ≥ arccos(1/3)`, so `τ(3, 6, 24) ≤ 0`. ∎

## 10. The genus 2 family of the height verifier (Proposition 10)

Let `X : y^2 = x^6 + a x^4 + a x^2 + 1` be smooth, `E : v^2 = w^3 + a w^2 + a w + 1`, and

```
t(x, y) = (−x, y),   u(x, y) = (1/x, y/x^3),   φ_1(x, y) = (x^2, y),   φ_2 = φ_1 ∘ u.
```

Heights are absolute in this section. Let `ĥ_E` be the canonical height on `E` for the
divisor `2(O)`, that is
`ĥ_E(Q) = lim 4^{-k} h(w(2^k Q))`, and `⟨·,·⟩_E` its pairing,
`2⟨a, b⟩_E = ĥ_E(a + b) − ĥ_E(a) − ĥ_E(b)`.

**Proposition 10.** `F_t = F_u = 2` and `s_t = s_u = 0`. For every algebraic point `P` of
`X`,

```
ĥ(j(P)) = 2 (ĥ_E(φ_1 P) + ĥ_E(φ_2 P)),
⟨j(P), t j(P)⟩ = 2 (ĥ_E(φ_1 P) − ĥ_E(φ_2 P)),
⟨j(P), u j(P)⟩ = 4 ⟨φ_1 P, φ_2 P⟩_E.
```

So Proposition 8 predicts that the last two quantities are bounded on `X(K̄)`.

*Proof.* The fixed points of `t` are `(0, ±1)`; the two points at infinity are exchanged,
because `y/x^3 ↦ −y/x^3`. A fixed point of `u` has `x = ±1`, since `u` exchanges the points
above `x = 0` with those at infinity. There are two different points with `x = 1`, as the
sextic takes the value `2 + 2a ≠ 0` there, and `u` fixes both. At `x = −1`, `u` changes the
sign of `y`, and `x = −1` is not a root of the sextic unless `a = −1`, which is excluded by
smoothness. In both cases the two fixed points are
exchanged by the hyperelliptic involution, so their sum is a canonical divisor `ω` and
`s = [2ω − 2ω] = 0`.

On `J` the hyperelliptic involution `ι` is `−1`. One checks `(tu)^2 = ι`, hence
`ut = ι tu` and `utu = ι t`; on `J` this is `utu = −t`. Since `φ_1` is the quotient by `t`,
`φ_1^* φ_{1*} = 1 + t` on `J`. Now `φ_{2*} = φ_{1*} u` and `φ_2^* = u^{-1} φ_1^* = u φ_1^*`,
so `φ_2^* φ_{2*} = u (1 + t) u = 1 + utu = 1 − t`. Hence

```
2z = φ_1^* φ_{1*} z + φ_2^* φ_{2*} z      for z in J.
```

(W3) Pull-back and push-forward are adjoint for the Néron–Tate pairings of the canonical
principal polarisations: `⟨φ^* a, z⟩ = ⟨a, φ_* z⟩_E` for `φ : X → E`, `a ∈ E`, `z ∈ J`. This
is the third textbook fact that we use without having re-read it at a source: `φ^*` and
`φ_*` are dual to each other under the principal polarisations, and the pairings are the
canonical heights of the Poincaré bundles. So for `z, z'` in `J`,
`2⟨z, z'⟩ = ⟨φ_{1*} z, φ_{1*} z'⟩_E + ⟨φ_{2*} z, φ_{2*} z'⟩_E`.

The canonical class of `X` is the sum of the two points at infinity, which `φ_1` and
`φ_2` send to `O` and to points with sum `O`. So `φ_{i*} j(P) = −2 φ_i(P)`. With
`z = z' = j(P)` this gives the first formula. Next, `φ_{1*} t = φ_{1*}` and
`φ_{2*} t = φ_{1*} u t = −φ_{1*} tu = −φ_{2*}`, which gives the second. Finally
`φ_{1*} u = φ_{2*}` and `φ_{2*} u = φ_{1*}`, which gives the third. ∎

The verifier computes `ĥ_E` on points with rational `w`-coordinate by six doublings of
`w`; `φ_1(P)` and `φ_2(P)` for `P = (x, √f(x))`, `x` rational, have rational
`w`-coordinates `x^2` and `1/x^2`, and so have their sum and difference, by the chord
formula.

## 11. The averaged criterion (Proposition 11)

Let `V_0 = J(K_0) ⊗ R`, with the positive definite form `ĥ`. Each `σ ∈ H` is an isometry
of `V_0` by (C8), so its adjoint is `σ^{-1}`, the operator `S_μ` is self-adjoint, and for
`v ∈ V_0`

```
(11.1)   ⟨v, S_μ v⟩ = Σ_σ μ(σ) ⟨v, σv⟩  ≥  β_μ ĥ(v).
```

*Part 1.* Put `s_μ = Σ_σ μ(σ)(σ + σ^{-1})/2 ∈ R[H]`. In a unitary representation `ρ` of `H`
of degree `d_ρ` the matrix `ρ(s_μ)` is hermitian, so its smallest eigenvalue is at most
`tr ρ(s_μ)/d_ρ`. Write `H^1(X(C), C) = ⊕ ρ^{m_ρ}`. Then `Σ_ρ m_ρ d_ρ = 2g`, and by Lemma 1

```
Σ_ρ m_ρ tr ρ(s_μ) = Σ_σ μ(σ) χ(σ) = 2g κ_μ,
```

because `χ` is real and `χ(σ) = 2g κ_σ` for `σ ≠ 1`. So the numbers `tr ρ(s_μ)/d_ρ`, with the
weights `m_ρ d_ρ/(2g)`, have the mean `κ_μ`. Hence there is `ρ_0` with `m_{ρ_0} > 0` such
that `ρ_0(s_μ)` has an eigenvalue `≤ κ_μ`.

The eigenvalues of `S_μ` on `V_0` are those of `s_μ` on `V_0 ⊗ C`. If `ρ_0` occurred in
`V_0 ⊗ C`, we would get `β_μ ≤ κ_μ`. So `β_μ > κ_μ` implies that `ρ_0` does not occur in
`V_0 ⊗ C`. The character of `V_0 ⊗ C` has rational values, because it comes from the
`Q[H]`-module `J(K_0) ⊗ Q`. So no Galois conjugate of `ρ_0` occurs either. Let `e` be the
primitive central idempotent of `Q[H]` that is the sum of the central idempotents of
`C[H]` of the conjugates of `ρ_0`. Then `e (J(K_0) ⊗ Q) = 0`, that is, `r_e = 0`. Since
`m_{ρ_0} > 0`, Lemma 1 gives `λ_e = n m_{ρ_0}/(2g d_{ρ_0}) > 0` as in Theorem 6.

Let `M` be a positive integer with `Me ∈ Z[H]`. By Remark 7.1 the image of `Me` in
`End(J)` is not zero, so `(Me)J` is a nonzero abelian subvariety, defined over `K_0`. Let
`b` be a `K_0`-point of `(Me)J`, and write `b = (Me)z` with `z ∈ J(K̄_0)`. As `e^2 = e`, we
get `(Me)b = M (Me) z = Mb`. Now `b ∈ J(K_0)`, and the class of `(Me)b` in `J(K_0) ⊗ Q` is
`M e(b ⊗ 1) = 0`. So `Mb` is a torsion point, and so is `b`. The torsion subgroup of the
finitely generated group `J(K_0)` is finite, hence `(Me)J` has finitely many `K_0`-points.
If `(Me) ∘ j` were constant, `Me` would vanish on all differences `j(P) − j(Q)`, which
generate `J`. ∎

*Part 2.* Let `v = j(P)` and `h = ĥ(v)`. For `σ` in the support of `μ`, `σP ≠ P`, the fixed
points of `σ` lie in `X(K)`, and `σv = j(σP)`. Theorem 5 and the Cauchy–Schwarz inequality
give `⟨v, σv⟩ ≤ κ_σ h + ĥ(s_σ)^{1/2} h^{1/2} + C_σ`. Multiply by `μ(σ)`, sum, and use (11.1):
`β_μ h ≤ κ_μ h + B_μ h^{1/2} + C_μ`. With `a = β_μ − κ_μ > 0` and `y = h^{1/2}` this is
`a y^2 ≤ B_μ y + C_μ`, so `y ≤ (B_μ + (B_μ^2 + 4a C_μ)^{1/2})/(2a)` and
`h ≤ (2 B_μ^2 + 2(B_μ^2 + 4a C_μ))/(4a^2) = (B_μ^2 + 2a C_μ)/a^2`. ∎

*Remark 11.1 (comparison with Prakash).* If `F_σ = 0`, then `s_σ = 0`, `κ_σ = 1/g` and
`C_σ = 4(g−1)^2 S_∞ + (1 + 1/g) φ`. With the bound (C7) for each `S_v`, summed over the
`[K:Q]` embeddings, `C_σ ≤ M(X)/(2g)` for the constant `M(X)` of GF–P. So for `μ` supported
on elements without fixed points and `K_0 = K`, the first inequality of part 2 reads
`(β_μ − 1/g) h ≤ M(X)/(2g)`, which is the bound `h ≤ M(X)/(2(g β_μ − 1))` of Prakash. The
second inequality of part 2 is weaker by a factor `2` when `B_μ = 0`.

*Remark 11.2 (the threshold can be lower).* Let `K_0` be a number field that contains a
primitive sixth root of unity `ζ`, let `c ∈ K_0` be nonzero, `X : y^2 = x^6 + c` and
`σ(x, y) = (ζx, y)`. Then `σ` acts on the differentials `dx/y`, `x dx/y` with the
eigenvalues `ζ`, `ζ^2`, so `χ(σ) = 0`, `F_σ = 2` (the two points with `x = 0`) and
`κ_σ = 0`. The quotients of `X` by `(x, y) ↦ (−x, −y)` and by `(x, y) ↦ (−x, y)` are
elliptic curves `E_1`, `E_2` over `K_0`, and `J` is isogenous over `K_0` to `E_1 × E_2`;
`σ` has order `6` on `E_1` and order `3` on `E_2`. Let `μ = δ_σ`, so that
`S_μ = (σ + σ^{-1})/2`. If `E_2(K_0)` is finite and `E_1(K_0)` is not, then `S_μ` is the
scalar `cos(π/3) = 1/2` on `V_0`. So `β_μ = 1/2 > κ_μ = 0`, and part 2 applies with
`K = K_0(√c)`, which contains the two fixed points, while `β_μ > 1/g = 1/2` fails. We did
not look for a value of `c` with these ranks.
