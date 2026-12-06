# Statements

Proofs are in `proof.md`. Sources are listed in `literature-notes.md`. "GF–P" is
Garcia-Fritz and Pasten, *Effective Mordell for curves with enough automorphisms*,
arXiv:2503.10443v2.

## 1. Setting

The setting and the normalisations are those of GF–P.

- `K` is a number field and `X` is a smooth, projective, geometrically integral curve over
  `K` of genus `g ≥ 2`. `J` is its Jacobian and `j : X → J` is `P ↦ [ω − 2(g−1)P]`, with
  `ω` the canonical class.
- `ĥ` is the Néron–Tate height on `J` for `2Θ`, normalised to `K`, and
  `2⟨x, y⟩ = ĥ(x+y) − ĥ(x) − ĥ(y)`. So `⟨x, x⟩ = ĥ(x)`.
- `H` is a finite subgroup of `Aut_K(X)` and `n = #H`. It acts on `J` by
  `σ[D] = [σ(D)]`, so `σ(j(P)) = j(σP)`, and it acts on `J(K) ⊗ R` by isometries of `ĥ`.
- For `σ ≠ 1` in `H`: `F_σ` is the number of fixed points of `σ` on `X` over an algebraic
  closure, `κ_σ = (2 − F_σ)/(2g)`, and `s_σ = Σ_{x ∈ Fix(σ)} j(x)`, a point of `J(K)`.
- `χ(1) = 2g` and `χ(σ) = 2 − F_σ` for `σ ≠ 1`.
- `A` is the real symmetric matrix `(χ(σ^{-1}τ)/(2g))` indexed by `H`, and `R_H` is its
  rank.
- `𝒳` is the minimal regular model of `X` over `O_K`, and `(ω̂.ω̂) ≥ 0` is the
  self-intersection of its Arakelov canonical sheaf.
- `φ = Σ_𝔭 φ_𝔭(X) log N𝔭`, with `φ_𝔭(X)` the fibral invariant of GF–P. It is `0` at
  primes where the fibre of `𝒳` is irreducible.
- For an embedding `v : K → C`, `γ_v` is the canonical logarithmic Green function of the
  Riemann surface `X_v`, `S_v = sup γ_v ≥ 0`, and `S_∞ = Σ_v S_v`. By Wilms,
  `S_v < (1/(24g)) max{6, g+1} δ(X_v) + (3g/4) log g + 4`, with `δ` the Faltings invariant.

The constant attached to `σ ≠ 1` is

```
C_σ = 4 (g−1)^2 a(F_σ) S_∞ + max(F_σ − 1, 0) (1 − 1/g) (ω̂.ω̂) + (F_σ + 1 + 1/g) φ,
a(0) = 1,   a(F) = 2g + 3 − F  for F ≥ 1,
```

and `C_H = Σ_{σ ≠ 1} C_σ`, `B_H = Σ_{σ ≠ 1} ĥ(s_σ)^{1/2}`.

`(G0)` is the condition that the quotient curve `X/H` has genus `0`. It holds when
`n > 4(g − 1)`, by the Riemann–Hurwitz formula, and whenever `X` is hyperelliptic and `H`
contains the hyperelliptic involution.

## 2. The matrix `A`

**Lemma 1.** `χ` is the character of `H` on `H^1(X(C), Q)`. The matrix `A` is positive
semidefinite with unit diagonal, and every other entry is at most `1/g`. Its rank `R_H` is
the dimension over `Q` of the image `Λ_H` of the group algebra `Q[H]` in `End(J) ⊗ Q`. Let
`m_ρ` be the multiplicity in `H^1(X(C), C)` of the irreducible complex representation `ρ`
of `H`, of degree `d_ρ`. Then `A = Σ_ρ (n m_ρ/(2g d_ρ)) P_ρ`, with mutually orthogonal
projectors `P_ρ` of rank `d_ρ^2`. So the nonzero eigenvalues of `A`, with multiplicity, are
the numbers `n m_ρ/(2g d_ρ)` for the `ρ` with `m_ρ > 0`, each taken `d_ρ^2` times. Under
`(G0)`, `Σ_{σ ≠ 1} κ_σ = −1`.

## 3. The rank condition of GF–P implies that of Manin and Demjanenko

For integers `r ≥ 1` and `n ≥ 2`, GF–P let `θ(r, n)` be the supremum, over sets `U` of `n`
different unit vectors in `R^r`, of the smallest angle between two elements of `U`. They
put `τ(g, r, n) = cos θ(r, n) − 1/g` for `r ≥ 2` and `τ(g, 1, n) = 1 − 1/g`. Their
Theorem 1.1 bounds `ĥ(j(P))` for `P ∈ X(K)` with trivial stabiliser in `H` when `n ≥ 3`
and `τ(g, r, n) > 0`, where `r = rk J(K)`.

**Theorem 2.** Let `n ≥ 3` and `r ≥ 1`. If `τ(g, r, n) > 0`, then `r < R_H`.

Choose `σ_1, …, σ_m` in `H` whose images form a basis of `Λ_H`. Then `m = R_H`, and the
morphisms `σ_i ∘ j : X → J` are linearly independent modulo constants. So `r < R_H` is the
hypothesis of the theorem of Manin and Demjanenko for these `m` morphisms to `J`. Hence
every curve to which Theorem 1.1 of GF–P applies also satisfies the hypothesis of Manin
and Demjanenko. GF–P write that "it does not seem (to the authors) that either contains
the other". For the set of curves covered, Theorem 2 gives one inclusion. It says nothing
about the size of the bounds: those of GF–P are explicit, and the classical method is not.

The converse fails for pairs `(X, H)`: Proposition 9 gives `R_H = 9` and
`τ(3, 6, 24) ≤ 0`.

## 4. Two local inequalities

**Proposition 3 (finite places).** Let `σ ≠ 1` in `H` have all its fixed points in `X(K)`,
and let `P ∈ X(K)` with `σP ≠ P`. Write `D_Q` for the closure of `Q ∈ X(K)` in `𝒳` and
`[·.·]_𝔭` for the intersection number above a prime `𝔭`. Then, for every `𝔭`,

```
[D_P . D_{σP}]_𝔭  ≥  Σ_{x ∈ Fix(σ)} [D_P . D_x]_𝔭.
```

**Proposition 4 (complex places).** Let `Y` be a compact Riemann surface of genus `g ≥ 1`
with canonical logarithmic Green function `γ`, let `S = sup γ`, and let `σ ≠ 1` be an
automorphism of `Y` of finite order with `F` fixed points. Then for every `P ∈ Y` that is
not fixed by `σ`,

```
Σ_{x ∈ Fix(σ)} γ(P, x) − γ(P, σP)  ≥  − a(F) S.
```

The left side extends to a smooth function `u_σ` on `Y`, and

```
u_σ(P) = − ∫_Y γ(Q, σQ) μ(Q) − ∫_Y γ(P, Q) ν_σ(Q).
```

Here `μ` is the Arakelov form and
`ν_σ = (i/2) Σ_k (α_k ∧ conj(σ^*α_k) + σ^*α_k ∧ conj(α_k))` for an orthonormal basis `(α_k)`
of the holomorphic forms. It satisfies `−2gμ ≤ ν_σ ≤ 2gμ` and `∫_Y ν_σ = 2 − F`.

## 5. The orbit inequality

**Theorem 5.** Let `σ ≠ 1` in `H` have all its fixed points in `X(K)`, and let `P ∈ X(K)`
with `σP ≠ P`. Then

```
⟨j(P), σ j(P)⟩  ≤  κ_σ ĥ(j(P)) + ⟨j(P), s_σ⟩ + C_σ.
```

Assume moreover `(G0)`, that every fixed point of every `σ ≠ 1` in `H` lies in `X(K)`, and
that `P` has trivial stabiliser in `H`. Put
`R_σ(P) = ⟨j(P), σ j(P)⟩ − κ_σ ĥ(j(P)) − ⟨j(P), s_σ⟩`. Then `Σ_{σ ≠ 1} R_σ(P) = 0`, hence

```
− Σ_{τ ≠ 1, σ} C_τ  ≤  R_σ(P)  ≤  C_σ      and      Σ_{σ ≠ 1} |R_σ(P)| ≤ 2 C_H.
```

For `F_σ = 0` the first inequality is the gap principle of GF–P (their Theorem 1.2) for
the pair `P, σP`, with `S_∞` in place of its upper bound. For `F_σ ≥ 1` the coefficient of
`ĥ(j(P))` drops from `1/g` to `(2 − F_σ)/(2g)`.

If `X/⟨σ⟩` has genus `0`, then `s_σ` is a torsion point, so `⟨j(P), s_σ⟩ = 0` and
`ĥ(s_σ) = 0` (Remark 6.2 of `proof.md`).

**Proposition 8 (classical form).** With absolute heights, for every `σ ≠ 1` in `H` there
is a constant `c(X, σ)` with
`|⟨j(P), σ j(P)⟩ − κ_σ ĥ(j(P)) − ⟨j(P), s_σ⟩| ≤ c(X, σ)` for all algebraic points `P` of
`X`.

Proposition 8 is the classical computation behind the method of Manin and Demjanenko,
applied to the morphisms `σ ∘ j`; `proof.md` sketches it from the Weil height machine and
does not use it elsewhere. What Theorem 5 adds is the explicit constant, in the
invariants of GF–P and `(ω̂.ω̂)`.

## 6. Explicit bound in the Manin–Demjanenko range

Let `e ≠ 0` be a central idempotent of `Q[H]`. Put `V_e = e R[H]`, a subspace of
`R^H = R[H]` of dimension `R_e`, which `A` maps to itself. Let `λ_e` be the smallest
eigenvalue of `A` on `V_e`. Let `K_0` be a subfield of `K` over which `X` and the elements
of `H` are defined, and `r_e = dim_Q e (J(K_0) ⊗ Q)`. The rank condition and the points are
taken over `K_0`; the larger field `K` only has to contain the fixed points, and the
heights and the constants `B_H`, `C_H` are those over `K`.

**Theorem 6.** Assume `(G0)` and that every fixed point of every `σ ≠ 1` in `H` lies in
`X(K)`. Let `e` be a central idempotent of `Q[H]` with `λ_e > 0` and `r_e < R_e`. Then every
`P ∈ X(K_0)` with trivial stabiliser in `H` satisfies

```
λ_e ĥ(j(P))  ≤  B_H ĥ(j(P))^{1/2} + 2 C_H,      hence      ĥ(j(P)) ≤ (B_H^2 + 4 λ_e C_H)/λ_e^2.
```

If `e` is the primitive central idempotent of a `Q`-irreducible representation whose
complex constituents have degree `d` and multiplicity `m > 0` in `H^1(X(C), C)`, then
`λ_e = n m/(2g d)`.

**Corollary 7.** Assume `(G0)` and that every fixed point of every `σ ≠ 1` in `H` lies in
`X(K)`. If `rk J(K_0) < R_H`, then every `P ∈ X(K_0)` with trivial stabiliser satisfies the
bound of Theorem 6 with `λ_e` replaced by the smallest positive eigenvalue of `A`.

The hypothesis `r_e < R_e` is the hypothesis of Manin and Demjanenko for the abelian
variety `eJ` and the morphisms `e σ j` (Remark 7.1 of `proof.md`). Under `(G0)`, Theorem 2
shows that Corollary 7 covers every pair `(X, H)` covered by Theorem 1.1 of GF–P: take
for `K_0` their base field and for `K` an extension that contains the fixed points. The
constants are different, and we do not claim that they are smaller.

The points of `X(K_0)` with nontrivial stabiliser are fixed points of elements of `H`
other than the identity.

## 7. Examples

**Proposition 9.** Let `X_t` be a smooth plane quartic
`x^4 + y^4 + z^4 + t(x^2y^2 + y^2z^2 + z^2x^2) = 0` over `K`, and let `H` be the group of
the 24 signed permutation matrices of determinant `1`. Then `H` acts on `X_t` with `(G0)`,
`χ(σ) = 2 tr(σ)`, `R_H = 9`, and the only nonzero eigenvalue of `A` is `8/3`. Moreover
`τ(3, 3, 24) > 0` and `τ(3, 6, 24) ≤ 0`. The Jacobian of `X_t` is isogenous, over the field
of definition of `X_t`, to the cube of an elliptic curve.

So for `X_t` over `K_0` with `rk J(X_t)(K_0) = 6`, Theorem 1.1 of GF–P does not apply to `(X_t, H)`, and
Corollary 7 does, with constants over a field `K` that contains the fixed points. As an
explicit bound this case is not new: Viada's explicit theorem for curves in a power of an
elliptic curve applies to the image of `X_t` in the cube. It covers the same ranks, and
more when the elliptic curve has complex multiplication, with other constants.

**Proposition 10.** Let `X : y^2 = x^6 + a x^4 + a x^2 + 1` be smooth,
`E : v^2 = w^3 + a w^2 + a w + 1`, `t(x, y) = (−x, y)`, `u(x, y) = (1/x, y/x^3)`,
`φ_1(x, y) = (x^2, y)` and `φ_2 = φ_1 ∘ u`. Then `F_t = F_u = 2`, `s_t = s_u = 0`, and with
absolute heights and `ĥ_E` the canonical height of `E` for `2(O)`,

```
ĥ(j(P)) = 2 (ĥ_E(φ_1 P) + ĥ_E(φ_2 P)),
⟨j(P), t j(P)⟩ = 2 (ĥ_E(φ_1 P) − ĥ_E(φ_2 P)),
⟨j(P), u j(P)⟩ = 4 ⟨φ_1 P, φ_2 P⟩_E.
```

By Proposition 8 the last two quantities are bounded on the algebraic points of `X`.
`verify_orbit_height_law.py` computes them for `a = 1, 2, 5`.

## 8. The averaged criterion of Prakash

Prakash (arXiv:2509.22672v1) takes a probability measure `μ` on `H ∖ {1}` and the operator
`S_μ = Σ_σ μ(σ) (σ + σ^{-1})/2` on `J(K) ⊗ R`. It is self-adjoint for the height pairing;
let `β_μ` be its smallest eigenvalue. Theorem 1.2 there says: if `β_μ > 1/g`, then
`ĥ(j(P)) ≤ M(X)/(2(g β_μ − 1))` for every `P ∈ X(K)` with trivial stabiliser in `H`. The
proof averages the gap principle of GF–P over `σ`.

Let `K_0 ⊆ K` be as in Section 6, assume `rk J(K_0) ≥ 1`, and from now on let `β_μ` be the
smallest eigenvalue of `S_μ` on `J(K_0) ⊗ R`. Put `κ_μ = Σ_σ μ(σ) κ_σ`,
`B_μ = Σ_σ μ(σ) ĥ(s_σ)^{1/2}` and `C_μ = Σ_σ μ(σ) C_σ`. Then `κ_μ ≤ 1/g`, with equality only
if no element of the support of `μ` has a fixed point.

**Proposition 11.** Let `μ` be a probability measure on `H ∖ {1}`.

1. If `β_μ > κ_μ`, in particular if `β_μ > 1/g`, then there is a primitive central
   idempotent `e` of `Q[H]` with `λ_e > 0` and `r_e = 0`. So `J` has a nonzero abelian
   subvariety `(Me)J`, with `M` a positive integer such that `Me ∈ Z[H]`, that has only
   finitely many points over `K_0`, and `(Me) ∘ j` maps `X` to it and is not constant.
2. Assume that the fixed points of every `σ` in the support of `μ` lie in `X(K)`. If
   `β_μ > κ_μ`, then every `P ∈ X(K_0)` that is fixed by no element of the support
   satisfies

```
(β_μ − κ_μ) ĥ(j(P))  ≤  B_μ ĥ(j(P))^{1/2} + C_μ,
hence      ĥ(j(P)) ≤ (B_μ^2 + 2 (β_μ − κ_μ) C_μ)/(β_μ − κ_μ)^2.
```

Part 2 does not need `(G0)`. If no element of the support has a fixed point, then
`B_μ = 0`, `κ_μ = 1/g` and `C_μ ≤ M(X)/(2g)`; for `K_0 = K` the first inequality of part 2
is then the theorem of Prakash. If some element of the support has fixed points, the
threshold for `β_μ` is lower than `1/g`. This has a price. Part 2 then needs the fixed
points of the support in `X(K)`, so in general a larger field `K` for the constants, and
its constants contain `(ω̂.ω̂)` and `B_μ`. The theorem of Prakash needs none of this
whenever `β_μ > 1/g`: it holds over the base field with the constant `M(X)`, also when
elements of the support have fixed points.

Part 1 limits both criteria. They can hold only if a nonzero factor of `J` cut out by `H`
has rank `0` over `K_0`. Then `X(K_0)` maps to the finite group of `K_0`-points of that
factor, which is the case of one morphism and rank `0` in the method of Manin and
Demjanenko. As in Section 3, this is a statement about which curves and ranks the
criteria cover. It gives finiteness, and it does not replace the explicit bound of
Prakash, which holds without `(G0)` and without adjoining fixed points. In the example of
Prakash, `g = 2` and `H` is generated by the hyperelliptic involution and one more
involution `σ`, which has two fixed points. A computation reported there, which we did
not repeat, shows that `σ` acts trivially on `J(Q) ⊗ R`; the factor is then `(1 − σ)J`.
It is an elliptic curve, because `g = 2` and `(1 + σ)J`, the image of the Jacobian of the
genus `1` curve `X/⟨σ⟩`, has dimension `1`. Under `(G0)` and with all fixed points
of all `σ ≠ 1` in `X(K)`, Theorem 6 applies with the idempotent `e` of part 1 whenever
`β_μ > κ_μ`; it bounds the points with trivial stabiliser in `H`.
