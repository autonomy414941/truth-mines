# Upper bounds in every dimension for the ratio of the first two eigenvalues of the buckling problem and of the clamped plate

Let n ≥ 2 and let Ω be a nonempty bounded open set of ℝⁿ.

**Theorem 1 (buckling).** The eigenvalues Λ₁ ≤ Λ₂ ≤ … of Δ²u = −ΛΔu, u ∈ H²₀(Ω), satisfy

    Λ₂/Λ₁ ≤ 1 + 4(n + 4)² / ((n + 2)(√(n(n + 2)) + 2√2)²)
          = 1 + 4(n + 4)² / ((n + 2)(n² + 2n + 8 + 4√(2n(n + 2)))).

**Theorem 2 (clamped plate).** The eigenvalues Γ₁ ≤ Γ₂ ≤ … of Δ²u = Γu, u ∈ H²₀(Ω), satisfy

    Γ₂/Γ₁ ≤ 1 + 64(n + 2) / (8n² + 12n − 1).

More generally Γ₂/Γ₁ ≤ 1 + (2n + 4)/Y for every number Y that passes the test of step 5 (d) of
the proof.

**Theorem 3 (comparison).** For every n ≥ 2 both bounds are smaller than the bounds of Hile and
Yeh (1984): (n² + 8n + 20)/(n + 2)² for the buckling problem, and for the plate the root larger
than 1 of (x − 1)³ = 512x/(n²(n + 2)). The cubic is the form in which Ashbaugh's survey
(arXiv:math/0008087) states the plate bound of Hile and Yeh. `literature-notes.md` derives it
from their Theorem 3: the root is the least value of their bound. Hile and Yeh state their
bounds for domains with smooth boundary; the theorems here need no such condition.

Status: the proofs are below. Lean 4 checks their algebraic half, and a script checks the
integral identities on explicit functions in exact arithmetic. Two other language models
refereed the proofs and found no gap; see "Checks by other models". The results are not peer
reviewed, and no person has checked the proofs.

| n | Hile–Yeh, buckling | Theorem 1 | ball | Hile–Yeh, plate | Theorem 2 | Theorem 2, best Y | ball |
| ---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 2 | 2.500000 | 2.125000 | 1.796395 | 7.102749 | 5.654546 | 5.640119 | 4.331076 |
| 3 | 2.120000 | 1.872879 | 1.645184 | 4.791879 | 3.990655 | 3.987621 | 3.238937 |
| 4 | 1.888889 | 1.714532 | 1.543396 | 3.703040 | 3.194286 | 3.193045 | 2.691140 |
| 5 | 1.734694 | 1.605308 | 1.470046 | 3.081222 | 2.729730 | 2.728949 | 2.361369 |
| 6 | 1.625000 | 1.525256 | 1.414590 | 2.683402 | 2.426184 | 2.425583 | 2.140783 |
| 7 | 1.543210 | 1.464002 | 1.371138 | 2.408913 | 2.212632 | 2.212132 | 1.982698 |
| 8 | 1.480000 | 1.415596 | 1.336141 | 2.209008 | 2.054366 | 2.053936 | 1.863751 |
| 9 | 1.429753 | 1.376364 | 1.307328 | 2.057394 | 1.932451 | 1.932075 | 1.770946 |
| 10 | 1.388889 | 1.343919 | 1.283177 | 1.938717 | 1.835691 | 1.835360 | 1.696478 |
| 100 | 1.039985 | 1.039350 |  | 1.081579 | 1.080396 | 1.080388 |  |
| 1000 | 1.004000 | 1.003994 |  | 1.008016 | 1.008004 | 1.008004 |  |

The bounds are rounded up to six decimals; they are the output of `verify_bounds.py`, which also
prints each Y. "Best Y" is explained after Lemma 5. The columns "ball" are floating point values
of the ratio for the ball, from `ball_check.py`. The ball does not give the largest ratio in
either problem (Dai, Sun, Zhang, arXiv:2611.13018 and arXiv:2611.17606), so the best constants
are larger than the values for the ball.

In the plane the bounds 1.982 and 5.002 of
[`../buckling-plate-eigenvalue-ratio-bounds`](../buckling-plate-eigenvalue-ratio-bounds/README.md)
are stronger than the row n = 2 here. That directory uses one more trial function and a computer
search. The bounds of this directory are closed formulas, and the proof is by hand.

[`literature-notes.md`](literature-notes.md) says what was read and what was not, and
[`prior-work.md`](prior-work.md) is the output of the search tool of this repository.

## Check the bounds

```sh
python3 verify_bounds.py
```

The script needs only the Python standard library and takes about ten seconds. It also runs
under `python -O`. `python3 independent_check.py` is a second check, written by another model
from this file alone; it compares its own numbers with the table below. Expected output of
`verify_bounds.py`:

```
algebra: 15 polynomial identities checked
all dimensions: 4 facts checked for every n >= 2
dimension 2: 19 integral identities checked on an explicit function
dimension 3: 21 integral identities checked on an explicit function
dimension 4: 23 integral identities checked on an explicit function
dimension 5: 25 integral identities checked on an explicit function
    n | Hile-Yeh  | buckling | Hile-Yeh  | plate    | plate, best Y | best Y
    2 | 2.500000 | 2.125000 | 7.102749 | 5.654546 | 5.640119 | 1.724094
    3 | 2.120000 | 1.872879 | 4.791879 | 3.990655 | 3.987621 | 3.347145
    4 | 1.888889 | 1.714532 | 3.703040 | 3.194286 | 3.193045 | 5.471846
    5 | 1.734694 | 1.605308 | 3.081222 | 2.729730 | 2.728949 | 8.097408
    6 | 1.625000 | 1.525256 | 2.683402 | 2.426184 | 2.425583 | 11.223479
    7 | 1.543210 | 1.464002 | 2.408913 | 2.212632 | 2.212132 | 14.849875
    8 | 1.480000 | 1.415596 | 2.209008 | 2.054366 | 2.053936 | 18.976490
    9 | 1.429753 | 1.376364 | 2.057394 | 1.932451 | 1.932075 | 23.603263
   10 | 1.388889 | 1.343919 | 1.938717 | 1.835691 | 1.835360 | 28.730150
  100 | 1.039985 | 1.039350 | 1.081579 | 1.080396 | 1.080388 | 2537.693589
 1000 | 1.004000 | 1.003994 | 1.008016 | 1.008004 | 1.008004 | 250377.377101
every check holds; each bound is rounded up to six decimals, and best Y is exact
```

The Lean file is `TruthMines/BucklingPlateRatio/AllDimensions.lean`. Build it from the root of
the repository with `lake build TruthMines.BucklingPlateRatio.AllDimensions`. It has no `sorry`
and uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## The proof

### Setting

All functions are real and all integrals are over Ω. H²₀(Ω) is the closure in H²(Ω) of the
smooth functions with compact support in Ω. Write a(f, g) = ∫ Δf Δg, and b(f, g) = ∫ ∇f·∇g for
the buckling problem, b(f, g) = ∫ f g for the plate. The numbers λ₁ ≤ λ₂ ≤ … are the eigenvalues
of a with respect to b on H²₀(Ω), counted with multiplicity. Two facts about them are used.

- (E1) There is u ≠ 0 in H²₀(Ω) with a(u, f) = λ₁ b(u, f) for every f in H²₀(Ω).
- (E2) For such a u, a(w, w) ≥ λ₂ b(w, w) for every w in H²₀(Ω) with b(w, u) = 0.

Both are standard. For smooth φ with compact support in Ω, two integrations by parts give
∫ (Δφ)² = Σⱼₖ ∫ (∂ⱼ∂ₖφ)², and the Poincaré inequality bounds ∫ φ² and ∫ |∇φ|² by a multiple of
that. So a is an inner product on H²₀(Ω) with a norm equivalent to the H² norm, and b is positive
definite. The embedding of H¹₀(Ω) in L²(Ω) is compact for every bounded open Ω. Applied to f and
to its first derivatives, it shows that the operator K with a(Kf, g) = b(f, g) is compact on
H²₀(Ω). K is symmetric and positive for a, and its eigenvalues are the numbers 1/λₖ. (E1) is an
eigenvector for the largest one. If u is as in (E1), then b(w, u) = 0 exactly when a(w, u) = 0,
and on that subspace the largest value of b(w, w)/a(w, w) is 1/λ₂. This is (E2). It holds also
when λ₁ is a multiple eigenvalue; then λ₂ = λ₁.

Nothing else is used about Ω or u. The boundary of Ω may be irregular, Ω may be disconnected,
u may change sign, and λ₁ may be multiple.

### Lemma 1 (integration by parts)

Let v be in H²₀(Ω), let P be a polynomial, let k be an index, and let each of F and G be v or a
first partial derivative of v. Then

    ∫ (∂ₖP) F G + ∫ P (∂ₖF) G + ∫ P F (∂ₖG) = 0.

Proof. Let v be smooth with compact support in Ω. The integrand is ∂ₖ(P F G), and P F G is smooth
with compact support in Ω. Extend it by zero to ℝⁿ and integrate first in the variable xₖ; the
result is zero. Now let v be any function of H²₀(Ω), and let smooth φⱼ with compact support in Ω
converge to v in H²(Ω). Each of the three integrals is the integral of a function that is bounded
on Ω (P or ∂ₖP) times a product of two derivatives of v of order at most 2. By the
Cauchy–Schwarz inequality it differs from the same integral for φⱼ by at most a constant times
‖v − φⱼ‖ (‖v‖ + ‖φⱼ‖), with the norm of H²(Ω). So the identity passes to the limit. ∎

No boundary term appears, and the proof uses no regularity of the boundary.

### Lemma 2 (products with polynomials)

If v is in H²₀(Ω) and P is a polynomial, then Pv is in H²₀(Ω), and its derivatives of order at
most 2 are given by the product rule. In particular

    ∇(xᵢv) = v eᵢ + xᵢ ∇v,          Δ(xᵢv) = xᵢ Δv + 2 ∂ᵢv,
    ∇(|x|²v) = 2v x + |x|² ∇v,      Δ(|x|²v) = |x|² Δv + 4 x·∇v + 2n v.

Proof. Let φⱼ be as above. Then Pφⱼ is smooth with compact support in Ω, and its derivatives of
order at most 2 are given by the product rule. P and its derivatives are bounded on Ω, so these
derivatives converge in L²(Ω) to the expressions that the product rule gives for Pv. Hence Pφⱼ
converges in H²(Ω), the limit is Pv, and Pv is in H²₀(Ω). ∎

### Lemma 3 (four identities)

For every v in H²₀(Ω):

- (I1) ∫ v Δv = −∫ |∇v|².
- (I2) ∫ v (x·∇v) = −(n/2) ∫ v², and ∫ v ∂ᵢv = 0 for every i.
- (I3) ∫ Δv (x·∇v) = ((n − 2)/2) ∫ |∇v|².
- (I4) ∫ |x|² v Δv = n ∫ v² − ∫ |x|² |∇v|².

Proof. Each is a sum of cases of Lemma 1.

- (I1) Take P = 1, F = v, G = ∂ₖv: ∫ (∂ₖv)² + ∫ v ∂ₖ∂ₖv = 0. Sum over k.
- (I2) Take P = xₖ, F = G = v: ∫ v² + 2 ∫ xₖ v ∂ₖv = 0. Sum over k. With P = 1, F = G = v and
  the index i: 2 ∫ v ∂ᵢv = 0.
- (I3) Take P = xⱼ, F = ∂ₖv, G = ∂ⱼv and the index k:
  ∫ δⱼₖ ∂ₖv ∂ⱼv + ∫ xⱼ ∂ₖ∂ₖv ∂ⱼv + ∫ xⱼ ∂ₖv ∂ⱼ∂ₖv = 0. Sum over j and k:
  ∫ |∇v|² + ∫ Δv (x·∇v) + N = 0 with N = Σⱼₖ ∫ xⱼ ∂ₖv ∂ⱼ∂ₖv.
  Take P = xⱼ, F = G = ∂ₖv and the index j: ∫ (∂ₖv)² + 2 ∫ xⱼ ∂ₖv ∂ⱼ∂ₖv = 0. Sum over j and k:
  n ∫ |∇v|² + 2N = 0. Eliminate N.
- (I4) Take P = |x|², F = v, G = ∂ₖv and the index k:
  2 ∫ xₖ v ∂ₖv + ∫ |x|² (∂ₖv)² + ∫ |x|² v ∂ₖ∂ₖv = 0. Sum over k and use (I2). ∎

### Lemma 4 (the trial functions)

For every u in H²₀(Ω), with A = ∫ |x|² (Δu)²:

- (T1) Σᵢ ∫ |∇(xᵢu)|² = ∫ |x|² |∇u|².
- (T2) Σᵢ ∫ (Δ(xᵢu))² = A + 2n ∫ |∇u|².
- (T3) ∫ Δu Δ(|x|²u) = A − 4 ∫ |∇u|².
- (T4) ∫ ∇u·∇(|x|²u) = ∫ |x|² |∇u|² − n ∫ u².
- (T5) ∫ ∇(xᵢu)·∇u = ∫ xᵢ |∇u|² for every i.

Proof. Insert the formulas of Lemma 2 and use Lemma 3.

- (T1) Σᵢ |u eᵢ + xᵢ∇u|² = n u² + 2u (x·∇u) + |x|² |∇u|², and (I2).
- (T2) Σᵢ (xᵢΔu + 2∂ᵢu)² = |x|² (Δu)² + 4 Δu (x·∇u) + 4 |∇u|², and (I3): 2(n − 2) + 4 = 2n.
- (T3) Δu (|x|²Δu + 4 x·∇u + 2n u), with (I3) and (I1): 2(n − 2) − 2n = −4.
- (T4) ∇u·(2u x + |x|²∇u), and (I2).
- (T5) (u eᵢ + xᵢ∇u)·∇u = u ∂ᵢu + xᵢ |∇u|², and (I2). ∎

All integrals above are finite because Ω is bounded and u is in H²(Ω).

### Proof of Theorem 1

1. **Normalisation.** Let u be as in (E1) for the buckling problem. Since b is positive definite,
   ∫ |∇u|² > 0. Multiply u by a constant so that ∫ |∇u|² = 1, and translate Ω so that
   ∫ xᵢ |∇u|² = 0 for every i. A translation does not change the eigenvalues. Write Λ = λ₁ and
   Λ₂ = λ₂. By (E1) with f = u, Λ = ∫ (Δu)². Put

       m = ∫ u²,   R = ∫ (x·∇u)²,   D = ∫ |x|² |∇u|²,   A = ∫ |x|² (Δu)².

   Then D > 0, because ∇u is not zero almost everywhere, and R ≤ D, because
   (x·∇u)² ≤ |x|² |∇u|² at every point.

2. **Rayleigh–Ritz.** By Lemma 2 the functions xᵢu are in H²₀(Ω). By (T5) and step 1,
   b(xᵢu, u) = 0. By (E2), Λ₂ b(xᵢu, xᵢu) ≤ a(xᵢu, xᵢu). Sum over i and use (T1) and (T2):
   Λ₂ D ≤ A + 2n.

3. **The equation.** Use (E1) with f = |x|²u, which is in H²₀(Ω). By (T3) and (T4),
   A − 4 = Λ (D − n m). With step 2:

       Λ₂ D ≤ Λ D − n Λ m + 2n + 4.                                              (1)

4. **Positivity.** For all real a, b, c, by (I1), (I2), (I3):

       0 ≤ ∫ (a u + b Δu + c x·∇u)² = m a² + Λ b² + R c² − 2ab − n m ac + (n − 2) bc.   (2)

5. **Algebra.** The rest uses only (1), (2), R ≤ D, Λ > 0 and D > 0.

   (a) At (a, b, c) = (Λ, 1, 0) the form (2) is Λ(Λm − 1). So Λm ≥ 1. If Λm = 1, then at
   (Λs, s, 1) with s = R + 1 the form is R − 2s = −R − 2 < 0. So μ = Λm − 1 > 0.

   (b) At (Λnm/2 − (n − 2)/2, m, μ) the form (2) is μ (μ (R − n²m/4) − m). So
   R ≥ n²m/4 + m/μ.

   (c) Hence ΛD ≥ ΛR ≥ Λm (n²μ + 4)/(4μ) = (1 + μ)(4 + n²μ)/(4μ).

   (d) Since nΛm = n + nμ, inequality (1) is (Λ₂ − Λ) D ≤ n + 4 − nμ.

   (e) Put s = √(n(n + 2)) + 2√2. For every real μ,

       (n + 4)² (1 + μ)(4 + n²μ) − (n + 2) s² μ (n + 4 − nμ)
           = ((2n + (n + 2)√(2n(n + 2))) μ − 2(n + 4))² ≥ 0.

   With (c): (n + 2) s² μ (n + 4 − nμ) ≤ (n + 4)² · 4μ · ΛD. Divide by (n + 2) s² μ > 0:
   n + 4 − nμ ≤ E ΛD with E = 4(n + 4)²/((n + 2) s²).

   (f) By (d) and (e), (Λ₂ − Λ) D ≤ E ΛD. Since D > 0, Λ₂ ≤ (1 + E) Λ. ∎

The second form of the bound in Theorem 1 follows from s² = n² + 2n + 8 + 4√(2n(n + 2)).
Equality in (e) holds for μ = 2(n + 4)/(2n + (n + 2)√(2n(n + 2))).

### Proof of Theorem 2

1. **Normalisation.** Let u be as in (E1) for the plate. Multiply u by a constant so that
   ∫ u² = 1, and translate Ω so that ∫ xᵢ u² = 0 for every i. Write Γ = λ₁ and Γ₂ = λ₂. By (E1)
   with f = u, Γ = ∫ (Δu)². Put

       g = ∫ |∇u|²,  S = ∫ |x|² u²,  R = ∫ (x·∇u)²,  T = ∫ |x|² |∇u|²,  A = ∫ |x|² (Δu)².

   Then g > 0 by the Poincaré inequality, S > 0, and R ≤ T.

2. **Rayleigh–Ritz.** b(xᵢu, u) = ∫ xᵢ u² = 0. By (E2), Γ₂ ∫ xᵢ² u² ≤ a(xᵢu, xᵢu). Sum over i and
   use (T2): Γ₂ S ≤ A + 2n g.

3. **The equation.** Use (E1) with f = |x|²u. By (T3), A − 4g = Γ S. With step 2:

       Γ₂ S ≤ Γ S + (2n + 4) g.                                                   (3)

4. **Positivity.** For all real a, b, c, by (I1) to (I4) and A = ΓS + 4g:

       0 ≤ ∫ (a u + b Δu + c x·∇u)² = a² + Γ b² + R c² − 2g ab − n ac + (n − 2) g bc,     (4)

       0 ≤ ∫ |a ∇u + b u x + c Δu x|²
         = g a² + S b² + (ΓS + 4g) c² − n ab + (n − 2) g ac + 2(n − T) bc.               (5)

   In (5) the mixed terms are 2ab ∫ u (x·∇u), 2ac ∫ Δu (x·∇u) and 2bc ∫ |x|² u Δu.

5. **Algebra.** The rest uses only (3), (4), (5), R ≤ T, g > 0 and S > 0. Put
   c₀ = (6 − n)(n + 2)/4. Note that n²/4 + c₀ = n + 3.

   (a) At (g, 1, 0) the form (4) is Γ − g². So Γ ≥ g². If Γ = g², then at (g(R + 1), R + 1, g)
   the form is −g²(R + 2) < 0. So δ = Γ − g² > 0. At (Γn/2 − (n − 2)g²/2, g, δ) the form (4) is
   δ ((R − n²/4) δ − g²). So, with θ = g²/δ > 0,

       T ≥ R ≥ n²/4 + θ.

   (b) At (nβ − (n − 2)gγ, 2gβ, 2gγ) the form (5) is

       g (4gS − n²) β² + 8g² (n(n + 2)/4 − T) βγ + 4g² (ΓS + c₀ g) γ².

   This is nonnegative for all real β, γ. Hence 4gS ≥ n², ΓS + c₀ g ≥ 0 and

       g (T − n(n + 2)/4)² ≤ (gS − n²/4)(ΓS + c₀ g).

   (c) Put y = ΓS/g. From Γ = g²(1 + θ)/θ, gS (1 + θ) = θ y. So (b) reads

       n² (1 + θ) ≤ 4θ y,     y + c₀ ≥ 0,
       (T − n(n + 2)/4)² (1 + θ) ≤ (θ y − n²(1 + θ)/4)(y + c₀).

   (d) **The test.** Let Y be a number with n²/4 < Y < n(n + 2)/4. Put

       p = 1 + n/2,   q = (Y − n²/4)(Y + c₀),   r = (n²/4 − (n/2)(Y − n²/4))(Y + c₀).

   Y passes the test if 4(p² + 3q)³ < (27r + 9pq + 2p³)². We claim that then y ≥ Y.
   Note that Y + c₀ > n + 3 > 0, so p, q, r > 0. Suppose y < Y.

   If θ ≤ n/2, the first inequality of (c) gives y ≥ n²/4 + n²/(4θ) ≥ n(n + 2)/4 > Y, a
   contradiction.

   If θ > n/2, put s = θ − n/2 > 0. By (a), T − n(n + 2)/4 ≥ s > 0. By (c), both factors on the
   right of its third inequality are nonnegative, and both grow with y. So

       s² (1 + θ) ≤ (θ y − n²(1 + θ)/4)(y + c₀) ≤ (θ Y − n²(1 + θ)/4)(Y + c₀).

   With θ = n/2 + s the difference of the two ends is s³ + p s² − q s + r. So this cubic is not
   positive at s. This contradicts Lemma 5.

   (e) By (3) and (d), Γ₂/Γ ≤ 1 + (2n + 4) g/(ΓS) = 1 + (2n + 4)/y ≤ 1 + (2n + 4)/Y.

   (f) By Lemma 6, Y = (8n² + 12n − 1)/32 passes the test. Then (2n + 4)/Y is
   64(n + 2)/(8n² + 12n − 1). ∎

### Lemma 5 (a cubic)

Let p, q, r > 0 with 4(p² + 3q)³ < (27r + 9pq + 2p³)². Then s³ + p s² − q s + r > 0 for every
s ≥ 0.

Proof. Put d = √(p² + 3q) and t = (d − p)/3. Then d > p, t > 0 and 3t² + 2pt = q. So

    s³ + p s² − q s + r = (s − t)² (s + p + 2t) + (27r + 9pq + 2p³ − 2d³)/27.

The first term is nonnegative for s ≥ 0. The second is positive, because 2d³ and
27r + 9pq + 2p³ are positive and (2d³)² = 4(p² + 3q)³. ∎

If the condition fails, the cubic is not positive at s = t. So the test of step 5 (d) is exact
for this argument. In the table, "best Y" is the bound 1 + (2n + 4)/Y for a number Y with six
decimals that passes the test while Y + 10⁻⁶ does not. The script finds it by bisection and
checks both facts exactly.

### Lemma 6 (the rational constant)

For every real n ≥ 2 the number Y = (8n² + 12n − 1)/32 passes the test.

Proof. Y − n²/4 = (12n − 1)/32 > 0 and n(n + 2)/4 − Y = (4n + 1)/32 > 0. For this Y, with
a = n − 2,

    2²⁸ ((27r + 9pq + 2p³)² − 4(p² + 3q)³)
      = 190992384 a⁶ + 1941829632 a⁵ + 6676445952 a⁴ + 13643368704 a³
        + 45936412848 a² + 116354806776 a + 101163580533,

which is positive for a ≥ 0. ∎

This Y is not the best one. With the best Y of the table the bound is smaller by 0.01442 for
n = 2, by 0.00303 for n = 3 and by 0.00033 for n = 10 (differences cut after five decimals).

### Proof of Theorem 3

Buckling. The bound of Hile and Yeh is 1 + 4(n + 4)/(n + 2)². The bound of Theorem 1 is smaller
exactly when (n + 4)(n + 2) < s² = n² + 2n + 8 + 4√(2n(n + 2)), that is, when
n < √(2n(n + 2)). This holds for every n > 0.

Plate. The function (x − 1)³ n²(n + 2) − 512x is negative at x = 1, convex for x ≥ 1 and
positive for large x. So it has exactly one zero H larger than 1, the root of
(x − 1)³ = 512x/(n²(n + 2)), and a number x > 1 is smaller than H exactly when this function is
negative at x. For x = 1 + 64(n + 2)/E with
E = 8n² + 12n − 1 this means 512 n² (n + 2)⁴ < E² (E + 64(n + 2)). With a = n − 2,

    E² (E + 64(n + 2)) − 512 n² (n + 2)⁴
      = 2304 a⁵ + 34496 a⁴ + 201344 a³ + 570728 a² + 783364 a + 416487 > 0. ∎

For large n the bound of Theorem 1 is 1 + 4/n − 16(√2 − 1)/n² + O(n⁻³) and that of Hile and Yeh
is 1 + 4/n + O(n⁻³). The bound of Theorem 2 is 1 + 8/n + 4/n² + O(n⁻³) and that of Hile and Yeh
is 1 + 8/n + 16/n² + O(n⁻³). We expanded these by hand; the rows n = 100 and n = 1000 of the
script agree with them.

## What checks what

| Part | Proof above | Lean (`AllDimensions.lean`) | `verify_bounds.py` |
| :--- | :--- | :--- | :--- |
| (E1), (E2), Lemmas 1 and 2 | yes | no | no |
| Lemmas 3 and 4, forms (2), (4), (5) | yes | no | both sides computed exactly on explicit functions, n = 2 to 5 |
| Theorem 1, step 5 | yes | `buckling_ratio_bound` | the forms at the given points, the square identity |
| Second form of the bound; value 17/8 for n = 2 | yes | `bucklingExcess_eq`, `bucklingExcess_two` | yes |
| Theorem 2, step 5 | yes | `plate_scalar_gram`, `plate_vector_gram`, `plate_algebra`, `plate_ratio_bound_of_disc` | the forms at the given points, the cubic |
| Lemma 5 | yes | `cubic_pos` | the identity |
| Lemma 6 and Theorem 2 with the rational constant | yes | `plateTest_rational`, `plate_ratio_bound` | the polynomial in a |
| Theorem 3 | yes | `bucklingExcess_lt_hileYeh`, `plateBound_lt_hileYeh` | yes, and per dimension |
| n = 3: Λ₂/Λ₁ < 1.873 and Γ₂/Γ₁ ≤ 427/107 < 3.991 | the table | `bucklingExcess_three_lt`, `plateBound_three` | yes |
| Column "best Y" | step 5 (d) with the Y printed | `plate_ratio_bound_of_disc` needs the test for that Y; not instantiated | the test, exactly, for each Y |

The Lean theorems take the integrals as real numbers. Their hypotheses are (1) and (2) with
R ≤ D for the buckling problem, and (3), (4), (5) with R ≤ T for the plate. Lean does not check
that these hold for an eigenfunction; steps 1 to 4 of the two proofs do. `plateBound_lt_hileYeh`
is stated for every H > 1 that solves the cubic. That exactly one such H exists is in the proof
of Theorem 3 and not in Lean.

The explicit functions of the script are polynomials on the cube [−1, 1]ⁿ that vanish to second
order on the boundary, without symmetry, with x measured from a point that is not the centre.
For a function that vanishes only to first order, (I3), (T2), (T3) and with them the forms (2),
(4), (5) fail; a test in `test_integral_identities.py` shows this.

## Checks by other models

- GPT (gpt-6.2-sol, reasoning effort high) received this file alone, without the code and the
  Lean file. It refereed the setting, Lemmas 1 to 6 and the three proofs, and wrote
  `independent_check.py`. Its report says that every step holds, and that the proofs use no
  regularity of the boundary, no connectedness, no sign of u and no simplicity of λ₁.
  `independent_check.py` checks with its own code 34 algebraic identities, the facts for every
  n ≥ 2, Lemmas 3 and 4 and the forms (2), (4), (5) on polynomials on a box with unequal sides
  for n = 2, 3, 4 in exact arithmetic, and every number of the table under "Check the bounds".
  It also draws 20,000 sets of real numbers for each problem and each n = 2, 3, 5 that satisfy
  the hypotheses of step 5. None exceeds the bounds. A floating point search over such numbers
  reaches 2.1250000000, 1.8728781598, 1.6053078691 for the buckling problem and 5.6401169380,
  3.9876204981, 2.7289481238 for the plate. These agree to eight decimals with Theorem 1 and
  with the last table below. This is floating point evidence, in three dimensions and within the
  tolerances of the search, that step 5 loses nothing. It is not a proof of that.
- Gemini (Gemini 4 Neon, Medium) read this file, the Lean file, the notes and the scripts, and
  ran nothing. Its report says that every step holds, and that the hypotheses of
  `buckling_ratio_bound`, `plate_ratio_bound_of_disc` and `plate_ratio_bound` equal (1) to (5)
  coefficient by coefficient.

Both read the first committed state of this directory. Their requests are met. The differences
after Lemma 6 were rounded up. The last table did not say which Y it uses or what the
semidefinite program maximises, and the conclusions from it were too strong. The sentence on
functions that vanish to first order pointed at no check. The notes said that our proof rotates
the axes. Two points of Gemini were more than wording. Theorem 3 took the cubic from the survey
without a check against the paper of Hile and Yeh, and `plateBound_lt_hileYeh` takes a root as
given. `literature-notes.md` now derives the cubic from their Theorem 3, and the proof of
Theorem 3 shows that the root exists and is unique.

After the reports we added that derivation, the column "best Y" in the output of
`verify_bounds.py`, three changed lines in `independent_check.py` so that it reads and checks
that column, and the two Lean statements for dimension three. Gemini, with the same settings,
then read these changes together with images of pages 124 and 127 to 129 of Hile and Yeh. Its
second report says that each change is correct, that the derivation holds step by step, and
that q(σ), M(m), the quotations and the printed values are copied correctly. Its remarks on
wording in that report are made. GPT did not review the changes. A separate GPT run, which
reviewed the record of this work, ran `verify_bounds.py` and `independent_check.py` after the
column was added, and both passed.

## What the method can give

These numbers are floating point values, not proved statements.

`level_one_relaxation.py` solves a semidefinite program with many more constraints than the
proof uses: all integration by parts identities for the integrals of x^α ∂^β u ∂^γ u with
|α| ≤ 2 and derivatives of order at most 2, the equation tested with Pu for every monomial P of
degree at most 2, and the positivity of the Gram matrix of all functions x^α ∂^β u with |α| ≤ 1.
Its value is the largest value that these constraints allow for the quotient of step 3 of the
proofs, divided by λ₁. That quotient is the sum over i of the numerators of the Rayleigh
quotients of the functions xᵢu, over the sum of their denominators.

| n | buckling, relaxation | Theorem 1 | plate, relaxation | Theorem 2, largest Y with nine decimals |
| ---: | :--- | :--- | :--- | :--- |
| 2 | 2.125000000 | 2.125000000 | 5.640116937 | 5.640116938 |
| 3 | 1.872878160 | 1.872878160 | 3.987620442 | 3.987620499 |
| 4 | 1.714531180 | 1.714531180 | 3.193044053 | 3.193044081 |
| 5 | 1.605307871 | 1.605307869 | 2.728948114 | 2.728948124 |

One run each, on one machine. The two values differ by at most 6·10⁻⁸. The solver reports
"Solved" for the buckling problem and for the plate in the plane, and "AlmostSolved" for the plate
in dimensions 3, 4 and 5. The last column uses the largest Y with nine decimals that passes the
test, so it is slightly below the column "best Y" of the first table, which uses six decimals.

In these runs the constraints that the proof does not use did not lower the value. This is
floating point evidence for dimensions 2 to 5 and not a proof. It says nothing about constraints
outside the list, such as weights of higher degree, or about other trial functions. In the plane
the additional trial function (|x|² − k)u lowers 2.125 to 1.982 and 5.640 to 5.002; see the
directory named above. We did not try it in higher dimensions.

`ball_check.py` computes the integrals of the proof for the first eigenfunction of the unit ball.
The equation of step 3 holds with a relative error below 10⁻¹², and for 2 ≤ n ≤ 10, in floating
point,

    ratio of the ball ≤ Rayleigh quotient of the functions xᵢu, divided by λ₁ ≤ bound.

On the ball the n functions xᵢu have the same Rayleigh quotient.

For n = 3 the three numbers are 1.645184, 1.661063, 1.872878 for the buckling problem and
3.238937, 3.281560, 3.987621 for the plate. The script rounds to the nearest value, so its
bound for the buckling problem is 1.872878 where the first table, which rounds up, has 1.872879.

We do not know how far the bounds are from the best constants.

## Files

| File | Content |
| :--- | :--- |
| `verify_bounds.py` | The check. Standard library only. |
| `independent_check.py` | The second check, written by GPT from this file alone. Standard library only. It reads the table of this file. |
| `ratio_bounds.py` | The bounds, the test of step 5 (d), and exact comparisons with Hile and Yeh. |
| `integral_identities.py` | Lemmas 3 and 4 and the forms (2), (4), (5), each side computed for an explicit function. |
| `product_functions.py` | Exact derivatives and integrals of sums of products of polynomials in one variable. |
| `polynomials.py` | Polynomials in several variables with rational coefficients. |
| `level_one_relaxation.py` | The semidefinite program. Needs numpy, scipy and clarabel. Not part of the proof. |
| `ball_check.py` | The check on the ball. Needs numpy and scipy. Not part of the proof. |
| `test_*.py` | Tests of the above. Run with `python3 -m pytest`. |
| `literature-notes.md`, `prior-work.md` | What was read, and the output of `tools/check_prior_art.py`. |
