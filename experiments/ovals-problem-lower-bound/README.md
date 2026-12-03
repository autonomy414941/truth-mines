# Ovals problem: the certified limit of the two-arc pointwise weight, and a half-angle weight

Let `γ` be a closed curve of length `2π` with curvature `κ`, and let `λ_γ` be the lowest eigenvalue of
`−d²/ds² + κ²` on the curve. Benguria and Loss conjectured `λ_γ ≥ 1`. The conjecture is open. This folder
does not improve the best known lower bound. It records three things.

1. The constant that the method behind the two most recent bounds can give lies in
   `[0.96221828, 0.96221850]`. Both ends are certified here in exact rational arithmetic (Theorem 1 and
   Proposition 2).
2. A second pointwise weight, built from a Hardy inequality with half-angle sines, with a proof
   (Proposition 3) and a two-parameter family of reparametrizations that it is compatible with
   (Proposition 4).
3. Floating-point measurements of both weights on 16 sample curves.

## Setting

Let `γ` be a smooth, strictly convex, closed plane curve of length `2π` with positive curvature, `φ(s)` its
tangent angle, `σ = φ⁻¹`, and `ℓ(α) = σ(α + π) − σ(α)` the length of the arc between the points with
tangent directions `e^{iα}` and `−e^{iα}`. Suragan (arXiv:2609.10775v1, Proposition 3.1 and Remark 3.5)
proves

    λ_γ ≥ min_β W(β),      W(β) = 2π ∫₀^π sin²t / ℓ(β − t)² dt.                              (1)

Call `W` the *two-arc weight*. The proof projects `Y = ψT` on every direction and uses the Dirichlet
Poincaré inequality on the two arcs between the zeros of the projection. By Denzler's existence and
regularity theorem, as used in Suragan's Proposition 4.1, a lower bound for `min_β W(β)` that holds for all
such curves and does not exceed `1` holds for `λ_γ` of every closed `W^{2,2}` curve of length `2π` in
`R^m`, `m ≥ 2`.

Fix `β` and put `L(t) = ℓ(β − t)`. With `g = 1/κ` as a function of the tangent angle, let `μ₁` be the
measure `g(β − u) du` and `μ₂` the measure `g(β + π − u) du` on `(0, π]`. Then

    L(t) = μ₁((0, t]) + μ₂((t, π]),   μ₁((0, π]) + μ₂((0, π]) = 2π,   ∫ cos u d(μ₁ − μ₂)(u) = 0.   (2)

The last identity is the real part of the closure condition `∫ e^{iθ} g(θ) dθ = 0`. A *length profile* is
any function `L` of the form (2) with positive measures `μ₁, μ₂` on `(0, π]`.

## Results

**Theorem 1 (certified lower bound).** For `0 < t₁ < t₂ < π/2` put `S(v) = v/2 − sin(2v)/4`,

    K(t₁, t₂) = S(t₁)/sin^{2/3} t₁ + ∫_{t₁}^{t₂} sin^{4/3} t dt + (π/4 − S(t₂))/sin^{2/3} t₂,
    m(t₁, t₂) = S(t₁)/sin t₁ + cos t₁ + 2 ((π/4 − S(t₂))/sin t₂ − cos t₂).

Every length profile `L` with `L > 0` on `(0, π)` satisfies

    2π ∫₀^π sin²t / L(t)² dt  ≥  4 K(t₁, t₂)³ / (π · max(1, m(t₁, t₂))²).

For `t₁ = 619/5000` and `t₂ = 282969/200000` the right side is at least `0.9622182`. Hence `W(β) ≥ 0.9622182`
for every curve of the setting and every `β`.

**Proposition 2 (certified upper bound).** There is a length profile with
`2π ∫₀^π sin²t / L(t)² dt ≤ 0.9622185`. It belongs to a closed convex curve of length `2π` that consists of
a straight side of length `2.848…`, two congruent arcs of length `1.717…`, each curved except for a
straight piece of length about `9.1·10⁻⁶`, and three corners, and `β` is a direction inside the corner
opposite the straight side. There are smooth strictly convex curves with positive curvature and
`min_β W(β) < 0.9622185`. So no lower bound for `min_β W` can turn (1) into more than
`λ_γ ≥ 0.9622185`.

**Proposition 3 (half-angle weight).** For `0 < L < 2π` and `f ∈ H¹₀(0, L)`,

    ∫₀^L (f'² − f²) da  ≥  cos(L/2) ∫₀^L f(a)² / (2 sin(a/2) sin((L − a)/2)) da,

with equality for `f(a) = sin(a/2) sin((L − a)/2)`. For a curve of the setting, a point `x` with tangent
angle `β = φ(x)`, and `0 < t < π`, let `a_x(t) = x − σ(β − t)` and `b_x(t) = σ(β − t + π) − x`. Then for every
`ψ ∈ H¹`,

    ∫ (ψ'² + κ²ψ²) ds ≥ ∫ W_h ψ² ds,   W_h(x) = 1/2 + (1/π) ∫₀^π sin²t · cot(a_x(t)/2) · cot(b_x(t)/2) dt,

so `λ_γ ≥ min_x W_h(x)`. If `φ(s + π) = φ(s) + π` for all `s`, then `W_h ≡ 1`.

**Proposition 4 (projective parameter).** Let `B ≥ 0`, `A = √(1 + B²)`, `η(s)² = A + B cos 2(s − s₀)`, and
`dσ = ds/η²`. Then `σ` has total length `2π`, and Proposition 3 holds with the lengths `a_x, b_x` measured
in `σ` in the form

    ∫ (ψ'² + κ²ψ²) ds ≥ ∫ (1 + η⁻⁴ (W_h^σ − 1)) ψ² ds.

### Measurements

`curve_weights.py` prints this table. `rho(t)` is the radius of curvature as a function of the tangent
angle before scaling to length `2π`. All entries are floating-point values on grids, not proofs. The
last columns give the largest value of `1 + min_x η⁻⁴(W_h^σ − 1)` that a grid and coordinate search over
`(B, s₀)` found, and where.

| curve `rho(t)` | eigenvalue | two-arc weight | half-angle weight | half-angle, best frame | `(B, s0)` |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `1 + 0.1 cos 3t` | 1.00280 | 0.99347 | 1.00108 | 1.00108 | (0.000, 0.000) |
| `1 + 0.5 cos 3t` | 1.08253 | 0.98049 | 1.02476 | 1.02476 | (0.000, 0.000) |
| `1 + 0.9 cos 3t` | 1.51703 | 0.98878 | 1.07739 | 1.07739 | (0.000, 0.000) |
| `1 + 0.5 cos 5t` | 1.12757 | 1.00300 | 1.00936 | 1.00936 | (0.000, 0.000) |
| `1 + 0.3 cos 2t + 0.05 cos 3t` | 1.00156 | 0.99657 | 0.99923 | 1.00023 | (0.367, 1.571) |
| `1 + 0.6 cos 2t + 0.3 sin 3t` | 1.07671 | 0.98436 | 0.99082 | 1.00603 | (0.676, 1.671) |
| `1 + 0.4 cos 2t + 0.3 cos 3t + 0.2 sin 3t` | 1.05392 | 0.98264 | 1.00253 | 1.01011 | (0.414, 1.702) |
| `1 + 0.4 cos 3t + 0.2 cos 5t + 0.2 sin 5t` | 1.10219 | 0.97929 | 1.01678 | 1.01729 | (0.050, 0.324) |
| `harmonics 2, 3, 4` | 1.04162 | 0.98374 | 1.00492 | 1.00950 | (0.246, 1.571) |
| `exp(1.5 cos 3t)` | 1.56145 | 1.00949 | 1.13132 | 1.13132 | (0.000, 0.000) |
| `exp(2.5 cos 3t)` | 2.07575 | 1.05159 | 1.21598 | 1.21598 | (0.000, 0.000) |
| `exp(3.5 cos 3t)` | 2.29792 | 1.07852 | 1.26172 | 1.26172 | (0.000, 0.000) |
| `1 + 0.9 cos 2t + 0.08 cos 3t` | 1.11104 | 0.99467 | 0.99186 | 0.99665 | (0.394, 1.571) |
| `1 + 0.95 cos 2t + 0.04 sin 3t` | 1.16994 | 0.99723 | 0.98551 | 0.99981 | (2.219, 1.587) |
| `1 + 0.7 cos 2t + 0.12 cos 3t + 0.08 sin 3t + 0.05 cos 4t` | 1.02804 | 0.99100 | 0.99236 | 0.99985 | (2.550, 1.833) |
| `exp(2 cos 2t) + 0.3 exp(2 cos 3t)` | 1.10291 | 0.98368 | 0.99083 | 0.99111 | (0.067, 0.000) |

The half-angle weight in arc length is above the two-arc weight in 14 of the 16 rows and below it in
two rows with a large second harmonic. With a projective parameter it is at least `1` in the first 12
rows. In the last four rows, which are elongated and not centrally symmetric, the search found no
parameter that reaches `1`.

The half-angle weight is not bounded below near sharp corners. The formula for `W_h` makes sense for a
convex polygon of perimeter `2π`. Let `x` lie on an edge at distance `p` after a vertex with exterior angle
`γ`, and let `b(t)` be the total length of the edges whose direction, measured from the direction of that
edge, lies in `[0, π − t)`. Then `a_x(t) = p` for `0 < t < γ`, and `a_x(t)` is at least the length of the
previous edge for `t > γ`, so

    p · W_h(x) → (2/π) ∫₀^γ sin²t · cot(b(t)/2) dt     as p → 0.

For the triangle with edge vectors `(4, 0), (1, 1), (−5, −1)`, scaled to perimeter `2π`, and the edge
`(4, 0)`, the limit is `−0.00767…` (`vertex_pole_coefficient`). Polygons are outside the setting. On a
smooth strictly convex approximation of this triangle (`smoothed_polygon` with concentration `20000`) the
measured values of `W_h` at arc lengths `3·10⁻³` and `10⁻³` after the smoothed vertex are `−0.74` and
`−4.13`.

### What is new and what is not

- The bound `λ_γ ≥ 0.96221` is not new. M. J. Colbrook, "A certified lower bound for the ovals problem"
  (note dated 3 November 2026, file `research/solutions/1034-ovals-certified-lower-bound/aim1034.tex` in
  the public repository `MColbrook/AIM` at commit `b2ec0fac559f`), certifies
  `λ_γ ≥ C₀ > 0.9622177760` with a dual certificate of the same three-piece shape as Theorem 1, and
  reports that numerical optimization suggests a best constant "around 0.9622183981", not asserted as
  certified. Theorem 1 was found independently and certifies `0.9622182`, which exceeds the constant of
  that note by about `4.2·10⁻⁷`.
- Proposition 2 certifies the upper side, which that note leaves numerical. Together with Theorem 1 it
  shows that the two-arc weight is exhausted: the gap to the conjectured value `1` cannot be closed by a
  sharper estimate of `min_β W`.
- The first inequality of Proposition 3 is the ground-state representation with
  `h(a) = sin(a/2) sin((L − a)/2)`, a standard technique. The weight `W_h`, its exactness on centrally
  symmetric curves, Proposition 4, and the measurements were not found in the sources read for this
  folder. Bernstein and Mettler relate the ovals problem to one-dimensional projective structures; that
  paper was not read for this folder, so overlap with Proposition 4 is not excluded.
- The earlier bounds are `1/2` (Benguria and Loss), `0.6085` (Linde 2006), `0.81` (Linde 2025), and
  `0.9618316523…` (Suragan 2026), as cited in Suragan's introduction and in the abstracts of Linde's
  papers.

## Proofs

### Theorem 1

Let `p` be the function on `(0, π)` with `p(π − t) = p(t)` and

    p(t) = sin²t / sin t₁ on (0, t₁],   p(t) = sin t on [t₁, t₂],   p(t) = sin²t / sin t₂ on [t₂, π/2].

Let `Q(u) = ∫₀^u p`, `P = Q(π)`, and `G(u) = Q(u) + cos u`. Then `G' = p − sin`, so `G` decreases on
`[0, t₁]`, is constant on `[t₁, t₂]`, increases on `[t₂, π − t₂]`, is constant on `[π − t₂, π − t₁]`, and
decreases on `[π − t₁, π]`. Its values are `G(0) = 1`, `G(t₁) = S(t₁)/sin t₁ + cos t₁ =: G₁`,
`G(π − t₂) = m`, and `G(π) = m + G₁ − 1`, and `P = m + G₁`. With `c = max(1, m)` this gives

    P − c ≤ G(u) ≤ c   for 0 ≤ u ≤ π.                                                       (3)

By (2) and Fubini,

    ∫₀^π p L dt = ∫ (P − Q(u)) dμ₁(u) + ∫ Q(u) dμ₂(u)
               ≤ ∫ (c + cos u) dμ₁(u) + ∫ (c − cos u) dμ₂(u) = 2π c.                        (4)

Convexity of `x ↦ x⁻²` gives `1/L² ≥ 3/A² − 2L/A³` for all `A, L > 0`. With `τ > 0` and
`A(t) = (sin²t / (τ p(t)))^{1/3}`,

    sin²t / L(t)² ≥ 3 τ^{2/3} sin^{2/3}t · p(t)^{2/3} − 2 τ p(t) L(t).

Integrate, use (4) and `∫₀^π sin^{2/3} p^{2/3} = 2K`: `∫₀^π sin²/L² ≥ 6 τ^{2/3} K − 4π c τ`. The choice
`τ = (K/(π c))³` gives `∫₀^π sin²/L² ≥ 2K³/(π c)²`, which is the claim.

For `t₁ → 0`, `t₂ → π/2` the bound becomes Suragan's Hölder constant `(∫₀^π sin^{4/3})³/(2π)`. The
plateaus of `G` are where the total-mass constraint in (2) is used; the Hölder estimate uses only
`∫₀^π L sin = 2π`.

### Proposition 2

Let `r = sin^{1/3} t₁` and require `sin t₂ ≤ 8 sin t₁`. Define `L = C r` on `(0, t₁]`, `L = C sin^{1/3} t` on
`(t₁, t₂)`, and `L = 2 C r` on `[t₂, π/2]`, with
`π/C = r (1 − cos t₁) + ∫_{t₁}^{t₂} sin^{4/3} + 2 r cos t₂`. On `(0, π/2]` the function `L` is nondecreasing
and rises by `e = C r`. Let `μ₁` be the derivative measure of `L` on `(0, π/2]` plus a point mass
`2π − 2e` at `u = π`, and let `μ₂` be the image of that derivative measure under `u ↦ π − u`. Then (2)
holds: `μ₁((0, t]) + μ₂((t, π])` equals `L(t)` on `(0, π/2]` and `L(π − t)` on `(π/2, π)` except at the
single point `π − t₂`, the total mass is `2π`, and
`∫ cos u d(μ₁ − μ₂) = 2 ∫ cos dL − (2π − 2e)`, which vanishes because
`∫₀^{π/2} L sin = e + ∫ cos dL = π` by the definition of `C`. Also `∫ sin u d(μ₁ − μ₂) = 0` by symmetry.
The program checks `e ≤ 2π/3`, which gives `2π − 2e ≥ 0`. The value is

    2π ∫₀^π sin²/L² = (4/π) (S(t₁)/r² + ∫_{t₁}^{t₂} sin^{4/3} + (π/4 − S(t₂))/(4r²)) (π/C)².

The measure `ρ*` on the circle that carries `μ₁` on `[β − π, β)` by `θ = β − u` and `μ₂` on `[β, β + π)` by
`θ = β + π − u` is positive, has mass `2π` and vanishing first Fourier coefficient, so it is the length
measure of a closed convex curve. Its function `ℓ*` takes values in `[e, 2e]` and in `[2π − 2e, 2π − e]`,
so `ℓ* ≥ e` because `e ≤ 2π/3`. For `ρ_ε = (1 − ε)(ρ* ∗ φ_ε) + ε dθ` with a smooth approximate identity
`φ_ε`, the density is smooth and positive, `ℓ_ε ≥ (1 − ε) e`, and `ℓ_ε → ℓ*` at every continuity point of
`ℓ*`, so `W_ε(β) → W*(β)` by dominated convergence, and `min W_ε ≤ W_ε(β) < 0.9622185` for small `ε`.

### Proposition 3

Let `h(a) = sin(a/2) sin((L − a)/2) = (cos(a − L/2) − cos(L/2))/2`. Then `h > 0` on `(0, L)` and
`−h'' = h + cos(L/2)/2`. For `f ∈ C_c^∞(0, L)`, `0 ≤ ∫ (f' − (h'/h) f)² = ∫ f'² + ∫ (h''/h) f²`, which is
the inequality. It extends to `H¹₀(0, L)` because `∫ f²/dist(a, {0, L}) ≤ C ∫ f'²`.

For `ψ ∈ H¹` and an angle `α` put `f_α(s) = ψ(s) sin(φ(s) − α)`. Then
`(1/π) ∫₀^{2π} f_α'² dα = ψ'² + κ²ψ²` and `(1/π) ∫₀^{2π} f_α² dα = ψ²`. The function `f_α` vanishes at
`σ(α)` and `σ(α + π)`. Apply the inequality on the two arcs between these points and integrate over `α`.
A point `s` lies in the arc from `σ(α)` to `σ(α + π)` exactly when `t = φ(s) − α ∈ (0, π)`, and then the
distances from `s` to the two zeros are `a_s(t)` and `b_s(t)`. Both arcs give the same contribution after
`α ↦ α + π`. Since `cos((a + b)/2) / (2 sin(a/2) sin(b/2)) = (cot(a/2) cot(b/2) − 1)/2`,

    ∫ (ψ'² + κ²ψ² − ψ²) ds ≥ ∫ ψ(s)² (2/π) ∫₀^π sin²t · (cot(a_s/2) cot(b_s/2) − 1)/2 dt ds,

which is the claim. Fubini applies because `sin²(φ(s) − α)` vanishes to second order at the zeros and
the Hardy weight has a first-order pole there. If `φ(s + π) = φ(s) + π`, then `a_x(t) + b_x(t) = π`, so
`cot(a/2) cot(b/2) = 1` and `W_h = 1`. The same argument with the Poincaré weight `(π/L)² − 1` on each arc
gives (1).

### Proposition 4

With `w = η²` one has `w'' = −4(w − A)` and `w'² = 4B² − 4(w − A)²`, hence
`η'' = (2ww'' − w'²)/(4w^{3/2}) = −η + η⁻³`. Let `Y = ψT = ηZ`. Then

    ∫ (|Y'|² − |Y|²) ds = ∫ |Z_σ|² dσ − ∫ η³(η'' + η) |Z|² dσ = ∫ (|Z_σ|² − |Z|²) dσ,

and `∫₀^{2π} ds/(A + B cos 2(s − s₀)) = 2π/√(A² − B²) = 2π`. The field `Z` has the direction of `T`, so its
projections vanish at the same points, and the proof of Proposition 3 applies in the parameter `σ`:
`∫ (|Z_σ|² − |Z|²) dσ ≥ ∫ (W_h^σ − 1) |Z|² dσ`. Finally `|Z|² dσ = η⁻⁴ ψ² ds`.

## Verification

```sh
python3 -B certify_pointwise_weight.py    # certified numbers of Theorem 1 and Proposition 2
python3 -B -m unittest                    # all tests in this folder
python3 -B curve_weights.py               # the table of measurements (needs numpy)
```

`certify_pointwise_weight.py` uses `fractions.Fraction` only. Every interval endpoint is rounded outward
to a multiple of `10⁻³⁰`. Sines and cosines come from alternating Taylor series with the remainder
bounded by the next term, `π` from Machin's formula, cube roots from integer cube roots, and
`∫ sin^{4/3}` from the midpoint and trapezoid rules on the two sides of the inflection point `π/6`. It
prints

    every length profile:   W >= 0.9622182822
    one length profile has: W <= 0.9622184991
    Hoelder constant lies in [0.9618315335, 0.9618317648]

The tests check the enclosures against floating-point values, check (3) on a grid for five pairs
`(t₁, t₂)`, check that `0.9622182` is a lower bound for the two-arc weight of 300 random convex polygons,
check that both certified numbers lie within `2.5·10⁻⁷` of a floating-point evaluation of the profile of
Proposition 2, and check the vertex limit and the smoothed triangle of the measurements.

## Open questions

- A universal lower bound above `0.9622185` needs more than a pointwise estimate of the two-arc weight.
  In the direction-by-direction scheme the choice of a Hardy weight on each arc is free, and the choice
  `V = −f''/f` for the projections `f` of the ground state loses nothing. Which rule for the weights, in
  terms of the curve alone, gives a universal bound?
- On the four elongated curves of the table the search found no projective parameter that makes the
  half-angle weight reach `1`. Which larger family of admissible weights does?
