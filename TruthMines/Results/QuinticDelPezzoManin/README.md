# Manin–Peyre Conjecture for Non-Split `(1, 1, 2)` Smooth Quintic Del Pezzo Surfaces over `ℚ`

This package gives a machine-checked proof in Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
only) of the full Manin–Peyre conjecture—including Peyre's exact Tamagawa leading constant
`c(S_d) = (1 / 24) · τ_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_d) > 0` and an explicit
`O_d(B (log B)² log log B)` error term—for **every** fixed non-split `(1, 1, 2)` smooth quintic del
Pezzo surface `S_d` over `ℚ`, parameterized by any non-square integer `d : ℤ` (`¬ IsSquare d`),
with respect to the specific `ℓ_∞` biprojective anticanonical height
`H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)` on the normal form `S_d`.

## Mathematical Model and Normal Form

Heath-Brown and Loughran (`arXiv:2506.02829`, §2.1, Lemma 2.1) show that every smooth quintic del
Pezzo surface over `ℚ` admitting a conic bundle structure embeds as a bidegree-`(2, 1)` divisor
`y₀ Q₀(x) + y₁ Q₁(x) = 0` in `ℙ²_ℚ × ℙ¹_ℚ`. Specializing to geometric blow-up type `(1, 1, 2)`
(Picard rank `ρ(S) = 4`, blowing up `ℙ²_ℚ` at two `ℚ`-rational points `P₁, P₂` and one
`ℚ(√d)`-conjugate pair `{Q₊, Q₋}` in general linear position, with `d ∈ ℤ` non-square), every such
surface `S` is isomorphic over `ℚ` via `PGL₃(ℚ) × PGL₂(ℚ)` to the explicit normal form

$$S_d : y_0 (x_0 x_1 - d x_2^2) + y_1 x_2 (x_0 - x_1) = 0 \subset \mathbb{P}^2_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}},$$

obtained by sending `P₁, P₂` to `[1 : 0 : 0]` and `[0 : 1 : 0]`, normalizing their span's unique
intersection with the `ℚ`-rational line `L_±` joining `Q₊, Q₋` to `[1 : 1 : 0]`, and choosing a
`ℚ`-basis vector on `L_±` so that `{Q₊, Q₋} = {[±√d : ±√d : 1]}` for a non-square integer `d : ℤ`.

* **Open complement `U_d` (`OffExceptional`)**: By Heath-Brown and Loughran (`arXiv:2506.02829`,
  Lemma 2.3(2)), the open complement `U_d ⊂ S_d` of all ten geometric `(-1)`-curves (the four
  exceptional curves above `M = {Q₀ = Q₁ = 0}` together with the six line components of the three
  singular conic fibers `detCubic d y = 2 y₀ (d y₀² - y₁²) = 0`) is defined by
  `(Q₀(x), Q₁(x)) ≠ (0, 0) ∧ detCubic d y ≠ 0`. On canonical primitive integral representatives for
  `¬ IsSquare d`, `offLines_iff_pos_coords` proves this is equivalent to
  `0 < x₂ ∧ 0 < y₀ ∧ x₀ ≠ x₁`.
* **Anticanonical height (`biprojHeight`)**: Since `-K_{S_d} = 𝒪(1, 1)|_{S_d}`, the specific `ℓ_∞`
  biprojective anticanonical Weil height on primitive representatives `([x], [y]) ∈ S_d(ℚ)` is
  `H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)`, corresponding to the `ℓ_∞` Segre
  anticanonical metric on `S_d ↪ ℙ⁵_ℚ`. For any `c ∈ ℚˣ` with `c² d ∈ ℤ`, the explicit morphism
  `([x₀ : x₁ : x₂], [y₀ : y₁]) ↦ ([x₀ : x₁ : c x₂], [c y₀ : y₁])` defines a `ℚ`-isomorphism
  `S_{c² d} ≅_ℚ S_d` that pulls back `H` on `S_d` to a rescaled anticanonical height on `S_{c² d}`
  whenever `|c| ≠ 1`. Because `¬ IsSquare d` excludes `d = 0` and `d = 1` and each non-trivial
  square class in `ℚˣ / (ℚˣ)² \ {1}` has a unique squarefree integer representative `d ∉ {0, 1}`,
  restricting `d` to squarefree integers `d ∉ {0, 1}` furnishes one canonical anticanonical height
  per `ℚ`-isomorphism class of type `(1, 1, 2)` (while our theorems hold directly for every
  non-square integer `d : ℤ`; transferring the asymptotic from `H(x, y)` to arbitrary adelic
  anticanonical metrics would require an equidistribution theorem analogous to Heath-Brown and
  Loughran, `arXiv:2506.02829`, Theorem 1.5, which is not proved here).
* **Peyre's Tamagawa constant (`peyreConstant d`)**:
  `c(S_d) = α(S_d) · τ_∞(S_d) · eulerProductAdic d` (`Br(S_d) / Br(ℚ) = 0` and
  `#H¹(ℚ, Pic S_{d,ℚ̄}) = 1` by `ℚ`-rationality of `S_d`), with:
  * `α(S_d) = 1 / 24` (`alphaPeyre`, Heath-Brown–Loughran Lemma 2.6);
  * `τ_∞(S_d)` (`tauInfty d`) defined by the real chart integral `(2.6)` of Heath-Brown–Loughran
    Lemma 2.9; and
  * `eulerProductAdic d = lim_{N → ∞} ∏_{p ≤ N, p prime} τ_p(S_d)` defined as the **ordered**
    prime-cutoff limit (avoiding unordered `∏'`, since `τ_p(S_d) = 1 + χ_{K_d}(p) / p + O(p⁻²)` for
    `p ∤ 4 |d|` is conditionally convergent via `L(1, χ_{K_d})`, where `χ_{K_d}` denotes the
    **primitive quadratic Artin character** of `K_d = ℚ(√d)`), where each local density
    `τ_p(S_d) = (1 - p⁻¹)⁴ lim_{k → ∞} f_S(p^k) p^{-2k}` (`tauAdic d p`) is defined directly from
    jointly unimodular homogeneous `(ℤ / p^k ℤ)`-point counts (`UnimodularMod3`, `UnimodularMod2`)
    on the integral model `𝒮_d ⊂ ℙ²_ℤ × ℙ¹_ℤ` (§2.4, equation (2.8)) for **all** primes `p`,
    including `p = 2` and `p ∣ d`. Because `Pic(S_{d,ℚ̄}) ≅ ℤ³ ⊕ ℤ[Gal(K_d/ℚ)]` has Artin
    `L`-function `ζ(s)⁴ L(s, χ_{K_d})`, the ordered product of `(1 - p⁻¹)⁴ ω_p` absorbs
    `L(1, χ_{K_d})` across all primes and equals Peyre's normalized Tamagawa product
    `lim_{s → 1} (s - 1)⁴ L(s, Pic S_{d,ℚ̄}) · ∏_p L_p(1, Pic S_{d,ℚ̄})⁻¹ ω_p`. (In
    `PadicDensity.lean`, convergence is proved via the auxiliary modulus-`4 |d|` Dirichlet character
    `χ_d` (`chiReal d` / `chiDirichlet`), which vanishes on primes `p ∣ 4 |d|`—e.g. for `d = 5`,
    `χ_5(2) = 0` whereas `χ_{ℚ(√5)}(2) = -1`, so `L(1, χ_5) = (3 / 2) L(1, χ_{ℚ(√5)})`; because
    `tendsto_eulerProductAdic` multiplies and divides each prime factor `τ_p(S_d)` by
    `(1 - χ_d(p) p⁻¹)`, the auxiliary factors cancel identically at every prime `p`, leaving
    `eulerProductAdic d` completely independent of the auxiliary modulus `4 |d|`.)

## Prior Literature, Quadratic Square Classes, and Novelty

Two surfaces `S_{d₁}` and `S_{d₂}` are isomorphic over `ℚ` if and only if `d₁ / d₂ ∈ (ℚˣ)²` (they
share the same quadratic splitting field `ℚ(√d)`), via
`([x₀ : x₁ : x₂], [y₀ : y₁]) ↦ ([x₀ : x₁ : c x₂], [c y₀ : y₁])` for `d₁ = c² d₂`, which changes the
`ℓ_∞` biprojective height `H(x, y)` on `S_{c² d}` when `|c| ≠ 1`.

As surveyed in Heath-Brown and Loughran (`arXiv:2506.02829`, June 2025, §1.1), Manin's conjecture
for smooth quintic del Pezzo surfaces over `ℚ` was previously established only for:

1. **Split `(1, 1, 1, 1)` (`ρ = 5`)**: R. de la Bretèche (*Duke Math. J.* **113** (2002), 421–464),
   T. D. Browning (*New York J. Math.* **28** (2022), 1193–1229), C. Bernert and U. Derenthal
   (*Adv. Math.* **482** (2025), 110561, `arXiv:2405.20293`, over arbitrary number fields),
   C. Bernert and U. Derenthal (`arXiv:2505.06065`, May 2025, elementary proof over `ℚ`), and
   C. Bernert, U. Derenthal, and F. Wilsch (`arXiv:2607.14866`, July 2026).
2. **Non-split `(1, 1, 2)` (`ρ = 4`) exclusively for the Gaussian splitting field `ℚ(i)`
   (`d = -c²` with `c ≠ 0`, proved for a standard anticanonical height on `S_{-1}`)**: R. de la
   Bretèche and É. Fouvry (*J. Reine Angew. Math.* **576** (2004), 63–122), using unique
   factorization and finiteness of units in `ℤ[i]`.
3. **Type `(4)` (`ρ = 2`) with Galois action `A₄` or `S₄`**: D. R. Heath-Brown and D. Loughran
   (`arXiv:2506.02829`, Theorem 1.2). For `(1, 1, 2)`, Heath-Brown and Loughran proved only the
   order-of-magnitude bounds `B (log B)³ ≪ N(U_d, B) ≪ B (log B)³` (Theorem 1.1) and the half-cone
   asymptotic for `N₁(U_d, B)` (`H(x) ≤ H(y)`, equation (1.2), Theorem 1.3).

While our theorems include `d = -c²` (`c ≠ 0`, `ℚ(i)`) for the normal-form height `H(x, y)`, the
novel external cases are all `d : ℤ` satisfying `¬ IsSquare d ∧ ¬ IsSquare (-d)`—every quadratic
splitting field `ℚ(√d) ≠ ℚ(i)`, covering **all** real quadratic fields `d > 1` with infinite Pell
unit groups and **all** imaginary quadratic fields `ℚ(√d) ≠ ℚ(i)` of arbitrary class number—which,
to the best of our knowledge (as surveyed in Heath-Brown and Loughran, `arXiv:2506.02829`, §1.1),
were previously open for any anticanonical height. For **each fixed** non-square integer `d : ℤ`
(`¬ IsSquare d`), our headline theorems establish the full Manin–Peyre asymptotic as `B → ∞`—with a
`d`-dependent implied error constant `C = C(d) > 0` in `O_d(B (log B)² log log B)`—with respect to
the `ℓ_∞` biprojective anticanonical height `H(x, y)` on `S_d`.

## Main Theorems (`Asymptotic.lean`)

* `QuinticDelPezzoManin.peyreConstant_pos`:
  `∀ {d : ℤ}, ¬ IsSquare d → 0 < peyreConstant d`
* `QuinticDelPezzoManin.manin_peyre_error`:
  `∀ {d : ℤ}, ¬ IsSquare d → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B → |(#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| ≤ C * B * (Real.log B) ^ 2 * Real.log (Real.log B)`
* `QuinticDelPezzoManin.manin_peyre_nonsplit_quintic_del_pezzo`:
  `∀ {d : ℤ}, ¬ IsSquare d → Tendsto (fun B : ℝ => (#(openPoints d B) : ℝ) / (B * (Real.log B) ^ 3)) atTop (𝓝 (peyreConstant d))`

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Model.lean` | Smooth bidegree-`(2, 1)` surface, `openPoints d B`, arithmetic characterization `offLines_iff_pos_coords`, joint unimodularity predicates `UnimodularMod3` / `UnimodularMod2` (`fS`), and Peyre constant definitions (`alphaPeyre`, `tauInfty`, `tauAdic`, ordered prime-cutoff `eulerProductAdic`, `peyreConstant`). |
| `Torsor.lean` | Pure `ℤ`-model `S₃`-symmetric 6-parameter integral gcd-descent parametrization (`card_openPoints_eq_card_torsorPoints`; dimension `2 + ρ(S_d) = 6`, distinct from a 7-dimensional geometric universal torsor), avoiding any class-number or unit-group hypotheses on `ℚ(√d)`; Plücker syzygy `Θ₀ + Θ₁ + Θ₂ = -d Φ`; exact 3-chamber `S₃`-Weyl partition (`card_openPoints_eq_sum_chambers`); and fiberwise 6-parameter reconstruction (`isTorsorTuple_extendInner`). |
| `RealDensity.lean` | Integrability and positivity `0 < τ_∞(S_d)` (`tauInfty_pos`); 3-chamber real-density invariance `integral_chamberIntegrand_eq_tauInfty` (proving via fiberwise 1D Möbius/Cremona change of variables `u ↦ v + (v² - d) / (u - v)` with Jacobian `|v² - d| / (u - v)²` that **each** Weyl chamber `k ∈ Fin 3` has 2D density integral equal to `τ_∞(S_d)`, and `(1 / 3) · τ_∞(S_d)` after integrating the inner 3D cone `volume_cone3D_sum_signs`); and sliver-boundary measure bound `volume_cone3DBad_le`. |
| `PadicDensity.lean` | Exact mod-`p^k` Hensel / blow-up point count (`fS_prime_pow_div_eq`, formalizing an explicit specialization of Heath-Brown and Loughran Lemma 2.12 with `f_M(p^j) = 2 + ν_d(p^j)`) uniformly for all primes `p` (including `p = 2` and `p ∣ d`) and `k ≥ 1`; equality between local `p`-adic density `tauAdic d p` and the local sieve Euler factor (`torsorEulerFactor_eq_tauAdic`); `L(1, χ_d) > 0` (`LOneChi_pos`) for the auxiliary modulus-`4 |d|` Dirichlet character `χ_d` and conditional prime-cutoff convergence `tendsto_eulerProductAdic` via Abel summation and character orthogonality (with identical cancellation of the auxiliary `(1 - χ_d(p) p⁻¹)` factors); and `peyreConstant_pos_of_not_isSquare`. |
| `CuspTruncation.lean` | `g₀^(-1/6)` divisibility decay (`card_torsor_div_le`) across 7-parameter dyadic size buckets (`(u₀, w₀, w₁, w₂, |m₀|, |m₁|, |m₂|)` on the 6-parameter descent space `(w₁, w₂, m₀, u₀, s₁, s₂)`) and real quadratic Pell cusps `d > 0`, and restriction of each chamber count to `goodChamberPoints` over the `T₃`-shaved effective-cone polytope (`card_chamberPoints_sub_goodChamberPoints_le`) with `O_d(B (log B)² log log B)` error. |
| `LatticeSieve.lean` | Collapse of `gcd(|s₀|, w₀) = 1` Möbius inversion (`sieveT0`) into congruence modulus `|m₀| k₀`, secondary Möbius truncations (`sieveT1a`, `sieveT1b`) on `gcd(|s_i|, u₀) = 1`, and 3D congruence-lattice geometry-of-numbers volume approximation (`abs_k0_a1_a2_sieve_sub_trunc_cone_le`) against `Cone3D` and `Cone3DBad`. |
| `SieveCompletion.lean` | Multiplicative completion of the truncated 4-tuple local sieve sum to the full arithmetic weight `baseSieveConst d · normSieveWeight d w₁ w₂ |m₀|` and reduction of the 2D outer-cone integral to `(1 / 3) τ_∞(S_d)` via `integral_chamberIntegrand_eq_tauInfty` (`chamberPoints_sieve_main`). |
| `PolytopeSum.lean` | 3D Euler-product Dirichlet convolution `normSieveWeight = (1 ∗ 1 ∗ (1 ∗ χ_d)) ∗ normConvH`, `L^1` / `σ = 3/4` tail bounds on `normConvH`, 1D summation of `(1 ∗ χ_d)(v₃) / v₃`, and elementary 2D cubic telescoping of `sliceLen` yielding volume `1 / 24 = α(S_d)` (`sum_outerNatPolytope_normSieveWeight_approx`). |
| `Asymptotic.lean` | Assembly of the three Weyl chambers and polytope evaluation to prove `peyreConstant_pos`, `manin_peyre_error`, and `manin_peyre_nonsplit_quintic_del_pezzo`. |
