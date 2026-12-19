# Manin–Peyre Conjecture for Non-Split `(1, 1, 2)` Smooth Quintic Del Pezzo Surfaces over `ℚ`

This package proves the full Manin–Peyre conjecture—including Peyre's exact Tamagawa leading
constant `c(S_d) = (1 / 24) · τ_∞(S_d) · ∏_p τ_p(S_d) > 0` and an explicit
`O_d(B (log B)² log log B)` error term—for **every** non-split `(1, 1, 2)` smooth quintic del
Pezzo surface over `ℚ`, parameterized by any non-square integer `d : ℤ` (`¬ IsSquare d`).

## Mathematical Model and Normal Form

Every smooth quintic del Pezzo surface `S` over `ℚ` of geometric blow-up type `(1, 1, 2)`
(Picard rank `ρ(S) = 4`, blowing up `ℙ²_ℚ` at two `ℚ`-rational points `P₁, P₂` and one
`ℚ(√d)`-conjugate pair `{Q₊, Q₋}` in general linear position, with `d ∈ ℤ` non-square) is
isomorphic over `ℚ` via `PGL₃(ℚ) × PGL₂(ℚ)` to the canonical bidegree-`(2, 1)` surface

$$S_d : y_0 (x_0 x_1 - d x_2^2) + y_1 x_2 (x_0 - x_1) = 0 \subset \mathbb{P}^2_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}}$$

of Heath-Brown and Loughran (`arXiv:2506.02829`, §2.1): sending `P₁, P₂` to `[1 : 0 : 0]` and
`[0 : 1 : 0]`, normalizing their span's unique intersection with the `ℚ`-rational line `L_±`
joining `Q₊, Q₋` to `[1 : 1 : 0]`, and choosing the third `ℚ`-basis vector on `L_±` moves
`{Q₊, Q₋}` to `[±√d : ±√d : 1]` (up to absorbing a rational square into `d`, which is covered
since our theorems quantify over **all** `d : ℤ` satisfying `¬ IsSquare d`).

* **Open complement `U_d` (`OffExceptional`)**: By Heath-Brown and Loughran (`arXiv:2506.02829`,
  Lemma 2.3(2)), the open complement `U_d ⊂ S_d` of all ten geometric `(-1)`-curves (the four
  exceptional curves above `M = {Q₀ = Q₁ = 0}` together with the six line components of the three
  singular conic fibers `detCubic d y = 2 y₀ (d y₀² - y₁²) = 0`) is defined by
  `(Q₀(x), Q₁(x)) ≠ (0, 0) ∧ detCubic d y ≠ 0`. On canonical primitive integral representatives for
  `¬ IsSquare d`, `offLines_iff_pos_coords` proves this is equivalent to
  `0 < x₂ ∧ 0 < y₀ ∧ x₀ ≠ x₁`.
* **Anticanonical height (`biprojHeight`)**: Since `-K_{S_d} = 𝒪(1, 1)|_{S_d}`, the canonical
  biprojective anticanonical Weil height on primitive representatives `([x], [y]) ∈ S_d(ℚ)` is
  `H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)` (matching the Segre anticanonical embedding
  `S_d ↪ ℙ⁵_ℚ` with the `ℓ_∞` norm at `∞`; changing to another smooth anticanonical height metric
  scales both `N(U_d, B)`'s leading coefficient and `τ_∞(S_d)` identically, while our formal
  theorems prove the asymptotic directly for this canonical biprojective height).
* **Peyre's Tamagawa constant (`peyreConstant d`)**:
  `c(S_d) = α(S_d) · τ_∞(S_d) · ∏_p τ_p(S_d)` (`Br(S_d) / Br(ℚ) = 0` by `ℚ`-rationality of `S_d`),
  with `α(S_d) = 1 / 24` (Heath-Brown–Loughran Lemma 2.6), `τ_∞(S_d)` defined by equation `(2.6)`
  of Heath-Brown–Loughran Lemma 2.9, and `τ_p(S_d) = (1 - p⁻¹)⁴ lim_{k → ∞} f_S(p^k) p^{-2k}`
  defined directly from homogeneous primitive `(ℤ / p^k ℤ)`-point counts on the integral model
  `𝒮_d ⊂ ℙ²_ℤ × ℙ¹_ℤ` (§2.4).

## Prior Literature and Novelty

As documented in Colpo, Derenthal, and Hwang (`arXiv:2612.22699`, Dec 2026, §1.1) and Heath-Brown
and Loughran (`arXiv:2506.02829`, June 2025, §1.1), Manin's conjecture for smooth quintic del
Pezzo surfaces over `ℚ` was previously established only for:

1. **Split `(1, 1, 1, 1)` (`ρ = 5`)**: R. de la Bretèche (*Duke Math. J.* **113** (2002), 421–464),
   T. D. Browning (*New York J. Math.* **28** (2022), 1193–1229), C. Bernert and U. Derenthal
   (*Adv. Math.* **482** (2025), 110561; `arXiv:2505.06065`, May 2025), and C. Bernert,
   U. Derenthal, and F. Wilsch (`arXiv:2607.14866`, July 2026).
2. **Non-split `(1, 1, 2)` (`ρ = 4`) exclusively for `d = -1` (`ℚ(i)`)**: R. de la Bretèche and
   É. Fouvry (*J. Reine Angew. Math.* **576** (2004), 63–122), using unique factorization and
   finiteness of units in `ℤ[i]`.
3. **Type `(4)` (`ρ = 2`) with Galois action `A₄` or `S₄`**: D. R. Heath-Brown and D. Loughran
   (`arXiv:2506.02829`, Theorem 1.2). For `(1, 1, 2)`, Heath-Brown and Loughran proved only the
   order-of-magnitude bounds `B (log B)³ ≪ N(U_d, B) ≪ B (log B)³` (Theorem 1.1) and the half-cone
   asymptotic `H(x) ≤ H(y)` (Theorem 1.3).

All non-split `(1, 1, 2)` surfaces `S_d` over `ℚ` with non-square `d ≠ -1`—covering every real
quadratic extension (`d > 1`, infinite Pell unit group) and every imaginary quadratic extension
(`d < -1`, arbitrary class number)—were open.

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Model.lean` | Smooth bidegree-`(2, 1)` surface `S_d`, `openPoints d B`, arithmetic simplification `offLines_iff_pos_coords`, and Peyre constant definitions (`alphaPeyre`, `tauInfty`, `tauAdic`, `peyreConstant`). |
| `Torsor.lean` | Pure `ℤ`-model `S₃`-symmetric universal torsor bijection (`card_openPoints_eq_card_torsorPoints`), avoiding any class-number or unit-group hypotheses on `ℚ(√d)`; Plücker syzygy `Θ₀ + Θ₁ + Θ₂ = -d Φ`; three-chamber `S₃`-Weyl partition (`card_openPoints_eq_sum_chambers`); and fiberwise reconstruction from outer `(w₁, w₂, m₀)` and inner `(u₀, s₁, s₂)` (`isTorsorTuple_extendInner`). |
| `LocalDensities.lean` | Cremona birational Jacobian identity equating each Weyl chamber's real volume to `(1 / 3) τ_∞(S_d)`, mod-`p^k` Hensel / blow-up point count `f_M(p^j) = 2 + ν_d(p^j)` for all primes `p` (including `p = 2` and `p ∣ d`), Euler product convergence, and `peyreConstant_pos`. |
| `CuspTruncation.lean` | Renormalized scale analysis `(B_{u₀}, B_{w₀}, B_{s₁}, B_{s₂})`, dyadic cusp truncation (`O_d(W^{-5/3} B (log B)⁴)` uniformly for `d < 0` and real quadratic Pell cusps `d > 0`), and `T₂`-tightened restriction of `(w₁, w₂, |m₀|)` to the 5-vertex effective-cone pyramid `𝒬` of volume `1 / 24 = α(S_d)`. |
| `LatticeSieve.lean` | Collapse of `gcd(|s₀|, w₀) = 1` Möbius inversion into modulus `|m₀| k₀`, squarefree divisor sieve on `gcd(|s_i|, u₀ w_i) = 1`, and 3D congruence-lattice volume estimation over `(u₀, s₁, s₂)`. |
| `Asymptotic.lean` | Partial summation of the Euler-product arithmetic density over `(w₁, w₂, |m₀|)` on `𝒬`, proving `manin_peyre_error`, `manin_peyre_nonsplit_quintic_del_pezzo`, and `peyreConstant_pos`. |
