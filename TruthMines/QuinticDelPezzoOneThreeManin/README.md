# Manin–Peyre Conjecture for Non-Split `(1, 3)` Smooth Quintic Del Pezzo Surfaces under the Normal-Form `ℓ_∞` Biprojective Height

This package gives a machine-checked proof in Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
only) of the Manin–Peyre conjecture—including Peyre's exact Tamagawa leading constant
`c(S_c) = (5 / 24) · τ_∞(S_c) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c) > 0` and an explicit
`O_c(B (log B) log log B)` error term—with respect to the normal-form `ℓ_∞` biprojective
anticanonical height `H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)` on **every** fixed
non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` over `ℚ`, parameterized by any monic
binary cubic form `f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³ ∈ ℤ[u, v]` with no rational root
(`NoRatRoot c`, covering **both** cyclic cubic `Gal = C₃` and non-abelian `Gal = S₃` splitting
fields), and—via the machine-checked `GL₃(ℚ) × GL₂(ℚ)` normal-form reduction in `NormalForm.lean`—for
every rational bidegree-`(2, 1)` conic-bundle pencil of non-split `(1, 3)` blow-up type with respect
to the pulled-back normal-form `ℓ_∞` biprojective anticanonical height `pulledBackHeight A My`.

## Mathematical Model, `GL₃(ℚ) × GL₂(ℚ)` Normal Form, and Height Scope

Heath-Brown and Loughran (`arXiv:2506.02829`, §2.1, Lemmas 2.1–2.3) show that every smooth quintic
del Pezzo surface over `ℚ` of geometric blow-up type `(1, 3)` (Picard rank `ρ(S) = 3`, blowing up
`ℙ²_ℚ` at one `ℚ`-rational point `P₀ = [v₀]` and one irreducible closed degree-`3` point
`M₃ = Spec K → ℙ²_ℚ` in general linear position over a cubic field `K / ℚ`) embeds via its
`2`-dimensional pencil `H⁰(ℙ²_ℚ, ℐ_M(2))` of conics through `M = {P₀} ⊔ M₃` as a bidegree-`(2, 1)`
divisor `wy₀ Q_a(z) + wy₁ Q_b(z) = 0` in `ℙ²_ℚ × ℙ¹_ℚ`.

In `NormalForm.lean` (`exists_normalForm_of_one_three_pencil`), we machine-check that every rational
conic pencil `(Q_a, Q_b)` satisfying `IsOneThreePencil K v0 w Q_a Q_b` admits an integral monic
binary cubic `c : CubicCoeffs` with `NoRatRoot c` (`K ≅_ℚ CubicField c`, automatically separable by
`discCubic_ne_zero`) and an explicit invertible coordinate transformation
`(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)` aligning `[v₀]` with `[0 : 0 : 1]` and `[w] ∈ ℙ²(K)` with `[θ : 1 : θ²]`
so that `wy₀ Q_a(z) + wy₁ Q_b(z)` transforms identically into the normal form

$$S_c : y_0 (x_1 x_2 - x_0^2) + y_1 (x_0 x_2 + a_1 x_0^2 + a_2 x_0 x_1 + a_3 x_1^2) = 0 \subset \mathbb{P}^2_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}}$$

(`x = A z`, `y = My wy`), and conversely every `c : CubicCoeffs` with `NoRatRoot c` defines a valid
non-split `(1, 3)` conic-bundle pencil over `CubicField c` (`canonical_isOneThreePencil`).

* **Open complement `U_c` (`OffExceptional` / `OffPencilExceptional`)**: By Heath-Brown and Loughran
  (`arXiv:2506.02829`, Lemma 2.3(2)), the open complement `U_c ⊂ S_c` of all ten geometric
  `(-1)`-curves (the four exceptional curves above `M = {Q₀ = Q₁ = 0}` together with the six line
  components of the three singular conic fibers `detCubic c y = 2 f_c(y₀, -y₁) = 0`) is defined by
  `(Q₀(x), Q₁(c; x)) ≠ (0, 0) ∧ detCubic c y ≠ 0`. Under `NoRatRoot c`, none of the nine non-rational
  geometric `(-1)`-curves carries a `ℚ`-rational point, and `offLines_iff_ne_zero` proves that on
  `S_c(ℚ)` this condition simplifies to `(x₀, x₁) ≠ (0, 0)`.
* **Anticanonical height (`biprojHeight` / `pulledBackHeight`)**: Since `-K_{S_c} = 𝒪(1, 1)|_{S_c}`,
  the normal-form `ℓ_∞` biprojective anticanonical Weil height on primitive representatives
  `([x], [y]) ∈ S_c(ℚ)` is `H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)`, corresponding to
  the `ℓ_∞` Segre anticanonical metric on `S_c ↪ ℙ⁵_ℚ`. For an arbitrary `(1, 3)` conic-bundle
  pencil `S(Q_a, Q_b)`, `card_openPencilSet_eq_card_openPoints` and
  `manin_peyre_general_one_three_pencil` establish the Manin–Peyre asymptotic with respect to the
  pulled-back normal-form anticanonical height `pulledBackHeight A My` under an existentially
  constructed normalization `(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)` (this transports the normal-form height and
  does not prove the asymptotic for the original-coordinate height `max(|z₀|, |z₁|, |z₂|) · max(|wy₀|, |wy₁|)`
  of Heath-Brown and Loughran `(1.1)` or arbitrary adelic anticanonical metrics on `S(Q_a, Q_b)`,
  which would require an equidistribution theorem analogous to Heath-Brown and Loughran,
  `arXiv:2506.02829`, Theorem 1.5, not proved here).
* **Peyre's Tamagawa constant (`peyreConstant c`)**:
  `c(S_c) = α(S_c) · τ_∞(S_c) · eulerProductAdic c` (`Br(S_c) / Br(ℚ) = 0` and
  `#H¹(ℚ, Pic S_{c,ℚ̄}) = 1` by `ℚ`-rationality of `S_c`), with:
  * `α(S_c) = 5 / 24` (`alphaPeyre`, Heath-Brown–Loughran Lemma 2.6, arising symmetrically in our
    Cremona torsor parametrization as `5 / 48 + 5 / 48` across the two torsor-projection chambers
    `height2 z ≤ height2 z'` and `height2 z' < height2 z`, where `z` is the primitive projection of
    `[x₀ : x₁]` and `height2 z' = H(y)`; by contrast, comparing with Heath-Brown and Loughran's
    Theorem 1.3 `H(x) ≤ H(y)` constant `1 / 24` at `ρ = 3`, an `H(x)`-vs-`H(y)` split partitions
    `5 / 24` asymmetrically into `1 / 24` and the derived difference `5 / 24 - 1 / 24 = 4 / 24`);
  * `τ_∞(S_c)` (`tauInfty c`) defined by the real Tamagawa chart integral on `[u₀ : 1 : u₂]`
    (`x₁ = 1`), which reduces (like Heath-Brown and Loughran's `[1 : u₁ : u₂]` (`x₀ = 1`) chart
    integral `(2.6)` of Lemma 2.9) to their chart-free surface integral
    `(1 / 2) ∫_{‖v‖_∞ ≤ 1} dv / h_Q(v)`; and
  * `eulerProductAdic c = lim_{N → ∞} ∏_{p ≤ N, p prime} τ_p(S_c)` defined as the **ordered**
    prime-cutoff limit, where each local density
    `τ_p(S_c) = (1 - p⁻¹)³ lim_{k → ∞} f_S(p^k) p^{-2k}` (`tauAdic c p`) is defined directly from
    jointly unimodular homogeneous `(ℤ / p^k ℤ)`-point counts (`UnimodularMod3`, `UnimodularMod2`)
    on `𝒮_c ⊂ ℙ²_ℤ × ℙ¹_ℤ` for **all** primes `p` (including ramified/singular primes `p ∣ 2 Δ(f_c)`).
    Convergence and strict positivity `0 < eulerProductAdic c` are proved **unconditionally** in
    `EulerProduct.lean` (`tendsto_eulerProductAdic`, `eulerProductAdic_pos`) via the Hecke–Landau
    analytic continuation of the pole-removed Dedekind zeta function `(s - 1) ζ_{K_c}(s)`
    (`poleRemovedL1`) for the cubic field `K_c = ℚ[t] / (f_c(t, 1))`, its nonzero residue at the
    simple pole `s = 1`, and boundary non-vanishing along `Re(s) ≥ 1` (so the entire pole-removed
    ratio `(s - 1) ζ_{K_c}(s) / ((s - 1) ζ(s))` is nonzero at `s = 1`, with zero `GRH` or
    Galois-closure assumptions, covering both `Gal = C₃` and `Gal = S₃`).

## Prior Literature and Novelty

As surveyed in Heath-Brown and Loughran (`arXiv:2506.02829`, June 2025, §1.1), the full-count
Manin–Peyre asymptotic for smooth quintic del Pezzo surfaces over `ℚ` of blow-up type `(1, 3)`
(`ρ(S) = 3`) was previously open for every surface and every anticanonical height: Heath-Brown and
Loughran established the order-of-magnitude bounds `B (log B)² ≪ N(U_c, B) ≪ B (log B)²`
(`arXiv:2506.02829`, Theorem 1.1) together with the `H(x) ≤ H(y)` sub-count asymptotic `N₁(U_c, B)`
with constant `2^{1 - ρ} / (3 (ρ - 1)!) · τ_∞(S_c) · ∏_p τ_p(S_c) = (1 / 24) · τ_∞(S_c) · ∏_p τ_p(S_c)`
at `ρ = 3` (Theorem 1.3), leaving the complementary `H(x) > H(y)` range (whose expected share
`(5 / 24 - 1 / 24) = 4 / 24` is derived by subtracting Theorem 1.3's `1 / 24` from Lemma 2.6's
`α = 5 / 24`) and the full count `N(U_c, B)` open (whereas their full asymptotic Theorem 1.2 covers
only the degree-`4` `A₄` / `S₄` case `ρ = 2`).

Rather than splitting by `H(x)` versus `H(y)`, our proof parametrizes `U_c(ℚ)` via the symmetric
off-diagonal primitive-pair Cremona torsor `(z, z')` (`z = [x₀ : x₁]` primitive,
`y = canonNeg2 z'` representing `[z'₀ : -z'₁] ∈ ℙ¹(ℚ)`)
and partitions by `height2 z ≤ height2 z'` versus `height2 z' < height2 z`, establishing the full
Manin–Peyre asymptotic `(5 / 24) · τ_∞(S_c) · ∏_p τ_p(S_c) · B (log B)²` on `U_c(ℚ)` under the
normal-form `ℓ_∞` biprojective anticanonical height with an explicit `O_c(B (log B) log log B)` error
term.

## Main Theorems (`Asymptotic.lean` & `NormalForm.lean`)

* `QuinticDelPezzoOneThreeManin.peyreConstant_pos`:
  `∀ {c : CubicCoeffs}, NoRatRoot c → 0 < peyreConstant c`
* `QuinticDelPezzoOneThreeManin.manin_peyre_error`:
  `∀ {c : CubicCoeffs}, NoRatRoot c → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B → |(#(openPoints c B) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2| ≤ C * B * Real.log B * Real.log (Real.log B)`
* `QuinticDelPezzoOneThreeManin.manin_peyre_nonsplit_one_three_quintic_del_pezzo`:
  `∀ {c : CubicCoeffs}, NoRatRoot c → Tendsto (fun B : ℝ => (#(openPoints c B) : ℝ) / (B * (Real.log B) ^ 2)) atTop (𝓝 (peyreConstant c))`
* `QuinticDelPezzoOneThreeManin.manin_peyre_general_one_three_pencil`:
  Manin–Peyre asymptotic for arbitrary `(1, 3)` rational conic-bundle pencils over any cubic field
  `K / ℚ` under the pulled-back normal-form `ℓ_∞` biprojective anticanonical height
  `pulledBackHeight A My` (for an existentially constructed `(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)`,
  transporting the normal-form height rather than the original-coordinate height `max|z| · max|wy|`),
  via `exists_normalForm_of_one_three_pencil` and `card_openPencilSet_eq_card_openPoints`.
* `QuinticDelPezzoOneThreeManin.exampleCyclicCubic_manin_peyre` &
  `exampleNonAbelianCubic_manin_peyre`:
  Concrete machine-checked `Gal = C₃` (`f(u, v) = u³ - 3 u v² + v³`, `Δ = 9²`) and `Gal = S₃`
  (`f(u, v) = u³ + u v² + v³`, `Δ = -31`) non-vacuity and `IsOneThreePencil` satisfiability
  witnesses.

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Model.lean` | Bidegree-`(2, 1)` surface `S_c ⊂ ℙ²_ℚ × ℙ¹_ℚ`, automatic separability `discCubic_ne_zero`, open complement `openPoints c B`, `offLines_iff_ne_zero`, joint unimodularity `fS`, and Peyre constant definitions (`alphaPeyre = 5 / 24`, `tauInfty`, `tauAdic`, ordered prime-cutoff `eulerProductAdic`, `peyreConstant`). |
| `Torsor.lean` | Pure `ℤ`-model off-diagonal primitive-pair `(z, z')` Cremona parametrization (`card_openPoints_eq_card_primPairs`, avoiding any class-number or unit-group assumptions on `K_c`), single-gcd identity `gcd_rawX_eq_w1` (`gcd(X₀, X₁, X₂) = gcd(det2 z z', f_c(z))`), Cremona involution symmetry `w1Nat_comm`, and exact `2`-chamber torsor partition `card_openPoints_eq_add_chambers` (`height2 z ≤ height2 z'` and `height2 z' < height2 z`). |
| `RealDensity.lean` | Integrability and positivity `0 < τ_∞(S_c)` (`integrable_tauIntegrand`, `tauInfty_pos`), slice Fubini identity `integral_pairKernel_eq_tauInfty` identifying both `pairKernel` slice integrals directly with `tauInfty c`, and `2D` star-body fiber volumes `volume_fiberStarOne` and `volume_fiberStarTwo` (for `R ≥ 0` and nonvanishing cubic fiber `f_c(u, 1) ≠ 0`). |
| `PadicDensity.lean` | Good-prime Hensel stabilization `nuCubic_prime_pow_of_coprime_disc` (`ν_c(p^k) = ν_c(p)` for `p ∤ |discCubic c|` and `k ≥ 1`), bad-prime uniform Hensel root-count bound `nuCubic_prime_pow_le` (`ν_c(p^k) ≤ p^{2 v_p(|discCubic c|) + 1}`), and exact mod-`p^k` blow-up point-count formula `fS_prime_pow_div_eq`, density convergence `tendsto_padicDensitySeq`, series identity `tauAdic_eq_series`, and positivity `tauAdic_pos` across **all** primes `p` (good or bad), specializing at good primes (`tauAdic_of_coprime`) to `tauAdic c p = (1 - p⁻¹)³ (1 + (2 + nuCubic c p) / p + p⁻²)`. |
| `EulerProduct.lean` | Unconditional conditional convergence and positivity `0 < eulerProductAdic c` (`tendsto_eulerProductAdic`, `eulerProductAdic_pos`) via prime-ideal splitting in `𝒪_{K_c}`, Hecke–Landau analytic continuation of the pole-removed Dedekind zeta function `(s - 1) ζ_{K_c}(s)` (`poleRemovedL1`, nonzero simple-pole residue at `s = 1` and boundary non-vanishing on `Re(s) ≥ 1`), and Dirichlet–Newman summation `tendsto_sum_nuCubic_sub_one_div_prime` of `∑_{p ≤ N} (nuCubic c p - 1) / p`. |
| `SieveWeight.lean` | Torsor sieve weight `sieveWeight c m = sieveBaseConst c * normSieveMult c m` (global base constant `sieveBaseConst c ∈ (0, 1)` times multiplicative `normSieveMult c m`, `normSieveMult_mul_of_coprime`) for `w₁ = gcd(det2 z z', f_c(z))`, exact local Euler factor identity `local_euler_sieveWeight_eq_tauAdic`, logarithmic interval asymptotics `abs_sum_sieveWeight_div_interval_approx`, and completed inner/outer sieve densities (`innerSieveComplete_eq_divisor_sum`, `innerK2Complete_eq`, `outer_sieveWeight_completion`). |
| `CuspTruncation.lean` | Chamber kernel integral `integral_chamberKernelSlice_eq_tauInfty` (`∫ u, chamberKernelSlice ch c u = tauInfty c`), `4`-to-`1` canonical sign quotient `card_primChamber_eq` (`#(primChamber false c B) = 4 #(chamberOne c B)` and `#(primChamber true c B) = 4 #(chamberTwo c B)`), divisor-moment bounds `sum_nuCubic_le`, and `2D` inner sublattice star-body volume approximation `abs_card_innerSublatticeFinset_sub_volume_le`. |
| `OuterLattice.lean` | Reduced `2D` congruence-sublattice basis `exists_reduced_congruence_basis`, shifted-square lattice asymptotic `abs_card_shifted_square_congruence_sub_le`, cubic divisor-moment bounds `sum_tau2_cubic_le` / `sum_tau3_cubic_le`, `3`-interval sublevel decomposition `exists_cubic_sublevel_three_intervals`, and outer shell bounds `sum_outerShell_window_le`. |
| `InnerSieve.lean` | Half-plane sign folding `abs_card_primChamber_sub_two_pos_le`, dyadic outer-shell cusp truncation (`sum_outerZShell_window_le`, `sum_outerZShell_large_slope_le`), active grid-box reduction `abs_card_primChamberPos_sub_activeInner_le`, and inner Möbius/sublattice reduction `abs_card_primChamber_sub_two_boxCenterSieve_le` (`#(primChamber ch c B) = 2 · boxCenterSieveSum ch c B + O_c(B log B log log B)`). |
| `LatticeSieve.lean` | Outer congruence-sublattice summation `abs_boxCenterSieveSum_sub_boxMainSum_le`, exact `3`-piece logarithmic pentagon integral `integral_gPentagon_eq_five_twentyfourths` giving `boxMainSum ch c B = (5 / 24) τ_∞(S_c) (∏_p τ_p) B (log B)² + O_c(B log B log log B)` (`abs_boxMainSum_sub_le`), hence `2 · (5 / 24) = 5 / 12` on `primChamber ch c B` (`primChamber_asymptotic_error`), `(1 / 4) · (5 / 12) = 5 / 48` on each canonical torsor chamber, and `5 / 48 + 5 / 48 = 5 / 24 = alphaPeyre` (`manin_peyre_error_all`). |
| `NormalForm.lean` | Machine-checked `GL₃(ℚ) × GL₂(ℚ)` normal-form reduction `exists_normalForm_of_one_three_pencil`, converse `IsOneThreePencil` satisfiability witness `canonical_isOneThreePencil`, and exact height-preserving point-count bijection `card_openPencilSet_eq_card_openPoints`. |
| `Asymptotic.lean` | Headline theorems `peyreConstant_pos`, `manin_peyre_error`, `manin_peyre_nonsplit_one_three_quintic_del_pezzo`, universal `(1, 3)` pencil theorem `manin_peyre_general_one_three_pencil`, and concrete `C₃` / `S₃` witnesses `exampleCyclicCubic_manin_peyre` and `exampleNonAbelianCubic_manin_peyre`. |
