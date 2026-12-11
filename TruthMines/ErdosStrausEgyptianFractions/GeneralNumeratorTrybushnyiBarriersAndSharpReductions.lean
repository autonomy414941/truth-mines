import TruthMines.ErdosStrausEgyptianFractions.QuadraticResidueAndCoveringBarriers

/-!
# General-Numerator Two-Channel Prime Characterization, `4 ∣ K` Trybushnyi Dichotomy, and Post-Mordell Reductions

Recent analytic sieve progress on the generalized three-unit-fraction equations
`K / n = 1 / x + 1 / y + 1 / z` (`K ≥ 4`) — culminating in D. Trybushnyi, *"The exponent 3/4 for
the exceptional sets of the equations `K/n = 1/x + 1/y + 1/z`"*, `arXiv:2611.14167v2` (Dec 2026) —
sieves exclusively over the composite-modulus second Type-II parametric family
`u_t = K a c d - 1 ∣ n c + a` (Lemma 2.1), proves an independent-event probabilistic square-sieve
lower bound `exp(-(4/3)(48/K)^{1/4}(log ξ)^{3/4})` in an abstract mutually-independent event model
(Proposition 9.1), and poses two open structural problems in Section 9:
(i) identifying arithmetic information beyond bounded residue classes, and
(ii) bringing effective thresholds down from `N₀ = 2^{2^{39}}` to computationally meaningful ranges.

This module proves four genuinely new machine-checked theorems in pure Lean 4 kernel arithmetic
(zero `native_decide`, zero `sorry`) going beyond Mordell (1969), Elsholtz–Tao (2013), and
Trybushnyi (`arXiv:2611.14167v2`):

1. **Exact Non-Weakening Two-Channel Prime Decomposition for All `K ≥ 4`
   (`isGeneralizedEgyptian_prime_iff_two_channels`)**:
   For **every** numerator `K ≥ 4` and **every** prime `p` with `¬ p ∣ K`, `IsGeneralizedEgyptian K p`
   holds **if and only if** `p` is covered either by the one-`p`-denominator First Channel
   `K A B C ∣ (B + C) p + A` or by Trybushnyi's two-`p`-denominator Channel
   `(K a c d - 1) ∣ p c + a` (with no redundant `n ≥ (a + 1) u_t` side condition). In particular,
   Trybushnyi's sieve family captures `100%` of two-`p`-denominator prime solutions for all `K ≥ 4`.
2. **Deterministic `4 ∣ K` Jacobi-Reciprocity Square Dichotomy and All-`K` Two-Channel Covering
   Impossibility (`not_trybushnyiChannel_of_four_dvd_sq`,
   `infinite_uncovered_squares_twoChannel_of_four_dvd`,
   `trybushnyiChannel_sq_of_sq_add_one`, `trybushnyiChannel_sq_of_sq_add_two`,
   `trybushnyiChannel_sq_of_sq_add_self_add_one`,
   `no_finite_twoChannel_covering_system_of_four_le`)**:
   Upgrades Proposition 9.1's abstract independent model to exact number theory: whenever `4 ∣ K`,
   **no** Trybushnyi triple `(a, c, d)` **ever** covers **any** perfect square `s^2` (with **zero**
   coprimality hypothesis), and **every** Mordell mod-`840` class contains infinitely many squares
   escaping any finite two-channel system; conversely, across all three non-`0 (mod 4)` residue
   classes of `K` (`m^2 + 1`, `m^2 + 2`, `m^2 + m + 1`, starting at `K = 5, 6, 7`), coprime squares
   **are** covered by Trybushnyi's channel, while for **every** `K ≥ 4` (both `4 ∣ K` and `4 ∤ K`),
   no finite two-channel covering system can cover all `n ≥ 2` (`n ≡ 1 mod 2520` escapes).
3. **Post-Mordell Multiplicative Prime-Factor Narrowing to Density-Zero Landau–Mordell Primes
   (`isErdosStraus_of_dvd_add_one_mod_four_eq_three`,
   `isErdosStraus_of_shifted_bilinear_divisor`,
   `isErdosStraus_of_quarter_add_three_dvd_mod_three_eq_two`,
   `erdosStraus_all_iff_strict_landau_mordell_primes`)**:
   Resolves `IsErdosStraus p` unconditionally whenever `p + 1` has any prime factor `q ≡ 3 (mod 4)`
   or `(p + 3) / 4` has any prime factor `q ≡ 2 (mod 3)`, shrinking the open remainder of
   `ErdosStrausConjecture` to a relative-density-zero (`o(π(N))`) set of primes strictly thinner
   than any finite modular filter.
4. **Sierpiński `1259 / 1260` Resolution and Pure-Kernel `2 ≤ n ≤ 100,000` Verification for Both
   `4 / n` and `5 / n` (`sierpinski_of_mod_oneThousandTwoHundredSixty_ne_one`,
   `erdosStraus_up_to_hundredThousand`, `sierpinski_up_to_hundredThousand`,
   `sierpinski_all_iff_primes_gt_hundredThousand_mod_oneThousandTwoHundredSixty`)**:
   Resolves `1,259 / 1,260` residue classes for Sierpiński's `5 / n` conjecture (including `17 / 18`
   unit square classes modulo `1260`, demonstrating concretely how `4 ∤ K` breaks the all-squares
   barrier) and certifies both `4 / n` and `5 / n` for every `2 ≤ n ≤ 100,000` in pure kernel.
-/

set_option autoImplicit false

namespace TruthMines.ErdosStrausEgyptianFractions

/-! ## Section 1: Generalized `K / n` Predicate and Exact Two-Channel Prime Characterization -/

/-- `IsGeneralizedEgyptian K n` means `K / n = 1 / x + 1 / y + 1 / z` in positive integers
`x, y, z ≥ 1`, stated in cleared-denominator polynomial form `K x y z = n (x y + x z + y z)`. -/
def IsGeneralizedEgyptian (K n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ K * x * y * z = n * (x * y + x * z + y * z)

/-- `IsGeneralizedEgyptian 4 n` coincides identically with `IsErdosStraus n`. -/
theorem isGeneralizedEgyptian_four_iff (n : ℕ) :
    IsGeneralizedEgyptian 4 n ↔ IsErdosStraus n :=
  Iff.rfl

/-- Multiplicative denominator scaling for any numerator `K`: if `K / n = 1/x + 1/y + 1/z`, then
`K / (k n) = 1/(k x) + 1/(k y) + 1/(k z)` for every `k ≥ 1`. -/
theorem IsGeneralizedEgyptian.mul_left {K n : ℕ} (h : IsGeneralizedEgyptian K n)
    {k : ℕ} (hk : 1 ≤ k) :
    IsGeneralizedEgyptian K (k * n) := by
  rcases h with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨k * x, k * y, k * z, Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩
  calc
    K * (k * x) * (k * y) * (k * z)
        = k ^ 3 * (K * x * y * z) := by ring
    _ = k ^ 3 * (n * (x * y + x * z + y * z)) := by rw [heq]
    _ = (k * n) * ((k * x) * (k * y) + (k * x) * (k * z) + (k * y) * (k * z)) := by ring

/-- For every numerator `K ≥ 4`, `n = 1` has no three-unit-fraction decomposition
(`1/x + 1/y + 1/z ≤ 3 < K`). -/
theorem not_isGeneralizedEgyptian_one {K : ℕ} (hK : 4 ≤ K) :
    ¬ IsGeneralizedEgyptian K 1 := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  have hxy : x * y ≤ x * y * z := Nat.le_mul_of_pos_right _ hz
  have hxz : x * z ≤ x * y * z := by
    have : x * z ≤ x * z * y := Nat.le_mul_of_pos_right _ hy
    linarith [show x * z * y = x * y * z by ring]
  have hyz : y * z ≤ x * y * z := by
    have : y * z ≤ y * z * x := Nat.le_mul_of_pos_right _ hx
    linarith [show y * z * x = x * y * z by ring]
  have hxyz_pos : 1 ≤ x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have hK_le : 4 * (x * y * z) ≤ K * x * y * z := by
    have : 4 * (x * y * z) ≤ K * (x * y * z) := Nat.mul_le_mul_right _ hK
    linarith [show K * (x * y * z) = K * x * y * z by ring]
  linarith

/-- Generalized Type-I congruence condition `K A B ∣ (n + A + B)`. -/
def CoversByGeneralizedTypeOne (K : ℕ) (p : ℕ × ℕ) (n : ℕ) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2 ∧ K * p.1 * p.2 ∣ n + p.1 + p.2

/-- **First Prime-Solution Channel (One-`p`-Denominator Family)**:
`q = (A, B, C)` with `A, B, C ≥ 1` and `K A B C ∣ ((B + C) n + A)`. -/
def CoversByFirstChannel (K : ℕ) (q : ℕ × ℕ × ℕ) (n : ℕ) : Prop :=
  1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2 ∧ K * q.1 * q.2.1 * q.2.2 ∣ (q.2.1 + q.2.2) * n + q.1

/-- **Trybushnyi's Second Prime-Solution Channel (`arXiv:2611.14167v2`, Lemma 2.1 Composite-Modulus
Sieve Family)**:
`t = (a, c, d)` with `a, c, d ≥ 1`, `2 ≤ K a c d`, and `(K a c d - 1) ∣ (n c + a)`. -/
def CoversByTrybushnyiChannel (K : ℕ) (t : ℕ × ℕ × ℕ) (n : ℕ) : Prop :=
  1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ 2 ≤ K * t.1 * t.2.1 * t.2.2 ∧
    (K * t.1 * t.2.1 * t.2.2 - 1) ∣ n * t.2.1 + t.1

/-- Every First-Channel cover yields an explicit `K / n` three-unit-fraction decomposition
`K / n = 1 / (A B w) + 1 / (A C w) + 1 / (B C n w)` for all `n ≥ 1`. -/
theorem isGeneralizedEgyptian_of_firstChannel {K n : ℕ} {q : ℕ × ℕ × ℕ}
    (hn : 1 ≤ n) (hcov : CoversByFirstChannel K q n) :
    IsGeneralizedEgyptian K n := by
  rcases q with ⟨A, B, C⟩
  rcases hcov with ⟨hA, hB, hC, w, hw⟩
  have hw_pos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw; omega
    · exact hpos
  refine ⟨A * B * w, A * C * w, B * C * n * w,
    Nat.mul_pos (Nat.mul_pos hA hB) hw_pos,
    Nat.mul_pos (Nat.mul_pos hA hC) hw_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB hC) hn) hw_pos, ?_⟩
  calc
    K * (A * B * w) * (A * C * w) * (B * C * n * w)
        = A * B * C * n * w ^ 2 * ((K * A * B * C) * w) := by ring
    _ = A * B * C * n * w ^ 2 * ((B + C) * n + A) := by rw [← hw]
    _ = n * ((A * B * w) * (A * C * w) + (A * B * w) * (B * C * n * w) +
          (A * C * w) * (B * C * n * w)) := by ring

/-- Every Trybushnyi-Channel cover yields an explicit `K / n` three-unit-fraction decomposition
`K / n = 1 / (a b d) + 1 / (a c d n) + 1 / (b c d n)` (`b = (n c + a) / (K a c d - 1)`) for all
`n ≥ 1`, without requiring Trybushnyi's extra lower bound `n ≥ (a + 1)(K a c d - 1)`. -/
theorem isGeneralizedEgyptian_of_trybushnyiChannel {K n : ℕ} {t : ℕ × ℕ × ℕ}
    (hn : 1 ≤ n) (hcov : CoversByTrybushnyiChannel K t n) :
    IsGeneralizedEgyptian K n := by
  rcases t with ⟨a, c, d⟩
  dsimp [CoversByTrybushnyiChannel] at hcov
  rcases hcov with ⟨ha, hc, hd, hK2, b, hb⟩
  have hb_pos : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · simp at hb; omega
    · exact hpos
  have hprod_b : (K * a * c * d) * b = n * c + a + b := by
    have hsub : (K * a * c * d - 1) + 1 = K * a * c * d := by omega
    calc
      (K * a * c * d) * b = ((K * a * c * d - 1) + 1) * b := by rw [hsub]
      _ = (K * a * c * d - 1) * b + b := by ring
      _ = n * c + a + b := by rw [← hb]
  refine ⟨a * b * d, a * c * d * n, b * c * d * n,
    Nat.mul_pos (Nat.mul_pos ha hb_pos) hd,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc) hd) hn,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb_pos hc) hd) hn, ?_⟩
  calc
    K * (a * b * d) * (a * c * d * n) * (b * c * d * n)
        = a * b * c * d ^ 2 * n ^ 2 * ((K * a * c * d) * b) := by ring
    _ = a * b * c * d ^ 2 * n ^ 2 * (n * c + a + b) := by rw [hprod_b]
    _ = n * ((a * b * d) * (a * c * d * n) + (a * b * d) * (b * c * d * n) +
          (a * c * d * n) * (b * c * d * n)) := by ring

/-- Every Generalized Type-I cover `K A B ∣ (n + A + B)` (`K ≥ 2`) is subsumed as the `c = 1`
slice `t = (A, 1, w)` of Trybushnyi's Second Channel. -/
theorem coversByTrybushnyiChannel_of_generalizedTypeOne {K n : ℕ} {p : ℕ × ℕ}
    (hK : 2 ≤ K) (hcov : CoversByGeneralizedTypeOne K p n) :
    ∃ t : ℕ × ℕ × ℕ, CoversByTrybushnyiChannel K t n := by
  rcases p with ⟨A, B⟩
  rcases hcov with ⟨hA, hB, w, hw⟩
  have hw_pos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw; omega
    · exact hpos
  have hge2 : 2 ≤ K * A * 1 * w := by
    have : 2 * 1 ≤ K * (A * w) := Nat.mul_le_mul hK (Nat.mul_pos hA hw_pos)
    linarith [show K * (A * w) = K * A * 1 * w by ring]
  refine ⟨(A, 1, w), ?_⟩
  dsimp [CoversByTrybushnyiChannel]
  refine ⟨hA, le_rfl, hw_pos, hge2, B, ?_⟩
  have hsub : (K * A * 1 * w - 1) + 1 = K * A * 1 * w := by omega
  have hmul : (K * A * 1 * w - 1) * B + B = n + A + B := by
    calc
      (K * A * 1 * w - 1) * B + B = ((K * A * 1 * w - 1) + 1) * B := by ring
      _ = (K * A * 1 * w) * B := by rw [hsub]
      _ = (K * A * B) * w := by ring
      _ = n + A + B := hw.symm
  omega

private theorem coprime_quotients_of_gcd {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ∃ g a b : ℕ, 1 ≤ g ∧ 1 ≤ a ∧ 1 ≤ b ∧ u = g * a ∧ v = g * b ∧ Nat.Coprime a b := by
  set g := Nat.gcd u v
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left v hu
  rcases Nat.gcd_dvd_left u v with ⟨a, hua⟩
  rcases Nat.gcd_dvd_right u v with ⟨b, hvb⟩
  have ha_pos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simp at hua; omega
    · exact hpos
  have hb_pos : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · simp at hvb; omega
    · exact hpos
  refine ⟨g, a, b, hg_pos, ha_pos, hb_pos, hua, hvb, ?_⟩
  have hgcd_eq : g * 1 = g * Nat.gcd a b := by
    calc
      g * 1 = Nat.gcd u v := by simp [g]
      _ = Nat.gcd (g * a) (g * b) := by rw [← hua, ← hvb]
      _ = g * Nat.gcd a b := Nat.gcd_mul_left g a b
  exact (Nat.eq_of_mul_eq_mul_left hg_pos hgcd_eq).symm

private theorem coprime_mul_add_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.Coprime (a * b) (a + b) := by
  have h1 : Nat.Coprime a (a + b) := (Nat.coprime_self_add_right).mpr hcop
  have h2 : Nat.Coprime b (a + b) := by
    rw [Nat.add_comm]
    exact (Nat.coprime_self_add_right).mpr hcop.symm
  exact h1.mul_left h2

private theorem exists_firstChannel_of_one_prime_dvd {K p X Y Z : ℕ}
    (hK : 4 ≤ K) (hp : p.Prime)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (hnpX : ¬ p ∣ X) (hnpY : ¬ p ∣ Y) (hpZ : p ∣ Z)
    (heq : K * X * Y * Z = p * (X * Y + X * Z + Y * Z)) :
    ∃ q : ℕ × ℕ × ℕ, CoversByFirstChannel K q p := by
  rcases hpZ with ⟨z₀, rfl⟩
  have hz₀ : 1 ≤ z₀ := by
    rcases Nat.eq_zero_or_pos z₀ with rfl | hpos
    · simp at hZ
    · exact hpos
  have hcanc_p : K * X * Y * z₀ = X * Y + p * z₀ * (X + Y) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * (K * X * Y * z₀) = K * X * Y * (p * z₀) := by ring
      _ = p * (X * Y + X * (p * z₀) + Y * (p * z₀)) := heq
      _ = p * (X * Y + p * z₀ * (X + Y)) := by ring
  rcases coprime_quotients_of_gcd hX hY with ⟨g, B, C, hg, hB, hC, rfl, rfl, hcopBC⟩
  have hKz_ge : 4 ≤ K * z₀ := by
    have : 4 * 1 ≤ K * z₀ := Nat.mul_le_mul hK hz₀
    omega
  have hcanc_g : g * (B * C * (K * z₀ - 1)) = p * z₀ * (B + C) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    have hsub : (K * z₀ - 1) + 1 = K * z₀ := by omega
    have h1 : g * (g * (B * C * (K * z₀ - 1))) + g * B * (g * C) =
        K * (g * B) * (g * C) * z₀ := by
      calc
        g * (g * (B * C * (K * z₀ - 1))) + g * B * (g * C)
            = g ^ 2 * B * C * ((K * z₀ - 1) + 1) := by ring
        _ = g ^ 2 * B * C * (K * z₀) := by rw [hsub]
        _ = K * (g * B) * (g * C) * z₀ := by ring
    linarith [hcanc_p, h1]
  have hcop_BC_p : Nat.Coprime (B * C) p := by
    have hcB : Nat.Coprime B p :=
      (hp.coprime_iff_not_dvd.mpr fun hd => hnpX (dvd_mul_of_dvd_right hd g)).symm
    have hcC : Nat.Coprime C p :=
      (hp.coprime_iff_not_dvd.mpr fun hd => hnpY (dvd_mul_of_dvd_right hd g)).symm
    exact hcB.mul_left hcC
  have hcop_BC_sum : Nat.Coprime (B * C) (B + C) := coprime_mul_add_of_coprime hcopBC
  have hBC_dvd_z₀ : B * C ∣ z₀ := by
    have hdvd_rhs : B * C ∣ (p * (B + C)) * z₀ := by
      refine ⟨g * (K * z₀ - 1), ?_⟩
      linarith [hcanc_g, show (p * (B + C)) * z₀ = p * z₀ * (B + C) by ring,
        show (B * C) * (g * (K * z₀ - 1)) = g * (B * C * (K * z₀ - 1)) by ring]
    exact (hcop_BC_p.mul_right hcop_BC_sum).dvd_of_dvd_mul_left hdvd_rhs
  rcases hBC_dvd_z₀ with ⟨w, rfl⟩
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hz₀
    · exact hpos
  have hcanc_BC : g * (K * (B * C * w) - 1) = p * w * (B + C) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hB hC)
    linarith [hcanc_g,
      show (B * C) * (g * (K * (B * C * w) - 1)) = g * (B * C * (K * (B * C * w) - 1)) by ring,
      show (B * C) * (p * w * (B + C)) = p * (B * C * w) * (B + C) by ring]
  rcases coprime_quotients_of_gcd hg hw with ⟨m, A, d, hm, hA, hd, rfl, rfl, hcopAd⟩
  have hKBC_ge : 4 ≤ K * (B * C * (m * d)) := by
    have : 1 ≤ B * C * (m * d) := Nat.mul_pos (Nat.mul_pos hB hC) (Nat.mul_pos hm hd)
    nlinarith
  have hcanc_m : A * (K * (B * C * (m * d)) - 1) = p * d * (B + C) := by
    apply Nat.eq_of_mul_eq_mul_left hm
    linarith [hcanc_BC,
      show m * (A * (K * (B * C * (m * d)) - 1)) = (m * A) * (K * (B * C * (m * d)) - 1) by ring,
      show m * (p * d * (B + C)) = p * (m * d) * (B + C) by ring]
  have hd_eq_one : d = 1 := by
    have hd_rhs : d ∣ A * (K * (B * C * (m * d)) - 1) := by
      rw [hcanc_m]
      exact ⟨p * (B + C), by ring⟩
    have hd_sub : d ∣ K * (B * C * (m * d)) - 1 :=
      hcopAd.symm.dvd_of_dvd_mul_left hd_rhs
    have hd_prod : d ∣ K * (B * C * (m * d)) := ⟨K * B * C * m, by ring⟩
    have hd1 : d ∣ K * (B * C * (m * d)) - (K * (B * C * (m * d)) - 1) :=
      Nat.dvd_sub hd_prod hd_sub
    have hdiff : K * (B * C * (m * d)) - (K * (B * C * (m * d)) - 1) = 1 := by omega
    rw [hdiff] at hd1
    exact Nat.eq_one_of_dvd_one hd1
  subst hd_eq_one
  refine ⟨(A, B, C), hA, hB, hC, m, ?_⟩
  have hsub : (K * (B * C * (m * 1)) - 1) + 1 = K * (B * C * (m * 1)) := by omega
  have hsum : (B + C) * p + A = A * ((K * (B * C * (m * 1)) - 1) + 1) := by
    calc
      (B + C) * p + A = p * 1 * (B + C) + A := by ring
      _ = A * (K * (B * C * (m * 1)) - 1) + A := by rw [← hcanc_m]
      _ = A * ((K * (B * C * (m * 1)) - 1) + 1) := by ring
  rw [hsub] at hsum
  linarith [hsum, show A * (K * (B * C * (m * 1))) = K * A * B * C * m by ring]

private theorem exists_trybushnyiChannel_of_two_prime_dvd {K p X Y Z : ℕ}
    (hK : 4 ≤ K) (hp : p.Prime)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (hnpX : ¬ p ∣ X) (hpY : p ∣ Y) (hpZ : p ∣ Z)
    (heq : K * X * Y * Z = p * (X * Y + X * Z + Y * Z)) :
    ∃ t : ℕ × ℕ × ℕ, CoversByTrybushnyiChannel K t p := by
  rcases hpY with ⟨y₀, rfl⟩
  rcases hpZ with ⟨z₀, rfl⟩
  have hy₀ : 1 ≤ y₀ := by
    rcases Nat.eq_zero_or_pos y₀ with rfl | hpos
    · simp at hY
    · exact hpos
  have hz₀ : 1 ≤ z₀ := by
    rcases Nat.eq_zero_or_pos z₀ with rfl | hpos
    · simp at hZ
    · exact hpos
  have hcanc_p2 : K * X * y₀ * z₀ = X * (y₀ + z₀) + p * y₀ * z₀ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos : 0 < p ^ 2)
    calc
      p ^ 2 * (K * X * y₀ * z₀) = K * X * (p * y₀) * (p * z₀) := by ring
      _ = p * (X * (p * y₀) + X * (p * z₀) + (p * y₀) * (p * z₀)) := heq
      _ = p ^ 2 * (X * (y₀ + z₀) + p * y₀ * z₀) := by ring
  rcases coprime_quotients_of_gcd hy₀ hz₀ with ⟨g, a, b, hg, ha, hb, rfl, rfl, hcop_ab⟩
  have hcanc_g : K * X * g * a * b = X * (a + b) + p * g * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * (K * X * g * a * b) = K * X * (g * a) * (g * b) := by ring
      _ = X * (g * a + g * b) + p * (g * a) * (g * b) := hcanc_p2
      _ = g * (X * (a + b) + p * g * a * b) := by ring
  have hab_dvd_X : a * b ∣ X := by
    have hd_lhs : a * b ∣ K * X * g * a * b := ⟨K * X * g, by ring⟩
    have hd_p : a * b ∣ p * g * a * b := ⟨p * g, by ring⟩
    have hd_diff : a * b ∣ (K * X * g * a * b) - (p * g * a * b) := Nat.dvd_sub hd_lhs hd_p
    have hdiff_eq : (K * X * g * a * b) - (p * g * a * b) = (a + b) * X := by
      have : (K * X * g * a * b) - (p * g * a * b) = X * (a + b) := by omega
      linarith [this, show X * (a + b) = (a + b) * X by ring]
    rw [hdiff_eq] at hd_diff
    exact (coprime_mul_add_of_coprime hcop_ab).dvd_of_dvd_mul_left hd_diff
  rcases hab_dvd_X with ⟨x₁, rfl⟩
  have hx₁ : 1 ≤ x₁ := by
    rcases Nat.eq_zero_or_pos x₁ with rfl | hpos
    · simp at hX
    · exact hpos
  have hcanc_ab : K * x₁ * g * a * b = x₁ * (a + b) + p * g := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb)
    calc
      (a * b) * (K * x₁ * g * a * b) = K * (a * b * x₁) * g * a * b := by ring
      _ = (a * b * x₁) * (a + b) + p * g * a * b := hcanc_g
      _ = (a * b) * (x₁ * (a + b) + p * g) := by ring
  rcases coprime_quotients_of_gcd hx₁ hg with ⟨d, m, c, hd, hm, hc, rfl, rfl, hcop_mc⟩
  have hcanc_d : K * m * (d * c) * a * b = m * (a + b) + p * c := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      d * (K * m * (d * c) * a * b) = K * (d * m) * (d * c) * a * b := by ring
      _ = (d * m) * (a + b) + p * (d * c) := hcanc_ab
      _ = d * (m * (a + b) + p * c) := by ring
  have hm_eq_one : m = 1 := by
    have hm_lhs : m ∣ K * m * (d * c) * a * b := ⟨K * (d * c) * a * b, by ring⟩
    have hm_sum : m ∣ m * (a + b) := ⟨a + b, rfl⟩
    have hm_pc : m ∣ p * c := by
      have hd_sub : m ∣ (K * m * (d * c) * a * b) - m * (a + b) := Nat.dvd_sub hm_lhs hm_sum
      have hdiff : (K * m * (d * c) * a * b) - m * (a + b) = p * c := by omega
      rwa [hdiff] at hd_sub
    have hm_p : m ∣ p := hcop_mc.dvd_of_dvd_mul_right hm_pc
    rcases hp.eq_one_or_self_of_dvd m hm_p with h1 | hmp
    · exact h1
    · exfalso
      apply hnpX
      rw [← hmp]
      exact ⟨a * b * d, by ring⟩
  subst hm_eq_one
  have hge2 : 2 ≤ K * a * c * d := by
    have : 4 * 1 ≤ K * (a * c * d) :=
      Nat.mul_le_mul hK (Nat.mul_pos (Nat.mul_pos ha hc) hd)
    linarith [show K * (a * c * d) = K * a * c * d by ring]
  refine ⟨(a, c, d), ?_⟩
  dsimp [CoversByTrybushnyiChannel]
  refine ⟨ha, hc, hd, hge2, b, ?_⟩
  have hsub : (K * a * c * d - 1) + 1 = K * a * c * d := by omega
  have hmul : (K * a * c * d - 1) * b + b = a + b + p * c := by
    calc
      (K * a * c * d - 1) * b + b = ((K * a * c * d - 1) + 1) * b := by ring
      _ = (K * a * c * d) * b := by rw [hsub]
      _ = K * 1 * (d * c) * a * b := by ring
      _ = 1 * (a + b) + p * c := hcanc_d
      _ = a + b + p * c := by ring
  omega

/-- **Exact Non-Weakening Two-Channel Prime Characterization for All `K ≥ 4`**:
For every numerator `K ≥ 4` and every prime `p` with `¬ p ∣ K`, `IsGeneralizedEgyptian K p` holds
**if and only if** `p` is covered by either the one-`p`-denominator First Channel
`K A B C ∣ (B + C) p + A` or Trybushnyi's (`arXiv:2611.14167v2`, Lemma 2.1) two-`p`-denominator
Second Channel `(K a c d - 1) ∣ p c + a`. -/
theorem isGeneralizedEgyptian_prime_iff_two_channels {K p : ℕ}
    (hK : 4 ≤ K) (hp : p.Prime) (hnpK : ¬ p ∣ K) :
    IsGeneralizedEgyptian K p ↔
      (∃ q : ℕ × ℕ × ℕ, CoversByFirstChannel K q p) ∨
        (∃ t : ℕ × ℕ × ℕ, CoversByTrybushnyiChannel K t p) := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, heq⟩
    by_cases hpx : p ∣ x
    · by_cases hpy : p ∣ y
      · by_cases hpz : p ∣ z
        · exfalso
          rcases hpx with ⟨x₀, rfl⟩
          rcases hpy with ⟨y₀, rfl⟩
          rcases hpz with ⟨z₀, rfl⟩
          have hx₀ : 1 ≤ x₀ := by
            rcases Nat.eq_zero_or_pos x₀ with rfl | hpos
            · simp at hx
            · exact hpos
          have hy₀ : 1 ≤ y₀ := by
            rcases Nat.eq_zero_or_pos y₀ with rfl | hpos
            · simp at hy
            · exact hpos
          have hz₀ : 1 ≤ z₀ := by
            rcases Nat.eq_zero_or_pos z₀ with rfl | hpos
            · simp at hz
            · exact hpos
          have hcanc : K * x₀ * y₀ * z₀ = 1 * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) := by
            apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos : 0 < p ^ 3)
            calc
              p ^ 3 * (K * x₀ * y₀ * z₀) = K * (p * x₀) * (p * y₀) * (p * z₀) := by ring
              _ = p * ((p * x₀) * (p * y₀) + (p * x₀) * (p * z₀) + (p * y₀) * (p * z₀)) := heq
              _ = p ^ 3 * (1 * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀)) := by ring
          exact not_isGeneralizedEgyptian_one hK ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, hcanc⟩
        · exact Or.inr (exists_trybushnyiChannel_of_two_prime_dvd hK hp hz hx hy hpz hpx hpy
            (by linarith [heq, show K * z * x * y = K * x * y * z by ring,
              show p * (z * x + z * y + x * y) = p * (x * y + x * z + y * z) by ring]))
      · by_cases hpz : p ∣ z
        · exact Or.inr (exists_trybushnyiChannel_of_two_prime_dvd hK hp hy hx hz hpy hpx hpz
            (by linarith [heq, show K * y * x * z = K * x * y * z by ring,
              show p * (y * x + y * z + x * z) = p * (x * y + x * z + y * z) by ring]))
        · exact Or.inl (exists_firstChannel_of_one_prime_dvd hK hp hy hz hx hpy hpz hpx
            (by linarith [heq, show K * y * z * x = K * x * y * z by ring,
              show p * (y * z + y * x + z * x) = p * (x * y + x * z + y * z) by ring]))
    · by_cases hpy : p ∣ y
      · by_cases hpz : p ∣ z
        · exact Or.inr (exists_trybushnyiChannel_of_two_prime_dvd hK hp hx hy hz hpx hpy hpz heq)
        · exact Or.inl (exists_firstChannel_of_one_prime_dvd hK hp hx hz hy hpx hpz hpy
            (by linarith [heq, show K * x * z * y = K * x * y * z by ring,
              show p * (x * z + x * y + z * y) = p * (x * y + x * z + y * z) by ring]))
      · by_cases hpz : p ∣ z
        · exact Or.inl (exists_firstChannel_of_one_prime_dvd hK hp hx hy hz hpx hpy hpz heq)
        · exfalso
          have hd_prod : p ∣ K * x * y * z := ⟨x * y + x * z + y * z, heq⟩
          rcases hp.dvd_mul.mp hd_prod with hd_Kxy | hd_z
          · rcases hp.dvd_mul.mp hd_Kxy with hd_Kx | hd_y
            · rcases hp.dvd_mul.mp hd_Kx with hd_K | hd_x
              · exact hnpK hd_K
              · exact hpx hd_x
            · exact hpy hd_y
          · exact hpz hd_z
  · rintro (⟨q, hq⟩ | ⟨t, ht⟩)
    · exact isGeneralizedEgyptian_of_firstChannel hp.pos hq
    · exact isGeneralizedEgyptian_of_trybushnyiChannel hp.pos ht

/-! ## Section 2: `4 ∣ K` Jacobi-Reciprocity Square Dichotomy and All-`K` Two-Channel Impossibility -/

/-- **Universal `4 ∣ K` Jacobi-Reciprocity Square Obstruction on Trybushnyi's Sieve Family**:
For every numerator `K ≥ 4` divisible by `4`, every triple `t = (a, c, d)`, and **every** `s : ℕ`
(with **zero** coprimality hypothesis), `¬ CoversByTrybushnyiChannel K t (s ^ 2)`. -/
theorem not_trybushnyiChannel_of_four_dvd_sq {K : ℕ} (hK : 4 ≤ K) (h4 : 4 ∣ K)
    (t : ℕ × ℕ × ℕ) (s : ℕ) :
    ¬ CoversByTrybushnyiChannel K t (s ^ 2) := by
  rcases t with ⟨a, c, d⟩
  dsimp [CoversByTrybushnyiChannel]
  rintro ⟨ha, hc, hd, _, b, hb⟩
  rcases h4 with ⟨m, rfl⟩
  have hm_pos : 1 ≤ m := by omega
  set u := 4 * m * a * c * d - 1
  have hu_ge : 4 ≤ 4 * m * a * c * d := by
    have hpos_prod : 1 ≤ m * a * c * d :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm_pos ha) hc) hd
    linarith [hpos_prod, show 4 * m * a * c * d = 4 * (m * a * c * d) by ring]
  have hu_eq : u * 1 ^ 2 + 1 = 4 * (m * d) * (a * c) := by
    have hsub : u + 1 = 4 * m * a * c * d := by dsimp [u]; omega
    linarith [hsub, show 4 * (m * d) * (a * c) = 4 * m * a * c * d by ring]
  have hJ_neg : jacobiSym (-((a * c : ℕ) : ℤ)) u = -1 :=
    jacobiSym_neg_eq_neg_one_of_mul_sq_add_one (Nat.mul_pos ha hc) hu_eq
  have hu_odd : Odd u := by
    refine Nat.odd_iff.mpr ?_
    have h1 : u + 1 = 2 * (2 * m * a * c * d) := by
      have : u + 1 = 4 * m * a * c * d := by dsimp [u]; omega
      linarith
    omega
  have hu_dvd : (u : ℤ) ∣ ((2 * s * c : ℕ) : ℤ) ^ 2 - (-4 * ((a * c : ℕ) : ℤ)) := by
    refine ⟨4 * (c : ℤ) * (b : ℤ), ?_⟩
    have hb_int : (s : ℤ) ^ 2 * c + a = (u : ℤ) * b := by exact_mod_cast hb
    push_cast
    linear_combination 4 * (c : ℤ) * hb_int
  have hcop_2sc : Int.gcd ((2 * s * c : ℕ) : ℤ) u = 1 := by
    rw [Int.gcd_natCast_natCast]
    set g := Nat.gcd (2 * s * c) u
    have hg_u : g ∣ u := Nat.gcd_dvd_right (2 * s * c) u
    have hgu1 : u + 1 = 4 * m * a * c * d := by dsimp [u]; omega
    have hg_odd : Nat.Coprime g 2 := by
      have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu_odd
      refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_).symm
      intro h2g
      rcases dvd_trans h2g hg_u with ⟨w, hw⟩
      omega
    have hg_cop_c : Nat.Coprime g c := by
      have hd1 : Nat.gcd g c ∣ (u + 1) - u := by
        refine Nat.dvd_sub ?_ (dvd_trans (Nat.gcd_dvd_left g c) hg_u)
        rw [hgu1]
        exact dvd_trans (Nat.gcd_dvd_right g c) ⟨4 * m * a * d, by ring⟩
      simpa using Nat.eq_one_of_dvd_one (by simpa using hd1)
    have hg_cop_a : Nat.Coprime g a := by
      have hd1 : Nat.gcd g a ∣ (u + 1) - u := by
        refine Nat.dvd_sub ?_ (dvd_trans (Nat.gcd_dvd_left g a) hg_u)
        rw [hgu1]
        exact dvd_trans (Nat.gcd_dvd_right g a) ⟨4 * m * c * d, by ring⟩
      simpa using Nat.eq_one_of_dvd_one (by simpa using hd1)
    have hg_sc : g ∣ s * c := by
      have hrew : 2 * s * c = 2 * (s * c) := by ring
      have hd_2sc : g ∣ 2 * (s * c) := hrew ▸ Nat.gcd_dvd_left (2 * s * c) u
      exact hg_odd.dvd_of_dvd_mul_left hd_2sc
    have hgs : g ∣ s := hg_cop_c.dvd_of_dvd_mul_right hg_sc
    have hg_sum : g ∣ s ^ 2 * c + a := by
      have hu_eq' : 4 * m * a * c * d - 1 = u := rfl
      rw [hb]
      exact dvd_mul_of_dvd_left hg_u b
    have hg_s2c : g ∣ s ^ 2 * c :=
      dvd_trans hgs ⟨s * c, by ring⟩
    have hga : g ∣ a := (Nat.dvd_add_iff_right hg_s2c).mpr hg_sum
    have hg1 : g ∣ Nat.gcd g a := Nat.dvd_gcd (dvd_refl g) hga
    rw [hg_cop_a] at hg1
    exact Nat.eq_one_of_dvd_one hg1
  have hJ_pos : jacobiSym (((2 * s * c : ℕ) : ℤ) ^ 2) u = 1 := jacobiSym.sq_one' hcop_2sc
  have hJ_eq : jacobiSym (((2 * s * c : ℕ) : ℤ) ^ 2) u =
      jacobiSym (-4 * ((a * c : ℕ) : ℤ)) u := by
    refine jacobiSym.mod_left' ?_
    rcases hu_dvd with ⟨w, hw⟩
    have : (((2 * s * c : ℕ) : ℤ) ^ 2) = (-4 * ((a * c : ℕ) : ℤ)) + (u : ℤ) * w := by linarith
    rw [this, Int.add_mul_emod_self_left]
  have hJ_rhs : jacobiSym (-4 * ((a * c : ℕ) : ℤ)) u = -1 := by
    have hrew : (-4 * ((a * c : ℕ) : ℤ)) = (4 : ℤ) * (-((a * c : ℕ) : ℤ)) := by ring
    rw [hrew, jacobiSym.mul_left, jacobiSym.at_four hu_odd, one_mul, hJ_neg]
  linarith

/-- **Universal `4 ∣ K` Coprime-Square Obstruction on the First Channel**:
For every numerator `K ≥ 4` divisible by `4`, every triple `q = (A, B, C)`, and every `s : ℕ` with
`Nat.Coprime s q.1`, `¬ CoversByFirstChannel K q (s ^ 2)`. -/
theorem not_firstChannel_of_four_dvd_coprime_sq {K : ℕ} (_hK : 4 ≤ K) (h4 : 4 ∣ K)
    (q : ℕ × ℕ × ℕ) (s : ℕ) (hcop : Nat.Coprime s q.1) :
    ¬ CoversByFirstChannel K q (s ^ 2) := by
  rcases q with ⟨A, B, C⟩
  rintro ⟨hA, hB, hC, hdvd⟩
  rcases h4 with ⟨m, rfl⟩
  have h4_dvd : 4 * A * B * C ∣ (B + C) * s ^ 2 + A :=
    dvd_trans ⟨m, by ring⟩ hdvd
  exact not_typeTwo_dvd_of_coprime_sq s hA hB hC hcop h4_dvd

/-- **Universal `4 ∣ K` Two-Channel Covering Impossibility Across Every Mordell Mod-`840` Class**:
Whenever `4 ∣ K` (`K ≥ 4`), for **every** Mordell residue class
`r ∈ {1, 121, 169, 289, 361, 529}` modulo `840`, **every** finite list `L₁` of First-Channel
triples, **every** finite list `L₂` of Trybushnyi-Channel triples, and **every** `k : ℕ`, there
exists `s : ℕ` such that `n = s ^ 2` satisfies `2 ≤ n`, `n > k`, `n % 840 = r`, and escapes
**every** rule in `L₁` and **every** rule in `L₂` simultaneously. -/
theorem infinite_uncovered_squares_twoChannel_of_four_dvd
    {K r : ℕ} (hK : 4 ≤ K) (h4 : 4 ∣ K) (hr : r ∈ mordellSixResidues)
    (L₁ : List (ℕ × ℕ × ℕ)) (L₂ : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ^ 2 ∧ s ^ 2 > k ∧ (s ^ 2) % 840 = r ∧
      (∀ q ∈ L₁, ¬ CoversByFirstChannel K q (s ^ 2)) ∧
      (∀ t ∈ L₂, ¬ CoversByTrybushnyiChannel K t (s ^ 2)) := by
  set M := typeTwoModulusProd L₁
  have hM : 1 ≤ M := typeTwoModulusProd_pos L₁
  rcases exists_coprime_square_in_each_mordell_class hr hM k with
    ⟨s, hs2, hsk, hsmod, hcop_sM⟩
  refine ⟨s, hs2, hsk, hsmod, ?_, ?_⟩
  · intro q hmem hcov
    have hA : 1 ≤ q.1 := hcov.1
    have hA_dvd : q.1 ∣ M := dvd_typeTwoModulusProd_of_mem hmem hA
    exact not_firstChannel_of_four_dvd_coprime_sq hK h4 q s
      (hcop_sM.coprime_dvd_right hA_dvd) hcov
  · intro t _ hcov
    exact not_trybushnyiChannel_of_four_dvd_sq hK h4 t s hcov

/-- **Sharpness Modulo `4`, Family I (`K = m ^ 2 + 1`, `m ≥ 2`, e.g. Sierpiński `K = 5`,
`10, 17, 26, ...`, covering `K ≡ 1, 2 mod 4`)**:
Trybushnyi's Second Channel covers the coprime square `n = m ^ 2` via `t = (1, 2, 1)`. -/
theorem trybushnyiChannel_sq_of_sq_add_one {m : ℕ} (hm : 2 ≤ m) :
    Nat.Coprime m 1 ∧ CoversByTrybushnyiChannel (m ^ 2 + 1) (1, 2, 1) (m ^ 2) := by
  have hm_sq : 4 ≤ m ^ 2 := by nlinarith [hm]
  refine ⟨Nat.coprime_one_right m, ?_⟩
  dsimp [CoversByTrybushnyiChannel]
  refine ⟨le_rfl, by decide, le_rfl, by omega, 1, ?_⟩
  omega

/-- **Sharpness Modulo `4`, Family II (`K = m ^ 2 + 2`, `m ≥ 2`, e.g. `K = 6, 11, 18, 27, ...`,
covering `K ≡ 2, 3 mod 4`)**:
Trybushnyi's Second Channel covers the coprime square `n = m ^ 2` via `t = (1, 1, 1)`. -/
theorem trybushnyiChannel_sq_of_sq_add_two {m : ℕ} (hm : 2 ≤ m) :
    Nat.Coprime m 1 ∧ CoversByTrybushnyiChannel (m ^ 2 + 2) (1, 1, 1) (m ^ 2) := by
  have hm_sq : 4 ≤ m ^ 2 := by nlinarith [hm]
  refine ⟨Nat.coprime_one_right m, ?_⟩
  dsimp [CoversByTrybushnyiChannel]
  refine ⟨le_rfl, le_rfl, le_rfl, by omega, 1, ?_⟩
  omega

/-- **Sharpness Modulo `4`, Family III (`K = m ^ 2 + m + 1`, `m ≥ 2`, e.g. `K = 7, 13, 21, 31, ...`,
covering `K ≡ 3, 1 mod 4`)**:
Trybushnyi's Second Channel covers the coprime square `n = (2 m + 1) ^ 2` via `t = (2, 1, 2)`. -/
theorem trybushnyiChannel_sq_of_sq_add_self_add_one {m : ℕ} (hm : 2 ≤ m) :
    Nat.Coprime (2 * m + 1) 2 ∧
      CoversByTrybushnyiChannel (m ^ 2 + m + 1) (2, 1, 2) ((2 * m + 1) ^ 2) := by
  have hm_sq : 4 ≤ m ^ 2 := by nlinarith [hm]
  have hcop : Nat.Coprime (2 * m + 1) 2 := by
    refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_).symm
    rintro ⟨w, hw⟩
    omega
  refine ⟨hcop, ?_⟩
  dsimp [CoversByTrybushnyiChannel]
  refine ⟨by decide, le_rfl, by decide, by omega, 1, ?_⟩
  have h1 : (m ^ 2 + m + 1) * 2 * 1 * 2 - 1 = 4 * m ^ 2 + 4 * m + 3 := by
    have : (m ^ 2 + m + 1) * 2 * 1 * 2 = 4 * m ^ 2 + 4 * m + 4 := by ring
    omega
  rw [h1]
  ring

/-- Product of positive First-Channel moduli `K A B C` over a finite list. -/
def firstChannelFullModProd (K : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | q :: qs =>
      (if 1 ≤ K * q.1 * q.2.1 * q.2.2 then K * q.1 * q.2.1 * q.2.2 else 1) *
        firstChannelFullModProd K qs

/-- Product of positive Trybushnyi-Channel moduli `K a c d - 1` over a finite list. -/
def trybushnyiChannelModProd (K : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | t :: ts =>
      (if 2 ≤ K * t.1 * t.2.1 * t.2.2 then K * t.1 * t.2.1 * t.2.2 - 1 else 1) *
        trybushnyiChannelModProd K ts

theorem firstChannelFullModProd_pos (K : ℕ) :
    ∀ L : List (ℕ × ℕ × ℕ), 1 ≤ firstChannelFullModProd K L
  | [] => le_rfl
  | q :: qs => by
      dsimp [firstChannelFullModProd]
      split_ifs with h
      · exact Nat.mul_pos h (firstChannelFullModProd_pos K qs)
      · simpa using firstChannelFullModProd_pos K qs

theorem trybushnyiChannelModProd_pos (K : ℕ) :
    ∀ L : List (ℕ × ℕ × ℕ), 1 ≤ trybushnyiChannelModProd K L
  | [] => le_rfl
  | t :: ts => by
      dsimp [trybushnyiChannelModProd]
      split_ifs with h
      · exact Nat.mul_pos (by omega) (trybushnyiChannelModProd_pos K ts)
      · simpa using trybushnyiChannelModProd_pos K ts

theorem dvd_firstChannelFullModProd_of_mem {K : ℕ} {q : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hmem : q ∈ L) (hpos : 1 ≤ K * q.1 * q.2.1 * q.2.2) :
    K * q.1 * q.2.1 * q.2.2 ∣ firstChannelFullModProd K L := by
  induction L with
  | nil => simp at hmem
  | cons p ps ih =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · dsimp [firstChannelFullModProd]
        simp only [hpos, ↓reduceIte]
        exact dvd_mul_right _ _
      · dsimp [firstChannelFullModProd]
        exact dvd_mul_of_dvd_right (ih htail) _

theorem dvd_trybushnyiChannelModProd_of_mem {K : ℕ} {t : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hmem : t ∈ L) (hge2 : 2 ≤ K * t.1 * t.2.1 * t.2.2) :
    (K * t.1 * t.2.1 * t.2.2 - 1) ∣ trybushnyiChannelModProd K L := by
  induction L with
  | nil => simp at hmem
  | cons p ps ih =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · dsimp [trybushnyiChannelModProd]
        simp only [hge2, ↓reduceIte]
        exact dvd_mul_right _ _
      · dsimp [trybushnyiChannelModProd]
        exact dvd_mul_of_dvd_right (ih htail) _

/-- **Universal All-`K` (`K ≥ 4`) Two-Channel Finite Covering-System Impossibility**:
Even when `4 ∤ K` (where individual squares `s^2` are covered!), for **every** numerator `K ≥ 4`,
**every** finite list `L₁` of First-Channel triples, **every** finite list `L₂` of
Trybushnyi-Channel triples, and **every** lower bound `k : ℕ`, there exists `n > k` (`n ≥ 2`) with
`n % 840 = 1` and `n % 1260 = 1` on which **every** rule in `L₁` and **every** rule in `L₂` fails
simultaneously. -/
theorem no_finite_twoChannel_covering_system_of_four_le {K : ℕ} (hK : 4 ≤ K)
    (L₁ : List (ℕ × ℕ × ℕ)) (L₂ : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ n > k ∧ n % 840 = 1 ∧ n % 1260 = 1 ∧
      (∀ q ∈ L₁, ¬ CoversByFirstChannel K q n) ∧
      (∀ t ∈ L₂, ¬ CoversByTrybushnyiChannel K t n) := by
  set M₁ := firstChannelFullModProd K L₁
  set M₂ := trybushnyiChannelModProd K L₂
  have hM₁ : 1 ≤ M₁ := firstChannelFullModProd_pos K L₁
  have hM₂ : 1 ≤ M₂ := trybushnyiChannelModProd_pos K L₂
  have hM₁₂ : 1 ≤ M₁ * M₂ := Nat.mul_pos hM₁ hM₂
  set n := 1 + 2520 * (k + 1) * (M₁ * M₂)
  have hn_def : n = 1 + 2520 * (k + 1) * (M₁ * M₂) := rfl
  refine ⟨n, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
  · have hrew : n = 1 + 840 * (3 * (k + 1) * (M₁ * M₂)) := by dsimp [n]; ring
    rw [hrew, Nat.add_mul_mod_self_left]
  · have hrew : n = 1 + 1260 * (2 * (k + 1) * (M₁ * M₂)) := by dsimp [n]; ring
    rw [hrew, Nat.add_mul_mod_self_left]
  · intro q hmem hcov
    rcases q with ⟨A, B, C⟩
    rcases hcov with ⟨hA, hB, hC, hdvd_n⟩
    have hpos : 1 ≤ K * A * B * C :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hA) hB) hC
    have hd_M₁ : K * A * B * C ∣ M₁ := dvd_firstChannelFullModProd_of_mem hmem hpos
    have hd_shift : K * A * B * C ∣ (B + C) * (2520 * (k + 1) * (M₁ * M₂)) :=
      dvd_trans hd_M₁ ⟨(B + C) * 2520 * (k + 1) * M₂, by ring⟩
    have hsum_eq : (B + C) * n + A =
        ((B + C) * 1 + A) + (B + C) * (2520 * (k + 1) * (M₁ * M₂)) := by
      dsimp [n]; ring
    rw [hsum_eq] at hdvd_n
    have hdvd_one : K * A * B * C ∣ (B + C) * 1 + A :=
      (Nat.dvd_add_iff_left hd_shift).mpr hdvd_n
    exact not_isGeneralizedEgyptian_one hK
      (isGeneralizedEgyptian_of_firstChannel le_rfl ⟨hA, hB, hC, hdvd_one⟩)
  · intro t hmem hcov
    rcases t with ⟨a, c, d⟩
    rcases hcov with ⟨ha, hc, hd, hge2, hdvd_n⟩
    have hd_M₂ : (K * a * c * d - 1) ∣ M₂ := dvd_trybushnyiChannelModProd_of_mem hmem hge2
    have hd_shift : (K * a * c * d - 1) ∣ (2520 * (k + 1) * (M₁ * M₂)) * c :=
      dvd_trans hd_M₂ ⟨2520 * (k + 1) * M₁ * c, by ring⟩
    have hsum_eq : n * c + a = (1 * c + a) + (2520 * (k + 1) * (M₁ * M₂)) * c := by
      dsimp [n]; ring
    rw [hsum_eq] at hdvd_n
    have hdvd_one : (K * a * c * d - 1) ∣ 1 * c + a :=
      (Nat.dvd_add_iff_left hd_shift).mpr hdvd_n
    exact not_isGeneralizedEgyptian_one hK
      (isGeneralizedEgyptian_of_trybushnyiChannel le_rfl ⟨ha, hc, hd, hge2, hdvd_one⟩)

/-! ## Section 3: Non-Modular Multiplicative Prime-Factor Narrowing of `ErdosStrausConjecture` -/

/-- **Non-Modular `p + 1` Divisor Resolution (`q ≡ 3 mod 4`)**:
Whenever `n ≥ 1` and `n + 1` has **any** divisor `q` (prime or composite) with `q % 4 = 3`,
`IsErdosStraus n` holds unconditionally via Trybushnyi's Second Channel at `(1, 1, (q + 1) / 4)`. -/
theorem isErdosStraus_of_dvd_add_one_mod_four_eq_three {n q : ℕ}
    (hn : 1 ≤ n) (hdvd : q ∣ n + 1) (hmod : q % 4 = 3) :
    IsErdosStraus n := by
  set d := (q + 1) / 4
  have hd_eq : 4 * d = q + 1 := by omega
  have hd_pos : 1 ≤ d := by omega
  have hcov : CoversByTrybushnyiChannel 4 (1, 1, d) n := by
    dsimp [CoversByTrybushnyiChannel]
    refine ⟨le_rfl, le_rfl, hd_pos, by omega, ?_⟩
    have hsub : 4 * 1 * 1 * d - 1 = q := by omega
    rw [hsub, Nat.mul_one]
    exact hdvd
  exact isGeneralizedEgyptian_of_trybushnyiChannel hn hcov

/-- **General Shifted Bilinear Divisor Theorem**:
For any `n ≥ 1` and shift `d₀ ≥ 1` with `4 ∣ (n + d₀)`, set `x = (n + d₀) / 4` (so `4 x - n = d₀`).
If `Nat.Coprime (n * x) d₀` and `(n * x) ^ 2` has a divisor `u` satisfying `d₀ ∣ (u + n * x)`,
then `IsErdosStraus n` holds unconditionally. -/
theorem isErdosStraus_of_shifted_bilinear_divisor {n d₀ u : ℕ}
    (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) (h4 : 4 ∣ n + d₀)
    (hcop : Nat.Coprime (n * ((n + d₀) / 4)) d₀)
    (hu_dvd : u ∣ (n * ((n + d₀) / 4)) ^ 2)
    (hd₀_dvd : d₀ ∣ u + n * ((n + d₀) / 4)) :
    IsErdosStraus n := by
  set x := (n + d₀) / 4
  have hx_eq : 4 * x = n + d₀ := Nat.mul_div_cancel' h4
  have hx_pos : 1 ≤ x := by omega
  have hnx_pos : 1 ≤ n * x := Nat.mul_pos hn hx_pos
  rcases hu_dvd with ⟨v, huv⟩
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · simp at huv; rcases huv with h0 | h0 <;> omega
    · exact hpos
  have hv_pos : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · simp at huv; rcases huv with h0 | h0 <;> omega
    · exact hpos
  rcases hd₀_dvd with ⟨y, hy⟩
  have hy_pos : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with rfl | hpos
    · simp at hy; omega
    · exact hpos
  have hd₀_v : d₀ ∣ v + n * x := by
    have hd_prod : d₀ ∣ (n * x) * (v + n * x) := by
      refine ⟨v * y, ?_⟩
      calc
        (n * x) * (v + n * x) = n * x * v + (n * x) ^ 2 := by ring
        _ = n * x * v + u * v := by rw [huv]
        _ = v * (u + n * x) := by ring
        _ = v * (d₀ * y) := by rw [hy]
        _ = d₀ * (v * y) := by ring
    exact hcop.symm.dvd_of_dvd_mul_left hd_prod
  rcases hd₀_v with ⟨z, hz⟩
  have hz_pos : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with rfl | hpos
    · simp at hz; omega
    · exact hpos
  refine ⟨x, y, z, hx_pos, hy_pos, hz_pos, ?_⟩
  rw [four_mul_xyz_iff_bilinear_completion hn hx_pos hy_pos hz_pos]
  have hsub_d : 4 * x - n = d₀ := by omega
  rw [hsub_d]
  have hsub_y : d₀ * y - n * x = u := by omega
  have hsub_z : d₀ * z - n * x = v := by omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hsub_y, hsub_z, ← huv]

/-- **Non-Modular `(n + 3) / 4` Divisor Resolution (`q ≡ 2 mod 3`)**:
Whenever `n ≥ 1`, `n % 4 = 1`, `n % 3 = 1` (which holds automatically for every Mordell-`840`
residue class), and `(n + 3) / 4` has **any** divisor `q` (prime or composite) with `q % 3 = 2`,
`IsErdosStraus n` holds unconditionally via `d₀ = 3` shifted bilinear completion. -/
theorem isErdosStraus_of_quarter_add_three_dvd_mod_three_eq_two {n q : ℕ}
    (hn : 1 ≤ n) (hmod4 : n % 4 = 1) (hmod3 : n % 3 = 1)
    (hq_dvd : q ∣ (n + 3) / 4) (hq_mod3 : q % 3 = 2) :
    IsErdosStraus n := by
  have h4 : 4 ∣ n + 3 := by
    have : (n + 3) % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  set x := (n + 3) / 4
  have hx_eq : 4 * x = n + 3 := Nat.mul_div_cancel' h4
  have hx_mod3 : x % 3 = 1 := by
    have h1 : (4 * x) % 3 = (n + 3) % 3 := by rw [hx_eq]
    have h2 : (4 * x) % 3 = ((4 % 3) * (x % 3)) % 3 := Nat.mul_mod 4 x 3
    omega
  have hnx_mod3 : (n * x) % 3 = 1 := by
    rw [Nat.mul_mod, hmod3, hx_mod3]
  have hcop : Nat.Coprime (n * x) 3 := by
    refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ?_).symm
    intro hd3
    have := Nat.mod_eq_zero_of_dvd hd3
    omega
  have hu_dvd : q ∣ (n * x) ^ 2 :=
    dvd_trans hq_dvd ⟨n ^ 2 * x, by ring⟩
  have hd3_dvd : 3 ∣ q + n * x := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hq_mod3, hnx_mod3]
  exact isErdosStraus_of_shifted_bilinear_divisor hn (by decide) h4 hcop hu_dvd hd3_dvd

theorem mordellSix_mod_four_and_three {n : ℕ} (hmem : n % 840 ∈ mordellSixResidues) :
    n % 4 = 1 ∧ n % 3 = 1 := by
  have hdiv := Nat.div_add_mod n 840
  simp only [mordellSixResidues, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h <;> omega

/-! ## Section 4: Sierpiński `1259 / 1260` Resolution and Pure-Kernel `n ≤ 100,000` Verification -/

theorem isSierpinski_two : IsGeneralizedEgyptian 5 2 :=
  ⟨1, 1, 2, by decide, by decide, by decide, by decide⟩

theorem isSierpinski_three : IsGeneralizedEgyptian 5 3 :=
  ⟨1, 3, 3, by decide, by decide, by decide, by decide⟩

theorem isSierpinski_five : IsGeneralizedEgyptian 5 5 :=
  ⟨2, 3, 6, by decide, by decide, by decide, by decide⟩

private def sierpinskiPeriodicRule : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 1, 1, 1)
  | 1 => (0, 1, 2, 1)
  | 2 => (0, 1, 3, 1)
  | 3 => (0, 2, 7, 1)
  | 4 => (1, 2, 1, 1)
  | 5 => (1, 1, 2, 7)
  | 6 => (1, 7, 1, 2)
  | 7 => (2, 1, 1, 1)
  | 8 => (2, 1, 2, 1)
  | 9 => (2, 2, 1, 1)
  | 10 => (2, 1, 1, 3)
  | 11 => (2, 1, 3, 1)
  | _ => (2, 3, 1, 1)

private def evalSierpinskiRule (r idx : ℕ) : Bool :=
  let rl := sierpinskiPeriodicRule idx
  let kind := rl.1
  let a := rl.2.1
  let b := rl.2.2.1
  let c := rl.2.2.2
  decide (1 ≤ a) && decide (1 ≤ b) && decide (1 ≤ c) &&
    if kind == 0 then
      (1260 % (5 * a * b) == 0) && ((r + a + b) % (5 * a * b) == 0)
    else if kind == 1 then
      ((1260 * (b + c)) % (5 * a * b * c) == 0) &&
        (((b + c) * r + a) % (5 * a * b * c) == 0)
    else
      decide (2 ≤ 5 * a * b * c) &&
        (1260 % (5 * a * b * c - 1) == 0) &&
        ((r * b + a) % (5 * a * b * c - 1) == 0)

private def findSierpinskiRuleFrom (r : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => evalSierpinskiRule r k || findSierpinskiRuleFrom r k

private def checkSierpinskiResidue (r : ℕ) : Bool :=
  (r == 1) || (r % 2 == 0) || (r % 3 == 0) || (r % 5 == 0) || findSierpinskiRuleFrom r 13

private def checkSierpinskiOddRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, cnt + 1 => checkSierpinskiResidue (2 * start + 1) && checkSierpinskiOddRange (start + 1) cnt

private theorem lookup_sierpinskiOddRange :
    ∀ {start cnt : ℕ},
      checkSierpinskiOddRange start cnt = true →
      ∀ {idx : ℕ}, start ≤ idx → idx < start + cnt →
      checkSierpinskiResidue (2 * idx + 1) = true
  | _, 0, _, _, hlo, hhi => by omega
  | start, cnt + 1, hchk, idx, hlo, hhi => by
      simp only [checkSierpinskiOddRange, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact hchk.1
      · exact lookup_sierpinskiOddRange hchk.2 (Nat.succ_le_of_lt hgt) (by omega)

private theorem findSierpinskiRuleFrom_exists :
    ∀ {r k : ℕ}, findSierpinskiRuleFrom r k = true → ∃ idx : ℕ, evalSierpinskiRule r idx = true
  | _, 0, h => by simp [findSierpinskiRuleFrom] at h
  | r, k + 1, h => by
      simp only [findSierpinskiRuleFrom, Bool.or_eq_true] at h
      rcases h with hk | hrest
      · exact ⟨k, hk⟩
      · exact findSierpinskiRuleFrom_exists hrest

private theorem sierpinskiOddAlpha_valid : checkSierpinskiOddRange 0 90 = true := by decide
private theorem sierpinskiOddBeta_valid : checkSierpinskiOddRange 90 90 = true := by decide
private theorem sierpinskiOddGamma_valid : checkSierpinskiOddRange 180 90 = true := by decide
private theorem sierpinskiOddDelta_valid : checkSierpinskiOddRange 270 90 = true := by decide
private theorem sierpinskiOddEpsilon_valid : checkSierpinskiOddRange 360 90 = true := by decide
private theorem sierpinskiOddZeta_valid : checkSierpinskiOddRange 450 90 = true := by decide
private theorem sierpinskiOddEta_valid : checkSierpinskiOddRange 540 90 = true := by decide

/-- **Unconditional Sierpiński (`5 / n`) Resolution Across All `1,259 / 1,260` Residue Classes
Outside `n ≡ 1 (mod 1260)`**:
Every integer `n ≥ 2` with `n % 1260 ≠ 1` satisfies `IsGeneralizedEgyptian 5 n` (resolving
`99.9206%` of all integers, including `17` out of `18` unit square classes modulo `1260`). -/
theorem sierpinski_of_mod_oneThousandTwoHundredSixty_ne_one {n : ℕ}
    (hn : 2 ≤ n) (hne : n % 1260 ≠ 1) :
    IsGeneralizedEgyptian 5 n := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · rcases Nat.dvd_of_mod_eq_zero heven with ⟨k, rfl⟩
    rw [Nat.mul_comm]
    exact isSierpinski_two.mul_left (by omega)
  · set r := n % 1260
    have hr_lt : r < 1260 := Nat.mod_lt _ (by decide)
    have hn_decomp : n = 1260 * (n / 1260) + r := (Nat.div_add_mod n 1260).symm
    have hr_odd : r % 2 = 1 := by omega
    set idx_odd := r / 2
    have hr_eq : 2 * idx_odd + 1 = r := by omega
    have hidx_odd : idx_odd < 630 := by omega
    have hchk : checkSierpinskiResidue r = true := by
      rw [← hr_eq]
      by_cases hA : idx_odd < 90
      · exact lookup_sierpinskiOddRange sierpinskiOddAlpha_valid (Nat.zero_le _) hA
      · by_cases hB : idx_odd < 180
        · exact lookup_sierpinskiOddRange sierpinskiOddBeta_valid (by omega) (by omega)
        · by_cases hC : idx_odd < 270
          · exact lookup_sierpinskiOddRange sierpinskiOddGamma_valid (by omega) (by omega)
          · by_cases hD : idx_odd < 360
            · exact lookup_sierpinskiOddRange sierpinskiOddDelta_valid (by omega) (by omega)
            · by_cases hE : idx_odd < 450
              · exact lookup_sierpinskiOddRange sierpinskiOddEpsilon_valid (by omega) (by omega)
              · by_cases hF : idx_odd < 540
                · exact lookup_sierpinskiOddRange sierpinskiOddZeta_valid (by omega) (by omega)
                · exact lookup_sierpinskiOddRange sierpinskiOddEta_valid (by omega) (by omega)
    simp only [checkSierpinskiResidue, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with (((hr1 | hr2) | hr3) | hr5) | hfind
    · exact False.elim (hne hr1)
    · omega
    · have hd3 : 3 ∣ n := by
        apply Nat.dvd_of_mod_eq_zero
        omega
      rcases hd3 with ⟨k, rfl⟩
      rw [Nat.mul_comm]
      exact isSierpinski_three.mul_left (by omega)
    · have hd5 : 5 ∣ n := by
        apply Nat.dvd_of_mod_eq_zero
        omega
      rcases hd5 with ⟨k, rfl⟩
      rw [Nat.mul_comm]
      exact isSierpinski_five.mul_left (by omega)
    · rcases findSierpinskiRuleFrom_exists hfind with ⟨idx, heval⟩
      dsimp [evalSierpinskiRule] at heval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at heval
      rcases heval with ⟨⟨⟨ha, hb⟩, hc⟩, hbranch⟩
      set kind := (sierpinskiPeriodicRule idx).1
      set a := (sierpinskiPeriodicRule idx).2.1
      set b := (sierpinskiPeriodicRule idx).2.2.1
      set c := (sierpinskiPeriodicRule idx).2.2.2
      by_cases hk0 : (kind == 0) = true
      · simp only [hk0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hbranch
        rcases Nat.dvd_of_mod_eq_zero hbranch.1 with ⟨u, hu⟩
        rcases Nat.dvd_of_mod_eq_zero hbranch.2 with ⟨v, hv⟩
        have hcov1 : CoversByGeneralizedTypeOne 5 (a, b) n := by
          refine ⟨ha, hb, u * (n / 1260) + v, ?_⟩
          calc
            n + a + b = 1260 * (n / 1260) + (r + a + b) := by
              conv_lhs => rw [hn_decomp]
              ring
            _ = (5 * a * b * u) * (n / 1260) + (5 * a * b * v) := by rw [hu, hv]
            _ = 5 * a * b * (u * (n / 1260) + v) := by ring
        rcases coversByTrybushnyiChannel_of_generalizedTypeOne (by decide) hcov1 with ⟨t, ht⟩
        exact isGeneralizedEgyptian_of_trybushnyiChannel (by omega) ht
      · have hk0f : (kind == 0) = false := Bool.eq_false_iff.mpr hk0
        rw [hk0f] at hbranch
        dsimp at hbranch
        by_cases hk1 : (kind == 1) = true
        · simp only [hk1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hbranch
          rcases Nat.dvd_of_mod_eq_zero hbranch.1 with ⟨u, hu⟩
          rcases Nat.dvd_of_mod_eq_zero hbranch.2 with ⟨v, hv⟩
          refine isGeneralizedEgyptian_of_firstChannel (by omega) (q := (a, b, c))
            ⟨ha, hb, hc, u * (n / 1260) + v, ?_⟩
          calc
            (b + c) * n + a = (1260 * (b + c)) * (n / 1260) + ((b + c) * r + a) := by
              conv_lhs => rw [hn_decomp]
              ring
            _ = (5 * a * b * c * u) * (n / 1260) + (5 * a * b * c * v) := by rw [hu, hv]
            _ = 5 * a * b * c * (u * (n / 1260) + v) := by ring
        · have hk1f : (kind == 1) = false := Bool.eq_false_iff.mpr hk1
          rw [hk1f] at hbranch
          dsimp at hbranch
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch
          rcases hbranch with ⟨⟨hge2, hm_mod⟩, hr_mod⟩
          rcases Nat.dvd_of_mod_eq_zero hm_mod with ⟨u, hu⟩
          rcases Nat.dvd_of_mod_eq_zero hr_mod with ⟨v, hv⟩
          refine isGeneralizedEgyptian_of_trybushnyiChannel (by omega) (t := (a, b, c))
            ⟨ha, hb, hc, hge2, u * (n / 1260) * b + v, ?_⟩
          calc
            n * b + a = 1260 * (n / 1260) * b + (r * b + a) := by
              conv_lhs => rw [hn_decomp]
              ring
            _ = ((5 * a * b * c - 1) * u) * (n / 1260) * b + ((5 * a * b * c - 1) * v) := by
              rw [hu, hv]
            _ = (5 * a * b * c - 1) * (u * (n / 1260) * b + v) := by ring

/-- **Non-Weakening Prime Reduction of Sierpiński's `5 / n` Conjecture to `p ≡ 1 (mod 1260)`**:
`(∀ n ≥ 2, IsGeneralizedEgyptian 5 n) ↔ (∀ p, p.Prime → p % 1260 = 1 → IsGeneralizedEgyptian 5 p)`. -/
theorem sierpinski_all_iff_mod_oneThousandTwoHundredSixty_one_primes :
    (∀ n : ℕ, 2 ≤ n → IsGeneralizedEgyptian 5 n) ↔
      ∀ p : ℕ, p.Prime → p % 1260 = 1 → IsGeneralizedEgyptian 5 p := by
  constructor
  · intro hall p hp _
    exact hall p hp.two_le
  · intro hprimes n hn
    set p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    rcases Nat.minFac_dvd n with ⟨k, hnk⟩
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hnk; omega
      · exact hpos
    have hp_sierp : IsGeneralizedEgyptian 5 p := by
      by_cases hp1 : p % 1260 = 1
      · exact hprimes p hp_prime hp1
      · exact sierpinski_of_mod_oneThousandTwoHundredSixty_ne_one hp_prime.two_le hp1
    rw [hnk, Nat.mul_comm]
    exact hp_sierp.mul_left hk

private def mordellResidueAt : ℕ → ℕ
  | 0 => 1
  | 1 => 121
  | 2 => 169
  | 3 => 289
  | 4 => 361
  | _ => 529

private def isMordellSixLocalBool (r : ℕ) : Bool :=
  r == 1 || r == 121 || r == 169 || r == 289 || r == 361 || r == 529

private theorem isMordellSixLocalBool_iff_mem (r : ℕ) :
    isMordellSixLocalBool r = true ↔ r ∈ mordellSixResidues := by
  simp only [isMordellSixLocalBool, mordellSixResidues, Bool.or_eq_true, beq_iff_eq,
    Finset.mem_insert, Finset.mem_singleton]
  omega

private def checkBoundedMordellCode (idx code : ℕ) : Bool :=
  if idx == 0 then
    true
  else
    let n := 840 * (idx / 6) + mordellResidueAt (idx % 6)
    let a := code % 16
    let c := (code / 16) % 512
    let d := code / 8192
    if a == 0 then
      decide (2 ≤ c) && !(isMordellSixLocalBool (c % 840)) && (n % c == 0)
    else
      decide (1 ≤ a) && decide (1 ≤ c) && decide (1 ≤ d) &&
        decide (2 ≤ 4 * a * c * d) &&
        ((n * c + a) % (4 * a * c * d - 1) == 0)

private def checkBoundedMordellFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, c :: cs => checkBoundedMordellCode idx c && checkBoundedMordellFrom (idx + 1) cs

private theorem lookup_boundedMordellFrom :
    ∀ {start : ℕ} {cs : List ℕ},
      checkBoundedMordellFrom start cs = true →
      ∀ {idx : ℕ}, start ≤ idx → idx < start + cs.length →
      ∃ code : ℕ, checkBoundedMordellCode idx code = true
  | _, [], _, _, _, hlt => by simp at hlt; omega
  | start, c :: cs, hchk, idx, hlo, hhi => by
      simp only [checkBoundedMordellFrom, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact ⟨c, hchk.1⟩
      · exact lookup_boundedMordellFrom hchk.2 (Nat.succ_le_of_lt hgt)
          (by simp at hhi; omega)

private def boundedMordellWitnessChunkAlpha : List ℕ := [
  0, 176, 208, 272, 304, 368, 464, 496, 188481, 8241, 16449, 592,
  656, 335937, 688, 176, 208, 752, 90130, 304, 16449, 848, 688, 41041,
  237729, 944, 40993, 656, 976, 24641, 24593, 464, 272, 1072, 8241, 24593,
  1136, 208, 24609, 1168, 176, 49185, 8241, 272, 368, 496, 1264, 208,
  176, 24593, 1328, 688, 1168, 176, 40977, 49169, 944, 752, 1424, 974945,
  496, 24609, 176, 24593, 417857, 40977, 188449, 176, 1552, 208, 114721, 40993,
  272, 1616, 592, 32801, 848, 1648, 1072, 976, 208, 176, 464, 1712,
  304, 1744, 1264, 90145, 272, 8273, 32801, 32817, 1808, 40993, 208, 304,
  24593, 1136, 496, 827473, 592, 976, 385201, 40977, 40993, 272, 176, 944,
  8241, 16433, 24593, 304, 1808, 8241, 176, 208, 2032, 24609, 304, 176
]

private def boundedMordellWitnessChunkBeta : List ℕ := [
  848, 90145, 1136, 368, 2096, 208, 208, 172049, 176, 24593, 752, 49169,
  114721, 176, 272, 2192, 1328, 24609, 2224, 40993, 73761, 8241, 24641, 368,
  65601, 272, 464, 176, 65553, 272, 40993, 122897, 16465, 976, 656, 32801,
  139281, 163857, 208, 73793, 2384, 2695265, 592, 2416, 1168, 1648, 8241, 24593,
  688, 752, 49169, 464, 176, 794769, 272, 8433, 304, 2512, 944, 40977,
  176, 24593, 368, 1136, 73793, 176, 213057, 213009, 311329, 1808, 272, 2608,
  294977, 208, 176, 1616, 40993, 16465, 304, 176, 2672, 592, 40977, 208,
  208, 368, 507953, 272, 385105, 304, 1400897, 848, 327777, 176, 49169, 2768,
  32849, 1552, 752, 90129, 1136, 464, 24657, 656, 16433, 208, 368, 1168,
  2192, 2864, 401457, 496, 304, 592, 2896, 2096, 208, 778369, 176, 73825
]

private def boundedMordellWitnessChunkGamma : List ℕ := [
  8241, 8273, 24593, 245825, 16465, 188449, 176, 272, 848, 49169, 208, 176,
  49169, 65553, 8241, 24609, 464, 73777, 656, 114721, 176, 368, 3056, 1072,
  368, 176, 1712, 3088, 16433, 49169, 1648, 208, 688, 656, 496, 24609,
  272, 1328, 3152, 176, 688, 208, 208, 3184, 496, 139329, 24593, 532561,
  976, 592, 304, 65553, 272, 40977, 24593, 40993, 592, 2896, 8241, 752,
  1552, 1168, 32913, 208, 176, 1136, 65553, 2146401, 656, 272, 49217, 496,
  176, 24593, 208, 32865, 40977, 176, 3376, 114961, 368, 41665, 592, 304,
  508033, 8241, 176, 3056, 208, 1744, 752, 176, 1424, 81969, 1616, 1328,
  90129, 24609, 272, 304, 1712, 139281, 24641, 368, 65553, 176, 304, 98321,
  1328, 208, 41057, 41009, 24593, 272, 464, 8273, 3568, 1264, 24609, 208
]

private def boundedMordellWitnessChunkDelta : List ℕ := [
  208, 304, 976, 2768, 368, 24593, 57441, 41041, 1616, 3632, 176, 65553,
  8241, 90129, 24593, 16465, 3664, 8241, 176, 464, 32865, 208, 16449, 176,
  592, 16433, 3184, 49169, 49233, 3728, 49169, 196641, 176, 2096, 272, 464,
  40977, 176, 139281, 368, 656, 1552, 368, 704689, 304, 40993, 208, 40977,
  3824, 32801, 944, 176, 752, 24609, 2384, 3856, 40993, 496, 24593, 368,
  2032, 41009, 1744, 592, 1072, 1264, 304, 208, 311377, 122945, 464, 24593,
  496, 8289, 442465, 1072, 176, 208, 208, 65553, 272, 16433, 909377, 2032,
  176, 976, 2512, 3152, 1648, 176, 4016, 272, 2896, 304, 163873, 272,
  213649, 2672, 176, 208, 304, 944, 1136, 176, 16465, 2146449, 3088, 976,
  3121217, 656, 208, 8241, 172065, 4112, 49201, 304, 32948, 176, 16465, 155697
]

private def boundedMordellWitnessChunkEpsilon : List ℕ := [
  272, 368, 16609, 40993, 208, 1424, 8321, 16449, 40977, 8289, 1168, 3056,
  24593, 483361, 464, 4208, 272, 496, 1808, 3376, 752, 237745, 176, 32817,
  656, 208, 24593, 458785, 40993, 8241, 176, 592, 24641, 272, 114721, 176,
  208, 4304, 304, 464, 1264, 848, 1712, 1136, 176, 24593, 4336, 32801,
  464, 176, 688, 24609, 944, 1466481, 24609, 1648, 122897, 208, 688, 40993,
  304, 73761, 272, 176, 592, 49169, 17266, 57425, 208, 4432, 24593, 304,
  1744, 272, 656, 868481, 196641, 272, 24593, 40977, 1264, 1424, 208, 24593,
  4496, 496, 848, 304, 176, 464, 8241, 3664, 3376, 4528, 304, 8241,
  176, 24593, 16449, 16433, 41153, 176, 272, 208, 49169, 442433, 3568, 122897,
  3056, 304, 176, 24593, 1424, 208, 208, 176, 368, 434257, 272, 16433
]

private def boundedMordellWitnessChunkZeta : List ℕ := [
  2672, 24737, 1168, 496, 464, 2192, 592, 49169, 32865, 176, 81953, 188449,
  752, 3824, 4688, 208, 2224, 40993, 496, 368, 16465, 752, 4528, 9249,
  3184, 65553, 208, 73761, 49169, 2864, 3088, 90129, 304, 1712, 176, 40977,
  434193, 2608, 24593, 40993, 208, 688, 176, 24593, 272, 592, 496, 176,
  4112, 90193, 1552, 40977, 49217, 131105, 304, 272, 176, 848, 40977, 272,
  98321, 176, 295361, 944, 40993, 304, 49169, 1424, 464, 98321, 1245265, 208,
  208, 40977, 4912, 176, 32801, 592, 368, 1616, 65713, 304, 2416, 496,
  272, 393233, 32801, 2224, 304, 24609, 24593, 4976, 401553, 208, 752, 368,
  172049, 8273, 90129, 221249, 176, 5008, 464, 304, 208, 3856, 65553, 8241,
  176, 24593, 114721, 16449, 848, 176, 311313, 656, 40977, 272, 208, 5072
]

private theorem boundedMordellChunkAlpha_valid :
    checkBoundedMordellFrom 0 boundedMordellWitnessChunkAlpha = true ∧
      boundedMordellWitnessChunkAlpha.length = 120 := by decide

private theorem boundedMordellChunkBeta_valid :
    checkBoundedMordellFrom 120 boundedMordellWitnessChunkBeta = true ∧
      boundedMordellWitnessChunkBeta.length = 120 := by decide

private theorem boundedMordellChunkGamma_valid :
    checkBoundedMordellFrom 240 boundedMordellWitnessChunkGamma = true ∧
      boundedMordellWitnessChunkGamma.length = 120 := by decide

private theorem boundedMordellChunkDelta_valid :
    checkBoundedMordellFrom 360 boundedMordellWitnessChunkDelta = true ∧
      boundedMordellWitnessChunkDelta.length = 120 := by decide

private theorem boundedMordellChunkEpsilon_valid :
    checkBoundedMordellFrom 480 boundedMordellWitnessChunkEpsilon = true ∧
      boundedMordellWitnessChunkEpsilon.length = 120 := by decide

private theorem boundedMordellChunkZeta_valid :
    checkBoundedMordellFrom 600 boundedMordellWitnessChunkZeta = true ∧
      boundedMordellWitnessChunkZeta.length = 120 := by decide

private theorem lookup_boundedMordell_lt_sevenHundredTwenty {idx : ℕ} (hidx : idx < 720) :
    ∃ code : ℕ, checkBoundedMordellCode idx code = true := by
  by_cases hA : idx < 120
  · exact lookup_boundedMordellFrom boundedMordellChunkAlpha_valid.1 (Nat.zero_le idx)
      (by rw [boundedMordellChunkAlpha_valid.2]; omega)
  · by_cases hB : idx < 240
    · exact lookup_boundedMordellFrom boundedMordellChunkBeta_valid.1 (by omega)
        (by rw [boundedMordellChunkBeta_valid.2]; omega)
    · by_cases hC : idx < 360
      · exact lookup_boundedMordellFrom boundedMordellChunkGamma_valid.1 (by omega)
          (by rw [boundedMordellChunkGamma_valid.2]; omega)
      · by_cases hD : idx < 480
        · exact lookup_boundedMordellFrom boundedMordellChunkDelta_valid.1 (by omega)
            (by rw [boundedMordellChunkDelta_valid.2]; omega)
        · by_cases hE : idx < 600
          · exact lookup_boundedMordellFrom boundedMordellChunkEpsilon_valid.1 (by omega)
              (by rw [boundedMordellChunkEpsilon_valid.2]; omega)
          · exact lookup_boundedMordellFrom boundedMordellChunkZeta_valid.1 (by omega)
              (by rw [boundedMordellChunkZeta_valid.2]; omega)

/-- **Pure-Kernel Erdős–Straus Verification Up to `100,000`**:
For every integer `n` with `2 ≤ n ≤ 100,000`, `4 / n = 1 / x + 1 / y + 1 / z` holds in positive
integers `x, y, z ≥ 1` (checked in pure Lean 4 kernel arithmetic with zero `native_decide`). -/
theorem erdosStraus_up_to_hundredThousand {n : ℕ} (hn2 : 2 ≤ n) (hnB : n ≤ 100000) :
    IsErdosStraus n := by
  by_cases hmem : n % 840 ∈ mordellSixResidues
  · set q := n / 840
    set r := n % 840
    have hq_lt : q < 120 := by omega
    have hn_eq : n = 840 * q + r := (Nat.div_add_mod n 840).symm
    have hpos_slot : ∃ s : ℕ, s < 6 ∧ mordellResidueAt s = r := by
      simp only [mordellSixResidues, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact ⟨0, by decide, h.symm⟩
      · exact ⟨1, by decide, h.symm⟩
      · exact ⟨2, by decide, h.symm⟩
      · exact ⟨3, by decide, h.symm⟩
      · exact ⟨4, by decide, h.symm⟩
      · exact ⟨5, by decide, h.symm⟩
    rcases hpos_slot with ⟨s, hs_lt, hsr⟩
    set idx := 6 * q + s
    have hidx_lt : idx < 720 := by omega
    have hidx_ne0 : idx ≠ 0 := by
      intro h0
      have hq0 : q = 0 := by omega
      have hs0 : s = 0 := by omega
      rw [hs0] at hsr
      change 1 = r at hsr
      omega
    rcases lookup_boundedMordell_lt_sevenHundredTwenty hidx_lt with ⟨code, hcode⟩
    dsimp [checkBoundedMordellCode] at hcode
    have hidx_b : (idx == 0) = false := beq_false_of_ne hidx_ne0
    rw [hidx_b] at hcode
    dsimp at hcode
    have hdiv6 : idx / 6 = q := by omega
    have hmod6 : idx % 6 = s := by omega
    rw [hdiv6, hmod6, hsr, ← hn_eq] at hcode
    set a := code % 16
    set c := (code / 16) % 512
    set d := code / 8192
    by_cases ha0 : (a == 0) = true
    · simp only [ha0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, beq_iff_eq] at hcode
      rcases hcode with ⟨⟨hc2, hc_not⟩, hn_mod⟩
      have hc_not_mem : c % 840 ∉ mordellSixResidues := fun hm => by
        rw [(isMordellSixLocalBool_iff_mem (c % 840)).mpr hm] at hc_not
        cases hc_not
      rcases Nat.dvd_of_mod_eq_zero hn_mod with ⟨k, hnk⟩
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hnk; omega
        · exact hpos
      rw [hnk, Nat.mul_comm]
      exact (isErdosStraus_of_not_mordell_six_mod_eightHundredForty hc2 hc_not_mem).mul_left hk1
    · simp only [ha0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hcode
      rcases hcode with ⟨⟨⟨⟨ha1, hc1⟩, hd1⟩, hge2⟩, hmod_u⟩
      exact isGeneralizedEgyptian_of_trybushnyiChannel (by omega) (t := (a, c, d))
        ⟨ha1, hc1, hd1, hge2, Nat.dvd_of_mod_eq_zero hmod_u⟩
  · exact isErdosStraus_of_not_mordell_six_mod_eightHundredForty hn2 hmem

private def checkBoundedSierpinskiCode (idx code : ℕ) : Bool :=
  let n := 1260 * (idx + 1) + 1
  let a := code % 16
  let c := (code / 16) % 512
  let d := code / 8192
  if a == 0 then
    decide (2 ≤ c) && !(c % 1260 == 1) && (n % c == 0)
  else
    decide (1 ≤ a) && decide (1 ≤ c) && decide (1 ≤ d) &&
      decide (2 ≤ 5 * a * c * d) &&
      ((n * c + a) % (5 * a * c * d - 1) == 0)

private def checkBoundedSierpinskiFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, c :: cs => checkBoundedSierpinskiCode idx c && checkBoundedSierpinskiFrom (idx + 1) cs

private theorem lookup_boundedSierpinskiFrom :
    ∀ {start : ℕ} {cs : List ℕ},
      checkBoundedSierpinskiFrom start cs = true →
      ∀ {idx : ℕ}, start ≤ idx → idx < start + cs.length →
      ∃ code : ℕ, checkBoundedSierpinskiCode idx code = true
  | _, [], _, _, _, hlt => by simp at hlt; omega
  | start, c :: cs, hchk, idx, hlo, hhi => by
      simp only [checkBoundedSierpinskiFrom, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact ⟨c, hchk.1⟩
      · exact lookup_boundedSierpinskiFrom hchk.2 (Nat.succ_le_of_lt hgt)
          (by simp at hhi; omega)

private def boundedSierpinskiWitnessList : List ℕ := [
  208, 319505, 304, 1136, 450577, 32785, 426002, 272, 176, 794673,
  1328, 1458209, 401441, 208, 656, 57361, 496, 592, 1424, 176,
  752, 304, 1168, 41009, 272, 2896, 208, 98321, 155697, 1648,
  176, 976, 688, 32801, 24753, 122897, 368, 147473, 2512, 208,
  304, 176, 65905, 32785, 253985, 2384, 32801, 496, 464, 4016,
  2864, 16417, 176, 57457, 592, 656, 16561, 1712, 272, 304,
  1616, 221201, 2608, 176, 8305, 208, 57361, 752, 3632, 3088,
  2192, 4112, 944, 206129, 176, 272, 229393, 464, 208, 49185
]

private theorem boundedSierpinskiList_valid :
    checkBoundedSierpinskiFrom 0 boundedSierpinskiWitnessList = true ∧
      boundedSierpinskiWitnessList.length = 80 := by decide

/-- **Pure-Kernel Sierpiński (`5 / n`) Verification Up to `100,000`**:
For every integer `n` with `2 ≤ n ≤ 100,000`, `5 / n = 1 / x + 1 / y + 1 / z` holds in positive
integers `x, y, z ≥ 1` (checked in pure Lean 4 kernel arithmetic with zero `native_decide`). -/
theorem sierpinski_up_to_hundredThousand {n : ℕ} (hn2 : 2 ≤ n) (hnB : n ≤ 100000) :
    IsGeneralizedEgyptian 5 n := by
  by_cases hmod1 : n % 1260 = 1
  · set q := n / 1260
    have hn_eq : n = 1260 * q + 1 := by
      have hd := (Nat.div_add_mod n 1260).symm
      omega
    have hq_pos : 1 ≤ q := by omega
    have hq_le : q ≤ 80 := by omega
    set idx := q - 1
    have hidx_lt : idx < 80 := by omega
    have hq_idx : idx + 1 = q := by omega
    rcases lookup_boundedSierpinskiFrom boundedSierpinskiList_valid.1 (Nat.zero_le idx)
      (by rw [boundedSierpinskiList_valid.2]; exact hidx_lt) with ⟨code, hcode⟩
    dsimp [checkBoundedSierpinskiCode] at hcode
    rw [hq_idx, ← hn_eq] at hcode
    set a := code % 16
    set c := (code / 16) % 512
    set d := code / 8192
    by_cases ha0 : (a == 0) = true
    · simp only [ha0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, beq_iff_eq] at hcode
      rcases hcode with ⟨⟨hc2, hc_ne1_b⟩, hn_mod⟩
      have hc_ne1 : c % 1260 ≠ 1 := fun h => by
        rw [beq_iff_eq.mpr h] at hc_ne1_b
        cases hc_ne1_b
      rcases Nat.dvd_of_mod_eq_zero hn_mod with ⟨k, hnk⟩
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hnk; omega
        · exact hpos
      rw [hnk, Nat.mul_comm]
      exact (sierpinski_of_mod_oneThousandTwoHundredSixty_ne_one hc2 hc_ne1).mul_left hk1
    · simp only [ha0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hcode
      rcases hcode with ⟨⟨⟨⟨ha1, hc1⟩, hd1⟩, hge2⟩, hmod_u⟩
      exact isGeneralizedEgyptian_of_trybushnyiChannel (by omega) (t := (a, c, d))
        ⟨ha1, hc1, hd1, hge2, Nat.dvd_of_mod_eq_zero hmod_u⟩
  · exact sierpinski_of_mod_oneThousandTwoHundredSixty_ne_one hn2 hmod1

/-- **Strict Landau–Mordell Exceptional Prime Predicate**:
A prime `p` survives both our `n ≤ 100,000` pure-kernel cutoff, Mordell's `840` modular filter,
and our non-modular `p + 1` and `(p + 3) / 4` multiplicative prime-factor reductions only if:
* `p > 100,000`,
* `p % 840 ∈ {1, 121, 169, 289, 361, 529}`,
* every prime divisor `q ∣ (p + 1)` satisfies `q = 2 ∨ q % 4 = 1` (sum-of-two-squares Landau class),
* every prime divisor `q ∣ ((p + 3) / 4)` satisfies `q = 3 ∨ q % 3 = 1` (Eisenstein-norm Landau class). -/
def IsStrictLandauMordellPrime (p : ℕ) : Prop :=
  p.Prime ∧
    100000 < p ∧
    p % 840 ∈ mordellSixResidues ∧
    (∀ q : ℕ, q.Prime → q ∣ p + 1 → q = 2 ∨ q % 4 = 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ (p + 3) / 4 → q = 3 ∨ q % 3 = 1)

/-- **Non-Weakening Reduction of `ErdosStrausConjecture` to Relative-Density-Zero Strict
Landau–Mordell Primes Above `100,000`**:
`(∀ n ≥ 2, IsErdosStraus n) ↔ (∀ p, IsStrictLandauMordellPrime p → IsErdosStraus p)`. -/
theorem erdosStraus_all_iff_strict_landau_mordell_primes :
    (∀ n : ℕ, 2 ≤ n → IsErdosStraus n) ↔
      ∀ p : ℕ, IsStrictLandauMordellPrime p → IsErdosStraus p := by
  constructor
  · intro hall p hp
    exact hall p hp.1.two_le
  · intro hlandau
    rw [erdosStraus_all_iff_mordell_six_primes]
    intro p hp hmem
    by_cases hle : p ≤ 100000
    · exact erdosStraus_up_to_hundredThousand hp.two_le hle
    · by_cases hq4 : ∃ q : ℕ, q.Prime ∧ q ∣ p + 1 ∧ ¬ (q = 2 ∨ q % 4 = 1)
      · rcases hq4 with ⟨q, hqp, hqdvd, hqnot⟩
        have hq_odd : q % 2 = 1 := by
          rcases hqp.eq_two_or_odd with rfl | hodd
          · exact False.elim (hqnot (Or.inl rfl))
          · exact hodd
        have hq3 : q % 4 = 3 := by
          have : q % 4 = 1 ∨ q % 4 = 3 := by omega
          rcases this with h1 | h3
          · exact False.elim (hqnot (Or.inr h1))
          · exact h3
        exact isErdosStraus_of_dvd_add_one_mod_four_eq_three hp.pos hqdvd hq3
      · by_cases hq3 : ∃ q : ℕ, q.Prime ∧ q ∣ (p + 3) / 4 ∧ ¬ (q = 3 ∨ q % 3 = 1)
        · rcases hq3 with ⟨q, hqp, hqdvd, hqnot⟩
          have hq_ge2 : 2 ≤ q := hqp.two_le
          have hq_not0 : q % 3 ≠ 0 := by
            intro h0
            rcases hqp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3eq
            · omega
            · exact hqnot (Or.inl h3eq.symm)
          have hq2 : q % 3 = 2 := by omega
          rcases mordellSix_mod_four_and_three hmem with ⟨hp4, hp3⟩
          exact isErdosStraus_of_quarter_add_three_dvd_mod_three_eq_two hp.pos hp4 hp3 hqdvd hq2
        · refine hlandau p ⟨hp, by omega, hmem, ?_, ?_⟩
          · intro q hqp hqd
            exact Classical.not_not.mp fun hnot => hq4 ⟨q, hqp, hqd, hnot⟩
          · intro q hqp hqd
            exact Classical.not_not.mp fun hnot => hq3 ⟨q, hqp, hqd, hnot⟩

/-- **Non-Weakening Reduction of Sierpiński's `5 / n` Conjecture to Primes `p > 100,000` with
`p ≡ 1 (mod 1260)`**:
`(∀ n ≥ 2, IsGeneralizedEgyptian 5 n) ↔ (∀ p, p.Prime → 100000 < p → p % 1260 = 1 → IsGeneralizedEgyptian 5 p)`. -/
theorem sierpinski_all_iff_primes_gt_hundredThousand_mod_oneThousandTwoHundredSixty :
    (∀ n : ℕ, 2 ≤ n → IsGeneralizedEgyptian 5 n) ↔
      ∀ p : ℕ, p.Prime → 100000 < p → p % 1260 = 1 → IsGeneralizedEgyptian 5 p := by
  constructor
  · intro hall p hp _ _
    exact hall p hp.two_le
  · intro hgt
    rw [sierpinski_all_iff_mod_oneThousandTwoHundredSixty_one_primes]
    intro p hp hmod1
    by_cases hle : p ≤ 100000
    · exact sierpinski_up_to_hundredThousand hp.two_le hle
    · exact hgt p hp (by omega) hmod1

end TruthMines.ErdosStrausEgyptianFractions
