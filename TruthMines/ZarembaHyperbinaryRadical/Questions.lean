import TruthMines.Frontier
import TruthMines.ZarembaHyperbinaryRadical.HyperbinaryFamilies

set_option autoImplicit false

/-!
# Settled Sub-Radical Theorems and Open Frontier Questions for Zaremba's Conjecture

Kernel-checked main theorems and open frontier questions on Zaremba's Conjecture:

* `UniversalHyperbinaryRadicalZarembaBound` (settled): universal seed-reduced and hyperbinary
  radical bounds `ZarembaBounded q (seedReducedBound q)` and
  `ZarembaBounded q (max (hyperbinaryRadical q - 1) 3)` for every `q ≥ 2`, the domination chain
  `seedReducedBound q ≤ max (hyperbinaryRadical q - 1) 3` and
  `2 ≤ hyperbinaryRadical q ≤ bitwiseRadical q ≤ radical q`, collapse of Shulga's multiplicative
  radical `∏ p` to `max p` on bit-disjoint prime powers, and strict four-level separation on
  `q = 240100`.
* `HyperbinaryCarrySmoothZarembaThresholds` (settled): exact characterization
  `hyperbinaryRadical (2^a * 3^b) ≤ 4 ↔ HyperbinaryAvoids a b`, exact congruence criterion
  `HyperbinaryAvoids a (2^k) ↔ a % 2^(k+1) ≠ 2^(k+1) - 1`, and sharp partial-quotient bounds `3`,
  `4`, and `5` across mixed `2^a 3^b`, `2^a 5^c`, three-parameter `5`-smooth `2^a 3^b 5^c`, and
  dyadic cones over `5` and `7`.
* `TopSeedResidueDyadicPowerReductions` (settled): closed-form `S₁(topSeedCost m)` seed theorem for
  all `m ≥ 5, m ≠ 6` and factor-of-`2`, `4`, and `8` reductions over `m - 1` across dyadic powers
  `m ^ (2 ^ N)`.
* `ZarembaStrongConjectureBoundFive` (open): Zaremba's 1971 strong conjecture at `M = 5` for all
  `q ≥ 2`.
* `HensleyFourZarembaConjecture` (open): partial-quotient bound `M = 4` for all
  `q ≥ 2` outside `{6, 54, 150}`.
* `PowersOfFiveBoundThreeConjecture` (open): partial-quotient bound `M = 3` for all powers `5^n`
  (`n ≥ 1`), extending Niederreiter's 1986 bound `4` and our dyadic-power theorem `5^(2^N)`.
-/

namespace TruthMines.ZarembaHyperbinaryRadical

/-- **Theorem A (Universal Seed-Reduced & Hyperbinary Radical Bound for Zaremba's Conjecture)**:
every integer `q ≥ 2` satisfies `ZarembaBounded q (seedReducedBound q)` and
`ZarembaBounded q (max (hyperbinaryRadical q - 1) 3)`, with
`seedReducedBound q ≤ max (hyperbinaryRadical q - 1) 3` and
`2 ≤ hyperbinaryRadical q ≤ bitwiseRadical q ≤ radical q`; pairwise bit-disjoint prime-power
exponents collapse `bitwiseRadical` from `∏ p` to `max p`; and `q = 240100 = 2^2 · 5^2 · 7^4`
exhibits strict simultaneous four-level separation `4 < 6 < 9 < 69`. -/
@[open_question, search_keys "Zaremba's conjecture" "radical bound" "Shulga"
  "hyperbinary radical" "bitwise radical"]
def UniversalHyperbinaryRadicalZarembaBound : Prop :=
  (∀ q : ℕ, 2 ≤ q →
    ZarembaBounded q (seedReducedBound q) ∧
    ZarembaBounded q (max (hyperbinaryRadical q - 1) 3) ∧
    ZarembaBounded q (max (bitwiseRadical q - 1) 3) ∧
    seedReducedBound q ≤ max (hyperbinaryRadical q - 1) 3 ∧
    2 ≤ hyperbinaryRadical q ∧
    hyperbinaryRadical q ≤ bitwiseRadical q ∧
    bitwiseRadical q ≤ radical q) ∧
  (∀ (ps : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, 1 ≤ e p) →
    (∀ p ∈ ps, ∀ r ∈ ps, p ≠ r → ∀ i : ℕ,
      ¬ ((e p).testBit i = true ∧ (e r).testBit i = true)) →
    ps.Nonempty →
    bitwiseRadical (ps.prod (fun p => p ^ e p)) ≤ ps.sup id) ∧
  (seedReducedBound 240100 ≤ 4 ∧
    hyperbinaryRadical 240100 = 7 ∧
    bitwiseRadical 240100 = 10 ∧
    radical 240100 = 70 ∧
    ZarembaBounded 240100 4)

theorem universalHyperbinaryRadicalZarembaBound_proved :
    UniversalHyperbinaryRadicalZarembaBound :=
  ⟨fun q hq =>
    ⟨zarembaBounded_seedReducedBound hq,
     zarembaBounded_hyperbinaryRadical hq,
     zarembaBounded_bitwiseRadical hq,
     seedReducedBound_le_max_hyperbinaryRadical hq,
     two_le_hyperbinaryRadical hq,
     hyperbinaryRadical_le_bitwiseRadical hq,
     bitwiseRadical_le_radical q⟩,
   fun ps e hp he hdisj hne => bitwiseRadical_prod_prime_pow_le_sup ps e hp he hdisj hne,
   strict_four_level_hierarchy_240100⟩

/-- **Theorem B (Exact Hyperbinary Carry Characterization and Smooth Thresholds at Bounds `3, 4, 5`)**:
`hyperbinaryRadical (2^a * 3^b) ≤ 4 ↔ HyperbinaryAvoids a b` (`(a, b) ≠ (0, 0)`),
`HyperbinaryAvoids a (2^k) ↔ a % 2^(k+1) ≠ 2^(k+1) - 1`, yielding optimal bound `3` on
`2^a * 3^b` and `2^a * 3^(2^k)` (`a % 2^(k+1) ≠ 2^(k+1) - 1`) as well as `5^(2^N)` and its
`{1..4}`-dyadic cone, bound `4` on `2^a * 5^c`, `2^a * 5^(2^k)`, and `7^(2^N)` with its
`{1..5}`-dyadic cone, and Zaremba's bound `5` across `5`-smooth numbers `2^a * 3^b * 5^c`
satisfying `HyperbinarySmooth5 a b c`. -/
@[open_question, search_keys "Zaremba's conjecture" "smooth denominators"
  "hyperbinary representation" "folding lemma" "partial quotients bounded by 3"]
def HyperbinaryCarrySmoothZarembaThresholds : Prop :=
  (∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) →
    (hyperbinaryRadical (2 ^ a * 3 ^ b) ≤ 4 ↔ HyperbinaryAvoids a b)) ∧
  (∀ a k : ℕ, HyperbinaryAvoids a (2 ^ k) ↔ a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1) ∧
  (∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) → HyperbinaryAvoids a b →
    ZarembaBounded (2 ^ a * 3 ^ b) 3) ∧
  (∀ a k : ℕ, a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 →
    ZarembaBounded (2 ^ a * 3 ^ (2 ^ k)) 3 ∧ ZarembaBounded (2 ^ a * 5 ^ (2 ^ k)) 4) ∧
  (∀ a b c : ℕ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → HyperbinarySmooth5 a b c →
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 5) ∧
  (∀ N : ℕ, ZarembaBounded (5 ^ (2 ^ N)) 3 ∧ ZarembaBounded (7 ^ (2 ^ N)) 4)

theorem hyperbinaryCarrySmoothZarembaThresholds_proved :
    HyperbinaryCarrySmoothZarembaThresholds :=
  ⟨fun _ _ hab => hyperbinaryRadical_two_pow_mul_three_pow_le_four_iff hab,
   hyperbinaryAvoids_two_pow_iff,
   fun _ _ hab hav => zarembaBounded_two_pow_mul_three_pow_three hab hav,
   fun a k hmod =>
     ⟨zarembaBounded_two_pow_mul_three_dyadic_three a k hmod,
      zarembaBounded_two_pow_mul_five_dyadic_four a k hmod⟩,
   fun _ _ _ hnz hs => zarembaBounded_five_smooth_five hnz hs,
   fun N => ⟨zarembaBounded_five_dyadic_pow_three N, zarembaBounded_seven_dyadic_pow_four N⟩⟩

/-- **Theorem C (Closed-Form Top-Seed Residue Reductions on General Dyadic Powers)**:
every integer `m ≥ 5` with `m ≠ 6` admits an explicit foldable witness in `S₁(topSeedCost m)`,
yielding partial-quotient bounds `(m + 1) / 2` for odd `m ^ (2 ^ N)` (`m ≥ 5`),
`max 3 (k - 1)` for `(4 k) ^ (2 ^ N)` (`k ≥ 2`), `max 5 j` for `(8 j + 6) ^ (2 ^ N)` (`j ≥ 1`),
and `max 4 j` for `(8 j + 10) ^ (2 ^ N)` (`j ≥ 1`). -/
@[open_question, search_keys "Zaremba's conjecture" "geometric sequences"
  "dyadic powers" "Niederreiter" "Dubno"]
def TopSeedResidueDyadicPowerReductions : Prop :=
  (∀ m : ℕ, 5 ≤ m → m ≠ 6 →
    ∃ w : List ℕ, IsFoldableCF (topSeedCost m) w ∧ cfDen w = m) ∧
  (∀ m N : ℕ, 5 ≤ m → m % 2 = 1 → ZarembaBounded (m ^ (2 ^ N)) ((m + 1) / 2)) ∧
  (∀ k N : ℕ, 2 ≤ k → ZarembaBounded ((4 * k) ^ (2 ^ N)) (max 3 (k - 1))) ∧
  (∀ j N : ℕ, 1 ≤ j →
    ZarembaBounded ((8 * j + 6) ^ (2 ^ N)) (max 5 j) ∧
    ZarembaBounded ((8 * j + 10) ^ (2 ^ N)) (max 4 j))

theorem topSeedResidueDyadicPowerReductions_proved :
    TopSeedResidueDyadicPowerReductions :=
  ⟨fun _ hm5 hne6 => exists_foldableCF_topSeedCost hm5 hne6,
   fun _ N hm5 hodd => zarembaBounded_odd_dyadic_pow hm5 hodd N,
   fun _ N hk2 => zarembaBounded_four_mul_dyadic_pow hk2 N,
   fun _ N hj1 =>
     ⟨zarembaBounded_eight_mod_six_dyadic_pow hj1 N,
      zarembaBounded_eight_mod_two_dyadic_pow hj1 N⟩⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier — Zaremba's Strong Conjecture at Sharp Bound `5` (Zaremba 1972)**:
every integer `q ≥ 2` admits a coprime numerator `1 ≤ a < q` whose regular continued fraction
`a / q = [0; a₁, …, aᵣ]` has all partial quotients bounded by `5`. -/
@[open_question, search_keys "Zaremba's conjecture" "partial quotients bounded by 5"
  "good lattice points" "Bourgain Kontorovich" "Huang 2015"]
def ZarembaStrongConjectureBoundFive : Prop :=
  ∀ q : ℕ, 2 ≤ q → ZarembaBounded q 5

/-- **Open Frontier — Hensley's `4`-Zaremba Conjecture Outside `{6, 54, 150}`**:
every integer `q ≥ 2` other than `6`, `54`, and `150` admits a coprime numerator `1 ≤ a < q` whose
regular continued fraction has all partial quotients bounded by `4`. -/
@[open_question, search_keys "Zaremba's conjecture" "4-Zaremba" "6, 54, 150"
  "Hensley" "partial quotients bounded by 4"]
def HensleyFourZarembaConjecture : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≠ 6 → q ≠ 54 → q ≠ 150 → ZarembaBounded q 4

/-- **Open Frontier — Powers of `5` with Partial Quotients Bounded by `3`**:
every power `5 ^ n` (`n ≥ 1`) admits a coprime numerator `1 ≤ a < 5 ^ n` whose regular continued
fraction has all partial quotients bounded by `3` (sharpening Niederreiter's 1986 bound `4`, and
extending `zarembaBounded_five_dyadic_pow_three` from `n = 2 ^ N` to all `n ≥ 1`). -/
@[open_question, search_keys "Zaremba's conjecture" "powers of 5" "Niederreiter 1986"
  "partial quotients bounded by 3"]
def PowersOfFiveBoundThreeConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ZarembaBounded (5 ^ n) 3

end TruthMines.ZarembaHyperbinaryRadical
