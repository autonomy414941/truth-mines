import TruthMines.Frontier
import TruthMines.WaringPositiveCubes.ReductionsAndObstructions

/-!
# Named Questions and Frontier for Waring's Problem for Positive Cubes

In 1770, Edward Waring conjectured that every positive integer is a sum of at most nine positive
cubes (`g(3) = 9`, proved by Wieferich 1909 and Kempner 1912, with `23` and `239` the sole
nine-cube integers by Dickson 1939). For sufficiently large integers, Maillet (1895) noted that
`N ≡ 4, 5 (mod 9)` cannot be written as sums of three signed integer cubes (`G(3) ≥ 4`), Linnik
(1943) proved `G(3) ≤ 7`, and Siksek (2016, `arXiv:1505.00647`) proved Jacobi's 1851 seven-cube
observation (`∀ N > 454`, at most seven positive cubes suffice). Whether `G(3) ≤ 6`, whether every
integer `N > 8042` is a sum of at most six positive cubes (Jacobi 1851, OEIS A018889), and whether
`G(3) = 4` remain among the oldest and best-known open problems in additive number theory (see
Maynard, *J. Lond. Math. Soc.* 113 (2026), §4.2).

## Open Frontier Questions
* `WaringSixPositiveCubesConjecture` (**open**): `G(3) ≤ 6` (`∃ N₀, ∀ N ≥ N₀, IsSumOfCubes 6 N`).
* `Jacobi1851SixPositiveCubesConjecture` (**open**): `∀ N > 8042, IsSumOfCubes 6 N`.
* `WaringFourPositiveCubesConjecture` (**open**): `G(3) = 4` (`∃ N₀, ∀ N ≥ N₀, IsSumOfCubes 4 N`).

## Settled Reductions, Thresholds, and Literature Obstructions
* `WaringCubesSharpThresholdsAndEightfoldBaseWindow` (**proved**): Maillet's signed three-cube
  mod-9 obstruction (`G(3) ≥ 4`), Wieferich–Kempner nine-cube exceptions (`23`, `239`), Siksek's
  sharp seven-cube threshold `454` with `[455, 8042]` covered in `7` cubes, Jacobi's sharp six-cube
  threshold `8042`, and pure-kernel six-cube certification across the full eightfold base window
  `[8043, 64336]` (`64336 = 8 * 8042`).
* `JacobiSixCubesNonMultipleOfEightEquivalence` (**proved**): unconditional non-weakening
  equivalence `JacobiSixCubesConjecture ↔ (∀ u > 8042, ¬(8 ∣ u) → IsSumOfCubes 6 u)`.
* `WaringSixCubesSparseFiveCubeMultiplesReduction` (**proved**): cube-surjectivity of `2`, `3`,
  every prime `p ≡ 2 (mod 3)`, and arbitrary coprime products, reducing `G(3) ≤ 6` to five-cube
  representability on multiples of `M` of arbitrarily small positive density `1/M`.
* `SiksekAndEqualSumPairedSixCubeObstructions` (**proved**): machine-checked barriers blocking
  (a) any three-pair six-cube decomposition whose pair sums `aⱼ + bⱼ` share a common factor `m ≥ 2`
  on primes `N > m` (applying at `m = 2r + 1` — and `6r + 3` via `N ≡ 8 t^3 (mod 6r + 3)` — when
  dropping the `(2t)^3` shift in Siksek's Lemma 2.1 `(r + 1 + xⱼ)^3 + (r - xⱼ)^3`, and at `m = 2`
  specifically for decompositions requiring even pair sums), and (b) Bertault–Ramaré–Zimmermann /
  DHL equal-sum two-pair decompositions `a₁ + b₁ = a₂ + b₂ = s` whenever a prime `q ≡ 3 (mod 4)`
  divides the reduced quadratic cofactor `Q` to first power.
* `DeshouillersSeeded24DigitSixCubeAscentAndCeilingObstruction` (**proved**): derives from the
  rounded sub-intervals `DeshouillersPublishedTables` six-cube coverage across
  `[1290741, 227062667137579367113368]` together with the universal `∀ k : ℕ` single-cube shift
  ceiling relative to the nine `dhlFiveCubeUpper` windows
  `[1290741, dhlFiveCubeUpper ((N_* - k^3) % 9)]` at `N_* = 227062667137579367113369 ≡ 1 (mod 9)`.
* `WooleyCircleMethodExceptionalSetPigeonholeObstruction` (**proved**): exact rational barriers on
  Wooley's 4-, 5-, and 6-cube exceptional-set exponents (`arXiv:1502.01944`) both at
  `τ = (2/7)(1/4 - 0.24871567)` and uniformly across all `τ ≤ 1/14`.
-/

set_option autoImplicit false

namespace TruthMines.WaringPositiveCubes

/-! ## Open Frontier Questions -/

/-- **Waring's Problem for Six Positive Cubes (`G(3) ≤ 6`)**:
Is every sufficiently large positive integer a sum of at most six positive integer cubes? -/
@[open_question, search_keys "Waring's problem for cubes" "six positive cubes" "G(3) <= 6" "Linnik seven cubes" "1505.00647"]
def WaringSixPositiveCubesConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsSumOfCubes 6 N

/-- **Jacobi's 1851 Six-Cubes Conjecture (OEIS A018889)**:
Is every integer strictly greater than `8042` a sum of at most six positive integer cubes? -/
@[open_question, search_keys "Jacobi six cubes" "8042" "A018889" "sum of six positive cubes" "7373170279850"]
def Jacobi1851SixPositiveCubesConjecture : Prop :=
  ∀ N : ℕ, 8042 < N → IsSumOfCubes 6 N

/-- **Waring's Problem for Four Positive Cubes (`G(3) = 4`)**:
Is every sufficiently large positive integer a sum of at most four positive integer cubes? -/
@[open_question, search_keys "Waring's problem for cubes" "G(3) = 4" "sum of four positive cubes" "7373170279850"]
def WaringFourPositiveCubesConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsSumOfCubes 4 N

/-! ## Settled Questions -/

/-- **Sharp Cube Thresholds and Pure-Kernel Eightfold Six-Cube Base Window**:
1. Every `N ≡ 4, 5 (mod 9)` fails to be a sum of three signed integer cubes (`G(3) ≥ 4`).
2. `23` and `239` are not sums of at most eight positive cubes.
3. `454` is not a sum of at most seven positive cubes, while `[455, 8042]` is covered in `7` cubes.
4. `8042` is not a sum of at most six positive cubes, while the entire eightfold scaling base
   window `[8043, 64336]` (`64336 = 8 * 8042`) is covered in at most `6` positive cubes. -/
@[open_question, search_keys "Waring's problem for cubes" "23 and 239" "454 seven cubes" "8042 six cubes" "64336"]
def WaringCubesSharpThresholdsAndEightfoldBaseWindow : Prop :=
  (∀ N : ℤ, N % 9 = 4 ∨ N % 9 = 5 → ¬ IsSumOfSignedCubes 3 N) ∧
  (¬ IsSumOfCubes 8 23 ∧ ¬ IsSumOfCubes 8 239) ∧
  (¬ IsSumOfCubes 7 454 ∧ ∀ n : ℕ, 455 ≤ n → n ≤ 8042 → IsSumOfCubes 7 n) ∧
  (¬ IsSumOfCubes 6 8042 ∧ ∀ n : ℕ, 8043 ≤ n → n ≤ 64336 → IsSumOfCubes 6 n)

theorem waringCubesSharpThresholdsAndEightfoldBaseWindow_proved :
    WaringCubesSharpThresholdsAndEightfoldBaseWindow :=
  ⟨fun _ hN => not_isSumOfSignedCubes_three_of_mod_nine hN,
   not_isSumOfCubes_eight_23_and_239,
   siksek_seven_cubes_sharp_threshold_454,
   ⟨not_isSumOfCubes_six_8042, isSumOfCubes_six_8043_to_64336⟩⟩

/-- **Unconditional Non-Multiple-of-8 Equivalence for Jacobi's Six-Cubes Conjecture**:
Every integer `N > 8042` is a sum of at most six positive cubes if and only if every integer
`u > 8042` not divisible by `8` is a sum of at most six positive cubes. -/
@[open_question, search_keys "Jacobi six cubes" "8042" "64336" "non-multiple of 8" "cube scaling reduction"]
def JacobiSixCubesNonMultipleOfEightEquivalence : Prop :=
  JacobiSixCubesConjecture ↔ ∀ u : ℕ, 8042 < u → ¬ (8 ∣ u) → IsSumOfCubes 6 u

theorem jacobiSixCubesNonMultipleOfEightEquivalence_proved :
    JacobiSixCubesNonMultipleOfEightEquivalence :=
  jacobi_six_cubes_iff_not_dvd_eight

/-- **Sparse Five-Cube Multiples Reduction for `G(3) ≤ 6`**:
`2`, `3`, every prime `p ≡ 2 (mod 3)`, and arbitrary coprime products thereof are cube-surjective
moduli, and for any cube-surjective modulus `M`, five-cube representability on multiples `M ∣ m`
(`m ≥ N₁`) implies `WaringSixCubesConjecture` with explicit threshold `N₀ = N₁ + (M - 1)^3`. -/
@[open_question, search_keys "Waring's problem for cubes" "G(3) <= 6" "cube-surjective modulus" "five cubes on multiples"]
def WaringSixCubesSparseFiveCubeMultiplesReduction : Prop :=
  IsCubeSurjectiveMod 6 ∧
  (∀ p : ℕ, Nat.Prime p → p % 3 = 2 → IsCubeSurjectiveMod p) ∧
  (∀ M₁ M₂ : ℕ, IsCubeSurjectiveMod M₁ → IsCubeSurjectiveMod M₂ →
    Nat.Coprime M₁ M₂ → IsCubeSurjectiveMod (M₁ * M₂)) ∧
  (∀ M N₁ : ℕ, IsCubeSurjectiveMod M →
    (∀ m : ℕ, N₁ ≤ m → M ∣ m → IsSumOfCubes 5 m) →
    ∀ N : ℕ, N₁ + (M - 1) ^ 3 ≤ N → IsSumOfCubes 6 N)

theorem waringSixCubesSparseFiveCubeMultiplesReduction_proved :
    WaringSixCubesSparseFiveCubeMultiplesReduction :=
  ⟨isCubeSurjectiveMod_six,
   fun _ hp hp3 => isCubeSurjectiveMod_prime_of_mod_three_eq_two hp hp3,
   fun _ _ h1 h2 hcop => isCubeSurjectiveMod_mul_of_coprime h1 h2 hcop,
   fun _ _ hM h5 => waring_six_cubes_of_five_cubes_on_multiples hM h5⟩

/-- **Paired-Cube Common-Divisor Collapse and Equal-Sum Two-Pair Quadratic Obstructions**:
1. No prime `N > m` (`m ≥ 2`) admits a three-pair six-cube decomposition `N = ∑_{j=0}^2 (aⱼ^3 + bⱼ^3)`
   whose pair sums `aⱼ + bⱼ` share common divisor `m`. In Siksek's Lemma 2.1 (`arXiv:1505.00647`,
   eq. (4)), `N = (2t)^3 + ∑ ((r + 1 + xⱼ)^3 + (r - xⱼ)^3)` has odd pair sums `2r + 1` (and
   `N ≡ 8 t^3 (mod 6r + 3)`), so dropping the `(2t)^3` shift forces `2r + 1` (indeed `6r + 3`) to
   divide `N`, excluding primes larger than that modulus; the parity case `m = 2` (excluding odd
   primes `N ≥ 3`) applies specifically to decompositions requiring even pair sums `2 ∣ (aⱼ + bⱼ)`.
2. No equal-sum two-pair decomposition `a₁ + b₁ = a₂ + b₂ = s` (`s ≠ 0`) of `N - a₃^3 - b₃^3` exists
   whenever `4 (N - a₃^3 - b₃^3) = s (2 s^2 + 3 Q)` carries a prime `q ≡ 3 (mod 4)` dividing `Q`
   to first power (`q ∣ Q` and `q^2 ∤ Q`). -/
@[open_question, search_keys "1505.00647" "Siksek seven cubes" "Bertault Ramare Zimmermann" "paired cubes obstruction"]
def SiksekAndEqualSumPairedSixCubeObstructions : Prop :=
  (∀ N m : ℕ, 2 ≤ m → Nat.Prime N → m < N →
    ¬ ∃ a₀ b₀ a₁ b₁ a₂ b₂ : ℕ,
        N = (a₀ ^ 3 + b₀ ^ 3) + (a₁ ^ 3 + b₁ ^ 3) + (a₂ ^ 3 + b₂ ^ 3) ∧
        m ∣ a₀ + b₀ ∧ m ∣ a₁ + b₁ ∧ m ∣ a₂ + b₂) ∧
  (∀ (N a₃ b₃ s Q : ℤ) (q : ℕ),
    Nat.Prime q → q % 4 = 3 → s ≠ 0 →
    4 * (N - a₃ ^ 3 - b₃ ^ 3) = s * (2 * s ^ 2 + 3 * Q) →
    (q : ℤ) ∣ Q → ¬ (((q : ℤ) ^ 2) ∣ Q) →
    ¬ ∃ a₁ b₁ a₂ b₂ : ℤ,
        a₁ + b₁ = s ∧ a₂ + b₂ = s ∧
        N = a₁ ^ 3 + b₁ ^ 3 + a₂ ^ 3 + b₂ ^ 3 + a₃ ^ 3 + b₃ ^ 3)

theorem siksekAndEqualSumPairedSixCubeObstructions_proved :
    SiksekAndEqualSumPairedSixCubeObstructions :=
  ⟨fun _ _ hm hp hgt => symmetric_paired_six_cube_prime_obstruction hm hp hgt,
   fun _ _ _ _ _ _ hq hq4 hs hres hd hnd =>
    two_pair_common_sum_quadratic_obstruction hq hq4 hs hres hd hnd⟩

/-- **Deshouillers–Hennecart–Landreau 24-Digit Six-Cube Ascent and Exact Ceiling Obstruction**:
From `DeshouillersPublishedTables`, every `N ∈ [1290741, 227062667137579367113368]` is a sum of at
most six positive cubes, while at `N_* = 227062667137579367113369 ≡ 1 (mod 9)` every nonnegative
single-cube shift `N_* - k^3` (`k : ℕ`) misses all nine residue-class five-cube windows
`[1290741, dhlFiveCubeUpper ((N_* - k^3) % 9)]`. -/
@[open_question, search_keys "Deshouillers Hennecart Landreau" "7373170279850" "227062667137579367113369" "Dickson ascent ceiling"]
def DeshouillersSeeded24DigitSixCubeAscentAndCeilingObstruction : Prop :=
  (DeshouillersPublishedTables →
    ∀ N : ℕ, 1290741 ≤ N → N ≤ 227062667137579367113368 → IsSumOfCubes 6 N) ∧
  (∀ k : ℕ,
    ¬ (k ^ 3 ≤ 227062667137579367113369 ∧
        1290741 ≤ 227062667137579367113369 - k ^ 3 ∧
        227062667137579367113369 - k ^ 3 ≤
          dhlFiveCubeUpper ((227062667137579367113369 - k ^ 3) % 9)))

theorem deshouillersSeeded24DigitSixCubeAscentAndCeilingObstruction_proved :
    DeshouillersSeeded24DigitSixCubeAscentAndCeilingObstruction :=
  ⟨deshouillers_seeded_six_cubes_to_227062667137579367113368,
   deshouillers_modular_ascent_ceiling_obstruction⟩

/-- **Wooley Circle-Method Exceptional-Set Pigeonhole Obstruction (`arXiv:1502.01944`)**:
Both at Wooley's world-record saving `τ = (2/7)(1/4 - 0.24871567)` and uniformly across all
`τ ≤ 1/14`, the 6-, 5-, and 4-cube exceptional-set exponents `3/7 - 2τ`, `5/7 - τ`, and `37/42 - τ`
remain strictly bounded above the 0-, 1-, and 2-cube pigeonhole shift thresholds `0`, `1/3`, and
`2/3`. -/
@[open_question, search_keys "1502.01944" "Wooley sums of three cubes" "six cubes exceptional set" "3/7 - 2 tau"]
def WooleyCircleMethodExceptionalSetPigeonholeObstruction : Prop :=
  ((2 / 5 : ℚ) < (3 / 7 : ℚ) - 2 * wooleySavingTau ∧
    (1 / 3 : ℚ) + (3 / 8 : ℚ) < (5 / 7 : ℚ) - wooleySavingTau ∧
    (2 / 3 : ℚ) + (1 / 5 : ℚ) < (37 / 42 : ℚ) - wooleySavingTau) ∧
  (∀ τ : ℚ, τ ≤ (1 / 14 : ℚ) →
    (2 / 7 : ℚ) ≤ (3 / 7 : ℚ) - 2 * τ ∧
    (1 / 3 : ℚ) + (13 / 42 : ℚ) ≤ (5 / 7 : ℚ) - τ ∧
    (2 / 3 : ℚ) + (1 / 7 : ℚ) ≤ (37 / 42 : ℚ) - τ)

theorem wooleyCircleMethodExceptionalSetPigeonholeObstruction_proved :
    WooleyCircleMethodExceptionalSetPigeonholeObstruction :=
  wooley_exceptional_set_counting_obstruction

end TruthMines.WaringPositiveCubes
