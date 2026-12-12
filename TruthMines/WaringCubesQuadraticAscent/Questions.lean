import TruthMines.Frontier
import TruthMines.WaringCubesQuadraticAscent.ModuloMQuadraticReduction

/-!
# Named Questions and Frontier for Higher-Order Dickson Ascent and Modulo-`M` Quadratic Reductions

This module registers the second-stage frontier advances on Waring's problem for six positive cubes
(`G(3) ≤ 6`) and Jacobi's 1851 six-cubes conjecture:

## Open Frontier Question
* `WaringSixCubesModuloSixUQuadraticTargetQuestion` (**open**): does every sufficiently large
  positive integer `N` admit a half-sum scale `u ≥ 1` and two cubes `z₁, z₂` placing
  `N - z₁^3 - z₂^3 ∈ [4 u^3, 10 u^3]` with `6 u ∣ (N - z₁^3 - z₂^3 - 4 u^3)` and reduced quotient
  `(N - z₁^3 - z₂^3 - 4 u^3) / (6 u)` a sum of two squares (which by
  `six_cubes_of_mod_six_u_two_squares_band` unconditionally implies `WaringSixCubesConjecture`,
  `G(3) ≤ 6`)?

## Settled Higher-Order Ascent, Quadratic Reductions, and Obstructions
* `DeshouillersExactNineClass24DigitSixCubeCeilings` (**proved**): determines to the exact integer
  the maximal 24-digit six-cube ascent ceiling `dhlExactSixCubeClassTop M` in **all nine residue
  classes `M ∈ {0, …, 8}` modulo `9`** from Deshouillers–Hennecart–Landreau's published tables
  (including step-2 leapfrog breakthroughs to `296872326959162779487174` on `M = 5` and
  `296876786084781109297819` on `M = 7`, and `{5, 6, 7}`-triad ascent to `839681745203017208417136`
  on `M = 6`), together with matching universal `∀ k : ℕ` single-cube shift failure at
  `dhlExactSixCubeClassTop M + 9` in every residue class.
* `TwoCubePairedQuadraticStaircaseAndExponentDominance` (**proved**): two-cube paired
  `(u + v)^3 + (u - v)^3 = 2 u^3 + 6 u v^2` quadratic-staircase `s → s + 2` ascent theorem and
  exact cascaded-vs-paired exponent dominance `(3/2)^2 - 2 = 1/4 > 0`.
* `ModuloSixUTernaryAndBinaryQuadraticCubeReductions` (**proved**): weighted ternary diagonal
  quadratic six-cube reduction, automatic-positivity three-squares `[6 u^3, 12 u^3]` and
  two-squares `[4 u^3, 10 u^3]` six-cube reductions, Euclid–Dirichlet infinitude of arbitrarily
  large cube-surjective moduli `M = 6 p` (`p ≡ 2 (mod 3)`), and universal modular partner
  solvability modulo `6 u`.
* `UnconditionalLagrangeFourSquareModuloSixUEightCubeBand` (**proved**): every integer
  `m ∈ [8 u^3, 14 u^3]` (`u ≥ 1`) with `6 u ∣ (m - 8 u^3)` is unconditionally a sum of eight
  nonnegative cubes via Lagrange's four-square theorem.
* `ModuloSixUQuadraticModEightAndScaleObstructions` (**proved**): Legendre mod-8 obstruction on
  equal-half-sum three-pair decompositions (`Q ≡ 7 (mod 8)`) and single-cube least-residue
  scale-ratio overflow `(6 u - 1)^3 > 12 u^3` (`u ≥ 1`) and `(6 u - 1)^3 > 14 u^3` (`u ≥ 2`).
-/

set_option autoImplicit false

namespace TruthMines.WaringCubesQuadraticAscent

/-! ## Open Frontier Question -/

/-- **Modulo-`6u` Dyadic Sum-of-Two-Squares Target Conjecture for `G(3) ≤ 6`**:
Does every sufficiently large integer `N` admit `u ≥ 1` and `z₁, z₂ : ℕ` such that
`z₁^3 + z₂^3 ≤ N`, `4 u^3 ≤ N - (z₁^3 + z₂^3) ≤ 10 u^3`, `6 u ∣ (N - (z₁^3 + z₂^3) - 4 u^3)`,
and `(N - (z₁^3 + z₂^3) - 4 u^3) / (6 u)` is a sum of two squares? -/
@[open_question, search_keys "Waring's problem for cubes" "G(3) <= 6" "modulo 6u quadratic reduction" "sum of two squares" "paired cubes"]
def WaringSixCubesModuloSixUQuadraticTargetQuestion : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ u z₁ z₂ v₁ v₂ : ℕ,
      1 ≤ u ∧ z₁ ^ 3 + z₂ ^ 3 ≤ N ∧
      4 * u ^ 3 ≤ N - (z₁ ^ 3 + z₂ ^ 3) ∧
      N - (z₁ ^ 3 + z₂ ^ 3) ≤ 10 * u ^ 3 ∧
      6 * u ∣ N - (z₁ ^ 3 + z₂ ^ 3) - 4 * u ^ 3 ∧
      v₁ ^ 2 + v₂ ^ 2 = (N - (z₁ ^ 3 + z₂ ^ 3) - 4 * u ^ 3) / (6 * u)

/-! ## Settled Questions -/

/-- **Complete Exact 9-Class 24-Digit Six-Cube Ascent Ceilings and Universal First-Miss Sharpness**:
Covers `[1290741, dhlExactSixCubeClassTop (N % 9)]` in six cubes across all nine residue classes
modulo `9` from `DeshouillersPublishedTables` (via step-2 leapfrog on `M = 5, 7, 8` and `{5, 6, 7}`
triad ascent to `839681745203017208417136` on `M = 6`), while `dhlExactSixCubeClassTop M + 9` fails
for every `k : ℕ` in every residue class `M < 9`. -/
@[open_question, search_keys "Deshouillers Hennecart Landreau" "839681745203017208417136" "296876786084781109297819" "step-2 leapfrog Dickson ascent"]
def DeshouillersExactNineClass24DigitSixCubeCeilings : Prop :=
  (DeshouillersPublishedTables →
    ∀ N : ℕ, 1290741 ≤ N → N ≤ dhlExactSixCubeClassTop (N % 9) → IsSumOfCubes 6 N) ∧
  (∀ M < 9, ∀ k : ℕ,
    ¬ (k ^ 3 ≤ dhlExactSixCubeClassTop M + 9 ∧
        1290741 ≤ (dhlExactSixCubeClassTop M + 9) - k ^ 3 ∧
        (dhlExactSixCubeClassTop M + 9) - k ^ 3 ≤
          dhlFiveCubeUpper (((dhlExactSixCubeClassTop M + 9) - k ^ 3) % 9)))

theorem deshouillersExactNineClass24DigitSixCubeCeilings_proved :
    DeshouillersExactNineClass24DigitSixCubeCeilings :=
  ⟨deshouillers_exact_nine_class_six_cubes,
   fun M hM k => deshouillers_exact_nine_class_first_miss_obstruction M hM k⟩

/-- **Two-Cube Paired Quadratic-Staircase Ascent and Cascaded Exponent Dominance**:
Formalizes `s → s + 2` paired quadratic-staircase ascent along `(u + v)^3 + (u - v)^3 = 2 u^3 + 6 u v^2`
and the `9/4 > 2` exponent margin of two-stage cascaded Dickson ascent. -/
@[open_question, search_keys "Waring's problem for cubes" "Dickson ascent" "paired cubes staircase" "exponent 9/4 vs 2"]
def TwoCubePairedQuadraticStaircaseAndExponentDominance : Prop :=
  (∀ (s A B u₀ U : ℕ) (V : ℕ → ℕ),
    u₀ ≤ U →
    (∀ u : ℕ, u₀ ≤ u → u ≤ U → V u ≤ u) →
    (∀ n : ℕ, A ≤ n → n ≤ B → IsSumOfCubes s n) →
    (∀ u : ℕ, u₀ ≤ u → u ≤ U → ∀ v < V u, A + 6 * u * (2 * v + 1) ≤ B + 1) →
    (∀ u : ℕ, u₀ ≤ u → u < U →
      A + 2 * (u + 1) ^ 3 ≤ B + 2 * u ^ 3 + 6 * u * (V u) ^ 2 + 1) →
    ∀ N : ℕ, A + 2 * u₀ ^ 3 ≤ N → N ≤ B + 2 * U ^ 3 + 6 * U * (V U) ^ 2 →
      IsSumOfCubes (s + 2) N) ∧
  (((3 / 2 : ℚ) ^ 2 - (2 : ℚ) = (1 / 4 : ℚ)) ∧ (2 : ℚ) < (3 / 2 : ℚ) ^ 2)

theorem twoCubePairedQuadraticStaircaseAndExponentDominance_proved :
    TwoCubePairedQuadraticStaircaseAndExponentDominance :=
  ⟨fun _ _ _ _ _ V hu₀ hVu hbase hrow hjoin =>
    dickson_two_cube_paired_staircase_ascent hu₀ V hVu hbase hrow hjoin,
   cascaded_dickson_exponent_gt_paired⟩

/-- **Modulo-`6u` Ternary and Binary Quadratic-Form Six-Cube Reductions**:
Combines automatic-positivity `[6 u^3, 12 u^3]` three-squares and `[4 u^3, 10 u^3]` two-squares
six-cube reductions, the implication `WaringSixCubesModuloSixUQuadraticTargetQuestion → WaringSixCubesConjecture`,
and the infinitude of arbitrarily large cube-surjective moduli `M = 6 p` (`p ≡ 2 (mod 3)`). -/
@[open_question, search_keys "Waring's problem for cubes" "Watson seven cubes" "modulo 6u quadratic reduction" "cube-surjective modulus"]
def ModuloSixUTernaryAndBinaryQuadraticCubeReductions : Prop :=
  (WaringSixCubesModuloSixUQuadraticTargetQuestion → WaringSixCubesConjecture) ∧
  (∀ u m : ℕ, 1 ≤ u → 6 * u ^ 3 ≤ m → m ≤ 12 * u ^ 3 → 6 * u ∣ m - 6 * u ^ 3 →
    (∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = (m - 6 * u ^ 3) / (6 * u)) →
    IsSumOfCubes 6 m) ∧
  (∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p ∧ p % 3 = 2 ∧ Nat.Coprime 6 p ∧
    IsCubeSurjectiveMod (6 * p)) ∧
  (∀ u N z₂ : ℕ, Nat.Coprime 6 u → IsCubeSurjectiveMod u →
    ∃ r < 6 * u, (r ^ 3 + z₂ ^ 3 + 4 * u ^ 3) % (6 * u) = N % (6 * u))

theorem moduloSixUTernaryAndBinaryQuadraticCubeReductions_proved :
    ModuloSixUTernaryAndBinaryQuadraticCubeReductions :=
  ⟨fun ⟨N₀, hN₀⟩ => ⟨N₀, fun N hN => by
      rcases hN₀ N hN with ⟨u, z₁, z₂, v₁, v₂, hu, hz, hlo, hhi, hdvd, h2sq⟩
      exact six_cubes_of_mod_six_u_two_squares_band hu hz hlo hhi hdvd ⟨v₁, v₂, h2sq⟩⟩,
   fun _ _ hu hlo hhi hdvd h3sq => six_cubes_of_mod_six_u_three_squares_band hu hlo hhi hdvd h3sq,
   exists_cubeSurjectiveMod_six_mul_prime_gt,
   fun _ N z₂ hcop hu => exists_mod_six_u_cube_partner hcop hu N z₂⟩

/-- **Unconditional Lagrange Four-Square Modulo-`6u` Eight-Cube Dyadic Band Theorem**:
Every integer `m ∈ [8 u^3, 14 u^3]` (`u ≥ 1`) with `6 u ∣ (m - 8 u^3)` is unconditionally a sum of
eight nonnegative cubes. -/
@[open_question, search_keys "Waring's problem for cubes" "Lagrange four-square theorem" "eight positive cubes" "dyadic band"]
def UnconditionalLagrangeFourSquareModuloSixUEightCubeBand : Prop :=
  ∀ u m : ℕ, 1 ≤ u → 8 * u ^ 3 ≤ m → m ≤ 14 * u ^ 3 → 6 * u ∣ m - 8 * u ^ 3 →
    IsSumOfCubes 8 m

theorem unconditionalLagrangeFourSquareModuloSixUEightCubeBand_proved :
    UnconditionalLagrangeFourSquareModuloSixUEightCubeBand :=
  fun _ _ hu hlo hhi hdvd => eight_cubes_of_mod_six_u_dyadic_band hu hlo hhi hdvd

/-- **Modulo-`6u` Legendre Mod-8 and Single-Cube Scale-Ratio Obstructions**:
Equal-half-sum three-pair decompositions `6 u^3 + 6 u Q` fail whenever `Q ≡ 7 (mod 8)`, and the
worst-case least residue `r = 6 u - 1` modulo `6 u` overflows `12 u^3` for all `u ≥ 1` and `14 u^3`
for all `u ≥ 2`. -/
@[open_question, search_keys "Waring's problem for cubes" "Watson 1951" "three squares mod 8 obstruction" "scale overflow 216"]
def ModuloSixUQuadraticModEightAndScaleObstructions : Prop :=
  (∀ u Q : ℕ, 1 ≤ u → Q % 8 = 7 →
    ¬ ∃ v₁ v₂ v₃ : ℕ,
        v₁ ≤ u ∧ v₂ ≤ u ∧ v₃ ≤ u ∧
        ((u + v₁) ^ 3 + (u - v₁) ^ 3) +
          ((u + v₂) ^ 3 + (u - v₂) ^ 3) +
          ((u + v₃) ^ 3 + (u - v₃) ^ 3) = 6 * u ^ 3 + 6 * u * Q) ∧
  (∀ u : ℕ, 1 ≤ u → 12 * u ^ 3 < (6 * u - 1) ^ 3 ∧ (2 ≤ u → 14 * u ^ 3 < (6 * u - 1) ^ 3))

theorem moduloSixUQuadraticModEightAndScaleObstructions_proved :
    ModuloSixUQuadraticModEightAndScaleObstructions :=
  ⟨fun _ _ hu hQ => equal_half_sum_three_pair_mod_eight_obstruction hu hQ,
   fun _ hu => single_cube_mod_six_u_scale_obstruction hu⟩

/-- **Deshouillers–Hennecart–Landreau Table 1 (`396953532`) Contiguous Six-Cube Extensions**:
Incorporating DHL Table 1's exact `0 (mod 9)` four-cube threshold `396953541` (`396953532` being the
last `0 (mod 9)` four-cube exception through `4.5 × 10^11`):
1. The two-shift bridge `61007314^3 + 223509^3` covers every `N ≡ 1 (mod 9)` in
   `[227062667137579367113369, 227062667138028967536373]` and combines with the other eight classes
   to give contiguous six-cube coverage on **`[1290741, 227062667138028967536381]`**.
2. Lifting `U₀` to `450000000000 + 223509^3 = 11166126640061229` via the same Table 1 bound pushes
   contiguous six-cube coverage a further `4.5668 × 10^15` integers to
   **`[1290741, 227067233930272948346918]`**. -/
@[open_question, search_keys "Deshouillers Hennecart Landreau Table 1" "396953532" "227062667138028967536381" "227067233930272948346918"]
def DeshouillersTable1ContiguousSixCubeExtension : Prop :=
  (DeshouillersTable1ZeroMod9 →
    ∀ N : ℕ, 227062667137579367113369 ≤ N → N ≤ 227062667138028967536373 →
      N % 9 = 1 → IsSumOfCubes 6 N) ∧
  (DeshouillersPublishedTables → DeshouillersTable1ZeroMod9 →
    ∀ N : ℕ, 1290741 ≤ N → N ≤ 227062667138028967536381 → IsSumOfCubes 6 N) ∧
  (DeshouillersPublishedTables → DeshouillersTable1ZeroMod9 →
    ∀ N : ℕ, 1290741 ≤ N → N ≤ 227067233930272948346918 → IsSumOfCubes 6 N)

theorem deshouillersTable1ContiguousSixCubeExtension_proved :
    DeshouillersTable1ContiguousSixCubeExtension :=
  ⟨deshouillers_table1_two_shift_class_one_bridge,
   deshouillers_table1_contiguous_six_cubes_to_227062667138028967536381,
   deshouillers_table1_upgraded_contiguous_to_227067233930272948346918⟩

end TruthMines.WaringCubesQuadraticAscent
