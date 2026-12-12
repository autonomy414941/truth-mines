import TruthMines.Frontier
import TruthMines.WaringAnisotropicLinnikWatson.LinnikWatsonMultiStageReduction

/-!
# Named Questions and Frontier for Anisotropic Mod-8 Escape and Linnik–Watson Multi-Stage Reductions

This module registers the third-stage frontier advances on Waring's problem for six positive cubes
(`G(3) ≤ 6`) and Jacobi's 1851 six-cubes conjecture:
1. **Unequal-weight (anisotropic) escape from Legendre's `Q ≡ 7 (mod 8)` obstruction** and
   `p`-adic Hensel relocation across `⟨1, 1, 2⟩`, `⟨1, 1, 3⟩`, and the `6 u`-compatible form
   `⟨1, 3, 5⟩` (`2^a · 3^b` simultaneous universality paired with `⟨1, 1, 1⟩`'s `5^c` universality);
2. **Linnik–Watson micro-prime scale escape** (`r < 6 p` with `r^3 < (p w)^3` for `w ≥ 6`,
   reversing the single-stage `(6 u - 1)^3 > 12 u^3` overflow), **modulo-9 obstruction on
   multiple-of-3 pair centers** (refuted by `(9 t + 1)^3 + 1 ≡ 2 (mod 9)`), and **varied-pair-center
   all-nine-residues divisor coverage** (`u = p * w` coprime to `3` along `z = s + 6 p k`) supplying
   explicit divisor witnesses across all nine residue classes modulo `9`.
-/

set_option autoImplicit false

namespace TruthMines.WaringAnisotropicLinnikWatson

/-! ## Open Frontier Question -/

/-- **Linnik–Watson Varied-Pair-Center Six-Cube Divisor Conjecture for `G(3) ≤ 6`**:
Does every sufficiently large positive integer `N` admit parameters `p, w, s, k, r : ℕ` with
pair center `u = p * w ≥ 1` coprime to `3` (`Nat.Coprime 3 (p * w)`), `r^3 + (s + 6 p k)^3 ≤ N`,
`2 p ∣ (N - r^3 - (s + 6 p k)^3)`, divisor witness `w ∣ ((N - r^3 - (s + 6 p k)^3) / (2 p))`,
`(r^3 + s^3 + 4 (p w)^3) % 3 = N % 3`, and `4 (p w)^3 ≤ N - r^3 - (s + 6 p k)^3 ≤ 10 (p w)^3`
such that `(N - r^3 - (s + 6 p k)^3 - 4 (p w)^3) / (6 p w)` is a sum of two squares? -/
@[open_question, search_keys "Waring's problem for cubes" "G(3) <= 6" "Linnik Watson varied pair centers" "divisor telescope" "all nine residues mod 9"]
def LinnikWatsonVariedCenterSixCubesDivisorConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ p w s k r v₁ v₂ : ℕ,
      1 ≤ p * w ∧
      Nat.Coprime 3 (p * w) ∧
      r ^ 3 + (s + 6 * p * k) ^ 3 ≤ N ∧
      2 * p ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      w ∣ (N - r ^ 3 - (s + 6 * p * k) ^ 3) / (2 * p) ∧
      (r ^ 3 + s ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3 ∧
      4 * (p * w) ^ 3 ≤ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      N - r ^ 3 - (s + 6 * p * k) ^ 3 ≤ 10 * (p * w) ^ 3 ∧
      v₁ ^ 2 + v₂ ^ 2 =
        (N - r ^ 3 - (s + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3) / (6 * p * w)

/-! ## Settled Questions -/

/-- **Mod-8 Escape vs. Depth-16 `2`-Adic Obstruction for `⟨1, 1, 2⟩`**:
Weighted three-pair decomposition with `(c₁, c₂, c₃) = (1, 1, 2)` induces `v₁^2 + v₂^2 + 2 v₃^2`,
which surjects onto all 8 residue classes modulo `8` (escaping `Q ≡ 7 (mod 8)`), yet fails on
`Q ≡ 14 (mod 16)`. -/
@[open_question, search_keys "Waring's problem for cubes" "anisotropic ternary quadratic form" "mod 8 escape" "mod 16 obstruction"]
def AnisotropicModEightEscapeAndDepthSixteenObstruction : Prop :=
  (∀ Q : ℕ, ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + 2 * v₃ ^ 2) % 8 = Q % 8) ∧
  (∀ Q : ℕ, Q % 16 = 14 → ¬ ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + v₂ ^ 2 + 2 * v₃ ^ 2 = Q)

theorem anisotropicModEightEscapeAndDepthSixteenObstruction_proved :
    AnisotropicModEightEscapeAndDepthSixteenObstruction :=
  ⟨mod_eight_surjective_one_one_two,
   fun _ hQ => not_one_one_two_mod_sixteen_eq_fourteen hQ⟩

/-- **Complete `2^k` Hensel Universality of `⟨1, 1, 3⟩` and `p = 3` Obstruction Relocation**:
Weighted three-pair decomposition with `(1, 1, 3)` is surjective modulo `2^k` for every `k : ℕ`
(eliminating the entire `2`-adic local obstruction), while Hilbert reciprocity relocates finite-place
anisotropy to `p = 3` (`Q ≡ 6 (mod 9)` unrepresented). -/
@[open_question, search_keys "Waring's problem for cubes" "2-adic Hensel lifting" "ternary quadratic form 1 1 3" "Hilbert reciprocity relocation"]
def CompleteTwoAdicSurjectivityAndModNineRelocation : Prop :=
  (∀ k Q : ℕ, ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) % 2 ^ k = Q % 2 ^ k) ∧
  (∀ Q : ℕ, Q % 9 = 6 → ¬ ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2 = Q)

theorem completeTwoAdicSurjectivityAndModNineRelocation_proved :
    CompleteTwoAdicSurjectivityAndModNineRelocation :=
  ⟨mod_two_pow_surjective_one_one_three,
   fun _ hQ => not_one_one_three_mod_nine_eq_six hQ⟩

/-- **`6 u`-Compatible Simultaneous `2^a · 3^b` Universality of `⟨1, 3, 5⟩` and `5^c` Complementarity**:
Because `1^3 + 3^3 + 5^3 = 153 = 3 × 51`, `⟨1, 3, 5⟩` acts directly on pure multiples of `6 u` in
`[306 u^3, 312 u^3]` with automatic positivity, is simultaneously surjective modulo `2^a * 3^b` for
all `a, b : ℕ`, relocates finite-place anisotropy to `p = 5` (`10, 15 mod 25`), and pairs with
`⟨1, 1, 1⟩`'s surjectivity modulo `5^c` for all `c : ℕ`. -/
@[open_question, search_keys "Waring's problem for cubes" "ternary quadratic form 1 3 5" "simultaneous 2-adic 3-adic universality" "mod 25 obstruction"]
def SimultaneousTwoThreeAdicUniversalityAndFiveAdicGenusCover : Prop :=
  (∀ u m : ℕ, 1 ≤ u → 306 * u ^ 3 ≤ m → m ≤ 312 * u ^ 3 → 6 * u ∣ m →
    (∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2 = (m - 306 * u ^ 3) / (6 * u)) →
    IsSumOfCubes 6 m) ∧
  (∀ a b Q : ℕ, ∃ v₁ v₂ v₃ : ℕ,
    (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % (2 ^ a * 3 ^ b) = Q % (2 ^ a * 3 ^ b)) ∧
  (∀ Q : ℕ, Q % 25 = 10 ∨ Q % 25 = 15 →
    ¬ ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2 = Q) ∧
  (∀ c Q : ℕ, ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) % 5 ^ c = Q % 5 ^ c)

theorem simultaneousTwoThreeAdicUniversalityAndFiveAdicGenusCover_proved :
    SimultaneousTwoThreeAdicUniversalityAndFiveAdicGenusCover :=
  ⟨fun _ _ hu hlo hhi hdvd hrep => six_cubes_of_one_three_five_band hu hlo hhi hdvd hrep,
   mod_two_pow_mul_three_pow_surjective_one_three_five,
   fun _ hQ => not_one_three_five_mod_twentyfive hQ,
   mod_five_pow_surjective_one_one_one⟩

/-- **Linnik–Watson Micro-Prime Scale Escape and Multi-Stage Divisor Telescopes**:
Combines Stage-1 micro-prime scale escape (`r < 6 p` with `r^3 < (p w)^3` for `w ≥ 6`, reversing
the single-stage `216 > 6` overflow), the mod-`2^a · 3^b`-free `⟨1, 3, 5⟩` seven-cube divisor
reduction, the non-weakening implication
`LinnikWatsonVariedCenterSixCubesDivisorConjecture → WaringSixCubesConjecture`, and the
unconditional two-stage Lagrange four-square ten-cube telescope on `[216 (p w)^3, 378 (p w)^3]`. -/
@[open_question, search_keys "Linnik 1943" "Watson 1951" "Siksek 2016" "micro-prime scale escape" "seven cube theorem"]
def LinnikWatsonMultiStageScaleEscapeAndDivisorTelescopes : Prop :=
  (∀ p w N : ℕ, Nat.Prime p → 3 < p → p % 3 = 2 → 6 ≤ w → (p * w) ^ 3 ≤ N →
    ∃ r < 6 * p, r ^ 3 < (p * w) ^ 3 ∧ 6 * p ∣ N - r ^ 3) ∧
  (∀ u z N : ℕ, 1 ≤ u → z ^ 3 ≤ N → 306 * u ^ 3 ≤ N - z ^ 3 → N - z ^ 3 ≤ 312 * u ^ 3 →
    6 * u ∣ N - z ^ 3 →
    (∃ v₁ v₂ v₃ : ℕ,
      v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2 = (N - z ^ 3 - 306 * u ^ 3) / (6 * u)) →
    IsSumOfCubes 7 N) ∧
  (LinnikWatsonVariedCenterSixCubesDivisorConjecture → WaringSixCubesConjecture) ∧
  (∀ p w k r N : ℕ, 1 ≤ p * w → 6 * p ∣ N - r ^ 3 → r ^ 3 + (6 * p * k) ^ 3 ≤ N →
    3 * w ∣ (N - r ^ 3 - (6 * p * k) ^ 3) / (6 * p) →
    216 * (p * w) ^ 3 ≤ N - r ^ 3 - (6 * p * k) ^ 3 →
    N - r ^ 3 - (6 * p * k) ^ 3 ≤ 378 * (p * w) ^ 3 →
    IsSumOfCubes 10 N)

theorem linnikWatsonMultiStageScaleEscapeAndDivisorTelescopes_proved :
    LinnikWatsonMultiStageScaleEscapeAndDivisorTelescopes :=
  ⟨fun _ _ _ hp hgt hp3 hw hN => linnik_watson_micro_prime_scale_escape hp hgt hp3 hw hN,
   fun _ _ _ hu hz hlo hhi hdvd hrep =>
     linnik_watson_one_three_five_seven_cubes hu hz hlo hhi hdvd hrep,
   fun ⟨N₀, hN₀⟩ => ⟨N₀, fun N hN => by
     rcases hN₀ N hN with ⟨p, w, s, k, r, v₁, v₂, hpw, hcop3, hrz, h2p, hw, hmod3, hlo, hhi, h2sq⟩
     exact linnik_watson_varied_center_six_cubes_two_squares
       hpw hcop3 hrz h2p hw hmod3 hlo hhi ⟨v₁, v₂, h2sq⟩⟩,
   fun _ _ _ _ _ hpw h6p hrz h3w hlo hhi =>
     linnik_watson_two_stage_unconditional_ten_cubes hpw h6p hrz h3w hlo hhi⟩

/-- **Mod-9 Multiple-of-3-Center Obstruction and Varied-Pair-Center All-Nine-Residues Coverage**:
1. Unshifted multiple-of-3 pair centers (`u = 3 p w`, `z = 6 p k`) force `N % 9 ∈ {0, 1, 8}` and
   fail on the infinite two-cube family `N_t = (9 t + 1)^3 + 1 ≡ 2 (mod 9)`.
2. Varying the pair center to `u = p * w` coprime to `3` along `z = s + 6 p k` covers **all nine
   residue classes modulo `9`**, supplying explicit micro-scale (`r^3 < (p w)^3`) and progression
   (`k < w`) divisor witnesses `w ∣ ((N - r^3 - (s + 6 p k)^3) / (2 p))` and
   `6 p w ∣ (N - r^3 - (s + 6 p k)^3 - 4 (p w)^3)` for every `N ≥ 221 (p w)^3`, plus arbitrarily
   large full six-cube divisor + size-band + two-square witnesses in every residue class `M < 9`
   modulo `9` (including all six previously untreated classes `{2, 3, 4, 5, 6, 7}`). -/
@[open_question, search_keys "Waring's problem for cubes" "mod 9 obstruction (9t+1)^3+1" "varied pair centers" "all nine residue classes divisor coverage"]
def VariedPairCenterAllNineResiduesCoverageAndModNineObstruction : Prop :=
  (∀ t : ℕ, IsSumOfCubes 2 ((9 * t + 1) ^ 3 + 1) ∧
    ((9 * t + 1) ^ 3 + 1) % 9 = 2 ∧
    ∀ p w k r : ℕ,
      ¬ (6 * p ∣ ((9 * t + 1) ^ 3 + 1) - r ^ 3 ∧
          r ^ 3 + (6 * p * k) ^ 3 ≤ (9 * t + 1) ^ 3 + 1 ∧
          3 * w ∣ (((9 * t + 1) ^ 3 + 1) - r ^ 3 - (6 * p * k) ^ 3) / (6 * p))) ∧
  (∀ p w N : ℕ, Nat.Prime p → 3 < p → p % 3 = 2 → 6 ≤ w → IsCubeSurjectiveMod w →
    Nat.Coprime (6 * p) w → 221 * (p * w) ^ 3 ≤ N → ∀ s < 3,
      ∃ r < 6 * p, ∃ k < w,
        r ^ 3 < (p * w) ^ 3 ∧
        Nat.Coprime 3 (p * w) ∧
        r ^ 3 + (s + 6 * p * k) ^ 3 + 4 * (p * w) ^ 3 ≤ N ∧
        2 * p ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
        w ∣ (N - r ^ 3 - (s + 6 * p * k) ^ 3) / (2 * p) ∧
        (r ^ 3 + s ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3 ∧
        6 * p * w ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3) ∧
  (∀ M < 9, ∀ B : ℕ,
    ∃ N p w s k r v₁ v₂ : ℕ,
      B < N ∧ N % 9 = M ∧
      p = 5 ∧ 6 ≤ w ∧ s < 3 ∧ r < 6 * p ∧ r ^ 3 < (p * w) ^ 3 ∧
      Nat.Coprime 3 (p * w) ∧
      r ^ 3 + (s + 6 * p * k) ^ 3 ≤ N ∧
      2 * p ∣ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      w ∣ (N - r ^ 3 - (s + 6 * p * k) ^ 3) / (2 * p) ∧
      (r ^ 3 + s ^ 3 + 4 * (p * w) ^ 3) % 3 = N % 3 ∧
      4 * (p * w) ^ 3 ≤ N - r ^ 3 - (s + 6 * p * k) ^ 3 ∧
      N - r ^ 3 - (s + 6 * p * k) ^ 3 ≤ 10 * (p * w) ^ 3 ∧
      v₁ ^ 2 + v₂ ^ 2 =
        (N - r ^ 3 - (s + 6 * p * k) ^ 3 - 4 * (p * w) ^ 3) / (6 * p * w) ∧
      IsSumOfCubes 6 N)

theorem variedPairCenterAllNineResiduesCoverageAndModNineObstruction_proved :
    VariedPairCenterAllNineResiduesCoverageAndModNineObstruction :=
  ⟨fun t => by
     rcases two_cube_family_mod_nine_eq_two_refutes_multiple_of_three_center t with
       ⟨h2, _, hm9, href⟩
     exact ⟨h2, hm9, href⟩,
   fun _ _ _ hp hgt hp3 hw hsurj hcop hN s hs =>
     varied_center_all_nine_residues_divisor_coverage hp hgt hp3 hw hsurj hcop hN s hs,
   varied_center_all_nine_classes_infinite_six_cube_witnesses⟩

end TruthMines.WaringAnisotropicLinnikWatson
