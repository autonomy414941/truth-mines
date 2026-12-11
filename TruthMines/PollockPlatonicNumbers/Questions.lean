import TruthMines.Frontier
import TruthMines.PollockPlatonicNumbers.MultiFiberTelescopesAndGenusReductions

/-!
# Named Questions and Frontier for Pollock's Platonic Polyhedral Numbers Conjectures (1850)

Registers the two remaining 176-year-old open Platonic figurate conjectures of Sir Frederick
Pollock (*Abstracts of the Papers Communicated to the Royal Society of London* 5 (1850), 922–924)
together with their sharp asymptotic cutoff conjectures, pure-kernel refutations of Pollock's
original icosahedral (`13`) and dodecahedral (`21`) bounds, Platonic `h*`-vector geometric
decompositions and sharp lower-bound thresholds, Watson–Brady quadratic pair-descent theorems,
exact `3`-smooth single-shift surjectivity classifications for `T_n` and `O_n`, sharp minimum
weight `18` and all-prime local universality classifications for `4a`-compatible `7`-octahedral
three-fiber ansätze `(2, 7, 9)` and `(1, 2, 15)`, single-stage congruence-shift overflow vs.
two-stage micro-scale escapes, `T_0 = 0` boundary-collapse `5`-tetrahedral families, and pure-kernel
cutoff certifications across `0 ≤ N ≤ 600`.
-/

set_option autoImplicit false

namespace TruthMines.PollockPlatonicNumbers

/-! ## Open Frontier Questions -/

/-- **Pollock's Octahedral Numbers Conjecture (1850)**:
Every natural number `N` is a sum of at most `7` octahedral numbers `O_n = n(2n^2 + 1) / 3`. -/
@[open_question, search_keys "Pollock octahedral numbers conjecture" "sums of seven octahedral numbers" "OEIS A005900" "Zarathustra Brady 2016"]
def PollockOctahedralConjecture : Prop :=
  ∀ N : ℕ, IsSumOfOctahedral 7 N

/-- **Six-Octahedral Threshold Conjecture (`N > 309`)**:
`309` is the largest natural number not representable as a sum of at most `6` octahedral numbers. -/
@[open_question, search_keys "Pollock octahedral numbers conjecture" "sums of six octahedral numbers" "309 largest exception" "OEIS A000798"]
def PollockOctahedralSixSummandCutoffConjecture : Prop :=
  ¬ IsSumOfOctahedral 6 309 ∧ ∀ N : ℕ, 309 < N → IsSumOfOctahedral 6 N

/-- **Pollock's Tetrahedral Numbers Conjecture (1850)**:
Every natural number `N` is a sum of at most `5` tetrahedral numbers `T_n = n(n + 1)(n + 2) / 6`. -/
@[open_question, search_keys "Pollock tetrahedral numbers conjecture" "sums of five tetrahedral numbers" "OEIS A000292" "Watson 1952"]
def PollockTetrahedralConjecture : Prop :=
  ∀ N : ℕ, IsSumOfTetrahedral 5 N

/-- **Salzer–Levine Four-Tetrahedral Cutoff Conjecture (1958)**:
`343867` is the largest natural number not representable as a sum of at most `4` tetrahedral
numbers (OEIS A000797). -/
@[open_question, search_keys "Salzer Levine tetrahedral conjecture" "343867" "sums of four tetrahedral numbers" "OEIS A000797"]
def SalzerLevineFourTetrahedralCutoffConjecture : Prop :=
  ¬ IsSumOfTetrahedral 4 343867 ∧ ∀ N : ℕ, 343867 < N → IsSumOfTetrahedral 4 N

/-! ## Refuted Original 1850 Conjectures and Settled Frontier Advances -/

/-- **Pollock's Original Icosahedral Conjecture (`13` Summands, 1850)**:
Refuted in pure kernel at `N = 95`, which requires `15` icosahedral numbers. -/
@[open_question, search_keys "Pollock icosahedral numbers conjecture" "13 icosahedral numbers" "95 counterexample 15 icosahedral"]
def PollockOriginalIcosahedralConjecture : Prop :=
  ∀ N : ℕ, IsSumOfIcosahedral 13 N

theorem pollockOriginalIcosahedralConjecture_refuted :
    ¬ PollockOriginalIcosahedralConjecture := by
  intro h
  exact not_isSumOfIcosahedral_thirteen_ninetyFive (h 95)

/-- **Pollock's Original Dodecahedral Conjecture (`21` Summands, 1850)**:
Refuted in pure kernel at `N = 79`, which requires `22` dodecahedral numbers. -/
@[open_question, search_keys "Pollock dodecahedral numbers conjecture" "21 dodecahedral numbers" "79 counterexample 22 dodecahedral"]
def PollockOriginalDodecahedralConjecture : Prop :=
  ∀ N : ℕ, IsSumOfDodecahedral 21 N

theorem pollockOriginalDodecahedralConjecture_refuted :
    ¬ PollockOriginalDodecahedralConjecture := by
  intro h
  exact not_isSumOfDodecahedral_twentyOne_seventyNine (h 79)

/-- **Platonic `h*`-Vector Decompositions and Sharp Lower-Bound Thresholds**:
Unifies the tetrahedral `h*`-decompositions of octahedral (`1 + 2 + 1 = 4`), cubic (`1 + 4 + 1 = 6`),
icosahedral (`1 + 8 + 6 = 15`), and dodecahedral (`D_n = T_{3n - 2}`) figurate numbers, the
four-corner gluing identity `O_n + 4 T_{n - 1} = T_{2n - 1}`, and the sharp lower bounds
`g(T) ≥ 5` (at `17` and `27`), `g(O) ≥ 7` (at `17` and `309`), `g(I) ≥ 15` (at `95`), and
`g(D) ≥ 22` (at `79`). -/
@[open_question, search_keys "Pollock Platonic figurate numbers" "h-star vector tetrahedral decomposition" "309 seven octahedral numbers" "95 fifteen icosahedral 79 twenty-two dodecahedral"]
def PollockPlatonicDecompositionAndSharpLowerBounds : Prop :=
  (∀ n : ℕ, dodecahedralNumber n = tetrahedralNumber (3 * n - 2)) ∧
  (∀ n : ℕ, 1 ≤ n →
    octahedralNumber n + 4 * tetrahedralNumber (n - 1) = tetrahedralNumber (2 * n - 1)) ∧
  (∀ n : ℕ, 2 ≤ n →
    octahedralNumber n =
      tetrahedralNumber n + 2 * tetrahedralNumber (n - 1) + tetrahedralNumber (n - 2)) ∧
  (∀ n : ℕ, 2 ≤ n →
    icosahedralNumber n =
      tetrahedralNumber n + 8 * tetrahedralNumber (n - 1) + 6 * tetrahedralNumber (n - 2)) ∧
  (¬ IsSumOfTetrahedral 4 17 ∧ IsSumOfTetrahedral 5 17 ∧ ¬ IsSumOfTetrahedral 4 27) ∧
  (¬ IsSumOfOctahedral 6 17 ∧ IsSumOfOctahedral 7 17 ∧
    ¬ IsSumOfOctahedral 6 309 ∧ IsSumOfOctahedral 7 309) ∧
  (¬ IsSumOfIcosahedral 14 95 ∧ IsSumOfIcosahedral 15 95) ∧
  (¬ IsSumOfDodecahedral 21 79 ∧ IsSumOfDodecahedral 22 79)

theorem pollockPlatonicDecompositionAndSharpLowerBounds_proved :
    PollockPlatonicDecompositionAndSharpLowerBounds :=
  ⟨dodecahedralNumber_eq_tetrahedralNumber,
   fun _ hn => octahedralNumber_add_four_tetrahedral_eq hn,
   fun _ hn => octahedralNumber_eq_four_tetrahedral hn,
   fun _ hn => icosahedralNumber_eq_fifteen_tetrahedral hn,
   ⟨not_isSumOfTetrahedral_four_seventeen,
    isSumOfTetrahedral_five_seventeen,
    not_isSumOfTetrahedral_four_twentySeven⟩,
   ⟨not_isSumOfOctahedral_six_seventeen,
    isSumOfOctahedral_seven_seventeen,
    not_isSumOfOctahedral_six_threeHundredNine,
    isSumOfOctahedral_seven_threeHundredNine⟩,
   ⟨not_isSumOfIcosahedral_fourteen_ninetyFive,
    isSumOfIcosahedral_fifteen_ninetyFive⟩,
   ⟨not_isSumOfDodecahedral_twentyOne_seventyNine,
    isSumOfDodecahedral_twentyTwo_seventyNine⟩⟩

/-- **Watson–Brady Quadratic Pair Descent, Unconditional Eight-Summand Cubic Bands, and
Single-Fiber vs. Anisotropic Multi-Fiber Barriers**:
Combines the centered and twisted cubic equivalence reductions, unconditional `8`-tetrahedral and
`8`-octahedral cubic-band representations via `Nat.sum_four_squares`, single-fiber `5`-tetrahedral
obstructions at `3 (mod 4)` (even pairs) and `5, 8 (mod 9)` (odd triangular pairs), and the
single-fiber `7`-octahedral Legendre `7 (mod 8)` obstruction together with Brady's anisotropic
`(a, a, 2a)` mod-`8` escape and `(a, a, 3a)` mod-`16` escape. -/
@[open_question, search_keys "Watson 1952 eight tetrahedral numbers" "Brady 2016 seven octahedral numbers" "single-fiber quadratic obstruction" "anisotropic three-fiber mod 8 escape"]
def PollockQuadraticDescentAndSingleFiberBarriers : Prop :=
  (∀ s N : ℕ, IsSumOfTetrahedral s N ↔
    ∃ m : Fin s → ℕ, (∀ i : Fin s, 1 ≤ m i) ∧ 6 * N + ∑ i, m i = ∑ i, (m i) ^ 3) ∧
  (∀ s N : ℕ, IsSumOfOctahedral s N ↔
    ∃ x : Fin s → ℕ, 3 * N = 2 * (∑ i, (x i) ^ 3) + ∑ i, x i) ∧
  (∀ a K : ℕ, 1 ≤ a → 3 ∣ a ^ 2 - 1 →
    4 * ((a ^ 2 - 1) / 3) ≤ K → K ≤ 4 * ((a ^ 2 - 1) / 3) + a ^ 2 →
    IsSumOfTetrahedral 8 (a * K)) ∧
  (∀ a M : ℕ, M ≤ a ^ 2 → IsSumOfOctahedral 8 (8 * octahedralNumber a + 4 * a * M)) ∧
  (∀ M : ℕ, M % 4 = 3 → ¬ ∃ b₁ b₂ : ℕ, b₁ ^ 2 + b₂ ^ 2 = M) ∧
  (∀ M : ℕ, M % 9 = 5 ∨ M % 9 = 8 →
    ¬ ∃ b₁ b₂ : ℕ, triangularNumber b₁ + triangularNumber b₂ = M) ∧
  (∀ M : ℕ, M % 8 = 7 → ¬ ∃ b₁ b₂ b₃ : ℕ, b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = M) ∧
  (∀ a c b₁ b₂ b₃ : ℕ, b₁ ≤ a → b₂ ≤ a → b₃ ≤ 2 * a →
    IsSumOfOctahedral 7
      (octahedralNumber c + 4 * octahedralNumber a + 2 * octahedralNumber (2 * a) +
        4 * a * (b₁ ^ 2 + b₂ ^ 2 + 2 * b₃ ^ 2))) ∧
  (∀ Q : ℕ, ∃ b₁ b₂ b₃ : ℕ, (b₁ ^ 2 + b₂ ^ 2 + 2 * b₃ ^ 2) % 8 = Q % 8) ∧
  (∀ M : ℕ, M % 16 = 14 → ¬ ∃ b₁ b₂ b₃ : ℕ, b₁ ^ 2 + b₂ ^ 2 + 2 * b₃ ^ 2 = M) ∧
  (∀ Q : ℕ, ∃ b₁ b₂ b₃ : ℕ, (b₁ ^ 2 + b₂ ^ 2 + 3 * b₃ ^ 2) % 16 = Q % 16)

theorem pollockQuadraticDescentAndSingleFiberBarriers_proved :
    PollockQuadraticDescentAndSingleFiberBarriers :=
  ⟨isSumOfTetrahedral_iff_centered_cubes,
   isSumOfOctahedral_iff_twisted_cubes,
   fun _ _ ha ha3 hlo hhi => isSumOfTetrahedral_eight_of_cubic_band ha ha3 hlo hhi,
   fun _ _ hM => isSumOfOctahedral_eight_of_cubic_band hM,
   fun _ hM => not_two_squares_of_mod_four_eq_three hM,
   fun _ hM => not_two_triangular_of_mod_nine hM,
   fun _ hM => not_three_squares_of_mod_eight_eq_seven hM,
   fun _ _ _ _ _ hb₁ hb₂ hb₃ => isSumOfOctahedral_seven_of_anisotropic_one_one_two hb₁ hb₂ hb₃,
   anisotropic_one_one_two_mod_eight_surjective,
   fun _ hM => not_anisotropic_one_one_two_mod_sixteen_eq_fourteen hM,
   anisotropic_one_one_three_mod_sixteen_surjective⟩

/-- **Exact `3`-Smooth Single-Shift Classification, Sharp Weight-`18` Lower Bound, and All-Prime
Genus-Pair Universality for Seven Octahedral Numbers**:
Proves that single-shift congruence maps `z ↦ T_z mod M` and `z ↦ O_z mod M` (`M ≥ 1`) are
surjective if and only if `M` is `3`-smooth (failing at every prime `p ≥ 5` by explicit off-diagonal
Cauchy–Davenport chord collisions), establishes `6 ∣ (c₁ + c₂ + c₃)` as the exact `4a`-divisibility
criterion for three-fiber `7`-octahedral base offsets, proves the sharp weight-`18` lower bound
(`c₁ + c₂ + c₃ < 18` fails modulo `16` across all positive `4a`-compatible triples), and classifies
all-prime-power local universality at the sharp threshold `18`: `(2, 7, 9)` (with `8×` automatic
nonnegativity `M ≤ 8 a^2`) surjects modulo `p^k` for all `k` iff `p ≠ 7`, while `(1, 2, 15)`
surjects modulo `p^k` for all `k` iff `p ≠ 5`. -/
@[open_question, search_keys "Pollock three-smooth single-shift surjectivity" "sharp weight 18 seven octahedral ternary quadratic" "genus pair 2 7 9 and 1 2 15 all-prime universality" "Cauchy-Davenport octahedral prime non-surjectivity"]
def PollockThreeSmoothSingleShiftAndWeightEighteenGenusClassification : Prop :=
  (∀ M : ℕ, 1 ≤ M →
    (IsSeqSurjectiveMod tetrahedralNumber M ↔
      ∀ p : ℕ, p.Prime → p ∣ M → p = 2 ∨ p = 3)) ∧
  (∀ M : ℕ, 1 ≤ M →
    (IsSeqSurjectiveMod octahedralNumber M ↔
      ∀ p : ℕ, p.Prime → p ∣ M → p = 2 ∨ p = 3)) ∧
  (∀ c₁ c₂ c₃ : ℕ,
    (∀ a : ℕ, 4 * a ∣
      2 * (octahedralNumber (c₁ * a) + octahedralNumber (c₂ * a) + octahedralNumber (c₃ * a))) ↔
      6 ∣ (c₁ + c₂ + c₃)) ∧
  (∀ c₁ c₂ c₃ : ℕ, 1 ≤ c₁ → 1 ≤ c₂ → 1 ≤ c₃ →
    6 ∣ (c₁ + c₂ + c₃) → c₁ + c₂ + c₃ < 18 →
    ¬ IsTernaryDiagSurjectiveMod c₁ c₂ c₃ 16) ∧
  (∀ a c M b₁ b₂ b₃ : ℕ, M ≤ 8 * a ^ 2 →
    2 * b₁ ^ 2 + 7 * b₂ ^ 2 + 9 * b₃ ^ 2 = M →
    IsSumOfOctahedral 7 (octahedralNumber c + 4 * a * (360 * a ^ 2 + 3 + M))) ∧
  (∀ p : ℕ, p.Prime →
    ((∀ k : ℕ, IsTernaryDiagSurjectiveMod 2 7 9 (p ^ k)) ↔ p ≠ 7)) ∧
  (∀ p : ℕ, p.Prime →
    ((∀ k : ℕ, IsTernaryDiagSurjectiveMod 1 2 15 (p ^ k)) ↔ p ≠ 5))

theorem pollockThreeSmoothSingleShiftAndWeightEighteenGenusClassification_proved :
    PollockThreeSmoothSingleShiftAndWeightEighteenGenusClassification :=
  ⟨fun _ hM => isSeqSurjectiveMod_tetrahedral_iff_three_smooth hM,
   fun _ hM => isSeqSurjectiveMod_octahedral_iff_three_smooth hM,
   four_mul_dvd_two_octahedral_triple_iff_six_dvd_sum,
   fun _ _ _ hc₁ hc₂ hc₃ h6 hlt =>
     no_four_a_compatible_mod_sixteen_universal_lt_eighteen hc₁ hc₂ hc₃ h6 hlt,
   fun _ _ _ _ _ _ hM hb =>
     isSumOfOctahedral_seven_of_weight_eighteen_two_seven_nine hM hb,
   fun _ hp => isTernaryDiagSurjectiveMod_two_seven_nine_prime_pow_iff hp,
   fun _ hp => isTernaryDiagSurjectiveMod_one_two_fifteen_prime_pow_iff hp⟩

/-- **Single-Stage Congruence-Shift Overflow, Two-Stage Micro-Scale Escape, `T_0 = 0` Boundary
Collapse, and Pure-Kernel `N ≤ 600` Cutoff Classifications**:
Proves Archimedean overflow `8 O_a + 4 a^3 + 7 ≤ O_{4a - 1}` for single-stage modulo-`4a` shifts,
establishes the two-stage `(r = N % 4, O_r ≤ 19; 4 ∣ O_{4k})` micro-scale congruence split, derives
infinite `5`-tetrahedral families by collapsing one or two `T(comp(a, a)) = T_0 = 0` companions in
the `6`-tetrahedral odd-fiber factorization, and certifies `IsSumOfTetrahedral 5 N`,
`IsSumOfOctahedral 7 N`, and `IsSumOfOctahedral 6 N ↔ N ∉ sixOctahedralExceptions` across all
`0 ≤ N ≤ 600` in pure kernel without `native_decide`. -/
@[open_question, search_keys "Pollock octahedral six-summand exceptions 309" "Pollock 600 pure-kernel certification" "single-stage congruence shift overflow" "tetrahedral odd-fiber boundary collapse"]
def PollockShiftOverflowBoundaryCollapseAndSixHundredCutoffs : Prop :=
  (∀ a : ℕ, 1 ≤ a → 8 * octahedralNumber a + 4 * a ^ 3 + 7 ≤ octahedralNumber (4 * a - 1)) ∧
  (∀ N k : ℕ,
    octahedralNumber (N % 4) % 4 = N % 4 ∧
      octahedralNumber (N % 4) ≤ 19 ∧
      4 ∣ octahedralNumber (4 * k)) ∧
  (∀ a b₁ b₂ : ℕ, b₁ ≤ a → b₂ ≤ a →
    IsSumOfTetrahedral 5
      ((2 * a + 1) * (a * (a + 1) + triangularNumber b₁ + triangularNumber b₂))) ∧
  (∀ z a b : ℕ, b ≤ a →
    IsSumOfTetrahedral 5
      (tetrahedralNumber z + (2 * a + 1) * (3 * triangularNumber a + triangularNumber b))) ∧
  (∀ N : ℕ, N ≤ 600 → IsSumOfTetrahedral 5 N ∧ IsSumOfOctahedral 7 N) ∧
  (∀ N : ℕ, N ≤ 600 → (IsSumOfOctahedral 6 N ↔ N ∉ sixOctahedralExceptions))

theorem pollockShiftOverflowBoundaryCollapseAndSixHundredCutoffs_proved :
    PollockShiftOverflowBoundaryCollapseAndSixHundredCutoffs :=
  ⟨fun _ ha => single_stage_octahedral_shift_overflow ha,
   two_stage_octahedral_micro_escape,
   fun _ _ _ hb₁ hb₂ => isSumOfTetrahedral_five_of_odd_fiber_collapse hb₁ hb₂,
   fun z _ _ hb => isSumOfTetrahedral_five_of_shifted_double_collapse z hb,
   fun _ hN => ⟨isSumOfTetrahedral_five_of_le_sixHundred hN,
                isSumOfOctahedral_seven_of_le_sixHundred hN⟩,
   fun _ hN => isSumOfOctahedral_six_iff_not_mem_exceptions_of_le_sixHundred hN⟩

end TruthMines.PollockPlatonicNumbers
