import TruthMines.Frontier
import TruthMines.TwinPrimeSieveAndParityBarriers.ClementCongruenceAndAdmissibleTuples
import TruthMines.TwinPrimeSieveAndParityBarriers.MaynardTaoSimplexBarriers
import TruthMines.TwinPrimeSieveAndParityBarriers.SelbergParityAndTraceBarriers

/-!
# Named Questions and Frontier for `TwinPrimeSieveAndParityBarriers`

Registers the three unconditional theorem suites proved in this package — Clement's congruence
equivalence and Euler–Sundaram hyperbolic sieve core with sharp minimal admissible tuple diameters
(`H(2) = 2`, `H(3) = 6`, `H(4) = 8`, `H(5) = 12`, and explicit narrow admissible `49`- and
`50`-tuples of diameters `240` and `246`), the Polymath8b universal Lebesgue simplex variational
ceiling `M_d(F) ≤ d * log d / (d - 1)` with exact dimensional phase-transition barriers at
`d = 4` (Elliott–Halberstam), `d = 50` (Bombieri–Vinogradov), and `d = 2972` (`3`-prime Bombieri–
Vinogradov), and the two-dimensional Selberg twin-parity and spectral-trace off-diagonal barriers —
alongside the open `TwinPrimeConjecture`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.TwinPrimeSieveAndParityBarriers

/-! ## Settled questions -/

/-- Exact arithmetic and admissible-tuple reductions for twin primes and bounded prime gaps:
Euler–Sundaram hyperbolic composite-grid equivalence, Clement's single-divisibility equivalence,
sharp minimal diameters `H(2) = 2`, `H(3) = 6`, `H(4) = 8`, `H(5) = 12`, and explicit narrow
admissible `49`- and `50`-tuples of diameters `240` and `246`. -/
@[open_question, search_keys "TwinPrimeConjecture" "AdmissibleTuples"]
def TwinPrimeClementAndAdmissibleTupleStructure : Prop :=
  (TwinPrimeConjecture ↔ {m : ℕ | 1 ≤ m ∧ ¬ InTwinCompositeGrid m}.Infinite) ∧
  (TwinPrimeConjecture ↔
    ∀ N : ℕ, ∃ n ≥ max N 2, n * (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n) ∧
  (∀ (H : Finset ℕ) (hne : H.Nonempty),
    IsAdmissibleTuple H →
      (H.card = 2 → 2 ≤ tupleDiameter H hne) ∧
      (H.card = 3 → 6 ≤ tupleDiameter H hne) ∧
      (H.card = 4 → 8 ≤ tupleDiameter H hne) ∧
      (H.card = 5 → 12 ≤ tupleDiameter H hne)) ∧
  (narrowAdmissible49.card = 49 ∧
    tupleDiameter narrowAdmissible49 narrowAdmissible49_nonempty = 240 ∧
    IsAdmissibleTuple narrowAdmissible49) ∧
  (narrowAdmissible50.card = 50 ∧
    tupleDiameter narrowAdmissible50 narrowAdmissible50_nonempty = 246 ∧
    IsAdmissibleTuple narrowAdmissible50)

theorem twinPrimeClementAndAdmissibleTupleStructure_proved :
    TwinPrimeClementAndAdmissibleTupleStructure :=
  ⟨twinPrimeConjecture_iff_hyperbolicGrid,
   twinPrimeConjecture_iff_clement_divisibility,
   fun _ hne hadm =>
     ⟨fun hc => admissible_two_tuple_diameter_ge_two hadm hc hne,
      fun hc => admissible_three_tuple_diameter_ge_six hadm hc hne,
      fun hc => admissible_four_tuple_diameter_ge_eight hadm hc hne,
      fun hc => admissible_five_tuple_diameter_ge_twelve hadm hc hne⟩,
   ⟨card_narrowAdmissible49, diameter_narrowAdmissible49, isAdmissibleTuple_narrowAdmissible49⟩,
   ⟨card_narrowAdmissible50, diameter_narrowAdmissible50, isAdmissibleTuple_narrowAdmissible50⟩⟩

/-- **Polymath8b Universal Simplex Variational Ceiling and Exact Dimensional Phase Transitions**:
for every `k ≥ 1` (`d = k + 1 ≥ 2`) and every continuous `F : (Fin (k + 1) → ℝ) → ℝ` with
`0 < I_{k+1}(F)`, `M_{k+1}(F) ≤ (k + 1) * log (k + 1) / k`, with exact phase transitions at
`d ≤ 4` (threshold `2`, Elliott–Halberstam), `d ≤ 50` (threshold `4`, Bombieri–Vinogradov,
covering `H(49) = 240` and `H(50) = 246`), and `d ≤ 2972` (threshold `8`, `3`-prime Bombieri–
Vinogradov). -/
@[open_question, search_keys "MaynardTaoSieve" "Polymath8bBarrier"]
def MaynardTaoSimplexPhaseTransitionBarriers : Prop :=
  (∀ (k : ℕ), 1 ≤ k → ∀ (F : (Fin (k + 1) → ℝ) → ℝ), Continuous F →
    0 < maynardTaoI (k + 1) F → maynardTaoRatio F ≤ polymath8bCeiling (k + 1)) ∧
  (∀ d : ℕ, 2 ≤ d → (polymath8bCeiling d < 2 ↔ d ≤ 4)) ∧
  (∀ d : ℕ, 2 ≤ d → (polymath8bCeiling d < 4 ↔ d ≤ 50)) ∧
  (∀ d : ℕ, 2 ≤ d → (polymath8bCeiling d < 8 ↔ d ≤ 2972))

theorem maynardTaoSimplexPhaseTransitionBarriers_proved :
    MaynardTaoSimplexPhaseTransitionBarriers :=
  ⟨fun _ hk _ hF hI => maynardTaoRatio_le_polymath8bCeiling hk hF hI,
   fun _ hd => polymath8bCeiling_lt_two_iff hd,
   fun _ hd => polymath8bCeiling_lt_four_iff hd,
   fun _ hd => polymath8bCeiling_lt_eight_iff hd⟩

/-- **Twin-Shift Selberg Parity Involution and Spectral-Trace Off-Diagonal Barriers**:
two-dimensional Selberg squared sieves cannot distinguish the uniform/twin-aligned divisor
distributions from a nonnegative parity-inverted distribution vanishing identically on the
twin-odd-parity sector, and diagonal spectral invariants are blind to shift-`2` correlations while
any assumed positive `shiftTwoCorrelation a X / X` limit on prime-supported weights circularly
implies `TwinPrimeConjecture`. -/
@[open_question, search_keys "SelbergParityBarrier" "TwinPrimeSpectralBarrier"]
def TwinShiftSelbergParityAndSpectralBarriers : Prop :=
  (∀ (n : ℕ) (ρ : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) → ℝ),
    (∀ q, ρ q ≠ 0 → 2 * (q.1.card + q.2.card) < 2 * (n + 1)) →
    (∑ p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)),
        twinParityMockWeight p.1 p.2 * (jointSieveEval ρ p.1 p.2) ^ 2) =
      ∑ p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)), (jointSieveEval ρ p.1 p.2) ^ 2) ∧
  (∀ (m : ℕ) (w : ℝ), 0 ≤ w →
    ∃ aPlus aZero : ℕ → ℝ,
      (∀ n, 0 ≤ aPlus n) ∧
      (∀ n, aZero n = aPlus (modFourBlockEquiv n)) ∧
      diagonalMass aZero (4 * m) = diagonalMass aPlus (4 * m) ∧
      diagonalEnergy aZero (4 * m) = diagonalEnergy aPlus (4 * m) ∧
      (m : ℝ) * w ^ 2 ≤ shiftTwoCorrelation aPlus (4 * m) ∧
      (∀ N : ℕ, shiftTwoCorrelation aZero N = 0)) ∧
  (∀ (a : ℕ → ℝ) (c : ℝ), (∀ n, a n ≠ 0 → n.Prime) → 0 < c →
    Filter.Tendsto (fun X : ℕ => shiftTwoCorrelation a X / (X : ℝ)) Filter.atTop (nhds c) →
    TwinPrimeConjecture)

theorem twinShiftSelbergParityAndSpectralBarriers_proved :
    TwinShiftSelbergParityAndSpectralBarriers :=
  ⟨fun n ρ hρ =>
    (selberg_squared_sieve_twin_parity_indistinguishability ρ (fun q hq => by
      have hlt := hρ q hq
      simp only [Fintype.card_fin]
      omega)).1,
   fun m _ hw => diagonal_spectrum_blind_to_twin_correlation m hw,
   fun _ _ hsupp hc htend => assumed_traceLimit_forces_twinPrimeConjecture hsupp hc htend⟩

/-! ## Open next question in the vein -/

/-- The Twin Prime Conjecture (`liminf (p_{n+1} - p_n) = 2`): infinitely many primes `p` satisfy
`(p + 2).Prime`. -/
@[open_question, search_keys "TwinPrimeConjecture" "BoundedGapsBetweenPrimes"]
def TwinPrimeInfinitudeConjecture : Prop :=
  TwinPrimeConjecture

end TruthMines.TwinPrimeSieveAndParityBarriers
