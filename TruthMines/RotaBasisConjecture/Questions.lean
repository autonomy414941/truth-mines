import TruthMines.Frontier
import TruthMines.RotaBasisConjecture.Defs
import TruthMines.RotaBasisConjecture.LatinSquaresAndHuangRotaOnn
import TruthMines.RotaBasisConjecture.GlynnPrimeMinusOneTheorem
import TruthMines.RotaBasisConjecture.IsotopyReductionAndRankFour

set_option autoImplicit false

namespace TruthMines.RotaBasisConjecture

/-!
# Named Frontier Questions and Settled Theorems on Rota's Basis Conjecture

Registers the machine-checked reductions, infinite-family resolutions, isotopy factorizations,
and method barriers proved in `TruthMines.RotaBasisConjecture`, together with the open frontier
formulations of Rota's Basis Conjecture and the Alon–Tarsi Conjecture.
-/

/-! ## Settled questions -/

/-- All-characteristic ranks `n ≤ 2` of Rota's Basis Conjecture (including `𝔽_2` where `AT(2) = 2`
vanishes modulo `2`) paired with the rank-3 greedy sequential rainbow-basis deadlock barrier
(Heinig, *arXiv:1312.5953*, 2014). -/
@[open_question, search_keys "Rota's basis conjecture" "online Rota's basis conjecture" "rainbow bases"]
def RotaLowRanksAndGreedyDeadlockBarrier : Prop :=
  RotaVectorSpaceConjecture ℚ 1 ∧
    RotaVectorSpaceConjecture ℚ 2 ∧
    RotaVectorSpaceConjecture (ZMod 2) 2 ∧
    ∃ A : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ,
      (∀ i : Fin 3, (A i).det ≠ 0) ∧
      (transversalMatrix A (fun _ => Equiv.refl (Fin 3)) 0).det ≠ 0 ∧
      (transversalMatrix A (fun _ => Equiv.refl (Fin 3)) 1).det ≠ 0 ∧
      (transversalMatrix A (fun _ => Equiv.refl (Fin 3)) 2).det = 0

theorem rotaLowRanksAndGreedyDeadlockBarrier_proved : RotaLowRanksAndGreedyDeadlockBarrier :=
  ⟨rotaVectorSpaceConjecture_one ℚ,
   rotaVectorSpaceConjecture_two ℚ,
   rotaVectorSpaceConjecture_two (ZMod 2),
   exists_greedy_sequential_deadlock_rank_three ℚ⟩

/-- Huang–Rota–Onn multilinear determinant identity, conditional reduction `AT(n) ≠ 0 ⟹ RBC(ℚ, n)`,
and the odd-dimension Alon–Tarsi parity vanishing barrier (`AT(n) = 0` for all odd `n ≥ 3`). -/
@[open_question, search_keys "Rota's basis conjecture" "Huang-Rota" "Onn" "Alon-Tarsi conjecture"]
def HuangRotaOnnDeterminantReductionAndOddBarrier : Prop :=
  (∀ (n : ℕ) (A : Fin n → Matrix (Fin n) (Fin n) ℚ),
    huangRotaOnnSum A = (alonTarsiNumber n : ℚ) * ∏ i : Fin n, (A i).det) ∧
  (∀ n : ℕ, alonTarsiNumber n ≠ 0 → RotaVectorSpaceConjecture ℚ n) ∧
  (∀ n : ℕ, 2 ≤ n → Odd n →
    alonTarsiNumber n = 0 ∧ evenLatinSquareCount n = oddLatinSquareCount n)

theorem huangRotaOnnDeterminantReductionAndOddBarrier_proved :
    HuangRotaOnnDeterminantReductionAndOddBarrier :=
  ⟨fun _ A => huang_rota_onn_determinant_identity A,
   fun n h => rotaVectorSpaceConjecture_of_alonTarsi_ne_zero ℚ n h,
   fun _ hn hodd => alonTarsiNumber_eq_zero_of_odd hn hodd⟩

/-- Janssen's (1995) universal Latin-square triality sign identity
`rowSign * colSign * symSign = (-1)^(n(n-1)/2)` and Huang–Rota row-sign duality. -/
@[open_question, search_keys "Janssen" "even and odd Latin squares" "Alon-Tarsi conjecture"]
def JanssenLatinTrialityAndRowSignDuality : Prop :=
  (∀ (n : ℕ) (τ : Fin n → Equiv.Perm (Fin n)) (hτ : IsLatinRowTuple τ),
    latinRowSign τ * latinColSign hτ * latinSymSign hτ = (-1 : ℤ) ^ (n * (n - 1) / 2)) ∧
  (∀ n : ℕ, alonTarsiNumber n = (-1 : ℤ) ^ (n * (n - 1) / 2) * alonTarsiRowNumber n)

theorem janssenLatinTrialityAndRowSignDuality_proved : JanssenLatinTrialityAndRowSignDuality :=
  ⟨fun _ _ hτ => janssen_latin_triality_sign hτ,
   alonTarsiNumber_eq_pow_mul_rowNumber⟩

/-- David Glynn's (2010) infinite-family theorem (*SIAM J. Discrete Math.* 24:394–399): for every
odd prime `p`, `alonTarsiNumber (p - 1) ≠ 0` and `RotaVectorSpaceConjecture ℚ (p - 1)` holds. -/
@[open_question, search_keys "Glynn" "dimension prime minus one" "Rota's basis conjecture" "Alon-Tarsi conjecture"]
def GlynnPrimeMinusOneAlonTarsiAndRotaTheorem : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p →
    alonTarsiNumber (p - 1) ≠ 0 ∧ RotaVectorSpaceConjecture ℚ (p - 1)

theorem glynnPrimeMinusOneAlonTarsiAndRotaTheorem_proved :
    GlynnPrimeMinusOneAlonTarsiAndRotaTheorem :=
  fun _ hp hodd =>
    ⟨(glynn_alonTarsi_prime_sub_one_ne_zero hp hodd).1,
     rotaVectorSpaceConjecture_prime_sub_one_charZero ℚ hp hodd⟩

/-- Even-order reduced isotopy factorization `AT(m + 1) = (m + 1)! * m! * AT_red(m + 1)`, exact
constants `AT(2) = 2` and `AT(4) = 576`, unconditional Rank-4 Rota's Basis Conjecture across
characteristics `∉ {2, 3}`, and odd-order reduced-vs-full isotopy breakdown at `n = 3`. -/
@[open_question, search_keys "Alon-Tarsi constants" "A065711" "Rota's basis conjecture" "576"]
def EvenIsotopyFactorizationAndRankFourRotaTheorem : Prop :=
  (∀ m : ℕ, Even (m + 1) →
    alonTarsiNumber (m + 1) =
      (((m + 1).factorial : ℕ) : ℤ) * ((m.factorial : ℕ) : ℤ) * reducedAlonTarsiNumber m) ∧
  alonTarsiNumber 2 = 2 ∧
  alonTarsiNumber 4 = 576 ∧
  RotaVectorSpaceConjecture ℚ 4 ∧
  (∀ (p : ℕ) [Fact (Nat.Prime p)], 5 ≤ p → RotaVectorSpaceConjecture (ZMod p) 4) ∧
  (reducedAlonTarsiNumber 2 = 1 ∧ alonTarsiNumber 3 = 0)

theorem evenIsotopyFactorizationAndRankFourRotaTheorem_proved :
    EvenIsotopyFactorizationAndRankFourRotaTheorem :=
  ⟨fun _ heven => alonTarsiNumber_eq_factorial_mul_reduced heven,
   alonTarsiNumber_two,
   alonTarsiNumber_four,
   rotaVectorSpaceConjecture_four_of_two_ne_zero_of_three_ne_zero ℚ
     (by norm_num) (by norm_num),
   by
     intro p _ hp5
     refine rotaVectorSpaceConjecture_four_of_two_ne_zero_of_three_ne_zero (ZMod p) ?_ ?_
     · intro h2
       have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
       have hle := Nat.le_of_dvd (by decide) hdvd
       omega
     · intro h3
       have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
       have hle := Nat.le_of_dvd (by decide) hdvd
       omega,
   ⟨odd_order_reduced_vs_full_alonTarsi_barrier_three.1,
    odd_order_reduced_vs_full_alonTarsi_barrier_three.2.1⟩⟩

/-! ## Open questions -/

/-- **Rota's Basis Conjecture for Vector Spaces over `ℚ` (Gian-Carlo Rota, 1989)**:
For every dimension `n : ℕ`, any `n` bases of `ℚ^n` can be rearranged into an `n × n` grid whose
rows are the given bases and whose columns are also `n` bases of `ℚ^n`. -/
@[open_question, search_keys "Rota's basis conjecture" "rainbow bases" "Huang-Rota"]
def RotaBasisConjectureOverRat : Prop :=
  ∀ n : ℕ, RotaVectorSpaceConjecture ℚ n

/-- **Rota's Basis Conjecture for General Symmetric-Exchange Matroids**:
Every rank-`n` symmetric-exchange matroid satisfies `RotaMatroidConjecture` (known for `n ≤ 3` and
paving matroids; open for general matroids of rank `n ≥ 4`). -/
@[open_question, search_keys "Rota's basis conjecture" "matroids" "Geelen-Humphries"]
def RotaMatroidBasisConjecture : Prop :=
  ∀ (n : ℕ) (M : SymmetricExchangeMatroid n ℕ), RotaMatroidConjecture M

/-- **Alon–Tarsi Even Latin Square Conjecture (Alon and Tarsi, 1992)**:
For every positive even integer `2k`, the number of even `(2k) × (2k)` Latin squares differs from
the number of odd `(2k) × (2k)` Latin squares (`alonTarsiNumber (2 * k) ≠ 0`). -/
@[open_question, search_keys "Alon-Tarsi conjecture" "even and odd Latin squares" "A065711"]
def AlonTarsiEvenLatinSquareConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → alonTarsiNumber (2 * k) ≠ 0

end TruthMines.RotaBasisConjecture
