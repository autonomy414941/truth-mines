import Mathlib.Data.Nat.Fib.Basic
import TruthMines.SingmasterConjecture.DefsAndColumnDecomposition

/-!
# Lind–Singmaster Fibonacci Collisions, Sharpness of the MRSTT Interior Bound, and Falling-Factorial Families

Establishes two infinite families of binomial and falling-factorial collisions in pure-kernel
Lean 4 and proves the unconditional sharpness of the interior multiplicity ceiling `4` of
Matomäki, Radziwiłł, Shao, Tao, and Teräväinen (`arXiv:2106.03335`, Theorem 1.3):

1. **Lind (1968) – Singmaster (1975) Fibonacci–Lucas Infinite Multiplicity-Six Family**:
   For every `i ≥ 1`, `n_i = F_{2i+2} F_{2i+3}` and `k_i = F_{2i} F_{2i+3}` satisfy
   `C(n_i, k_i) = C(n_i - 1, k_i + 1)`, yielding six pairwise distinct Pascal representations of
   `t_i = C(n_i, k_i)` (`t_1 = 3003`, `t_2 = C(104, 39)`, ...).
2. **Unconditional Sharpness of MRSTT's Interior Four-Solution Bound**:
   Every index `i ≥ 1` places all four non-edge representations of `t_i` inside the linear interior
   `[n / 3, 2 n / 3]`, proving that for every threshold `T` and every sublinear boundary profile
   `W` satisfying `3 * W n ≤ n` for large `n`, there exist `t ≥ T` with
   `4 ≤ (interiorRegionSolutionSet W t).card` and `6 ≤ pascalMultiplicity t`.
3. **MRSTT Two-Parameter Falling-Factorial Collision Family (`arXiv:2106.03335`, Eq. (1.5))**:
   For every `b ≥ 2` and `r > b`, `N₁ = r.descFactorial b` and `M₁ = N₁ - r` satisfy
   `N₁.descFactorial M₁ = (N₁ - 1).descFactorial (M₁ + b - 1)`, producing infinitely many non-trivial
   falling-factorial collisions with arbitrarily prescribed length gap `b - 1 ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.SingmasterConjecture

/-! ## Absorption and Adjacent-Diagonal Binomial Equality -/

/-- Binomial absorption over `ℕ`: `(k + 1) * C(m + 1, k + 1) = (m + 1) * C(m, k)`. -/
theorem succ_mul_choose_succ_eq :
    ∀ (m k : ℕ), (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k
  | 0, 0 => rfl
  | 0, k + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
      simp
  | m + 1, 0 => by simp
  | m + 1, k + 1 => by
      have ihOne := succ_mul_choose_succ_eq m k
      have ihTwo := succ_mul_choose_succ_eq m (k + 1)
      have hLeft : Nat.choose (m + 2) (k + 2) = Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2) :=
        Nat.choose_succ_succ (m + 1) (k + 1)
      have hRight : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
        Nat.choose_succ_succ m k
      calc
        (k + 2) * Nat.choose (m + 2) (k + 2)
            = (k + 2) * Nat.choose (m + 1) (k + 1) + (k + 2) * Nat.choose (m + 1) (k + 2) := by
              rw [hLeft, Nat.mul_add]
        _ = (k + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) +
              (m + 1) * Nat.choose m (k + 1) := by
              rw [ihTwo]; ring
        _ = (m + 1) * Nat.choose m k + (Nat.choose m k + Nat.choose m (k + 1)) +
              (m + 1) * Nat.choose m (k + 1) := by
              rw [ihOne, hRight]
        _ = (m + 2) * (Nat.choose m k + Nat.choose m (k + 1)) := by ring
        _ = (m + 2) * Nat.choose (m + 1) (k + 1) := by rw [← hRight]

/-- Same-row column step over `ℕ`: `(k + 1) * C(m, k + 1) = (m - k) * C(m, k)` for `k ≤ m`. -/
theorem succ_mul_choose_eq_sub_mul {m k : ℕ} (hkm : k ≤ m) :
    (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k := by
  have hAbs := succ_mul_choose_succ_eq m k
  have hPas : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
    Nat.choose_succ_succ m k
  rw [hPas, Nat.mul_add] at hAbs
  have hSplit : (m + 1) * Nat.choose m k = (k + 1) * Nat.choose m k + (m - k) * Nat.choose m k := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

/-- Row-step identity over `ℕ`: `(m + 1 - k) * C(m + 1, k) = (m + 1) * C(m, k)` for `k ≤ m`. -/
theorem sub_mul_choose_succ_row_eq {m k : ℕ} (hkm : k ≤ m) :
    (m + 1 - k) * Nat.choose (m + 1) k = (m + 1) * Nat.choose m k := by
  have hSymL : Nat.choose (m + 1) k = Nat.choose (m + 1) (m + 1 - k) :=
    (Nat.choose_symm (by omega)).symm
  have hSymR : Nat.choose m k = Nat.choose m (m - k) :=
    (Nat.choose_symm hkm).symm
  have hSubEq : m + 1 - k = (m - k) + 1 := by omega
  rw [hSymL, hSymR, hSubEq]
  exact succ_mul_choose_succ_eq m (m - k)

/-- **Adjacent-Diagonal Binomial Criterion**:
For `k + 1 ≤ m`, if `(m + 1) * (k + 1) = (m + 1 - k) * (m - k)`, then
`C(m + 1, k) = C(m, k + 1)`. -/
theorem choose_succ_eq_choose_succ_right_of_mul_eq {m k : ℕ} (hkm : k + 1 ≤ m)
    (hMul : (m + 1) * (k + 1) = (m + 1 - k) * (m - k)) :
    Nat.choose (m + 1) k = Nat.choose m (k + 1) := by
  have hRow := sub_mul_choose_succ_row_eq (m := m) (k := k) (by omega)
  have hCol := succ_mul_choose_eq_sub_mul (m := m) (k := k) (by omega)
  have hPos : 0 < (m + 1 - k) * (k + 1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left hPos
  calc
    (m + 1 - k) * (k + 1) * Nat.choose (m + 1) k
        = (k + 1) * ((m + 1 - k) * Nat.choose (m + 1) k) := by ring
    _ = (k + 1) * ((m + 1) * Nat.choose m k) := by rw [hRow]
    _ = ((m + 1) * (k + 1)) * Nat.choose m k := by ring
    _ = ((m + 1 - k) * (m - k)) * Nat.choose m k := by rw [hMul]
    _ = (m + 1 - k) * ((m - k) * Nat.choose m k) := by ring
    _ = (m + 1 - k) * ((k + 1) * Nat.choose m (k + 1)) := by rw [← hCol]
    _ = (m + 1 - k) * (k + 1) * Nat.choose m (k + 1) := by ring

/-! ## Cassini Identities and the Lind–Singmaster Infinite Fibonacci Collision Family -/

/-- Simultaneous unsigned Cassini identities at odd and even Fibonacci indices. -/
theorem fib_cassini_pair :
    ∀ i : ℕ,
      Nat.fib (2 * i + 1) ^ 2 = Nat.fib (2 * i) * Nat.fib (2 * i + 2) + 1 ∧
      Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) = Nat.fib (2 * i + 2) ^ 2 + 1
  | 0 => by decide
  | i + 1 => by
      obtain ⟨_, ihEven⟩ := fib_cassini_pair i
      have hThree : Nat.fib (2 * i + 3) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * i + 1)
      have hFour : Nat.fib (2 * i + 4) = Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * i + 2)
      have hFive : Nat.fib (2 * i + 5) = Nat.fib (2 * i + 3) + Nat.fib (2 * i + 4) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * i + 3)
      have hOddNext : Nat.fib (2 * i + 3) ^ 2 = Nat.fib (2 * i + 2) * Nat.fib (2 * i + 4) + 1 := by
        calc
          Nat.fib (2 * i + 3) ^ 2
              = Nat.fib (2 * i + 3) * (Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2)) := by
                rw [sq, ← hThree]
          _ = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) +
                Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) := by ring
          _ = (Nat.fib (2 * i + 2) ^ 2 + 1) + Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) := by
                rw [ihEven]
          _ = Nat.fib (2 * i + 2) * (Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3)) + 1 := by ring
          _ = Nat.fib (2 * i + 2) * Nat.fib (2 * i + 4) + 1 := by rw [← hFour]
      have hEvenNext :
          Nat.fib (2 * i + 3) * Nat.fib (2 * i + 5) = Nat.fib (2 * i + 4) ^ 2 + 1 := by
        calc
          Nat.fib (2 * i + 3) * Nat.fib (2 * i + 5)
              = Nat.fib (2 * i + 3) * (Nat.fib (2 * i + 3) + Nat.fib (2 * i + 4)) := by
                rw [hFive]
          _ = Nat.fib (2 * i + 3) ^ 2 + Nat.fib (2 * i + 3) * Nat.fib (2 * i + 4) := by ring
          _ = (Nat.fib (2 * i + 2) * Nat.fib (2 * i + 4) + 1) +
                Nat.fib (2 * i + 3) * Nat.fib (2 * i + 4) := by rw [hOddNext]
          _ = (Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3)) * Nat.fib (2 * i + 4) + 1 := by ring
          _ = Nat.fib (2 * i + 4) ^ 2 + 1 := by rw [← hFour, sq]
      have hIdxA : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
      have hIdxB : 2 * (i + 1) = 2 * i + 2 := by omega
      have hIdxC : 2 * i + 2 + 2 = 2 * i + 4 := by omega
      have hIdxD : 2 * i + 2 + 3 = 2 * i + 5 := by omega
      rw [hIdxA, hIdxB, hIdxC, hIdxD]
      exact ⟨hOddNext, hEvenNext⟩

/-- Shifted Fibonacci product identity `F_{2i} F_{2i+3} + 1 = F_{2i+1} F_{2i+2}`. -/
theorem fib_mul_add_three_succ (i : ℕ) :
    Nat.fib (2 * i) * Nat.fib (2 * i + 3) + 1 = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) := by
  have hOdd := (fib_cassini_pair i).1
  have hTwo : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * i)
  have hThree : Nat.fib (2 * i + 3) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * i + 1)
  calc
    Nat.fib (2 * i) * Nat.fib (2 * i + 3) + 1
        = Nat.fib (2 * i) * Nat.fib (2 * i + 1) +
            (Nat.fib (2 * i) * Nat.fib (2 * i + 2) + 1) := by
          rw [hThree]; ring
    _ = Nat.fib (2 * i) * Nat.fib (2 * i + 1) + Nat.fib (2 * i + 1) ^ 2 := by
          rw [← hOdd]
    _ = Nat.fib (2 * i + 1) * (Nat.fib (2 * i) + Nat.fib (2 * i + 1)) := by ring
    _ = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) := by rw [← hTwo]

/-- Row index `n_i = F_{2i+2} F_{2i+3}` of the Lind–Singmaster family (`n_1 = 15`, `n_2 = 104`, ...). -/
def lindRow (i : ℕ) : ℕ :=
  Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3)

/-- Column index `k_i = F_{2i} F_{2i+3}` of the Lind–Singmaster family (`k_1 = 5`, `k_2 = 39`, ...). -/
def lindCol (i : ℕ) : ℕ :=
  Nat.fib (2 * i) * Nat.fib (2 * i + 3)

/-- Common Pascal value `t_i = C(n_i, k_i)` of the Lind–Singmaster family (`t_1 = 3003`, ...). -/
def lindEntry (i : ℕ) : ℕ :=
  Nat.choose (lindRow i) (lindCol i)

/-- Linear ratio bounds for `(lindRow i, lindCol i)` when `1 ≤ i`:
`5 ≤ lindCol i`, `lindRow i ≤ 3 * lindCol i`, and `3 * lindCol i + 5 ≤ 2 * lindRow i`. -/
theorem lindRow_lindCol_bounds {i : ℕ} (hi : 1 ≤ i) :
    5 ≤ lindCol i ∧ lindRow i ≤ 3 * lindCol i ∧
      2 * (lindCol i + 1) + 2 ≤ lindRow i ∧ 3 * lindCol i + 5 ≤ 2 * lindRow i := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
  have hFOne : 1 ≤ Nat.fib (2 * j + 1) := Nat.fib_pos.mpr (by omega)
  have hFTwoGeOne : Nat.fib (2 * j + 1) ≤ Nat.fib (2 * j + 2) :=
    Nat.fib_mono (by omega)
  have hFTwo : 1 ≤ Nat.fib (2 * j + 2) := le_trans hFOne hFTwoGeOne
  have hFThreeEq : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * j + 1)
  have hFFourEq : Nat.fib (2 * j + 4) = Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * j + 2)
  have hFFiveGe : 5 ≤ Nat.fib (2 * j + 5) := by
    have hBase : (5 : ℕ) = Nat.fib 5 := by decide
    rw [hBase]
    exact Nat.fib_mono (by omega)
  have hIdxTwo : 2 * (j + 1) = 2 * j + 2 := by omega
  have hIdxFour : 2 * j + 2 + 2 = 2 * j + 4 := by omega
  have hIdxFive : 2 * j + 2 + 3 = 2 * j + 5 := by omega
  dsimp [lindRow, lindCol]
  rw [hIdxTwo, hIdxFour, hIdxFive]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · rw [hFFourEq, hFThreeEq]
    nlinarith
  · rw [hFFourEq, hFThreeEq]
    nlinarith
  · rw [hFFourEq, hFThreeEq]
    nlinarith

/-- **Lind (1968) – Singmaster (1975) Adjacent-Diagonal Binomial Collision Identity**:
`C(lindRow i, lindCol i) = C(lindRow i - 1, lindCol i + 1)` for every `i ≥ 1`. -/
theorem lind_choose_collision {i : ℕ} (hi : 1 ≤ i) :
    Nat.choose (lindRow i) (lindCol i) = Nat.choose (lindRow i - 1) (lindCol i + 1) := by
  have hBnd := lindRow_lindCol_bounds hi
  have hRowPos : 1 ≤ lindRow i := by omega
  set m : ℕ := lindRow i - 1
  have hmSucc : m + 1 = lindRow i := by omega
  rw [← hmSucc]
  apply choose_succ_eq_choose_succ_right_of_mul_eq (by omega)
  rw [hmSucc]
  have hDiff : lindRow i - lindCol i = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) := by
    dsimp [lindRow, lindCol]
    have hStep : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * i)
    rw [hStep, Nat.add_mul, Nat.add_sub_cancel_left]
  have hSubOne : m - lindCol i = Nat.fib (2 * i + 2) ^ 2 := by
    have hEq : m - lindCol i = lindRow i - lindCol i - 1 := by omega
    rw [hEq, hDiff, (fib_cassini_pair i).2, Nat.add_sub_cancel]
  rw [hDiff, hSubOne]
  dsimp only [lindRow, lindCol]
  rw [fib_mul_add_three_succ i]
  ring

/-- Linear interior `[n / 3, 2 n / 3]` Pascal solution set (`n ≤ 3 * k ∧ 3 * k ≤ 2 * n`). -/
def linearInteriorSolutionSet (t : ℕ) : Finset (ℕ × ℕ) :=
  (pascalSolutionSet t).filter (fun p => p.1 ≤ 3 * p.2 ∧ 3 * p.2 ≤ 2 * p.1)

/-- Strict monotonicity of `i ↦ lindEntry i` for `i ≥ 1`. -/
theorem lindEntry_lt_succ {i : ℕ} (hi : 1 ≤ i) :
    lindEntry i < lindEntry (i + 1) := by
  have hBnd := lindRow_lindCol_bounds hi
  have hBndNext := lindRow_lindCol_bounds (i := i + 1) (by omega)
  have hColLt : lindCol i < lindCol (i + 1) := by
    dsimp [lindCol]
    have hF1 : Nat.fib (2 * i) < Nat.fib (2 * (i + 1)) := by
      have hTwo : Nat.fib (2 * (i + 1)) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) := by
        have hEq : 2 * (i + 1) = 2 * i + 2 := by omega
        rw [hEq]
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * i)
      have hPos : 0 < Nat.fib (2 * i + 1) := Nat.fib_pos.mpr (by omega)
      omega
    have hF2 : Nat.fib (2 * i + 3) ≤ Nat.fib (2 * (i + 1) + 3) := Nat.fib_mono (by omega)
    have hPos2 : 0 < Nat.fib (2 * i + 3) := Nat.fib_pos.mpr (by omega)
    nlinarith
  -- Bound `C(lindRow i, lindCol i) ≤ C(3 * lindCol i, lindCol i) < C(2 * lindCol (i+1), lindCol (i+1))`?
  -- Even simpler: `C(n_i, k_i) < C(n_{i+1}, k_i) ≤ C(n_{i+1}, k_{i+1})`!
  -- Wait: for `k_i < k_{i+1} ≤ n_{i+1} / 2`, `C(n_{i+1}, k_i) < C(n_{i+1}, k_{i+1})` by unimodality,
  -- OR directly `n_i < n_{i+1}` and `C(n_i, k_i) = C(n_i, n_i - k_i)`? Let's prove unimodality step
  -- `2 * (k + 1) ≤ n → C(n, k) ≤ C(n, k + 1)` in 3 lines from `succ_mul_choose_eq_sub_mul`!
  have hUnimodal : ∀ {n a b : ℕ}, a ≤ b → 2 * b ≤ n → Nat.choose n a ≤ Nat.choose n b := by
    intro n a b hab h2b
    induction hab with
    | refl => exact le_refl _
    | @step r har ih =>
        refine le_trans (ih (by omega)) ?_
        have hEq := succ_mul_choose_eq_sub_mul (m := n) (k := r) (by omega)
        have hGe : (r + 1) * Nat.choose n r ≤ (n - r) * Nat.choose n r :=
          Nat.mul_le_mul_right _ (by omega)
        have hLeMul : (r + 1) * Nat.choose n r ≤ (r + 1) * Nat.choose n (r + 1) := by
          omega
        exact Nat.le_of_mul_le_mul_left hLeMul (by omega)
  have hRowLt : lindRow i < lindRow (i + 1) := by
    dsimp [lindRow]
    have hA : Nat.fib (2 * i + 2) < Nat.fib (2 * (i + 1) + 2) := by
      have hStep : Nat.fib (2 * (i + 1) + 2) = Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3) := by
        have hEq : 2 * (i + 1) + 2 = (2 * i + 2) + 2 := by omega
        rw [hEq]
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * i + 2)
      have hP : 0 < Nat.fib (2 * i + 3) := Nat.fib_pos.mpr (by omega)
      omega
    have hB : Nat.fib (2 * i + 3) ≤ Nat.fib (2 * (i + 1) + 3) := Nat.fib_mono (by omega)
    have hPB : 0 < Nat.fib (2 * i + 3) := Nat.fib_pos.mpr (by omega)
    nlinarith
  dsimp [lindEntry]
  calc
    Nat.choose (lindRow i) (lindCol i)
        < Nat.choose (lindRow (i + 1)) (lindCol i) :=
          choose_strictMono_row (by omega) (by omega) hRowLt
    _ ≤ Nat.choose (lindRow (i + 1)) (lindCol (i + 1)) :=
          hUnimodal (le_of_lt hColLt) (by omega)

/-- Lower bound `i + 3002 ≤ lindEntry i` for every `i ≥ 1`. -/
theorem add_le_lindEntry : ∀ {i : ℕ}, 1 ≤ i → i + 3002 ≤ lindEntry i
  | 0, hi => by omega
  | 1, _ => by decide
  | i + 2, _ => by
      have ih := add_le_lindEntry (i := i + 1) (by omega)
      have hlt := lindEntry_lt_succ (i := i + 1) (by omega)
      have hIdx : i + 1 + 1 = i + 2 := by omega
      rw [hIdx] at hlt
      omega

/-- Every Lind–Singmaster term `lindEntry i` (`i ≥ 1`) has at least `4` linear-interior solutions
and at least `6` total Pascal solutions. -/
theorem four_le_linearInterior_and_six_le_pascalMultiplicity_lindEntry {i : ℕ} (hi : 1 ≤ i) :
    4 ≤ (linearInteriorSolutionSet (lindEntry i)).card ∧
      6 ≤ pascalMultiplicity (lindEntry i) := by
  have hBnd := lindRow_lindCol_bounds hi
  have hColl := lind_choose_collision hi
  have hEntryGe : 3003 ≤ lindEntry i := by
    have h := add_le_lindEntry hi
    omega
  set n : ℕ := lindRow i
  set k : ℕ := lindCol i
  set t : ℕ := lindEntry i
  have hnLeT : n < t := by
    -- `n < C(n, 2) ≤ C(n, k) = t` since `k ≥ 5` and `2k < n` (`n ≥ 14`)
    have hTwo : n < Nat.choose n 2 := by
      have hAbs := succ_mul_choose_succ_eq (n - 1) 1
      have hSub : n - 1 + 1 = n := by omega
      rw [hSub] at hAbs
      have hC1 : Nat.choose (n - 1) 1 = n - 1 := Nat.choose_one_right (n - 1)
      rw [hC1] at hAbs
      nlinarith
    have hLeK : Nat.choose n 2 ≤ Nat.choose n k := by
      have hStep : ∀ {a b : ℕ}, a ≤ b → 2 * b ≤ n → Nat.choose n a ≤ Nat.choose n b := by
        intro a b hab h2b
        induction hab with
        | refl => exact le_refl _
        | @step r _ ih =>
            refine le_trans (ih (by omega)) ?_
            have hEq := succ_mul_choose_eq_sub_mul (m := n) (k := r) (by omega)
            have hGe : (r + 1) * Nat.choose n r ≤ (n - r) * Nat.choose n r :=
              Nat.mul_le_mul_right _ (by omega)
            exact Nat.le_of_mul_le_mul_left (by omega : (r + 1) * Nat.choose n r ≤ (r + 1) * Nat.choose n (r + 1)) (by omega)
      exact hStep (by omega) (by omega)
    exact lt_of_lt_of_le hTwo hLeK
  let fourSet : Finset (ℕ × ℕ) := {(n, k), (n, n - k), (n - 1, k + 1), (n - 1, n - 2 - k)}
  let sixSet : Finset (ℕ × ℕ) := insert (t, 1) (insert (t, t - 1) fourSet)
  have hFourSub : fourSet ⊆ linearInteriorSolutionSet t := by
    rintro ⟨a, b⟩ hp
    simp only [fourSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    simp only [linearInteriorSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨by omega, by omega, rfl⟩, by omega, by omega⟩
    · refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [Nat.choose_symm (by omega)]
      rfl
    · exact ⟨⟨by omega, by omega, hColl.symm⟩, by omega, by omega⟩
    · refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      have hSub : n - 2 - k = (n - 1) - (k + 1) := by omega
      rw [hSub, Nat.choose_symm (by omega)]
      exact hColl.symm
  have hFourCard : fourSet.card = 4 := by
    dsimp [fourSet]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hSixSub : sixSet ⊆ pascalSolutionSet t := by
    intro p hp
    simp only [sixSet, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hpFour
    · rw [mem_pascalSolutionSet_iff]
      exact ⟨by omega, by omega, Nat.choose_one_right t⟩
    · rw [mem_pascalSolutionSet_iff]
      refine ⟨by omega, by omega, ?_⟩
      have hSub : t = (t - 1) + 1 := by omega
      calc
        Nat.choose t (t - 1) = Nat.choose ((t - 1) + 1) (t - 1) := by
          conv_lhs => arg 1; rw [hSub]
        _ = (t - 1) + 1 := Nat.choose_succ_self_right (t - 1)
        _ = t := hSub.symm
    · exact (Finset.mem_filter.mp (hFourSub hpFour)).1
  have hSixCard : sixSet.card = 6 := by
    dsimp [sixSet]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hFourCard]
    · simp only [fourSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [fourSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  exact ⟨hFourCard ▸ Finset.card_le_card hFourSub, hSixCard ▸ Finset.card_le_card hSixSub⟩

/-- **Unconditional Sharpness of MRSTT's Interior `4`-Solution Bound (`arXiv:2106.03335`, Theorem 1.3)**:
For any sublinear boundary profile `W : ℕ → ℕ` satisfying `3 * W n ≤ n` for all `n ≥ nThreshold`
(including `W(n) = ⌈exp((log n)^(2/3 + ε))⌉`), there exist arbitrarily large integers `t` having at
least `4` solutions inside `interiorRegionSolutionSet W t` and at least `6` total Pascal solutions. -/
theorem mrstt_interior_four_bound_sharp
    (W : ℕ → ℕ) {nThreshold : ℕ} (hSublinear : ∀ n : ℕ, nThreshold ≤ n → 3 * W n ≤ n)
    (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ 4 ≤ (interiorRegionSolutionSet W t).card ∧ 6 ≤ pascalMultiplicity t := by
  let idx : ℕ := max 1 (max T (nThreshold + 1))
  have hIdxOne : 1 ≤ idx := le_max_left _ _
  have hBnd := lindRow_lindCol_bounds hIdxOne
  have hColl := lind_choose_collision hIdxOne
  have hRowGeIdx : idx ≤ lindRow idx := by
    dsimp [lindRow]
    have hF1 : idx ≤ Nat.fib (2 * idx + 2) := by
      have hStep : ∀ m : ℕ, m ≤ Nat.fib (2 * m + 2) := by
        intro m
        induction m with
        | zero => decide
        | succ q ih =>
            have hEq : 2 * (q + 1) + 2 = (2 * q + 2) + 2 := by omega
            rw [hEq, Nat.fib_add_two]
            have hPos : 1 ≤ Nat.fib ((2 * q + 2) + 1) := Nat.fib_pos.mpr (by omega)
            omega
      exact hStep idx
    have hF2 : 1 ≤ Nat.fib (2 * idx + 3) := Nat.fib_pos.mpr (by omega)
    nlinarith
  have hThr : nThreshold + 1 ≤ lindRow idx :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRowGeIdx
  set n : ℕ := lindRow idx
  set k : ℕ := lindCol idx
  set t : ℕ := lindEntry idx
  have hWn : 3 * W n ≤ n := hSublinear n (by omega)
  have hWnPred : 3 * W (n - 1) ≤ n - 1 := hSublinear (n - 1) (by omega)
  refine ⟨t, ?_, ?_, (four_le_linearInterior_and_six_le_pascalMultiplicity_lindEntry hIdxOne).2⟩
  · have hGe := add_le_lindEntry hIdxOne
    have hT : T ≤ idx := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  · let fourSet : Finset (ℕ × ℕ) := {(n, k), (n, n - k), (n - 1, k + 1), (n - 1, n - 2 - k)}
    have hSub : fourSet ⊆ interiorRegionSolutionSet W t := by
      rintro ⟨a, b⟩ hp
      simp only [fourSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      simp only [interiorRegionSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff]
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨by omega, by omega, rfl⟩, by omega, by omega, by omega, by omega⟩
      · refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega, by omega, by omega⟩
        rw [Nat.choose_symm (by omega)]
        rfl
      · exact ⟨⟨by omega, by omega, hColl.symm⟩, by omega, by omega, by omega, by omega⟩
      · refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega, by omega, by omega⟩
        have hSubEq : n - 2 - k = (n - 1) - (k + 1) := by omega
        rw [hSubEq, Nat.choose_symm (by omega)]
        exact hColl.symm
    have hCard : fourSet.card = 4 := by
      dsimp [fourSet]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    exact hCard ▸ Finset.card_le_card hSub

/-! ## MRSTT Two-Parameter Falling-Factorial Collision Family (`arXiv:2106.03335`, Eq. (1.5)) -/

/-- Multiplicative splitting of descending factorials: `(x)_{a + b} = (x)_a * (x - a)_b`. -/
theorem descFactorial_add_eq (x a : ℕ) :
    ∀ b : ℕ, x.descFactorial (a + b) = x.descFactorial a * (x - a).descFactorial b
  | 0 => by simp
  | b + 1 => by
      rw [← Nat.add_assoc, Nat.descFactorial_succ, descFactorial_add_eq x a b,
        Nat.descFactorial_succ]
      have hSub : x - (a + b) = (x - a) - b := by omega
      rw [hSub]
      ring

/-- Top-factor extraction for descending factorials: `(y + 1)_{m + 1} = (y + 1) * (y)_m`. -/
theorem succ_descFactorial_succ_eq (y : ℕ) :
    ∀ m : ℕ, (y + 1).descFactorial (m + 1) = (y + 1) * y.descFactorial m
  | 0 => by simp
  | m + 1 => by
      rw [Nat.descFactorial_succ (y + 1) (m + 1), succ_descFactorial_succ_eq y m,
        Nat.descFactorial_succ y m]
      have hSub : (y + 1) - (m + 1) = y - m := by omega
      rw [hSub]
      ring

/-- Positivity and growth lower bound `r * (r - 1) ≤ r.descFactorial b` for `2 ≤ b ≤ r`. -/
theorem mul_pred_le_descFactorial {r b : ℕ} (hbTwo : 2 ≤ b) (hbr : b ≤ r) :
    r * (r - 1) ≤ r.descFactorial b := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = 2 + d := ⟨b - 2, by omega⟩
  rw [descFactorial_add_eq r 2 d]
  have hBase : r.descFactorial 2 = r * (r - 1) := by
    simp [Nat.descFactorial_succ]
    ring
  have hPos : 1 ≤ (r - 2).descFactorial d := by
    have hLe : d ≤ r - 2 := by omega
    exact Nat.descFactorial_pos.mpr hLe
  rw [hBase]
  nlinarith

/-- **MRSTT Two-Parameter Falling-Factorial Collision Identity (`arXiv:2106.03335`, Eq. (1.5))**:
For every `b ≥ 2` and `r > b`, `N₁ = r.descFactorial b` and `M₁ = N₁ - r` satisfy
`1 ≤ M₁`, `M₁ + b - 1 < N₁ - 1`, and
`N₁.descFactorial M₁ = (N₁ - 1).descFactorial (M₁ + b - 1)`. -/
theorem mrstt_descFactorial_collision {r b : ℕ} (hbTwo : 2 ≤ b) (hbr : b < r) :
    let nFirst := r.descFactorial b
    let mFirst := nFirst - r
    1 ≤ mFirst ∧
      mFirst + b - 1 < nFirst - 1 ∧
      nFirst.descFactorial mFirst = (nFirst - 1).descFactorial (mFirst + b - 1) := by
  dsimp only
  have hGrow := mul_pred_le_descFactorial hbTwo (le_of_lt hbr)
  have hrThree : 3 ≤ r := by omega
  have hTwoR : r * 2 ≤ r * (r - 1) := Nat.mul_le_mul_left r (by omega)
  set nFirst : ℕ := r.descFactorial b
  have hnGe : 2 * r ≤ nFirst := by
    have hComm : 2 * r = r * 2 := Nat.mul_comm 2 r
    rw [hComm]
    exact le_trans hTwoR hGrow
  refine ⟨by omega, by omega, ?_⟩
  set y : ℕ := nFirst - 1
  set lLen : ℕ := nFirst - r - 1
  have hySucc : y + 1 = nFirst := by omega
  have hlSucc : lLen + 1 = nFirst - r := by omega
  have hGapEq : (nFirst - r) + b - 1 = lLen + b := by omega
  have hySub : y - lLen = r := by omega
  calc
    nFirst.descFactorial (nFirst - r)
        = (y + 1).descFactorial (lLen + 1) := by rw [hySucc, hlSucc]
    _ = (y + 1) * y.descFactorial lLen := succ_descFactorial_succ_eq y lLen
    _ = (y - lLen).descFactorial b * y.descFactorial lLen := by rw [hySub, hySucc]
    _ = y.descFactorial (lLen + b) := by rw [descFactorial_add_eq y lLen b]; ring
    _ = (nFirst - 1).descFactorial ((nFirst - r) + b - 1) := by rw [hGapEq]

/-- **Arbitrary-Gap Infinite Falling-Factorial Multiplicity Theorem**:
For every prescribed positive length gap `gap ≥ 1` and threshold `T : ℕ`, there exist `t ≥ T` and
non-trivial falling-factorial representations `N₁.descFactorial M₁ = t = N₂.descFactorial M₂` with
`1 ≤ M₁ < N₁`, `1 ≤ M₂ < N₂`, `N₂ + 1 = N₁`, and `M₂ - M₁ = gap`. -/
theorem infinite_arbitraryGap_descFactorial_collisions {gap : ℕ} (hGap : 1 ≤ gap) (T : ℕ) :
    ∃ t nFirst mFirst nSecond mSecond : ℕ,
      T ≤ t ∧
      1 ≤ mFirst ∧ mFirst < nFirst ∧
      1 ≤ mSecond ∧ mSecond < nSecond ∧
      nSecond + 1 = nFirst ∧
      mSecond - mFirst = gap ∧
      nFirst.descFactorial mFirst = t ∧
      nSecond.descFactorial mSecond = t := by
  let b : ℕ := gap + 1
  let r : ℕ := max (b + 1) (T + 2)
  have hbTwo : 2 ≤ b := by omega
  have hbr : b < r := lt_of_lt_of_le (by omega) (le_max_left _ _)
  obtain ⟨hmPos, hmSecondLt, hEq⟩ := mrstt_descFactorial_collision hbTwo hbr
  set nFirst : ℕ := r.descFactorial b
  set mFirst : ℕ := nFirst - r
  set nSecond : ℕ := nFirst - 1
  set mSecond : ℕ := mFirst + b - 1
  have hGrow := mul_pred_le_descFactorial hbTwo (le_of_lt hbr)
  have hrGeT : T + 2 ≤ r := le_max_right _ _
  have hnFirstGe : r ≤ nFirst := by
    have hOneR : r * 1 ≤ r * (r - 1) := Nat.mul_le_mul_left r (by omega)
    simpa using le_trans hOneR hGrow
  have htGeN : nFirst ≤ nFirst.descFactorial mFirst := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, mFirst = 1 + q := ⟨mFirst - 1, by omega⟩
    rw [hq, descFactorial_add_eq nFirst 1 q, Nat.descFactorial_one]
    have hPos : 1 ≤ (nFirst - 1).descFactorial q := Nat.descFactorial_pos.mpr (by omega)
    nlinarith
  refine ⟨nFirst.descFactorial mFirst, nFirst, mFirst, nSecond, mSecond,
    by omega, hmPos, by omega, by omega, hmSecondLt, by omega, by omega, rfl, hEq.symm⟩

end TruthMines.SingmasterConjecture

