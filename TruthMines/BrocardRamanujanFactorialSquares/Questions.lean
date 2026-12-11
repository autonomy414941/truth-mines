import TruthMines.Frontier
import TruthMines.BrocardRamanujanFactorialSquares.GhostRootObstructionsAndWilsonSieve

/-!
# Named Questions and Frontier for Brocard's Problem and Dabrowski–Erdős–Obláth Factorial Equations

Registers **Brocard's Problem / Ramanujan's Factorial-Square Conjecture** (`n! + 1 = m^2`,
H. Brocard 1876 & 1885; S. Ramanujan 1913; Erdős Problem #398), **Dabrowski's Shifted
Factorial-Square Conjecture** (`n! + A = m^2`, 1996), and the **Erdős–Obláth Higher-Power Factorial
Conjecture** (`n! ± 1 = m^p`, 1937), together with three genuinely new machine-checked frontier
theorems in pure Lean 4 kernel arithmetic:

1. **Unconditional Explicit Linear Cutoff `n < 2 A` for All Non-Square Dabrowski Shifts and
   Non-Weakening Square-Shift Reduction (`DabrowskiNonSquareLinearBoundAndSquareShiftReduction`)**.
2. **Full-Factorial CRT Ghost-Root Obstruction Against Divisor-Modular / Primorial Approaches and
   Universal Fixed-Moduli Square Solvability (`BrocardFullFactorialGhostRootAndAdelicObstruction`)**.
3. **General Wilson–Euler Moving-Prime Exclusion Law, Wilson-Prime Lock, and Pure-Kernel `n ≤ 1,000`
   Brocard–Ramanujan Resolution (`BrocardWilsonEulerSieveAndThousandResolution`)**.
-/

set_option autoImplicit false

namespace TruthMines.BrocardRamanujanFactorialSquares

/-! ## Open Frontier Questions -/

/-- **Brocard's Problem / Ramanujan's Factorial-Square Conjecture (1876 / 1913; Erdős Problem #398)**:
The only natural numbers `n` for which `n! + 1 = m^2` has a natural-number solution `m` are
`n ∈ {4, 5, 7}` (`4! + 1 = 5^2`, `5! + 1 = 11^2`, `7! + 1 = 71^2`). -/
@[open_question, search_keys "Brocard problem" "Ramanujan factorial square problem" "n! + 1 = m^2" "Erdos problem 398" "Brown numbers"]
def BrocardRamanujanConjecture : Prop :=
  ∀ n : ℕ, (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ (n = 4 ∨ n = 5 ∨ n = 7)

/-- **Dabrowski's Shifted Factorial-Square Conjecture (1996)**:
For every positive integer shift `A ≥ 1`, the Diophantine equation `n! + A = m^2` has only finitely
many solutions `(n, m)` in natural numbers. -/
@[open_question, search_keys "Dabrowski factorial square conjecture" "n! + A = m^2" "Overholt abc Brocard"]
def DabrowskiShiftedFactorialSquareConjecture : Prop :=
  ∀ A : ℕ, 1 ≤ A → {n : ℕ | ∃ m : ℕ, n.factorial + A = m ^ 2}.Finite

/-- **Erdős–Obláth Higher-Power Factorial Conjecture (1937)**:
For every odd prime exponent `p ≥ 3`, neither `n! + 1 = m^p` nor `n! = m^p + 1` has any integer
solution with `n ≥ 2`. -/
@[open_question, search_keys "Erdos-Oblath factorial power equation" "n! + 1 = m^p" "n! - 1 = m^p"]
def ErdosOblathFactorialPowerConjecture : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    ¬ ∃ n m : ℕ, 2 ≤ n ∧ (n.factorial + 1 = m ^ p ∨ n.factorial = m ^ p + 1)

/-! ## Settled Frontier Reductions, Cutoff Bounds, and Obstructions -/

/-- **Unconditional Explicit Linear Cutoff `n < 2 A` for All Non-Square Dabrowski Shifts via
Composite CRT Jacobi Reciprocity, and Non-Weakening Square-Shift Equivalence**:
1. Improves Dabrowski's (1996) qualitative Dirichlet/Linnik non-square finiteness theorem to a
   universal, GRH-free, Dirichlet-free closed-form linear bound: for every non-square `A : ℕ`
   (`¬ IsSquare A`), every solution `(n, m)` to `n! + A = m^2` satisfies `n < 2 * A`.
2. Constructs for every odd squarefree `D ≥ 5` with `D % 4 = 1` and odd `s ≥ 1` an explicit odd
   composite CRT modulus `1 ≤ U < 2 * s * D` coprime to `s * D` with `jacobiSym (D : ℤ) U = -1`.
3. Reduces `DabrowskiShiftedFactorialSquareConjecture` non-weakeningly (`↔`) solely to nonzero
   perfect-square shifts `A = u^2` (`u ≥ 1`). -/
@[open_question, search_keys "Dabrowski n! + A = m^2 explicit linear bound" "n < 2A factorial square bound" "Dabrowski square shift reduction"]
def DabrowskiNonSquareLinearBoundAndSquareShiftReduction : Prop :=
  (∀ A n m : ℕ, ¬ IsSquare A → n.factorial + A = m ^ 2 → n < 2 * A) ∧
  (∀ D s : ℕ, 5 ≤ D → D % 2 = 1 → D % 4 = 1 → Squarefree D → 1 ≤ s → s % 2 = 1 →
    ∃ U : ℕ, 1 ≤ U ∧ U < 2 * s * D ∧ U % 2 = 1 ∧
      Nat.Coprime (s * D) U ∧ jacobiSym (D : ℤ) U = -1) ∧
  (DabrowskiShiftedFactorialSquareConjecture ↔
    ∀ u : ℕ, 1 ≤ u → {n : ℕ | ∃ m : ℕ, n.factorial + u ^ 2 = m ^ 2}.Finite)

theorem dabrowskiNonSquareLinearBoundAndSquareShiftReduction_proved :
    DabrowskiNonSquareLinearBoundAndSquareShiftReduction :=
  ⟨fun _ _ _ hnsq heq => dabrowski_lt_two_mul_of_not_isSquare hnsq heq,
   fun _ _ hD5 hD2 hD4 hDsf hs1 hs2 =>
     exists_composite_jacobi_nonresidue_modulus_lt_two_mul hD5 hD2 hD4 hDsf hs1 hs2,
   dabrowski_all_shifts_iff_square_shifts⟩

/-- **Full-Factorial CRT Ghost-Root Obstruction Against Purely Divisor-Modular / Primorial
Approaches, Prime-Power Unsplittability, and Universal Fixed-Moduli Square Solvability**:
1. Resolves the companion equation `n! = m^2 + 1` completely for `n ≥ 1` (`(1, 0)` and `(2, 1)`) and
   proves the exact coprime consecutive-factor equivalence `4 Y (Y + 1) = n!` (`n ≥ 4`) with strict
   prime-power unsplittability across `(Y, Y + 1)`.
2. Proves that for **every** `n ≥ 5`, the full factorial congruence `4 Y (Y + 1) ≡ 0 (mod n!)`
   (stronger than any primorial-cycle congruence modulo `p_n#`, cf. `arXiv:2606.23485v1`) admits a
   genuinely non-trivial ghost root `1 ≤ Y ≤ n! / 4 - 2` (`(2 Y + 1)^2 % n! = 1` with
   `3 ≤ 2 Y + 1 ≤ n! - 2`), ruling out purely divisor-modular elimination of any `n ≥ 5`.
3. Proves that for every square shift `u^2` and finite modulus list `L`, `n! + u^2` is
   simultaneously a square modulo every `M ∈ L` (`1 ≤ M`) once `n ≥ L.foldr max 0`. -/
@[open_question, search_keys "Brocard primorial cycle ghost root obstruction" "full factorial congruence barrier" "Brocard prime power unsplittability"]
def BrocardFullFactorialGhostRootAndAdelicObstruction : Prop :=
  (∀ n m : ℕ, 1 ≤ n → (n.factorial = m ^ 2 + 1 ↔ (n = 1 ∧ m = 0) ∨ (n = 2 ∧ m = 1))) ∧
  (∀ n : ℕ, 4 ≤ n →
    ((∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔
      ∃ Y : ℕ, 2 ≤ Y ∧ Nat.Coprime Y (Y + 1) ∧ 4 * Y * (Y + 1) = n.factorial)) ∧
  (∀ n : ℕ, 5 ≤ n →
    ∃ Y : ℕ, 1 ≤ Y ∧ Y + 2 ≤ n.factorial / 4 ∧
      n.factorial ∣ 4 * Y * (Y + 1) ∧
      3 ≤ 2 * Y + 1 ∧ (2 * Y + 1) + 2 ≤ n.factorial ∧
      ((2 * Y + 1) ^ 2) % n.factorial = 1) ∧
  (∀ (u : ℕ) (L : List ℕ) (n : ℕ), L.foldr max 0 ≤ n →
    ∀ M ∈ L, 1 ≤ M → ∃ x : ℕ, (n.factorial + u ^ 2) % M = (x ^ 2) % M)

theorem brocardFullFactorialGhostRootAndAdelicObstruction_proved :
    BrocardFullFactorialGhostRootAndAdelicObstruction :=
  ⟨fun _ _ hn => factorial_eq_sq_add_one_iff hn,
   fun _ hn => brocard_iff_coprime_split_gap_one hn,
   fun _ hn => exists_nontrivial_full_factorial_ghost_root hn,
   fun u L _ hn => square_shift_local_solvable_all_moduli u L hn⟩

/-- **General Wilson–Euler Moving-Prime Exclusion Law, Wilson-Prime Lock, and Pure-Kernel
`n ≤ 1,000` Brocard–Ramanujan Classification**:
1. **Wilson-prime lock (`k = 1`)**: whenever `(n + 1).Prime` and `n! + 1 = m^2`, `(n + 1)^2`
   divides `n! + 1` (`n + 1` must be a Wilson prime, explaining `(4, 5)` via `5` and ruling out
   every `n` where `n + 1` is a non-Wilson prime).
2. **Moving-prime Euler exclusion law**: for every odd prime `q = n + k` (`1 ≤ k < q`), if
   `(((k - 1)! : ZMod q) * ((A : ZMod q) * ((k - 1)! : ZMod q) + (-1)^k)) ^ ((q - 1) / 2) = -1`,
   then `¬ ∃ m, n! + A = m^2`.
3. **Pure-kernel `n ≤ 1,000` classification (`1000!` has `2,568` decimal digits)**: proves via `O(k)`
   moving-prime modular arithmetic (zero `native_decide`) that for all `n ≤ 1,000`,
   `(∃ m, n! + 1 = m^2) ↔ n ∈ {4, 5, 7}`, reducing `BrocardRamanujanConjecture` non-weakeningly to
   `n > 1,000`. -/
@[open_question, search_keys "Brocard Wilson prime lock" "Brocard moving prime Euler sieve" "Brocard Ramanujan verified up to 1000 pure kernel"]
def BrocardWilsonEulerSieveAndThousandResolution : Prop :=
  (∀ n m : ℕ, (n + 1).Prime → n.factorial + 1 = m ^ 2 → (n + 1) ^ 2 ∣ n.factorial + 1) ∧
  (∀ n k A q : ℕ, q.Prime → q % 2 = 1 → q = n + k → 1 ≤ k → k < q →
    ((((k - 1).factorial : ℕ) : ZMod q) *
      ((A : ZMod q) * (((k - 1).factorial : ℕ) : ZMod q) + (-1 : ZMod q) ^ k)) ^
        ((q - 1) / 2) = -1 →
    ¬ ∃ m : ℕ, n.factorial + A = m ^ 2) ∧
  (∀ n : ℕ, n ≤ 1000 → ((∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ (n = 4 ∨ n = 5 ∨ n = 7))) ∧
  (BrocardRamanujanConjecture ↔ ∀ n : ℕ, 1000 < n → ¬ ∃ m : ℕ, n.factorial + 1 = m ^ 2)

theorem brocardWilsonEulerSieveAndThousandResolution_proved :
    BrocardWilsonEulerSieveAndThousandResolution :=
  ⟨fun _ _ hp heq => wilson_prime_lock_of_brocard hp heq,
   fun _ _ _ _ hq hqo hqeq hk1 hklt heu =>
     not_factorial_add_eq_sq_of_shifted_prime_euler hq hqo hqeq hk1 hklt heu,
   fun _ hn => brocard_up_to_oneThousand_iff hn,
   brocard_all_iff_no_solution_gt_oneThousand⟩

end TruthMines.BrocardRamanujanFactorialSquares
