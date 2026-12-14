import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import TruthMines.Core.ComputationalModels.WordRAM
import TruthMines.BitLevelMatrixMultiplication.TriRectangularRank
import TruthMines.BitLevelMatrixMultiplication.KroneckerWordRAM
import TruthMines.BitLevelMatrixMultiplication.UniformWordRAMSolver

/-!
# Uniform Sub-Linear & Cube-Root Word-Length Word-RAM Matrix Multiplication

This module bridges cleared-denominator integer bilinear matrix-multiplication schemes
(`ScaledIntMatMulScheme`, `exists_scaledIntMatMulScheme`) with 3D Kronecker block multiplication
and Yates's iterative `k`-stage tensor-power butterfly on the standard transdichotomous `BitVec W`
Word RAM (`StdInstr`, `execStd`), closing the gap between the 3D block-outer-rank exponent formula
`max(2, 9 / 4 - (3 / 4) * γ)` (`γ_* = 1 / 3`) and executable uniform `StdInstr` machine code:

1. **Uniform Word-Capacity Solvability (`Problem.SolvedInTimeWordCapacityStd`,
   `Problem.SolvedInTimeCubeRootWordStd`)**:
   Generalizes `Problem.SolvedInTime` (`γ = 0`, `W = Ω(log n)`) and
   `Problem.SolvedInTimeLinearWordStd` (`γ = 1`, `W = Ω(n log n)`) to arbitrary word-capacity
   exponents `γ ∈ [0, 1]` with `W ≥ b * ⌈n^γ⌉ * (⌊log₂ n⌋ + 1)` and a single `n`- and
   `W`-independent program `P : List StdInstr`.
2. **Yates's Iterative Tensor-Power Butterfly & Target-Masked Dual-Unsigned 3D Kronecker Algebra**:
   Factors `k`-fold Kronecker tensor powers of any `ScaledIntMatMulScheme` into `k` non-recursive
   stages over dual-unsigned `(X⁺, X⁻)` 3D-packed `B × B` block words, masking intermediate
   4-way block products with `targetMaskNat B S` so target inner-product slots coalesce without
   carry or borrow interference, followed by exact signed division by `scale ^ k` via `.udiv`.
3. **Executable Word-Length Phase Transition (`intMatMulProblem_solvedInTimeWordCapacityStd`,
   `intMatMulProblem_solvedInTimeCubeRootWordStd`)**:
   Proves that for every `0 ≤ γ ≤ 1` and every rational `r` with
   `(r : ℝ) > max 2 (9 / 4 - 3 / 4 * γ)`, `IntMatMulProblem.SolvedInTimeWordCapacityStd γ r`
   holds—in particular, at **cube-root word length** `γ = 1 / 3` (`W = Θ(n^{1/3} log n)`),
   `IntMatMulProblem.SolvedInTimeCubeRootWordStd (2 + ε)` holds for every rational `ε > 0`.

4. **Comparison with Alman–Yu (*SODA 2020* / `arXiv:1911.01351`, Theorem 4, Theorem 5, Lemma 3)**:
   Alman and Yu combine constant-depth bilinear recursion (Theorem 5) with 3D integer-multiplication
   word packing (Lemma 3) to multiply small matrices **over a finite prime field `𝔽_p`**
   (`p ≤ poly(w)`), using a `(2 d_a d_b d_c + d_b d_c) g`-bit packing layout, an external `Õ(1)`
   bit-permutation routine (Brodnik–Miltersen–Munro, *WADS* 1997, Proposition 2), and a separate
   non-uniform recursive algorithm for each fixed constant arity `q`. Here we solve **exact signed
   integer matrix multiplication over `ℤ`** on arbitrary polynomially bounded signed inputs
   `A_{ij}, B_{jk} ∈ [-n^κ, n^κ]` (laid out one entry per word in `IntMatMulProblem`) via a **single
   fixed `n`- and `W`-independent `List StdInstr` program** (`P`, `b`, `T` quantified outside
   `∀ n, (A, B), W`), clearing rational denominators via `ScaledIntMatMulScheme`, preventing signed
   carry/borrow overflow across recursive stages via dual-unsigned `(X⁺, X⁻)` target-masked 3D
   packing, and executing the entire `k`-stage tensor power iteratively in `StdInstr` via Yates's
   butterfly `yatesProg` without any external bit-permutation oracle.
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical
open TruthMines.Core.ComputationalModels.WordRAM
open TruthMines.TetrahedronCircuitExponent

/-! ## Section 1: Uniform Word-Capacity Model, Target-Masked 3D Kronecker Algebra & Yates Butterfly -/

/-- Uniform word-capacity-`γ` (`W ≥ b * ⌈n^γ⌉ * (⌊log₂ n⌋ + 1)`) solvability on the standard
transdichotomous `StdInstr` Word RAM in polynomial time `O(n^r)`. At `γ = 0` this requires
`W = Ω(log n)` words; at `γ = 1 / 3` cube-root `W = Ω(n^{1/3} log n)` words; and at `γ = 1` it
coincides verbatim with `Problem.SolvedInTimeLinearWordStd`. -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.Problem.SolvedInTimeWordCapacityStd
    (Q : Problem) (γ : ℝ) (r : Rat) : Prop :=
  ∀ κ : Nat, ∃ (P : List StdInstr) (b : Nat) (T : Nat → Nat), BigO T r ∧
    ∀ (n : Nat) (x : Q.Instance n),
      (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) →
      ∀ W ≥ b * Nat.ceil ((n : ℝ) ^ γ) * (Nat.log2 n + 1),
        Q.SolvedByStd x P W (T n)

/-- Uniform cube-root word-length (`W ≥ b * ⌈n^{1/3}⌉ * (⌊log₂ n⌋ + 1)`) solvability on the
standard transdichotomous `StdInstr` Word RAM in polynomial time `O(n^r)`. -/
abbrev _root_.TruthMines.Core.ComputationalModels.WordRAM.Problem.SolvedInTimeCubeRootWordStd
    (Q : Problem) (r : Rat) : Prop :=
  Q.SolvedInTimeWordCapacityStd ((1 : ℝ) / 3) r

theorem solvedInTimeWordCapacityStd_one_iff_linearWord (Q : Problem) (r : Rat) :
    Q.SolvedInTimeWordCapacityStd 1 r ↔ Q.SolvedInTimeLinearWordStd r := by
  have hceil : ∀ n : ℕ, Nat.ceil ((n : ℝ) ^ (1 : ℝ)) = n := fun n => by
    rw [Real.rpow_one, Nat.ceil_natCast]
  simp only [Problem.SolvedInTimeWordCapacityStd, Problem.SolvedInTimeLinearWordStd, hceil]

/-- Target-slot mixed-radix packing placing `Z i j` directly at `targetSlot B₁ B₂ i j`. -/
def packTarget (R B₁ B₂ : ℕ) {B₃ : ℕ} (Z : Fin B₁ → Fin B₃ → ℕ) : ℕ :=
  ∑ i : Fin B₁, ∑ j : Fin B₃, Z i j * R ^ targetSlot B₁ B₂ i j

/-- Bitmask selecting all `B₁ * B₃` `S`-bit target inner-product slots `targetSlot B₁ B₂ i j`. -/
def targetMaskNat (B₁ B₂ B₃ S : ℕ) : ℕ :=
  ∑ i : Fin B₁, ∑ j : Fin B₃, (2 ^ S - 1) * (2 ^ S) ^ targetSlot B₁ B₂ i j

lemma packLeft_zero (R B₁ B₂ : ℕ) :
    packLeft R (fun (_ : Fin B₁) (_ : Fin B₂) => 0) = 0 := by
  simp [packLeft]

lemma packLeft_add (R : ℕ) {B₁ B₂ : ℕ} (X₁ X₂ : Fin B₁ → Fin B₂ → ℕ) :
    packLeft R (fun i k => X₁ i k + X₂ i k) = packLeft R X₁ + packLeft R X₂ := by
  simp only [packLeft, add_mul, Finset.sum_add_distrib]

lemma packLeft_smul (R c : ℕ) {B₁ B₂ : ℕ} (X : Fin B₁ → Fin B₂ → ℕ) :
    packLeft R (fun i k => c * X i k) = c * packLeft R X := by
  simp only [packLeft, mul_assoc, Finset.mul_sum]

lemma packRight_zero (R B₁ B₂ B₃ : ℕ) :
    packRight R B₁ (fun (_ : Fin B₂) (_ : Fin B₃) => 0) = 0 := by
  simp [packRight]

lemma packRight_add (R B₁ : ℕ) {B₂ B₃ : ℕ} (Y₁ Y₂ : Fin B₂ → Fin B₃ → ℕ) :
    packRight R B₁ (fun k j => Y₁ k j + Y₂ k j) = packRight R B₁ Y₁ + packRight R B₁ Y₂ := by
  simp only [packRight, add_mul, Finset.sum_add_distrib]

lemma packRight_smul (R B₁ c : ℕ) {B₂ B₃ : ℕ} (Y : Fin B₂ → Fin B₃ → ℕ) :
    packRight R B₁ (fun k j => c * Y k j) = c * packRight R B₁ Y := by
  simp only [packRight, mul_assoc, Finset.mul_sum]

lemma packTarget_zero (R B₁ B₂ B₃ : ℕ) :
    packTarget R B₁ B₂ (fun (_ : Fin B₁) (_ : Fin B₃) => 0) = 0 := by
  simp [packTarget]

lemma packTarget_add (R B₁ B₂ : ℕ) {B₃ : ℕ} (Z₁ Z₂ : Fin B₁ → Fin B₃ → ℕ) :
    packTarget R B₁ B₂ (fun i j => Z₁ i j + Z₂ i j) =
      packTarget R B₁ B₂ Z₁ + packTarget R B₁ B₂ Z₂ := by
  simp only [packTarget, add_mul, Finset.sum_add_distrib]

lemma packTarget_smul (R B₁ B₂ c : ℕ) {B₃ : ℕ} (Z : Fin B₁ → Fin B₃ → ℕ) :
    packTarget R B₁ B₂ (fun i j => c * Z i j) = c * packTarget R B₁ B₂ Z := by
  simp only [packTarget, mul_assoc, Finset.mul_sum]

lemma targetSlot_injective {B₁ B₂ B₃ : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    Function.Injective (fun p : Fin B₁ × Fin B₃ => targetSlot B₁ B₂ p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  unfold targetSlot at heq
  have hstride : 0 < 2 * B₂ - 1 := by omega
  have hpair : j₁.1 * B₁ + i₁.1 = j₂.1 * B₁ + i₂.1 := by
    have hmul : (j₁.1 * B₁ + i₁.1) * (2 * B₂ - 1) = (j₂.1 * B₁ + i₂.1) * (2 * B₂ - 1) := by
      omega
    exact Nat.eq_of_mul_eq_mul_right hstride hmul
  have hi : i₁.1 = i₂.1 := by
    have h1 : (j₁.1 * B₁ + i₁.1) % B₁ = i₁.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₁.2]
    have h2 : (j₂.1 * B₁ + i₂.1) % B₁ = i₂.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₂.2]
    rw [← h1, ← h2, hpair]
  have hj : j₁.1 = j₂.1 := by
    have : j₁.1 * B₁ = j₂.1 * B₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right hB₁ this
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Embed a target-slot function `Z : Fin B₁ → Fin B₃ → ℕ` into the full `B₁ * B₃ * (2 * B₂ - 1)`
digit array (zero outside target slots). -/
noncomputable def targetDigit {B₁ B₂ B₃ : ℕ} (Z : Fin B₁ → Fin B₃ → ℕ)
    (t : Fin (B₁ * B₃ * (2 * B₂ - 1))) : ℕ :=
  if h : ∃ p : Fin B₁ × Fin B₃, targetSlot B₁ B₂ p.1 p.2 = t.1 then
    Z (Classical.choose h).1 (Classical.choose h).2
  else 0

lemma targetDigit_at_targetSlot {B₁ B₂ B₃ : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (Z : Fin B₁ → Fin B₃ → ℕ) (i₀ : Fin B₁) (j₀ : Fin B₃) :
    targetDigit Z ⟨targetSlot B₁ B₂ i₀ j₀, targetSlot_lt hB₂ i₀ j₀⟩ = Z i₀ j₀ := by
  unfold targetDigit
  have hex : ∃ p : Fin B₁ × Fin B₃, targetSlot B₁ B₂ p.1 p.2 = targetSlot B₁ B₂ i₀ j₀ :=
    ⟨(i₀, j₀), rfl⟩
  simp only [hex, ↓reduceDIte]
  have hp : Classical.choose hex = (i₀, j₀) :=
    targetSlot_injective hB₁ hB₂ (Classical.choose_spec hex)
  rw [hp]

lemma targetDigit_lt {B₁ B₂ B₃ R : ℕ} (hR : 0 < R)
    {Z : Fin B₁ → Fin B₃ → ℕ} (hZ : ∀ i j, Z i j < R)
    (t : Fin (B₁ * B₃ * (2 * B₂ - 1))) :
    targetDigit Z t < R := by
  unfold targetDigit
  split_ifs with h
  · exact hZ _ _
  · exact hR

lemma packTarget_eq_radix_sum (R : ℕ) {B₁ B₂ B₃ : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (Z : Fin B₁ → Fin B₃ → ℕ) :
    packTarget R B₁ B₂ Z =
      ∑ t : Fin (B₁ * B₃ * (2 * B₂ - 1)), targetDigit Z t * R ^ t.1 := by
  unfold packTarget
  rw [← Fintype.sum_prod_type (fun p : Fin B₁ × Fin B₃ => Z p.1 p.2 * R ^ targetSlot B₁ B₂ p.1 p.2)]
  symm
  trans (∑ t : Fin (B₁ * B₃ * (2 * B₂ - 1)), ∑ p : Fin B₁ × Fin B₃,
    if targetSlot B₁ B₂ p.1 p.2 = t.1 then Z p.1 p.2 * R ^ t.1 else 0)
  · refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hex : ∃ p : Fin B₁ × Fin B₃, targetSlot B₁ B₂ p.1 p.2 = t.1
    · let p₀ := Classical.choose hex
      have hp₀ : targetSlot B₁ B₂ p₀.1 p₀.2 = t.1 := Classical.choose_spec hex
      rw [Finset.sum_eq_single p₀]
      · unfold targetDigit
        simp [hex, p₀, hp₀]
      · intro p _ hne
        have hne_slot : targetSlot B₁ B₂ p.1 p.2 ≠ t.1 := fun h =>
          hne (targetSlot_injective hB₁ hB₂ (h.trans hp₀.symm))
        simp [hne_slot]
      · intro habs; exact (habs (Finset.mem_univ p₀)).elim
    · rw [Finset.sum_eq_zero]
      · unfold targetDigit; simp [hex]
      · intro p _
        have hne_slot : targetSlot B₁ B₂ p.1 p.2 ≠ t.1 := fun h => hex ⟨p, h⟩
        simp [hne_slot]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    let tₚ : Fin (B₁ * B₃ * (2 * B₂ - 1)) := ⟨targetSlot B₁ B₂ p.1 p.2, targetSlot_lt hB₂ p.1 p.2⟩
    rw [Finset.sum_eq_single tₚ]
    · simp [tₚ]
    · intro t _ hne
      have hne_val : targetSlot B₁ B₂ p.1 p.2 ≠ t.1 := fun h => hne (Fin.ext h.symm)
      simp [hne_val]
    · intro habs; exact (habs (Finset.mem_univ tₚ)).elim

lemma targetMaskNat_eq_packTarget (B₁ B₂ B₃ S : ℕ) :
    targetMaskNat B₁ B₂ B₃ S =
      packTarget (2 ^ S) B₁ B₂ (fun (_ : Fin B₁) (_ : Fin B₃) => 2 ^ S - 1) :=
  rfl

lemma packTarget_lt {R B₁ B₂ B₃ : ℕ} (hR : 0 < R) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    {Z : Fin B₁ → Fin B₃ → ℕ} (hZ : ∀ i j, Z i j < R) :
    packTarget R B₁ B₂ Z < R ^ (B₁ * B₃ * (2 * B₂ - 1)) := by
  rw [packTarget_eq_radix_sum R hB₁ hB₂ Z]
  exact radix_sum_lt hR _ (targetDigit_lt hR hZ)

lemma packTarget_extract {R B₁ B₂ B₃ : ℕ} (hR : 0 < R) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    {Z : Fin B₁ → Fin B₃ → ℕ} (hZ : ∀ i j, Z i j < R)
    (i₀ : Fin B₁) (j₀ : Fin B₃) :
    ((packTarget R B₁ B₂ Z / R ^ targetSlot B₁ B₂ i₀ j₀) % R) = Z i₀ j₀ := by
  rw [packTarget_eq_radix_sum R hB₁ hB₂ Z]
  have hex := radix_extract hR (targetDigit Z) (targetDigit_lt hR hZ)
    ⟨targetSlot B₁ B₂ i₀ j₀, targetSlot_lt hB₂ i₀ j₀⟩
  simpa [targetDigit_at_targetSlot hB₁ hB₂ Z i₀ j₀] using hex

private lemma radix_sum_pow2_testBit {S T : ℕ} (hS : 0 < S)
    (D : Fin T → ℕ) (hD : ∀ t : Fin T, D t < 2 ^ S) (b : ℕ) :
    (∑ t : Fin T, D t * (2 ^ S) ^ t.1).testBit b =
      if h : b / S < T then (D ⟨b / S, h⟩).testBit (b % S) else false := by
  let val := ∑ t : Fin T, D t * (2 ^ S) ^ t.1
  have hlt : val < (2 ^ S) ^ T := radix_sum_lt (Nat.pow_pos (by omega : 0 < 2)) D hD
  rw [← pow_mul] at hlt
  by_cases hb : b / S < T
  · simp only [hb, ↓reduceDIte]
    let t₀ : Fin T := ⟨b / S, hb⟩
    have hb_eq : b = S * t₀.1 + b % S := (Nat.div_add_mod b S).symm
    have hrem : b % S < S := Nat.mod_lt b hS
    have hex := radix_extract (Nat.pow_pos (by omega : 0 < 2)) D hD t₀
    rw [← pow_mul] at hex
    calc
      val.testBit b = val.testBit (S * t₀.1 + b % S) := by rw [← hb_eq]
      _ = (val >>> (S * t₀.1)).testBit (b % S) :=
            (Nat.testBit_shiftRight (x := val) (i := S * t₀.1) (j := b % S)).symm
      _ = (val / 2 ^ (S * t₀.1)).testBit (b % S) := by rw [Nat.shiftRight_eq_div_pow]
      _ = ((val / 2 ^ (S * t₀.1)) % 2 ^ S).testBit (b % S) := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hrem, Bool.true_and]
      _ = (D t₀).testBit (b % S) := by rw [hex]
  · simp only [hb, ↓reduceDIte]
    have hge : S * T ≤ b := by
      have h1 : T ≤ b / S := Nat.le_of_not_lt hb
      calc S * T ≤ S * (b / S) := Nat.mul_le_mul_left S h1
        _ ≤ b := Nat.mul_div_le b S
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge))

/-- Bitwise AND of a 3D Kronecker block product with `targetMaskNat B₁ B₂ B₃ S` zeros out all
non-target cross-slots and leaves `packTarget (2 ^ S) B₁ B₂ (X · Y)` in `ℕ`. -/
theorem nat_land_targetMask_eq_packTarget {B₁ B₂ B₃ M S : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hS : 0 < S) (hR : B₂ * M ^ 2 < 2 ^ S)
    {X : Fin B₁ → Fin B₂ → ℕ} {Y : Fin B₂ → Fin B₃ → ℕ}
    (hX : ∀ i k, X i k ≤ M) (hY : ∀ k j, Y k j ≤ M) :
    (packLeft (2 ^ S) X * packRight (2 ^ S) B₁ Y) &&& targetMaskNat B₁ B₂ B₃ S =
      packTarget (2 ^ S) B₁ B₂ (fun i j => ∑ k : Fin B₂, X i k * Y k j) := by
  have h2S_pos : 0 < 2 ^ S := Nat.pow_pos (by omega)
  have hconv_lt : ∀ t : Fin (B₁ * B₃ * (2 * B₂ - 1)), convDigit X Y t < 2 ^ S :=
    fun t => lt_of_le_of_lt (convDigit_le hX hY t) hR
  have hmask_lt : ∀ i : Fin B₁, ∀ j : Fin B₃, 2 ^ S - 1 < 2 ^ S :=
    fun _ _ => Nat.sub_lt h2S_pos (by omega)
  have hprod_lt : ∀ i : Fin B₁, ∀ j : Fin B₃, (∑ k : Fin B₂, X i k * Y k j) < 2 ^ S := by
    intro i j
    rw [← convDigit_targetSlot hB₂ X Y i j]
    exact hconv_lt _
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and,
    packLeft_mul_packRight_eq_radix_sum (2 ^ S) X Y,
    targetMaskNat_eq_packTarget,
    packTarget_eq_radix_sum (2 ^ S) hB₁ hB₂ (fun _ _ => 2 ^ S - 1),
    packTarget_eq_radix_sum (2 ^ S) hB₁ hB₂ (fun i j => ∑ k : Fin B₂, X i k * Y k j),
    radix_sum_pow2_testBit hS _ hconv_lt b,
    radix_sum_pow2_testBit hS _ (targetDigit_lt h2S_pos hmask_lt) b,
    radix_sum_pow2_testBit hS _ (targetDigit_lt h2S_pos hprod_lt) b]
  by_cases hb : b / S < B₁ * B₃ * (2 * B₂ - 1)
  · simp only [hb, ↓reduceDIte]
    have hrem : b % S < S := Nat.mod_lt b hS
    unfold targetDigit
    dsimp only
    by_cases hex : ∃ p : Fin B₁ × Fin B₃, targetSlot B₁ B₂ p.1 p.2 = b / S
    · simp only [hex, ↓reduceDIte]
      let p₀ := Classical.choose hex
      have hp₀ : targetSlot B₁ B₂ p₀.1 p₀.2 = b / S := Classical.choose_spec hex
      have ht₀_eq : (⟨b / S, hb⟩ : Fin (B₁ * B₃ * (2 * B₂ - 1))) =
          ⟨targetSlot B₁ B₂ p₀.1 p₀.2, targetSlot_lt hB₂ p₀.1 p₀.2⟩ :=
        Fin.ext hp₀.symm
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hrem, Bool.and_true, ht₀_eq,
        convDigit_targetSlot hB₂ X Y p₀.1 p₀.2]
    · simp only [hex, ↓reduceDIte, Nat.zero_testBit, Bool.and_false]
  · simp [hb]

/-- `BitVec W` version of `nat_land_targetMask_eq_packTarget` when `B₁ * B₃ * (2 * B₂ - 1) * S ≤ W`. -/
theorem bitvec_mul_and_targetMask_eq_packTarget {B₁ B₂ B₃ M S W : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hS : 0 < S) (hR : B₂ * M ^ 2 < 2 ^ S)
    (hW : B₁ * B₃ * (2 * B₂ - 1) * S ≤ W)
    {X : Fin B₁ → Fin B₂ → ℕ} {Y : Fin B₂ → Fin B₃ → ℕ}
    (hX : ∀ i k, X i k ≤ M) (hY : ∀ k j, Y k j ≤ M) :
    (BitVec.ofNat W (packLeft (2 ^ S) X) * BitVec.ofNat W (packRight (2 ^ S) B₁ Y)) &&&
        BitVec.ofNat W (targetMaskNat B₁ B₂ B₃ S) =
      BitVec.ofNat W (packTarget (2 ^ S) B₁ B₂ (fun i j => ∑ k : Fin B₂, X i k * Y k j)) := by
  have hprod_lt : packLeft (2 ^ S) X * packRight (2 ^ S) B₁ Y < 2 ^ W := by
    have h1 := (kronecker3D_single_mul_extracts_matmul hB₂ hR hX hY).1
    rw [← pow_mul, mul_comm S] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hW)
  have hmask_lt : targetMaskNat B₁ B₂ B₃ S < 2 ^ W := by
    have h2S_pos : 0 < 2 ^ S := Nat.pow_pos (by omega)
    have h1 : targetMaskNat B₁ B₂ B₃ S < (2 ^ S) ^ (B₁ * B₃ * (2 * B₂ - 1)) :=
      packTarget_lt h2S_pos hB₁ hB₂ (fun _ _ => Nat.sub_lt h2S_pos (by omega))
    rw [← pow_mul, mul_comm S] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hW)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.mul_mod, Nat.mod_eq_of_lt hprod_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask_lt,
    nat_land_targetMask_eq_packTarget hB₁ hB₂ hS hR hX hY,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h2S_pos : 0 < 2 ^ S := Nat.pow_pos (by omega)
  have h1 : packTarget (2 ^ S) B₁ B₂ (fun i j => ∑ k : Fin B₂, X i k * Y k j) <
      (2 ^ S) ^ (B₁ * B₃ * (2 * B₂ - 1)) :=
    packTarget_lt h2S_pos hB₁ hB₂ fun i j => by
      rw [← convDigit_targetSlot hB₂ X Y i j]
      exact lt_of_le_of_lt (convDigit_le hX hY _) hR
  rw [← pow_mul, mul_comm S] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hW)

/-- Exact `BitVec W` slot extraction from `packTarget (2 ^ S) B₁ B₂ Z` via `>>>` and `&&&`. -/
theorem bitvec_extract_packTarget {B₁ B₂ B₃ S W : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hW : B₁ * B₃ * (2 * B₂ - 1) * S ≤ W)
    {Z : Fin B₁ → Fin B₃ → ℕ} (hZ : ∀ i j, Z i j < 2 ^ S)
    (i₀ : Fin B₁) (j₀ : Fin B₃) :
    ((BitVec.ofNat W (packTarget (2 ^ S) B₁ B₂ Z) >>> (targetSlot B₁ B₂ i₀ j₀ * S)) &&&
        BitVec.ofNat W (2 ^ S - 1)) =
      BitVec.ofNat W (Z i₀ j₀) := by
  have h2S_pos : 0 < 2 ^ S := Nat.pow_pos (by omega)
  have hSW : S ≤ W := by
    have hB₃ : 1 ≤ B₃ := Nat.succ_le_of_lt (Fin.pos j₀)
    have hprod : 1 ≤ B₁ * B₃ * (2 * B₂ - 1) :=
      Nat.mul_pos (Nat.mul_pos hB₁ hB₃) (by omega)
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ B₁ * B₃ * (2 * B₂ - 1) * S := Nat.mul_le_mul_right S hprod
      _ ≤ W := hW
  have h2SW : 2 ^ S ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hSW
  have hpt_lt : packTarget (2 ^ S) B₁ B₂ Z < 2 ^ W := by
    have h1 := packTarget_lt h2S_pos hB₁ hB₂ hZ
    rw [← pow_mul, mul_comm S] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hW)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hpt_lt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.sub_lt h2S_pos (by omega)) h2SW),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (hZ i₀ j₀) h2SW),
    Nat.shiftRight_eq_div_pow, mul_comm (targetSlot B₁ B₂ i₀ j₀) S, pow_mul,
    Nat.and_two_pow_sub_one_eq_mod]
  exact packTarget_extract h2S_pos hB₁ hB₂ hZ i₀ j₀

/-! ### Dual-unsigned packed block representation & Yates `k`-stage tensor-power butterfly -/

/-- Dual-unsigned `(wp, wm)` representation of a signed `B × B` block `X : Fin B → Fin B → ℤ`
under a general packing map `pack : (Fin B → Fin B → ℕ) → ℕ`. -/
def DualPacked {B : ℕ} (pack : (Fin B → Fin B → ℕ) → ℕ)
    (Bound wp wm : ℕ) (X : Fin B → Fin B → ℤ) : Prop :=
  ∃ Xp Xm : Fin B → Fin B → ℕ,
    wp = pack Xp ∧ wm = pack Xm ∧
    (∀ i j, Xp i j ≤ Bound ∧ Xm i j ≤ Bound) ∧
    ∀ i j, X i j = (Xp i j : ℤ) - (Xm i j : ℤ)

lemma dualPacked_zero {B : ℕ} (pack : (Fin B → Fin B → ℕ) → ℕ)
    (hz : pack (fun _ _ => 0) = 0) :
    DualPacked pack 0 0 0 (fun _ _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ => 0, hz.symm, hz.symm, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl⟩

lemma dualPacked_mono {B : ℕ} {pack : (Fin B → Fin B → ℕ) → ℕ}
    {Bound₁ Bound₂ wp wm : ℕ} {X : Fin B → Fin B → ℤ}
    (hle : Bound₁ ≤ Bound₂) (h : DualPacked pack Bound₁ wp wm X) :
    DualPacked pack Bound₂ wp wm X := by
  rcases h with ⟨Xp, Xm, hwp, hwm, hbnd, hdiff⟩
  exact ⟨Xp, Xm, hwp, hwm, fun i j => ⟨(hbnd i j).1.trans hle, (hbnd i j).2.trans hle⟩, hdiff⟩

/-- Signed scalar multiplication + addition on dual-unsigned packed words without inter-slot
carries or borrows (valid for `packLeft R`, `packRight R B`, and `packTarget R B B`). -/
lemma dualPacked_add_smul {B : ℕ} (pack : (Fin B → Fin B → ℕ) → ℕ)
    (hadd : ∀ U V, pack (fun i j => U i j + V i j) = pack U + pack V)
    (hsmul : ∀ c U, pack (fun i j => c * U i j) = c * pack U)
    {B_acc B_x wp_acc wm_acc wp_x wm_x : ℕ}
    {Acc X : Fin B → Fin B → ℤ} (c : ℤ)
    (hAcc : DualPacked pack B_acc wp_acc wm_acc Acc)
    (hX : DualPacked pack B_x wp_x wm_x X) :
    let cp : ℕ := c.toNat
    let cm : ℕ := (-c).toNat
    DualPacked pack (B_acc + c.natAbs * B_x)
      (wp_acc + cp * wp_x + cm * wm_x)
      (wm_acc + cp * wm_x + cm * wp_x)
      (fun i j => Acc i j + c * X i j) := by
  intro cp cm
  rcases hAcc with ⟨Ap, Am, hAp, hAm, hbA, hdA⟩
  rcases hX with ⟨Xp, Xm, hXp, hXm, hbX, hdX⟩
  have hc_split : (cp : ℤ) - (cm : ℤ) = c := by
    dsimp [cp, cm]; omega
  have hc_sum : cp + cm = c.natAbs := by
    dsimp [cp, cm]; omega
  refine ⟨fun i j => Ap i j + (cp * Xp i j + cm * Xm i j),
          fun i j => Am i j + (cp * Xm i j + cm * Xp i j),
          ?_, ?_, ?_, ?_⟩
  · rw [hadd, hadd, hsmul, hsmul, ← hAp, ← hXp, ← hXm, Nat.add_assoc]
  · rw [hadd, hadd, hsmul, hsmul, ← hAm, ← hXm, ← hXp, Nat.add_assoc]
  · intro i j
    rcases hbA i j with ⟨h1, h2⟩
    rcases hbX i j with ⟨h3, h4⟩
    constructor
    · calc Ap i j + (cp * Xp i j + cm * Xm i j)
          ≤ B_acc + (cp * B_x + cm * B_x) :=
            Nat.add_le_add h1 (Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h4))
        _ = B_acc + (cp + cm) * B_x := by ring
        _ = B_acc + c.natAbs * B_x := by rw [hc_sum]
    · calc Am i j + (cp * Xm i j + cm * Xp i j)
          ≤ B_acc + (cp * B_x + cm * B_x) :=
            Nat.add_le_add h2 (Nat.add_le_add (Nat.mul_le_mul_left _ h4) (Nat.mul_le_mul_left _ h3))
        _ = B_acc + (cp + cm) * B_x := by ring
        _ = B_acc + c.natAbs * B_x := by rw [hc_sum]
  · intro i j
    dsimp only
    rw [hdA i j, hdX i j, ← hc_split]
    push_cast
    ring

/-- Pointwise 4-way target-masked 3D Kronecker block multiplication bridging
`DualPacked (packLeft (2^S))` and `DualPacked (packRight (2^S) B)` to
`DualPacked (packTarget (2^S) B B)` in `BitVec W`. -/
theorem dualPacked_fourWay_targetMul {B M_U M_V S W : ℕ}
    (hB : 0 < B) (hS : 0 < S)
    (hR : B * (max M_U M_V) ^ 2 < 2 ^ S)
    (hW : B * B * (2 * B - 1) * S ≤ W)
    {up um vp vm : ℕ} {X Y : Fin B → Fin B → ℤ}
    (hX : DualPacked (packLeft (2 ^ S)) M_U up um X)
    (hY : DualPacked (packRight (2 ^ S) B) M_V vp vm Y) :
    ∃ zp zm : ℕ,
      DualPacked (packTarget (2 ^ S) B B) (2 * B * M_U * M_V) zp zm
        (fun i j => ∑ k : Fin B, X i k * Y k j) ∧
      ((BitVec.ofNat W up * BitVec.ofNat W vp) &&& BitVec.ofNat W (targetMaskNat B B B S)) +
        ((BitVec.ofNat W um * BitVec.ofNat W vm) &&& BitVec.ofNat W (targetMaskNat B B B S)) =
          BitVec.ofNat W zp ∧
      ((BitVec.ofNat W up * BitVec.ofNat W vm) &&& BitVec.ofNat W (targetMaskNat B B B S)) +
        ((BitVec.ofNat W um * BitVec.ofNat W vp) &&& BitVec.ofNat W (targetMaskNat B B B S)) =
          BitVec.ofNat W zm := by
  rcases hX with ⟨Xp, Xm, rfl, rfl, hbX, hdX⟩
  rcases hY with ⟨Yp, Ym, rfl, rfl, hbY, hdY⟩
  let M := max M_U M_V
  have hXpM : ∀ i k, Xp i k ≤ M := fun i k => (hbX i k).1.trans (le_max_left _ _)
  have hXmM : ∀ i k, Xm i k ≤ M := fun i k => (hbX i k).2.trans (le_max_left _ _)
  have hYpM : ∀ k j, Yp k j ≤ M := fun k j => (hbY k j).1.trans (le_max_right _ _)
  have hYmM : ∀ k j, Ym k j ≤ M := fun k j => (hbY k j).2.trans (le_max_right _ _)
  let Zp : Fin B → Fin B → ℕ := fun i j =>
    (∑ k : Fin B, Xp i k * Yp k j) + (∑ k : Fin B, Xm i k * Ym k j)
  let Zm : Fin B → Fin B → ℕ := fun i j =>
    (∑ k : Fin B, Xp i k * Ym k j) + (∑ k : Fin B, Xm i k * Yp k j)
  refine ⟨packTarget (2 ^ S) B B Zp, packTarget (2 ^ S) B B Zm,
    ⟨Zp, Zm, rfl, rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    have hsum_le : ∀ (A₁ A₂ : Fin B → Fin B → ℕ),
        (∀ k, A₁ i k ≤ M_U) → (∀ k, A₂ k j ≤ M_V) →
        (∑ k : Fin B, A₁ i k * A₂ k j) ≤ B * M_U * M_V := by
      intro A₁ A₂ h1 h2
      calc (∑ k : Fin B, A₁ i k * A₂ k j)
          ≤ ∑ _k : Fin B, M_U * M_V :=
            Finset.sum_le_sum fun k _ => Nat.mul_le_mul (h1 k) (h2 k)
        _ = B * (M_U * M_V) := by simp
        _ = B * M_U * M_V := by ring
    have h1 := hsum_le Xp Yp (fun k => (hbX i k).1) (fun k => (hbY k j).1)
    have h2 := hsum_le Xm Ym (fun k => (hbX i k).2) (fun k => (hbY k j).2)
    have h3 := hsum_le Xp Ym (fun k => (hbX i k).1) (fun k => (hbY k j).2)
    have h4 := hsum_le Xm Yp (fun k => (hbX i k).2) (fun k => (hbY k j).1)
    dsimp [Zp, Zm]
    exact ⟨by linarith, by linarith⟩
  · intro i j
    dsimp [Zp, Zm]
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdX i k, hdY k j]
    ring
  · rw [bitvec_mul_and_targetMask_eq_packTarget hB hB hS hR hW hXpM hYpM,
        bitvec_mul_and_targetMask_eq_packTarget hB hB hS hR hW hXmM hYmM,
        ← BitVec.ofNat_add, ← packTarget_add]
  · rw [bitvec_mul_and_targetMask_eq_packTarget hB hB hS hR hW hXpM hYmM,
        bitvec_mul_and_targetMask_eq_packTarget hB hB hS hR hW hXmM hYpM,
        ← BitVec.ofNat_add, ← packTarget_add]

/-- Stage `s` of Yates's non-recursive tensor-power butterfly transforming a base-`d_in` array
slice into a base-`d_out` array slice along `Φ : Fin d_out → Fin d_in → ℤ`. -/
def yatesSingleStage (d_out d_in : ℕ) (hd_out : 0 < d_out)
    (Φ : Fin d_out → Fin d_in → ℤ) (s : ℕ) (F : ℕ → ℤ) (addr : ℕ) : ℤ :=
  let α := addr % (d_out ^ s)
  let q := addr / (d_out ^ s)
  let ρ : Fin d_out := ⟨q % d_out, Nat.mod_lt q hd_out⟩
  let β := q / d_out
  ∑ d₀ : Fin d_in, Φ ρ d₀ * F (α + d_out ^ s * (d₀.1 + d_in * β))

lemma yatesSingleStage_apply {d_out d_in : ℕ} (hd_out : 0 < d_out)
    (Φ : Fin d_out → Fin d_in → ℤ) (s : ℕ) (F : ℕ → ℤ)
    {α : ℕ} (β : ℕ) (hα : α < d_out ^ s) (ρ : Fin d_out) :
    yatesSingleStage d_out d_in hd_out Φ s F (α + d_out ^ s * (ρ.1 + d_out * β)) =
      ∑ d₀ : Fin d_in, Φ ρ d₀ * F (α + d_out ^ s * (d₀.1 + d_in * β)) := by
  unfold yatesSingleStage
  have hpow : 0 < d_out ^ s := Nat.pow_pos hd_out
  have hmod1 : (α + d_out ^ s * (ρ.1 + d_out * β)) % (d_out ^ s) = α := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hα]
  have hdiv1 : (α + d_out ^ s * (ρ.1 + d_out * β)) / (d_out ^ s) = ρ.1 + d_out * β := by
    rw [Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hα, zero_add]
  have hmod2 : (ρ.1 + d_out * β) % d_out = ρ.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ρ.2]
  have hdiv2 : (ρ.1 + d_out * β) / d_out = β := by
    rw [Nat.add_mul_div_left _ _ hd_out, Nat.div_eq_of_lt ρ.2, zero_add]
  dsimp only
  simp only [hmod1, hdiv1, hmod2, hdiv2, Fin.eta]

/-- Execute `s` consecutive Yates stages `0, 1, …, s - 1`. -/
def yatesRun (d_out d_in : ℕ) (hd_out : 0 < d_out)
    (Φ : Fin d_out → Fin d_in → ℤ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, F => F
  | s + 1, F => yatesSingleStage d_out d_in hd_out Φ s (yatesRun d_out d_in hd_out Φ s F)

lemma yatesRun_zero_fn {d_out d_in : ℕ} (hd_out : 0 < d_out)
    (Φ : Fin d_out → Fin d_in → ℤ) :
    ∀ (s : ℕ) (addr : ℕ), yatesRun d_out d_in hd_out Φ s (fun _ => 0) addr = 0
  | 0, _ => rfl
  | s + 1, addr => by
    simp only [yatesRun, yatesSingleStage, yatesRun_zero_fn hd_out Φ s, mul_zero,
      Finset.sum_const_zero]

lemma yatesRun_add {d_out d_in : ℕ} (hd_out : 0 < d_out)
    (Φ : Fin d_out → Fin d_in → ℤ) (F₁ F₂ : ℕ → ℤ) :
    ∀ (s : ℕ) (addr : ℕ),
      yatesRun d_out d_in hd_out Φ s (fun x => F₁ x + F₂ x) addr =
        yatesRun d_out d_in hd_out Φ s F₁ addr + yatesRun d_out d_in hd_out Φ s F₂ addr
  | 0, _ => rfl
  | s + 1, addr => by
    simp only [yatesRun, yatesSingleStage]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [yatesRun_add hd_out Φ F₁ F₂ s, mul_add]

lemma yatesRun_smul {d_out d_in : ℕ} (hd_out : 0 < d_out)
    (Φ : Fin d_out → Fin d_in → ℤ) (c : ℤ) (F : ℕ → ℤ) :
    ∀ (s : ℕ) (addr : ℕ),
      yatesRun d_out d_in hd_out Φ s (fun x => c * F x) addr =
        c * yatesRun d_out d_in hd_out Φ s F addr
  | 0, _ => rfl
  | s + 1, addr => by
    simp only [yatesRun, yatesSingleStage, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [yatesRun_smul hd_out Φ c F s]
    ring

lemma yatesRun_sum {ι : Type*} {d_out d_in : ℕ} (hd_out : 0 < d_out)
    (Φ : Fin d_out → Fin d_in → ℤ) (S : Finset ι) (F : ι → ℕ → ℤ) (s addr : ℕ) :
    yatesRun d_out d_in hd_out Φ s (fun x => ∑ a ∈ S, F a x) addr =
      ∑ a ∈ S, yatesRun d_out d_in hd_out Φ s (F a) addr := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using yatesRun_zero_fn hd_out Φ s addr
  | @insert b T hb ih =>
    have hfn : (fun x => ∑ a ∈ insert b T, F a x) =
        (fun x => F b x + ∑ a ∈ T, F a x) := by
      funext x; exact Finset.sum_insert hb
    rw [hfn, yatesRun_add hd_out Φ, ih, Finset.sum_insert hb]

/-- High-digit shift invariance of `yatesRun`: stages `0 .. s - 1` transform the lower `s` digits
independently of any leading digit block `γ`. -/
lemma yatesRun_shift {d_out d_in : ℕ} (hd_out : 0 < d_out)
    (Φ : Fin d_out → Fin d_in → ℤ) :
    ∀ (s : ℕ) (F : ℕ → ℤ) {α : ℕ} (_hα : α < d_out ^ s) (γ : ℕ),
      yatesRun d_out d_in hd_out Φ s F (α + d_out ^ s * γ) =
        yatesRun d_out d_in hd_out Φ s (fun x => F (x + d_in ^ s * γ)) α
  | 0, F, α, hα, γ => by
    have hα0 : α = 0 := by simpa using hα
    subst hα0; simp [yatesRun]
  | s + 1, F, α, hα, γ => by
    have hpow : 0 < d_out ^ s := Nat.pow_pos hd_out
    let α₀ : ℕ := α % d_out ^ s
    have hα₀ : α₀ < d_out ^ s := Nat.mod_lt α hpow
    have hρ_lt : α / d_out ^ s < d_out := by
      rw [Nat.div_lt_iff_lt_mul hpow, ← pow_succ']
      exact hα
    let ρ : Fin d_out := ⟨α / d_out ^ s, hρ_lt⟩
    have hα_split : α = α₀ + d_out ^ s * ρ.1 := (Nat.mod_add_div α (d_out ^ s)).symm
    have haddr1 : α + d_out ^ (s + 1) * γ = α₀ + d_out ^ s * (ρ.1 + d_out * γ) := by
      calc α + d_out ^ (s + 1) * γ
          = (α₀ + d_out ^ s * ρ.1) + (d_out ^ s * d_out) * γ := by rw [← hα_split, pow_succ]
        _ = α₀ + d_out ^ s * (ρ.1 + d_out * γ) := by ring
    have haddr2 : α = α₀ + d_out ^ s * (ρ.1 + d_out * 0) := by
      simpa using hα_split
    rw [yatesRun, haddr1, yatesSingleStage_apply hd_out Φ s _ γ hα₀ ρ]
    conv_rhs =>
      rw [yatesRun, haddr2, yatesSingleStage_apply hd_out Φ s _ 0 hα₀ ρ]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    congr 1
    rw [yatesRun_shift hd_out Φ s F hα₀ (d₀.1 + d_in * γ)]
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [yatesRun_shift hd_out Φ s (fun x => F (x + d_in ^ (s + 1) * γ)) hα₀ d₀.1]
    have hfn : (fun x => F (x + d_in ^ s * (d₀.1 + d_in * γ))) =
        (fun x => F ((x + d_in ^ s * d₀.1) + d_in ^ (s + 1) * γ)) := by
      funext x; congr 1; rw [pow_succ]; ring
    rw [hfn]

/-- Decode `d : Fin (K₀ * K₀)` into `(d / K₀, d % K₀) : Fin K₀ × Fin K₀`. -/
def decodeDigitPair {K₀ : ℕ} (hK₀ : 0 < K₀) (d : Fin (K₀ * K₀)) : Fin K₀ × Fin K₀ :=
  (⟨d.1 / K₀, (Nat.div_lt_iff_lt_mul hK₀).mpr d.2⟩, ⟨d.1 % K₀, Nat.mod_lt d.1 hK₀⟩)

/-- Encode `(p, q) : Fin K₀ × Fin K₀` into `p * K₀ + q : Fin (K₀ * K₀)`. -/
def encodeDigitPair {K₀ : ℕ} (pq : Fin K₀ × Fin K₀) : Fin (K₀ * K₀) :=
  ⟨pq.1.1 * K₀ + pq.2.1, by
    have h1 : pq.1.1 + 1 ≤ K₀ := pq.1.2
    have h2 : pq.2.1 < K₀ := pq.2.2
    nlinarith⟩

lemma decode_encodeDigitPair {K₀ : ℕ} (hK₀ : 0 < K₀) (pq : Fin K₀ × Fin K₀) :
    decodeDigitPair hK₀ (encodeDigitPair pq) = pq := by
  rcases pq with ⟨p, q⟩
  unfold decodeDigitPair encodeDigitPair
  dsimp only
  have hdiv : (p.1 * K₀ + q.1) / K₀ = p.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK₀, Nat.div_eq_of_lt q.2, zero_add]
  have hmod : (p.1 * K₀ + q.1) % K₀ = q.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2]
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

lemma encode_decodeDigitPair {K₀ : ℕ} (hK₀ : 0 < K₀) (d : Fin (K₀ * K₀)) :
    encodeDigitPair (decodeDigitPair hK₀ d) = d := by
  unfold decodeDigitPair encodeDigitPair
  apply Fin.ext
  dsimp only
  rw [mul_comm _ K₀]
  exact Nat.div_add_mod d.1 K₀

/-- Little-endian base-`K₀²` interleaving of two `k`-digit base-`K₀` indices `(P, Q)`. -/
def interleaveDigits (K₀ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, P, Q =>
      ((P % K₀) * K₀ + (Q % K₀)) + (K₀ * K₀) * interleaveDigits K₀ k (P / K₀) (Q / K₀)

lemma interleaveDigits_lt {K₀ : ℕ} (hK₀ : 0 < K₀) :
    ∀ (k P Q : ℕ), interleaveDigits K₀ k P Q < (K₀ * K₀) ^ k
  | 0, _, _ => by simp [interleaveDigits]
  | k + 1, P, Q => by
    simp only [interleaveDigits]
    have hp : P % K₀ < K₀ := Nat.mod_lt P hK₀
    have hq : Q % K₀ < K₀ := Nat.mod_lt Q hK₀
    have hlow : (P % K₀) * K₀ + (Q % K₀) < K₀ * K₀ := by
      have hp1 : P % K₀ + 1 ≤ K₀ := hp
      nlinarith
    have hih : interleaveDigits K₀ k (P / K₀) (Q / K₀) ≤ (K₀ * K₀) ^ k - 1 :=
      Nat.le_sub_one_of_lt (interleaveDigits_lt hK₀ k _ _)
    have hmul : (K₀ * K₀) * interleaveDigits K₀ k (P / K₀) (Q / K₀) ≤
        (K₀ * K₀) * ((K₀ * K₀) ^ k - 1) := Nat.mul_le_mul_left _ hih
    have hpow : (K₀ * K₀) + (K₀ * K₀) * ((K₀ * K₀) ^ k - 1) = (K₀ * K₀) ^ (k + 1) := by
      have hpos : 1 ≤ (K₀ * K₀) ^ k := Nat.pow_pos (Nat.mul_pos hK₀ hK₀)
      calc (K₀ * K₀) + (K₀ * K₀) * ((K₀ * K₀) ^ k - 1)
          = (K₀ * K₀) * (1 + ((K₀ * K₀) ^ k - 1)) := by ring
        _ = (K₀ * K₀) * (K₀ * K₀) ^ k := by rw [Nat.add_sub_of_le hpos]
        _ = (K₀ * K₀) ^ (k + 1) := by rw [pow_succ, mul_comm]
    omega

lemma interleaveDigits_top_split {K₀ : ℕ} (hK₀ : 0 < K₀) :
    ∀ (k : ℕ) {P' Q' : ℕ}, P' < K₀ ^ k → Q' < K₀ ^ k →
      ∀ (p_top q_top : Fin K₀),
        interleaveDigits K₀ (k + 1) (P' + K₀ ^ k * p_top.1) (Q' + K₀ ^ k * q_top.1) =
          interleaveDigits K₀ k P' Q' +
            (K₀ * K₀) ^ k * (encodeDigitPair (p_top, q_top)).1
  | 0, P', Q', hP', hQ', p_top, q_top => by
    have hP0 : P' = 0 := by simpa using hP'
    have hQ0 : Q' = 0 := by simpa using hQ'
    subst hP0 hQ0
    simp only [interleaveDigits, encodeDigitPair, pow_zero, one_mul, zero_add, mul_zero, add_zero,
      Nat.mod_eq_of_lt p_top.2, Nat.mod_eq_of_lt q_top.2]
  | k + 1, P', Q', hP', hQ', p_top, q_top => by
    have hsplit_mod_div : ∀ (X : ℕ) (x : Fin K₀),
        (X + K₀ ^ (k + 1) * x.1) % K₀ = X % K₀ ∧
        (X + K₀ ^ (k + 1) * x.1) / K₀ = X / K₀ + K₀ ^ k * x.1 := by
      intro X x
      have hrew : X + K₀ ^ (k + 1) * x.1 = X + K₀ * (K₀ ^ k * x.1) := by
        rw [pow_succ]; ring
      rw [hrew]
      refine ⟨Nat.add_mul_mod_self_left _ _ _, ?_⟩
      rw [Nat.add_mul_div_left _ _ hK₀]
    rcases hsplit_mod_div P' p_top with ⟨hPm, hPd⟩
    rcases hsplit_mod_div Q' q_top with ⟨hQm, hQd⟩
    have hPd_lt : P' / K₀ < K₀ ^ k := by
      rw [Nat.div_lt_iff_lt_mul hK₀, ← pow_succ]; exact hP'
    have hQd_lt : Q' / K₀ < K₀ ^ k := by
      rw [Nat.div_lt_iff_lt_mul hK₀, ← pow_succ]; exact hQ'
    conv_lhs =>
      unfold interleaveDigits
      rw [hPm, hQm, hPd, hQd,
        interleaveDigits_top_split hK₀ k hPd_lt hQd_lt p_top q_top]
    conv_rhs => unfold interleaveDigits
    rw [pow_succ]
    ring

private lemma sum_range_pow_succ_split {K₀ k : ℕ} (hK₀ : 0 < K₀) (f : ℕ → ℤ) :
    (∑ Q ∈ Finset.range (K₀ ^ (k + 1)), f Q) =
      ∑ q_top : Fin K₀, ∑ Q' ∈ Finset.range (K₀ ^ k), f (Q' + K₀ ^ k * q_top.1) := by
  have hpow : 0 < K₀ ^ k := Nat.pow_pos hK₀
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun Q hQ => (⟨Q / K₀ ^ k, ?_⟩, Q % K₀ ^ k))
    (fun p _ => p.2 + K₀ ^ k * p.1.1)
    ?_ ?_ ?_ ?_ ?_
  · rw [Finset.mem_range] at hQ
    rwa [Nat.div_lt_iff_lt_mul hpow, ← pow_succ']
  · intro Q hQ
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact Nat.mod_lt Q hpow
  · rintro ⟨q_top, Q'⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp
    rw [Finset.mem_range, pow_succ]
    have hq1 : q_top.1 + 1 ≤ K₀ := q_top.2
    nlinarith
  · intro Q _
    exact Nat.mod_add_div Q (K₀ ^ k)
  · rintro ⟨q_top, Q'⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp
    have hd : (Q' + K₀ ^ k * q_top.1) / K₀ ^ k = q_top.1 := by
      rw [Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hp, zero_add]
    have hm : (Q' + K₀ ^ k * q_top.1) % K₀ ^ k = Q' := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
    exact Prod.ext (Fin.ext hd) hm
  · intro Q _
    rw [Nat.mod_add_div]

/-- **Tensor-Power Block Matrix-Multiplication Identity via Three Yates Butterflies**:
Given `S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀)` (`K₀ > 0`, `r₀ > 0`) and `B × B`
block grids `A_blk, B_blk : ℕ → Fin B → Fin B → ℤ` indexed via `interleaveDigits K₀ k`, encoding
`A_blk` and `B_blk` by `k`-stage Yates butterflies, multiplying pointwise as `B × B` matrices, and
decoding by a `k`-stage Yates butterfly produces `(S₀.scale ^ k : ℤ)` times the exact `K₀^k × K₀^k`
block-matrix product at every block `(I_blk, K_blk) < K₀^k × K₀^k` and entry `(i₀, j₀)`. -/
theorem scaledScheme_yates_block_matmul_ident {K₀ r₀ B : ℕ}
    (hK₀ : 0 < K₀) (hr₀ : 0 < r₀)
    (S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀)) :
    ∀ (k : ℕ) (A_blk B_blk : ℕ → Fin B → Fin B → ℤ)
      {I_blk K_blk : ℕ}, I_blk < K₀ ^ k → K_blk < K₀ ^ k →
      ∀ (i₀ j₀ : Fin B),
        yatesRun (K₀ * K₀) r₀ (Nat.mul_pos hK₀ hK₀)
            (fun d ρ => S₀.w ρ (decodeDigitPair hK₀ d)) k
            (fun α => ∑ l : Fin B,
              yatesRun r₀ (K₀ * K₀) hr₀ (fun ρ d => S₀.u ρ (decodeDigitPair hK₀ d)) k
                (fun idx => A_blk idx i₀ l) α *
              yatesRun r₀ (K₀ * K₀) hr₀ (fun ρ d => S₀.v ρ (decodeDigitPair hK₀ d)) k
                (fun idx => B_blk idx l j₀) α)
            (interleaveDigits K₀ k I_blk K_blk) =
          ((S₀.scale : ℤ) ^ k) *
            ∑ Q_blk ∈ Finset.range (K₀ ^ k), ∑ l : Fin B,
              A_blk (interleaveDigits K₀ k I_blk Q_blk) i₀ l *
              B_blk (interleaveDigits K₀ k Q_blk K_blk) l j₀ := by
  intro k
  induction k with
  | zero =>
    intro A_blk B_blk I_blk K_blk hI hK i₀ j₀
    have hI0 : I_blk = 0 := by simpa using hI
    have hK0 : K_blk = 0 := by simpa using hK
    subst hI0 hK0
    simp [yatesRun, interleaveDigits]
  | succ k ih =>
    intro A_blk B_blk I_blk K_blk hI hK i₀ j₀
    have hpowK : 0 < K₀ ^ k := Nat.pow_pos hK₀
    have hM₀ : 0 < K₀ * K₀ := Nat.mul_pos hK₀ hK₀
    let I' := I_blk % K₀ ^ k
    let K' := K_blk % K₀ ^ k
    have hI' : I' < K₀ ^ k := Nat.mod_lt I_blk hpowK
    have hK' : K' < K₀ ^ k := Nat.mod_lt K_blk hpowK
    let i_top : Fin K₀ := ⟨I_blk / K₀ ^ k, by
      rwa [Nat.div_lt_iff_lt_mul hpowK, ← pow_succ']⟩
    let k_top : Fin K₀ := ⟨K_blk / K₀ ^ k, by
      rwa [Nat.div_lt_iff_lt_mul hpowK, ← pow_succ']⟩
    have hI_eq : I_blk = I' + K₀ ^ k * i_top.1 := (Nat.mod_add_div I_blk (K₀ ^ k)).symm
    have hK_eq : K_blk = K' + K₀ ^ k * k_top.1 := (Nat.mod_add_div K_blk (K₀ ^ k)).symm
    let e_top : Fin (K₀ * K₀) := encodeDigitPair (i_top, k_top)
    have hinter_out :
        interleaveDigits K₀ (k + 1) I_blk K_blk =
          interleaveDigits K₀ k I' K' +
            (K₀ * K₀) ^ k * (e_top.1 + (K₀ * K₀) * 0) := by
      rw [hI_eq, hK_eq, interleaveDigits_top_split hK₀ k hI' hK' i_top k_top]
      simp [e_top]
    let Φ_U : Fin r₀ → Fin (K₀ * K₀) → ℤ := fun ρ d => S₀.u ρ (decodeDigitPair hK₀ d)
    let Φ_V : Fin r₀ → Fin (K₀ * K₀) → ℤ := fun ρ d => S₀.v ρ (decodeDigitPair hK₀ d)
    let Ψ_W : Fin (K₀ * K₀) → Fin r₀ → ℤ := fun d ρ => S₀.w ρ (decodeDigitPair hK₀ d)
    let H_next : ℕ → ℤ := fun α => ∑ l : Fin B,
      yatesRun r₀ (K₀ * K₀) hr₀ Φ_U (k + 1) (fun idx => A_blk idx i₀ l) α *
      yatesRun r₀ (K₀ * K₀) hr₀ Φ_V (k + 1) (fun idx => B_blk idx l j₀) α
    change yatesRun (K₀ * K₀) r₀ hM₀ Ψ_W (k + 1) H_next
        (interleaveDigits K₀ (k + 1) I_blk K_blk) = _
    rw [yatesRun, hinter_out,
      yatesSingleStage_apply hM₀ Ψ_W k _ 0 (interleaveDigits_lt hK₀ k I' K') e_top]
    have hshift_W : ∀ ρ_top : Fin r₀,
        yatesRun (K₀ * K₀) r₀ hM₀ Ψ_W k H_next
            (interleaveDigits K₀ k I' K' + (K₀ * K₀) ^ k * (ρ_top.1 + r₀ * 0)) =
          yatesRun (K₀ * K₀) r₀ hM₀ Ψ_W k
            (fun α' => H_next (α' + r₀ ^ k * ρ_top.1))
            (interleaveDigits K₀ k I' K') := by
      intro ρ_top
      simp only [Nat.mul_zero, Nat.add_zero]
      exact yatesRun_shift hM₀ Ψ_W k H_next (interleaveDigits_lt hK₀ k I' K') ρ_top.1
    simp_rw [hshift_W]
    -- Expand `H_next (α' + r₀^k * ρ_top.1)` via `yatesRun_shift` on `Φ_U` and `Φ_V`.
    have hH_expand : ∀ (ρ_top : Fin r₀),
        yatesRun (K₀ * K₀) r₀ hM₀ Ψ_W k
            (fun α' => H_next (α' + r₀ ^ k * ρ_top.1))
            (interleaveDigits K₀ k I' K') =
          ∑ dA : Fin (K₀ * K₀), ∑ dB : Fin (K₀ * K₀),
            (Φ_U ρ_top dA * Φ_V ρ_top dB) *
              (((S₀.scale : ℤ) ^ k) *
                ∑ Q' ∈ Finset.range (K₀ ^ k), ∑ l : Fin B,
                  A_blk (interleaveDigits K₀ k I' Q' + (K₀ * K₀) ^ k * dA.1) i₀ l *
                  B_blk (interleaveDigits K₀ k Q' K' + (K₀ * K₀) ^ k * dB.1) l j₀) := by
      intro ρ_top
      -- On `α' < r₀^k`, `H_next (α' + r₀^k * ρ_top.1)` agrees with the sum over `(dA, dB)`.
      have hagree : ∀ α' : ℕ, α' < r₀ ^ k →
          H_next (α' + r₀ ^ k * ρ_top.1) =
            ∑ dA : Fin (K₀ * K₀), ∑ dB : Fin (K₀ * K₀),
              (Φ_U ρ_top dA * Φ_V ρ_top dB) *
                ∑ l : Fin B,
                  yatesRun r₀ (K₀ * K₀) hr₀ Φ_U k
                    (fun idx => A_blk (idx + (K₀ * K₀) ^ k * dA.1) i₀ l) α' *
                  yatesRun r₀ (K₀ * K₀) hr₀ Φ_V k
                    (fun idx => B_blk (idx + (K₀ * K₀) ^ k * dB.1) l j₀) α' := by
        intro α' hα'
        dsimp only [H_next]
        have hU : ∀ l : Fin B,
            yatesRun r₀ (K₀ * K₀) hr₀ Φ_U (k + 1) (fun idx => A_blk idx i₀ l)
                (α' + r₀ ^ k * ρ_top.1) =
              ∑ dA : Fin (K₀ * K₀), Φ_U ρ_top dA *
                yatesRun r₀ (K₀ * K₀) hr₀ Φ_U k
                  (fun idx => A_blk (idx + (K₀ * K₀) ^ k * dA.1) i₀ l) α' := by
          intro l
          have ha : α' + r₀ ^ k * ρ_top.1 = α' + r₀ ^ k * (ρ_top.1 + r₀ * 0) := by simp
          rw [yatesRun, ha, yatesSingleStage_apply hr₀ Φ_U k _ 0 hα' ρ_top]
          refine Finset.sum_congr rfl fun dA _ => ?_
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [yatesRun_shift hr₀ Φ_U k _ hα' dA.1]
        have hV : ∀ l : Fin B,
            yatesRun r₀ (K₀ * K₀) hr₀ Φ_V (k + 1) (fun idx => B_blk idx l j₀)
                (α' + r₀ ^ k * ρ_top.1) =
              ∑ dB : Fin (K₀ * K₀), Φ_V ρ_top dB *
                yatesRun r₀ (K₀ * K₀) hr₀ Φ_V k
                  (fun idx => B_blk (idx + (K₀ * K₀) ^ k * dB.1) l j₀) α' := by
          intro l
          have ha : α' + r₀ ^ k * ρ_top.1 = α' + r₀ ^ k * (ρ_top.1 + r₀ * 0) := by simp
          rw [yatesRun, ha, yatesSingleStage_apply hr₀ Φ_V k _ 0 hα' ρ_top]
          refine Finset.sum_congr rfl fun dB _ => ?_
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [yatesRun_shift hr₀ Φ_V k _ hα' dB.1]
        simp_rw [hU, hV, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun dA _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun dB _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      -- `yatesRun M₀ r₀ _ Ψ_W k` at `addr < M₀^k` only reads inputs `< r₀^k`!
      have hlocality : ∀ (s : ℕ) (G₁ G₂ : ℕ → ℤ) (β : ℕ),
          (∀ x < r₀ ^ s, G₁ (x + r₀ ^ s * β) = G₂ (x + r₀ ^ s * β)) →
          ∀ addr < (K₀ * K₀) ^ s,
            yatesRun (K₀ * K₀) r₀ hM₀ Ψ_W s G₁ (addr + (K₀ * K₀) ^ s * β) =
              yatesRun (K₀ * K₀) r₀ hM₀ Ψ_W s G₂ (addr + (K₀ * K₀) ^ s * β) := by
        intro s
        induction s with
        | zero =>
          intro G₁ G₂ β hG addr haddr
          have h0 : addr = 0 := by simpa using haddr
          subst h0; simpa [yatesRun] using hG 0 (by simp)
        | succ s ih_s =>
          intro G₁ G₂ β hG addr haddr
          have hpowM : 0 < (K₀ * K₀) ^ s := Nat.pow_pos hM₀
          let a₀ := addr % (K₀ * K₀) ^ s
          have ha₀ : a₀ < (K₀ * K₀) ^ s := Nat.mod_lt addr hpowM
          let d_m : Fin (K₀ * K₀) := ⟨addr / (K₀ * K₀) ^ s, by
            rwa [Nat.div_lt_iff_lt_mul hpowM, ← pow_succ']⟩
          have hsplit_a : addr + (K₀ * K₀) ^ (s + 1) * β =
              a₀ + (K₀ * K₀) ^ s * (d_m.1 + (K₀ * K₀) * β) := by
            have := (Nat.mod_add_div addr ((K₀ * K₀) ^ s)).symm
            calc addr + (K₀ * K₀) ^ (s + 1) * β
                = (a₀ + (K₀ * K₀) ^ s * d_m.1) + ((K₀ * K₀) ^ s * (K₀ * K₀)) * β := by
                  rw [← this, pow_succ]
              _ = a₀ + (K₀ * K₀) ^ s * (d_m.1 + (K₀ * K₀) * β) := by ring
          rw [yatesRun, yatesRun, hsplit_a,
            yatesSingleStage_apply hM₀ Ψ_W s _ β ha₀ d_m,
            yatesSingleStage_apply hM₀ Ψ_W s _ β ha₀ d_m]
          refine Finset.sum_congr rfl fun ρ₀ _ => ?_
          congr 1
          apply ih_s G₁ G₂ (ρ₀.1 + r₀ * β) _ a₀ ha₀
          intro x hx
          have hlt_x : x + r₀ ^ s * ρ₀.1 < r₀ ^ (s + 1) := by
            have h1 : ρ₀.1 + 1 ≤ r₀ := ρ₀.2
            rw [pow_succ]; nlinarith
          have hassoc : x + r₀ ^ s * (ρ₀.1 + r₀ * β) = (x + r₀ ^ s * ρ₀.1) + r₀ ^ (s + 1) * β := by
            rw [pow_succ]; ring
          rw [hassoc]
          exact hG _ hlt_x
      have hloc := hlocality k
        (fun α' => H_next (α' + r₀ ^ k * ρ_top.1))
        (fun α' => ∑ dA : Fin (K₀ * K₀), ∑ dB : Fin (K₀ * K₀),
          (Φ_U ρ_top dA * Φ_V ρ_top dB) *
            ∑ l : Fin B,
              yatesRun r₀ (K₀ * K₀) hr₀ Φ_U k
                (fun idx => A_blk (idx + (K₀ * K₀) ^ k * dA.1) i₀ l) α' *
              yatesRun r₀ (K₀ * K₀) hr₀ Φ_V k
                (fun idx => B_blk (idx + (K₀ * K₀) ^ k * dB.1) l j₀) α')
        0 (fun x hx => by simpa using hagree x hx)
        (interleaveDigits K₀ k I' K') (interleaveDigits_lt hK₀ k I' K')
      simp only [Nat.mul_zero, Nat.add_zero] at hloc
      rw [hloc, yatesRun_sum hM₀ Ψ_W]
      refine Finset.sum_congr rfl fun dA _ => ?_
      rw [yatesRun_sum hM₀ Ψ_W]
      refine Finset.sum_congr rfl fun dB _ => ?_
      rw [yatesRun_smul hM₀ Ψ_W]
      congr 1
      exact ih
        (fun idx => A_blk (idx + (K₀ * K₀) ^ k * dA.1))
        (fun idx => B_blk (idx + (K₀ * K₀) ^ k * dB.1))
        hI' hK' i₀ j₀
    simp_rw [hH_expand]
    have hΨ_top : ∀ ρ_top : Fin r₀, Ψ_W e_top ρ_top = S₀.w ρ_top (i_top, k_top) := by
      intro ρ_top; dsimp [Ψ_W, e_top]; rw [decode_encodeDigitPair hK₀]
    simp only [hΨ_top]
    simp_rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin (K₀ * K₀))))]
    rw [Finset.sum_comm]
    trans (∑ dA : Fin (K₀ * K₀), ∑ dB : Fin (K₀ * K₀),
      (if (decodeDigitPair hK₀ dA).1 = i_top ∧
          (decodeDigitPair hK₀ dA).2 = (decodeDigitPair hK₀ dB).1 ∧
          (decodeDigitPair hK₀ dB).2 = k_top
       then (S₀.scale : ℤ) else 0) *
      (((S₀.scale : ℤ) ^ k) *
        ∑ Q' ∈ Finset.range (K₀ ^ k), ∑ l : Fin B,
          A_blk (interleaveDigits K₀ k I' Q' + (K₀ * K₀) ^ k * dA.1) i₀ l *
          B_blk (interleaveDigits K₀ k Q' K' + (K₀ * K₀) ^ k * dB.1) l j₀))
    · refine Finset.sum_congr rfl fun dA _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun dB _ => ?_
      rw [← S₀.ident i_top k_top
        (decodeDigitPair hK₀ dA).1 (decodeDigitPair hK₀ dB).2
        (decodeDigitPair hK₀ dA).2 (decodeDigitPair hK₀ dB).1,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ_top _ => ?_
      dsimp [Φ_U, Φ_V]
      ring
    · let eqv : Fin K₀ × Fin K₀ ≃ Fin (K₀ * K₀) :=
        { toFun := encodeDigitPair
          invFun := decodeDigitPair hK₀
          left_inv := decode_encodeDigitPair hK₀
          right_inv := encode_decodeDigitPair hK₀ }
      have heqv_app : ∀ p : Fin K₀ × Fin K₀, eqv p = encodeDigitPair p := fun _ => rfl
      conv_rhs => rw [sum_range_pow_succ_split hK₀, Finset.mul_sum]
      conv_lhs => rw [← eqv.sum_comp, Fintype.sum_prod_type]
      simp only [heqv_app, decode_encodeDigitPair hK₀]
      rw [Finset.sum_eq_single i_top]
      · refine Finset.sum_congr rfl fun q_top _ => ?_
        conv_lhs => rw [← eqv.sum_comp, Fintype.sum_prod_type]
        simp only [heqv_app, decode_encodeDigitPair hK₀]
        rw [Finset.sum_eq_single q_top]
        · rw [Finset.sum_eq_single k_top]
          · simp only [and_self, ↓reduceIte, pow_succ]
            have hsum_eq :
                (∑ Q' ∈ Finset.range (K₀ ^ k), ∑ l : Fin B,
                  A_blk (interleaveDigits K₀ k I' Q' +
                    (K₀ * K₀) ^ k * (encodeDigitPair (i_top, q_top)).1) i₀ l *
                  B_blk (interleaveDigits K₀ k Q' K' +
                    (K₀ * K₀) ^ k * (encodeDigitPair (q_top, k_top)).1) l j₀) =
                (∑ Q' ∈ Finset.range (K₀ ^ k), ∑ l : Fin B,
                  A_blk (interleaveDigits K₀ (k + 1) I_blk (Q' + K₀ ^ k * q_top.1)) i₀ l *
                  B_blk (interleaveDigits K₀ (k + 1) (Q' + K₀ ^ k * q_top.1) K_blk) l j₀) := by
              refine Finset.sum_congr rfl fun Q' hQ' => ?_
              have hQ'_lt : Q' < K₀ ^ k := Finset.mem_range.mp hQ'
              rw [hI_eq, hK_eq,
                interleaveDigits_top_split hK₀ k hI' hQ'_lt i_top q_top,
                interleaveDigits_top_split hK₀ k hQ'_lt hK' q_top k_top]
            rw [hsum_eq]
            ring
          · intro p₁ _ hne; simp only [hne, and_false, ↓reduceIte, zero_mul]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        · intro q₁ _ hne
          refine Finset.sum_eq_zero fun p₁ _ => ?_
          have hne' : ¬ (q_top = q₁) := fun h => hne h.symm
          simp only [hne', false_and, and_false, ↓reduceIte, zero_mul]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      · intro p₀ _ hne
        refine Finset.sum_eq_zero fun q₀ _ => Finset.sum_eq_zero fun dB _ => ?_
        simp only [hne, false_and, ↓reduceIte, zero_mul]
      · intro habs; exact (habs (Finset.mem_univ _)).elim

/-! ## Section 2: Relocatable `StdInstr` Program Combinators (`RelocProg` & `RelocRunsWithin`) -/

/-- Position-independent relocatable `StdInstr` code fragment parameterized by its starting `pc`. -/
structure RelocProg where
  len : ℕ
  build : ℕ → List StdInstr
  len_build : ∀ pc : ℕ, (build pc).length = len

/-- Compositional upper-bounded continuation semantics: `R` advances `pc` from `P₀.length` to
`P₀.length + R.len` in at most `T_max` steps, reaching a memory state satisfying `Post`. -/
def RelocRunsWithin {W : ℕ} (R : RelocProg) (T_max : ℕ)
    (m : Int → BitVec W) (Post : (Int → BitVec W) → Prop) : Prop :=
  ∀ (P₀ P₂ : List StdInstr),
    ∃ (t_act : ℕ) (m' : Int → BitVec W),
      t_act ≤ T_max ∧ Post m' ∧
      ∀ t_rem : ℕ,
        execStd (P₀ ++ R.build P₀.length ++ P₂) (t_act + t_rem) P₀.length m =
          execStd (P₀ ++ R.build P₀.length ++ P₂) t_rem (P₀.length + R.len) m'

namespace RelocProg

/-- Straight-line instruction block (containing no `.bltz`, `.accept`, or `.reject`). -/
def sl (B : List StdInstr) : RelocProg where
  len := B.length
  build := fun _ => B
  len_build := fun _ => rfl

/-- Sequential composition `R₁ ;; R₂`. -/
def seq (R₁ R₂ : RelocProg) : RelocProg where
  len := R₁.len + R₂.len
  build pc := R₁.build pc ++ R₂.build (pc + R₁.len)
  len_build pc := by simp [R₁.len_build, R₂.len_build]

/-- Relocatable `if (m rA - m rB).toInt < 0 then thenProg else elseProg` using `rNegOne`
(holding a negative two's-complement value such as `-1`) for the unconditional jump past
`thenProg`. -/
def ifLt (rA rB rCond rNegOne : Int) (thenProg elseProg : RelocProg) : RelocProg where
  len := elseProg.len + thenProg.len + 3
  build pc :=
    [StdInstr.sub rCond rA rB, StdInstr.bltz rCond (pc + elseProg.len + 3)] ++
      elseProg.build (pc + 2) ++
      [StdInstr.bltz rNegOne (pc + (elseProg.len + thenProg.len + 3))] ++
      thenProg.build (pc + elseProg.len + 3)
  len_build pc := by
    simp [elseProg.len_build, thenProg.len_build]
    omega

/-- Relocatable counted loop `for rIdx = 0 .. N - 1` (`N ≥ 1`, read from `rBound`). -/
def forLoop (rIdx rOne rBound rCond : Int) (body : RelocProg) : RelocProg where
  len := body.len + 4
  build pc := countedLoopStd rIdx rOne rBound rCond pc (body.build (pc + 1))
  len_build pc := by simp [body.len_build]

/-- Relocatable counted loop `for rIdx = 0 .. N - 1` valid for **all** `N ≥ 0` (including `N = 0`). -/
def forLoopZeroOk (rZero rOne rNegOne rIdx rBound rCond : Int) (body : RelocProg) : RelocProg :=
  ifLt rZero rBound rCond rNegOne (forLoop rIdx rOne rBound rCond body) (sl [])

end RelocProg

lemma RelocRunsWithin.mono {W : ℕ} {R : RelocProg} {T₁ T₂ : ℕ}
    {m : Int → BitVec W} {Post₁ Post₂ : (Int → BitVec W) → Prop}
    (hT : T₁ ≤ T₂) (hP : ∀ m', Post₁ m' → Post₂ m')
    (h : RelocRunsWithin R T₁ m Post₁) :
    RelocRunsWithin R T₂ m Post₂ := by
  intro P₀ P₂
  rcases h P₀ P₂ with ⟨t_act, m', ht, hp, hex⟩
  exact ⟨t_act, m', ht.trans hT, hP m' hp, hex⟩

lemma RelocRunsWithin.toExecStdAccept {W : ℕ} {R : RelocProg} {T_max T_budget : ℕ}
    {m₀ : Int → BitVec W} {Post : (Int → BitVec W) → Prop}
    (h : RelocRunsWithin R T_max m₀ Post) (hT : T_max + 1 ≤ T_budget) :
    ∃ m' : Int → BitVec W, Post m' ∧
      execStd (R.build 0 ++ [StdInstr.accept]) T_budget 0 m₀ = some (true, m') := by
  rcases h [] [StdInstr.accept] with ⟨t_act, m', ht, hp, hex⟩
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hex
  have hex1 := hex 1
  have hget : (R.build 0 ++ [StdInstr.accept]).getD R.len StdInstr.reject = StdInstr.accept := by
    rw [← R.len_build 0]
    simp [List.getD_eq_getElem?_getD]
  have hacc : execStd (R.build 0 ++ [StdInstr.accept]) 1 R.len m' = some (true, m') := by
    rw [execStd, hget]
  rw [hacc] at hex1
  exact ⟨m', hp, execStd_mono _ (by omega : t_act + 1 ≤ T_budget) 0 m₀ hex1⟩

lemma RelocProg.runs_sl {W : ℕ} (B : List StdInstr) (m m' : Int → BitVec W)
    {Post : (Int → BitVec W) → Prop}
    (hrun : runStraightLine B m = some m') (hPost : Post m') :
    RelocRunsWithin (RelocProg.sl B) B.length m Post := by
  intro P₀ P₂
  exact ⟨B.length, m', le_rfl, hPost, fun t_rem =>
    execStd_straightLine_block P₀ B P₂ t_rem m m' hrun⟩

lemma RelocProg.runs_seq {W : ℕ} {R₁ R₂ : RelocProg} {T₁ T₂ : ℕ}
    {m : Int → BitVec W} {Mid Post : (Int → BitVec W) → Prop}
    (h₁ : RelocRunsWithin R₁ T₁ m Mid)
    (h₂ : ∀ m₁, Mid m₁ → RelocRunsWithin R₂ T₂ m₁ Post) :
    RelocRunsWithin (R₁.seq R₂) (T₁ + T₂) m Post := by
  intro P₀ P₂
  rcases h₁ P₀ (R₂.build (P₀.length + R₁.len) ++ P₂) with ⟨t₁, m₁, ht₁, hmid, hex₁⟩
  rcases h₂ m₁ hmid (P₀ ++ R₁.build P₀.length) P₂ with ⟨t₂, m₂, ht₂, hpost, hex₂⟩
  have hlen₁ : (P₀ ++ R₁.build P₀.length).length = P₀.length + R₁.len := by
    rw [List.length_append, R₁.len_build]
  refine ⟨t₁ + t₂, m₂, Nat.add_le_add ht₁ ht₂, hpost, fun t_rem => ?_⟩
  have hprog₁ : P₀ ++ (R₁.seq R₂).build P₀.length ++ P₂ =
      P₀ ++ R₁.build P₀.length ++ (R₂.build (P₀.length + R₁.len) ++ P₂) := by
    simp [RelocProg.seq, List.append_assoc]
  have hprog₂ : P₀ ++ R₁.build P₀.length ++ (R₂.build (P₀.length + R₁.len) ++ P₂) =
      (P₀ ++ R₁.build P₀.length) ++
        R₂.build (P₀ ++ R₁.build P₀.length).length ++ P₂ := by
    rw [hlen₁]; simp [List.append_assoc]
  rw [hprog₁, Nat.add_assoc, hex₁ (t₂ + t_rem), hprog₂, ← hlen₁, hex₂ t_rem]
  have hpc_end : (P₀ ++ R₁.build P₀.length).length + R₂.len =
      P₀.length + (R₁.seq R₂).len := by
    rw [hlen₁]; dsimp [RelocProg.seq]; omega
  rw [hpc_end, ← hprog₂, ← hprog₁]

lemma RelocProg.runs_ifLt_true {W : ℕ}
    (rA rB rCond rNegOne : Int) (thenProg elseProg : RelocProg)
    {T_then T_else : ℕ} {m : Int → BitVec W} {Post : (Int → BitVec W) → Prop}
    (hcond : (m rA - m rB).toInt < 0)
    (hthen : RelocRunsWithin thenProg T_then
      (fun x => if x = rCond then m rA - m rB else m x) Post) :
    RelocRunsWithin (RelocProg.ifLt rA rB rCond rNegOne thenProg elseProg)
      (3 + max T_then T_else) m Post := by
  intro P₀ P₂
  let m₁ : Int → BitVec W := fun x => if x = rCond then m rA - m rB else m x
  let pre_then :=
    P₀ ++ [StdInstr.sub rCond rA rB, StdInstr.bltz rCond (P₀.length + elseProg.len + 3)] ++
      elseProg.build (P₀.length + 2) ++
      [StdInstr.bltz rNegOne (P₀.length + (elseProg.len + thenProg.len + 3))]
  have hpre_len : pre_then.length = P₀.length + elseProg.len + 3 := by
    simp [pre_then, elseProg.len_build]; omega
  rcases hthen pre_then P₂ with ⟨t_t, m₂, ht_t, hpost, hex_t⟩
  rw [hpre_len] at hex_t
  refine ⟨2 + t_t, m₂, by omega, hpost, fun t_rem => ?_⟩
  let P := P₀ ++ (RelocProg.ifLt rA rB rCond rNegOne thenProg elseProg).build P₀.length ++ P₂
  have hP_eq : P = pre_then ++ thenProg.build (P₀.length + elseProg.len + 3) ++ P₂ := by
    dsimp [P, pre_then, RelocProg.ifLt]
    simp [List.append_assoc]
  have hget0 : P.getD P₀.length .reject = .sub rCond rA rB := by
    dsimp [P, RelocProg.ifLt]
    simp only [List.append_assoc, List.cons_append]
    simp [List.getD_eq_getElem?_getD]
  have hget1 : P.getD (P₀.length + 1) .reject = .bltz rCond (P₀.length + elseProg.len + 3) := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rCond rA rB]) ++
        ([StdInstr.bltz rCond (P₀.length + elseProg.len + 3)] ++
          elseProg.build (P₀.length + 2) ++
          [StdInstr.bltz rNegOne (P₀.length + (elseProg.len + thenProg.len + 3))] ++
          thenProg.build (P₀.length + elseProg.len + 3) ++ P₂) := by
      dsimp [P, RelocProg.ifLt]; simp [List.append_assoc]
    have hl : (P₀ ++ [StdInstr.sub rCond rA rB]).length = P₀.length + 1 := by simp
    rw [hsplit, ← hl]
    simp [List.getD_eq_getElem?_getD]
  have hsteps : (2 + t_t) + t_rem = ((t_t + t_rem) + 1) + 1 := by omega
  change execStd P ((2 + t_t) + t_rem) P₀.length m = _
  rw [hsteps, execStd, hget0]
  change execStd P ((t_t + t_rem) + 1) (P₀.length + 1) m₁ = _
  rw [execStd, hget1]
  have hm₁_c : (m₁ rCond).toInt < 0 := by dsimp [m₁]; simpa using hcond
  simp only [hm₁_c, ↓reduceIte]
  rw [hP_eq, hex_t t_rem, ← hP_eq]
  have hpc_end : P₀.length + elseProg.len + 3 + thenProg.len =
      P₀.length + (RelocProg.ifLt rA rB rCond rNegOne thenProg elseProg).len := by
    dsimp [RelocProg.ifLt]; omega
  rw [hpc_end]

lemma RelocProg.runs_ifLt_false {W : ℕ}
    (rA rB rCond rNegOne : Int) (thenProg elseProg : RelocProg)
    {T_then T_else : ℕ} {m : Int → BitVec W} {Post : (Int → BitVec W) → Prop}
    (hcond : ¬ ((m rA - m rB).toInt < 0))
    (helse : RelocRunsWithin elseProg T_else
      (fun x => if x = rCond then m rA - m rB else m x)
      (fun m' => (m' rNegOne).toInt < 0 ∧ Post m')) :
    RelocRunsWithin (RelocProg.ifLt rA rB rCond rNegOne thenProg elseProg)
      (3 + max T_then T_else) m Post := by
  intro P₀ P₂
  let m₁ : Int → BitVec W := fun x => if x = rCond then m rA - m rB else m x
  let pre_else := P₀ ++ [StdInstr.sub rCond rA rB, StdInstr.bltz rCond (P₀.length + elseProg.len + 3)]
  let post_else :=
    [StdInstr.bltz rNegOne (P₀.length + (elseProg.len + thenProg.len + 3))] ++
      thenProg.build (P₀.length + elseProg.len + 3) ++ P₂
  have hpre_len : pre_else.length = P₀.length + 2 := by simp [pre_else]
  rcases helse pre_else post_else with ⟨t_e, m₂, ht_e, ⟨hneg, hpost⟩, hex_e⟩
  rw [hpre_len] at hex_e
  refine ⟨3 + t_e, m₂, by omega, hpost, fun t_rem => ?_⟩
  let P := P₀ ++ (RelocProg.ifLt rA rB rCond rNegOne thenProg elseProg).build P₀.length ++ P₂
  have hP_eq : P = pre_else ++ elseProg.build (P₀.length + 2) ++ post_else := by
    dsimp [P, pre_else, post_else, RelocProg.ifLt]
    simp [List.append_assoc]
  have hget0 : P.getD P₀.length .reject = .sub rCond rA rB := by
    dsimp [P, RelocProg.ifLt]
    simp only [List.append_assoc, List.cons_append]
    simp [List.getD_eq_getElem?_getD]
  have hget1 : P.getD (P₀.length + 1) .reject = .bltz rCond (P₀.length + elseProg.len + 3) := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rCond rA rB]) ++
        ([StdInstr.bltz rCond (P₀.length + elseProg.len + 3)] ++
          elseProg.build (P₀.length + 2) ++ post_else) := by
      dsimp [P, post_else, RelocProg.ifLt]; simp [List.append_assoc]
    have hl : (P₀ ++ [StdInstr.sub rCond rA rB]).length = P₀.length + 1 := by simp
    rw [hsplit, ← hl]
    simp [List.getD_eq_getElem?_getD]
  have hget_jmp : P.getD (P₀.length + 2 + elseProg.len) .reject =
      .bltz rNegOne (P₀.length + (elseProg.len + thenProg.len + 3)) := by
    have hsplit : P = (pre_else ++ elseProg.build (P₀.length + 2)) ++ post_else := by
      dsimp [P, pre_else, post_else, RelocProg.ifLt]; simp [List.append_assoc]
    have hl : (pre_else ++ elseProg.build (P₀.length + 2)).length =
        P₀.length + 2 + elseProg.len := by
      simp [pre_else, elseProg.len_build]; omega
    rw [hsplit, ← hl]
    dsimp [post_else]
    simp only [List.append_assoc]
    simp [List.getD_eq_getElem?_getD]
  have hsteps : (3 + t_e) + t_rem = ((t_e + (t_rem + 1)) + 1) + 1 := by omega
  change execStd P ((3 + t_e) + t_rem) P₀.length m = _
  rw [hsteps, execStd, hget0]
  change execStd P ((t_e + (t_rem + 1)) + 1) (P₀.length + 1) m₁ = _
  rw [execStd, hget1]
  have hm₁_c : ¬ ((m₁ rCond).toInt < 0) := by dsimp [m₁]; simpa using hcond
  simp only [hm₁_c, ↓reduceIte]
  have hpc2 : P₀.length + 1 + 1 = P₀.length + 2 := by omega
  rw [hpc2, hP_eq, hex_e (t_rem + 1), ← hP_eq]
  rw [execStd, hget_jmp]
  simp only [hneg, ↓reduceIte]
  rfl

/-- Variable-body-time counted loop theorem for `RelocProg.forLoop` (`N ≥ 1`). -/
theorem RelocProg.runs_forLoop {W : ℕ}
    (rIdx rOne rBound rCond : Int) (body : RelocProg)
    (h_ne1 : rCond ≠ rIdx) (h_ne2 : rCond ≠ rOne) (h_ne3 : rCond ≠ rBound)
    (h_ne4 : rIdx ≠ rOne) (h_ne5 : rIdx ≠ rBound)
    {N T_body : ℕ} (hN_pos : 0 < N) (hNW : 2 * (N + 1) ≤ 2 ^ W)
    (Inv : ℕ → (Int → BitVec W) → Prop)
    (hBody : ∀ (idx : ℕ) (m : Int → BitVec W), idx < N → Inv idx m →
      RelocRunsWithin body T_body m fun m_b =>
        m_b rIdx = BitVec.ofInt W (idx : Int) ∧
        m_b rOne = BitVec.ofInt W 1 ∧
        m_b rBound = BitVec.ofInt W (N : Int) ∧
        Inv (idx + 1)
          (fun x =>
            if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
            else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
            else m_b x))
    (m_init : Int → BitVec W)
    (_hInit_one : m_init rOne = BitVec.ofInt W 1)
    (hInit_inv : Inv 0 (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x)) :
    RelocRunsWithin (RelocProg.forLoop rIdx rOne rBound rCond body)
      (1 + N * (T_body + 3)) m_init (Inv N) := by
  intro P₀ P₂
  let B_code := body.build (P₀.length + 1)
  have hB_len : B_code.length = body.len := body.len_build _
  let L := countedLoopStd rIdx rOne rBound rCond P₀.length B_code
  let P := P₀ ++ L ++ P₂
  have hget0 : P.getD P₀.length .reject = .sub rIdx rOne rOne := by
    dsimp [P, L, countedLoopStd]
    simp only [List.append_assoc, List.cons_append]
    simp [List.getD_eq_getElem?_getD]
  have hget_add : P.getD (P₀.length + 1 + body.len) .reject = .add rIdx rIdx rOne := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ B_code) ++
        ([StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound,
          StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen : (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ B_code).length =
        P₀.length + 1 + body.len := by simp [hB_len]; omega
    rw [hsplit, ← hlen]
    simp [List.getD_eq_getElem?_getD]
  have hget_sub : P.getD (P₀.length + 1 + body.len + 1) .reject = .sub rCond rIdx rBound := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ B_code ++
          [StdInstr.add rIdx rIdx rOne]) ++
        ([StdInstr.sub rCond rIdx rBound, StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen : (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ B_code ++
        [StdInstr.add rIdx rIdx rOne]).length = P₀.length + 1 + body.len + 1 := by
      simp [hB_len]; omega
    rw [hsplit, ← hlen]
    simp [List.getD_eq_getElem?_getD]
  have hget_bltz : P.getD (P₀.length + 1 + body.len + 2) .reject =
      .bltz rCond (P₀.length + 1) := by
    have hsplit : P =
        (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ B_code ++
          [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound]) ++
        ([StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen :
        (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ B_code ++
          [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound]).length =
        P₀.length + 1 + body.len + 2 := by
      simp [hB_len]; omega
    rw [hsplit, ← hlen]
    simp [List.getD_eq_getElem?_getD]
  have hiter : ∀ (rem : ℕ), 1 ≤ rem → rem ≤ N →
      ∀ (m : Int → BitVec W), Inv (N - rem) m →
      ∃ (t_act : ℕ) (m_end : Int → BitVec W),
        t_act ≤ rem * (T_body + 3) ∧ Inv N m_end ∧
        ∀ t_after : ℕ,
          execStd P (t_act + t_after) (P₀.length + 1) m =
            execStd P t_after (P₀.length + (body.len + 4)) m_end := by
    intro rem
    induction rem with
    | zero => intro h1; omega
    | succ rem' ih =>
      intro _ hrem_le m hinv
      let idx := N - (rem' + 1)
      have hidx_lt : idx < N := by omega
      let pre_b := P₀ ++ [StdInstr.sub rIdx rOne rOne]
      let post_b :=
        [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound,
          StdInstr.bltz rCond (P₀.length + 1)] ++ P₂
      have hpre_b_len : pre_b.length = P₀.length + 1 := by simp [pre_b]
      rcases hBody idx m hidx_lt hinv pre_b post_b with
        ⟨t_b, m_b, ht_b, ⟨hb_idx, hb_one, hb_bnd, hinv_next⟩, hex_b⟩
      rw [hpre_b_len] at hex_b
      have hP_b : P = pre_b ++ body.build (P₀.length + 1) ++ post_b := by
        dsimp [P, L, B_code, pre_b, post_b, countedLoopStd]
        simp [List.append_assoc]
      let m₁ : Int → BitVec W := fun x => if x = rIdx then m_b rIdx + m_b rOne else m_b x
      let m₂ : Int → BitVec W := fun x => if x = rCond then m₁ rIdx - m₁ rBound else m₁ x
      have hm₂_eq : m₂ = (fun x =>
          if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
          else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
          else m_b x) := by
        funext x
        dsimp [m₂, m₁]
        by_cases hc : x = rCond
        · subst hc
          simp only [↓reduceIte, h_ne5.symm]
          rw [hb_idx, hb_one, hb_bnd, ← BitVec.ofInt_add, ← bitvec_ofInt_sub]
        · simp only [hc, ↓reduceIte]
          by_cases hi : x = rIdx
          · subst hi; simp only [↓reduceIte, hb_idx, hb_one, ← BitVec.ofInt_add]
          · simp [hi]
      have hinv₂ : Inv (idx + 1) m₂ := hm₂_eq ▸ hinv_next
      have hcond_toInt : (m₂ rCond).toInt = ((idx + 1 : ℕ) : Int) - (N : Int) := by
        rw [hm₂_eq]
        simp only [↓reduceIte]
        apply toInt_ofInt_of_two_mul_le
        have : (((idx + 1 : ℕ) : Int) - (N : Int)).natAbs ≤ N := by omega
        omega
      have hfooter : ∀ t_rest : ℕ,
          execStd P ((t_b + 3) + t_rest) (P₀.length + 1) m =
            execStd P t_rest
              (if ((idx + 1 : ℕ) : Int) - (N : Int) < 0 then P₀.length + 1
               else P₀.length + (body.len + 4)) m₂ := by
        intro t_rest
        have ht_eq : (t_b + 3) + t_rest = t_b + (t_rest + 1 + 1 + 1) := by omega
        rw [ht_eq, hP_b, hex_b (t_rest + 1 + 1 + 1), ← hP_b]
        rw [execStd, hget_add]
        change execStd P (t_rest + 1 + 1) (P₀.length + 1 + body.len + 1) m₁ = _
        rw [execStd, hget_sub]
        change execStd P (t_rest + 1) (P₀.length + 1 + body.len + 2) m₂ = _
        rw [execStd, hget_bltz]
        dsimp only
        rw [hcond_toInt]
        have hpc_end : P₀.length + 1 + body.len + 2 + 1 = P₀.length + (body.len + 4) := by omega
        rw [hpc_end]
      rcases Nat.eq_zero_or_pos rem' with rfl | hrem'_pos
      · have hidx_end : idx + 1 = N := by dsimp [idx]; omega
        refine ⟨t_b + 3, m₂, by omega, hidx_end ▸ hinv₂, fun t_after => ?_⟩
        rw [hfooter t_after, hidx_end, sub_self]
        simp
      · have hidx_mid : idx + 1 = N - rem' := by dsimp [idx]; omega
        have hneg : ((idx + 1 : ℕ) : Int) - (N : Int) < 0 := by omega
        rcases ih hrem'_pos (Nat.le_of_succ_le hrem_le) m₂ (hidx_mid ▸ hinv₂) with
          ⟨t_rest_act, m_end, ht_rest, hinv_end, hih⟩
        refine ⟨(t_b + 3) + t_rest_act, m_end, ?_, hinv_end, fun t_after => ?_⟩
        · calc (t_b + 3) + t_rest_act
              ≤ (T_body + 3) + rem' * (T_body + 3) :=
                Nat.add_le_add (by omega) ht_rest
            _ = (rem' + 1) * (T_body + 3) := by ring
        · rw [Nat.add_assoc, hfooter (t_rest_act + t_after)]
          simp only [hneg, ↓reduceIte]
          exact hih t_after
  let m₀' : Int → BitVec W := fun x => if x = rIdx then m_init rOne - m_init rOne else m_init x
  have hm₀'_eq : m₀' = (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x) := by
    funext x; dsimp [m₀']; rw [BitVec.sub_self]
  rcases hiter N hN_pos le_rfl m₀' (by rw [Nat.sub_self, hm₀'_eq]; exact hInit_inv) with
    ⟨t_loop, m_end, ht_loop, hinv_end, hex_loop⟩
  refine ⟨1 + t_loop, m_end, by omega, hinv_end, fun t_rem => ?_⟩
  have ht_eq : (1 + t_loop) + t_rem = (t_loop + t_rem) + 1 := by omega
  change execStd P ((1 + t_loop) + t_rem) P₀.length m_init = _
  rw [ht_eq, execStd, hget0]
  exact hex_loop t_rem

/-- Zero-trip-safe counted loop theorem for `RelocProg.forLoopZeroOk` (`N ≥ 0`). -/
theorem RelocProg.runs_forLoopZeroOk {W : ℕ}
    (rZero rOne rNegOne rIdx rBound rCond : Int) (body : RelocProg)
    (h_ne1 : rCond ≠ rIdx) (h_ne2 : rCond ≠ rOne) (h_ne3 : rCond ≠ rBound)
    (h_ne4 : rIdx ≠ rOne) (h_ne5 : rIdx ≠ rBound)
    (h_ne7 : rCond ≠ rNegOne)
    {N T_body : ℕ} (hNW : 2 * (N + 1) ≤ 2 ^ W)
    (Inv : ℕ → (Int → BitVec W) → Prop)
    (hBody : ∀ (idx : ℕ) (m : Int → BitVec W), idx < N → Inv idx m →
      RelocRunsWithin body T_body m fun m_b =>
        m_b rIdx = BitVec.ofInt W (idx : Int) ∧
        m_b rOne = BitVec.ofInt W 1 ∧
        m_b rBound = BitVec.ofInt W (N : Int) ∧
        Inv (idx + 1)
          (fun x =>
            if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
            else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
            else m_b x))
    (m_init : Int → BitVec W)
    (hInit_zero : m_init rZero = BitVec.ofInt W 0)
    (hInit_one : m_init rOne = BitVec.ofInt W 1)
    (hInit_neg : (m_init rNegOne).toInt < 0)
    (hInit_bnd : m_init rBound = BitVec.ofInt W (N : Int))
    (hInit_inv : ∀ m' : Int → BitVec W,
      (0 < N → m' rIdx = BitVec.ofInt W 0) →
      (∀ x, x ≠ rCond → x ≠ rIdx → m' x = m_init x) → Inv 0 m') :
    RelocRunsWithin (RelocProg.forLoopZeroOk rZero rOne rNegOne rIdx rBound rCond body)
      (4 + N * (T_body + 3)) m_init (Inv N) := by
  unfold RelocProg.forLoopZeroOk
  have hsub_toInt : (m_init rZero - m_init rBound).toInt = -((N : ℕ) : Int) := by
    rw [hInit_zero, hInit_bnd, ← bitvec_ofInt_sub, zero_sub]
    apply toInt_ofInt_of_two_mul_le
    rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hnot : ¬ ((m_init rZero - m_init rBound).toInt < 0) := by
      rw [hsub_toInt]; omega
    apply RelocRunsWithin.mono
      (T₁ := 3 + max (1 + 0 * (T_body + 3)) 0) (by omega) (fun _ h => h)
    refine RelocProg.runs_ifLt_false rZero rBound rCond rNegOne _ (RelocProg.sl []) hnot ?_
    refine RelocProg.runs_sl [] _ _ rfl ⟨?_, ?_⟩
    · simp only [h_ne7.symm, ↓reduceIte]; exact hInit_neg
    · apply hInit_inv _ (fun h => by omega)
      intro x hxc _; simp [hxc]
  · have hlt : (m_init rZero - m_init rBound).toInt < 0 := by
      rw [hsub_toInt]; omega
    apply RelocRunsWithin.mono
      (T₁ := 3 + max (1 + N * (T_body + 3)) 0) (by omega) (fun _ h => h)
    refine RelocProg.runs_ifLt_true rZero rBound rCond rNegOne _ (RelocProg.sl []) hlt ?_
    refine RelocProg.runs_forLoop rIdx rOne rBound rCond body
      h_ne1 h_ne2 h_ne3 h_ne4 h_ne5 hN_pos hNW Inv hBody _ ?_ ?_
    · simp only [h_ne2.symm, ↓reduceIte]; exact hInit_one
    · apply hInit_inv _ (fun _ => by simp)
      intro x hxc hxi; simp [hxc, hxi]

/-! ### Unrolled straight-line constant-exponent power & Yates dual linear-combination helpers -/

lemma packLeft_lt {R B : ℕ} (hR : 1 < R) (hB : 0 < B)
    {X : Fin B → Fin B → ℕ} (hX : ∀ i k, X i k < R) :
    packLeft R X < R ^ (B * B * (2 * B - 1)) := by
  let D : Fin (B * B * (2 * B - 1)) → ℕ := fun t =>
    if h : ∃ p : Fin B × Fin B, leftSlot B p.1 p.2 = t.1 then
      X (Classical.choose h).1 (Classical.choose h).2
    else 0
  have hD_lt : ∀ t, D t < R := fun t => by
    dsimp [D]; split_ifs with h
    · exact hX _ _
    · omega
  have hslot_inj : Function.Injective (fun p : Fin B × Fin B => leftSlot B p.1 p.2) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    dsimp [leftSlot] at heq
    have hk₁ : k₁.1 < 2 * B - 1 := by have := k₁.2; omega
    have hk₂ : k₂.1 < 2 * B - 1 := by have := k₂.2; omega
    have hi : i₁.1 = i₂.1 := by
      have hdiv := congrArg (· / (2 * B - 1)) heq
      rwa [Nat.add_comm (i₁.1 * _), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hk₁, zero_add,
        Nat.add_comm (i₂.1 * _), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hk₂, zero_add] at hdiv
    have hk : k₁.1 = k₂.1 := by rw [hi] at heq; omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hk)
  have hslot_lt : ∀ p : Fin B × Fin B, leftSlot B p.1 p.2 < B * B * (2 * B - 1) := by
    rintro ⟨i, k⟩
    dsimp only
    have := leftSlot_add_rightSlot_lt (B₃ := B) i k k ⟨0, hB⟩
    omega
  have heq : packLeft R X = ∑ t : Fin (B * B * (2 * B - 1)), D t * R ^ t.1 := by
    unfold packLeft
    rw [← Fintype.sum_prod_type (fun p : Fin B × Fin B => X p.1 p.2 * R ^ leftSlot B p.1 p.2)]
    symm
    trans (∑ t : Fin (B * B * (2 * B - 1)), ∑ p : Fin B × Fin B,
      if leftSlot B p.1 p.2 = t.1 then X p.1 p.2 * R ^ t.1 else 0)
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hex : ∃ p : Fin B × Fin B, leftSlot B p.1 p.2 = t.1
      · let p₀ := Classical.choose hex
        have hp₀ : leftSlot B p₀.1 p₀.2 = t.1 := Classical.choose_spec hex
        rw [Finset.sum_eq_single p₀]
        · dsimp [D]; simp [hex, p₀, hp₀]
        · intro p _ hne
          have hns : leftSlot B p.1 p.2 ≠ t.1 := fun h => hne (hslot_inj (h.trans hp₀.symm))
          simp [hns]
        · intro habs; exact (habs (Finset.mem_univ p₀)).elim
      · rw [Finset.sum_eq_zero]
        · dsimp [D]; simp [hex]
        · intro p _; have hns : leftSlot B p.1 p.2 ≠ t.1 := fun h => hex ⟨p, h⟩; simp [hns]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      let tₚ : Fin (B * B * (2 * B - 1)) := ⟨leftSlot B p.1 p.2, hslot_lt p⟩
      rw [Finset.sum_eq_single tₚ]
      · simp [tₚ]
      · intro t _ hne; have hv : leftSlot B p.1 p.2 ≠ t.1 := fun h => hne (Fin.ext h.symm); simp [hv]
      · intro habs; exact (habs (Finset.mem_univ tₚ)).elim
  rw [heq]
  exact radix_sum_lt (by omega) D hD_lt

lemma packRight_lt {R B : ℕ} (hR : 1 < R) (hB : 0 < B)
    {Y : Fin B → Fin B → ℕ} (hY : ∀ k j, Y k j < R) :
    packRight R B Y < R ^ (B * B * (2 * B - 1)) := by
  let D : Fin (B * B * (2 * B - 1)) → ℕ := fun t =>
    if h : ∃ p : Fin B × Fin B, rightSlot B B p.1 p.2 = t.1 then
      Y (Classical.choose h).1 (Classical.choose h).2
    else 0
  have hD_lt : ∀ t, D t < R := fun t => by
    dsimp [D]; split_ifs with h
    · exact hY _ _
    · omega
  have hslot_inj : Function.Injective (fun p : Fin B × Fin B => rightSlot B B p.1 p.2) := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
    dsimp [rightSlot] at heq
    have hB_le : B ≤ B * (2 * B - 1) := Nat.le_mul_of_pos_right B (by omega)
    have hr₁ : B - 1 - k₁.1 < B * (2 * B - 1) := by omega
    have hr₂ : B - 1 - k₂.1 < B * (2 * B - 1) := by omega
    have hj : j₁.1 = j₂.1 := by
      have hdiv := congrArg (· / (B * (2 * B - 1))) heq
      have hrew1 : j₁.1 * B * (2 * B - 1) = j₁.1 * (B * (2 * B - 1)) := by ring
      have hrew2 : j₂.1 * B * (2 * B - 1) = j₂.1 * (B * (2 * B - 1)) := by ring
      rw [hrew1, hrew2] at hdiv
      rwa [Nat.add_comm (j₁.1 * _), Nat.add_mul_div_right _ _ (Nat.mul_pos hB (by omega)),
        Nat.div_eq_of_lt hr₁, zero_add,
        Nat.add_comm (j₂.1 * _), Nat.add_mul_div_right _ _ (Nat.mul_pos hB (by omega)),
        Nat.div_eq_of_lt hr₂, zero_add] at hdiv
    have hk : k₁.1 = k₂.1 := by
      rw [hj] at heq
      have := k₁.2; have := k₂.2; omega
    exact Prod.ext (Fin.ext hk) (Fin.ext hj)
  have hslot_lt : ∀ p : Fin B × Fin B, rightSlot B B p.1 p.2 < B * B * (2 * B - 1) := by
    rintro ⟨k, j⟩
    dsimp only
    have := leftSlot_add_rightSlot_lt (B₁ := B) ⟨0, hB⟩ ⟨0, hB⟩ k j
    omega
  have heq : packRight R B Y = ∑ t : Fin (B * B * (2 * B - 1)), D t * R ^ t.1 := by
    unfold packRight
    rw [← Fintype.sum_prod_type (fun p : Fin B × Fin B => Y p.1 p.2 * R ^ rightSlot B B p.1 p.2)]
    symm
    trans (∑ t : Fin (B * B * (2 * B - 1)), ∑ p : Fin B × Fin B,
      if rightSlot B B p.1 p.2 = t.1 then Y p.1 p.2 * R ^ t.1 else 0)
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hex : ∃ p : Fin B × Fin B, rightSlot B B p.1 p.2 = t.1
      · let p₀ := Classical.choose hex
        have hp₀ : rightSlot B B p₀.1 p₀.2 = t.1 := Classical.choose_spec hex
        rw [Finset.sum_eq_single p₀]
        · dsimp [D]; simp [hex, p₀, hp₀]
        · intro p _ hne
          have hns : rightSlot B B p.1 p.2 ≠ t.1 := fun h => hne (hslot_inj (h.trans hp₀.symm))
          simp [hns]
        · intro habs; exact (habs (Finset.mem_univ p₀)).elim
      · rw [Finset.sum_eq_zero]
        · dsimp [D]; simp [hex]
        · intro p _; have hns : rightSlot B B p.1 p.2 ≠ t.1 := fun h => hex ⟨p, h⟩; simp [hns]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      let tₚ : Fin (B * B * (2 * B - 1)) := ⟨rightSlot B B p.1 p.2, hslot_lt p⟩
      rw [Finset.sum_eq_single tₚ]
      · simp [tₚ]
      · intro t _ hne; have hv : rightSlot B B p.1 p.2 ≠ t.1 := fun h => hne (Fin.ext h.symm); simp [hv]
      · intro habs; exact (habs (Finset.mem_univ tₚ)).elim
  rw [heq]
  exact radix_sum_lt (by omega) D hD_lt

/-- Unrolled straight-line instructions setting `rDst := (m rBase) ^ e` (using `rOne = 1`,
`rZero = 0`, `rDst ≠ rBase, rOne, rZero`). -/
def unrollPowInstrs (rDst rBase rZero rOne : Int) : ℕ → List StdInstr
  | 0 => [StdInstr.add rDst rOne rZero]
  | e + 1 => unrollPowInstrs rDst rBase rZero rOne e ++ [StdInstr.mul rDst rDst rBase]

@[simp]
lemma length_unrollPowInstrs (rDst rBase rZero rOne : Int) (e : ℕ) :
    (unrollPowInstrs rDst rBase rZero rOne e).length = e + 1 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [unrollPowInstrs, ih]

lemma runStraightLine_unrollPowInstrs {W : ℕ}
    (rDst rBase rZero rOne : Int)
    (hne_base : rDst ≠ rBase)
    (e x : ℕ) (m : Int → BitVec W)
    (hz : m rZero = BitVec.ofNat W 0) (ho : m rOne = BitVec.ofNat W 1)
    (hb : m rBase = BitVec.ofNat W x) :
    ∃ m' : Int → BitVec W,
      runStraightLine (unrollPowInstrs rDst rBase rZero rOne e) m = some m' ∧
      m' rDst = BitVec.ofNat W (x ^ e) ∧
      ∀ a : Int, a ≠ rDst → m' a = m a := by
  induction e with
  | zero =>
    let m' : Int → BitVec W := fun a => if a = rDst then m rOne + m rZero else m a
    refine ⟨m', rfl, ?_, fun a ha => by simp [m', ha]⟩
    dsimp [m']
    simp only [↓reduceIte, ho, hz, ← BitVec.ofNat_add, Nat.add_zero]
  | succ e ih =>
    rcases ih with ⟨m₁, hrun₁, hdst₁, hpres₁⟩
    let m₂ : Int → BitVec W := fun a => if a = rDst then m₁ rDst * m₁ rBase else m₁ a
    refine ⟨m₂, ?_, ?_, ?_⟩
    · simp only [unrollPowInstrs, runStraightLine_append, hrun₁, Option.bind_some,
        runStraightLine, stepStraightLine]
      rfl
    · dsimp [m₂]
      simp only [↓reduceIte, hdst₁, hpres₁ rBase hne_base.symm, hb, ← BitVec.ofNat_mul, pow_succ]
    · intro a ha
      dsimp [m₂]; simp only [ha, ↓reduceIte]; exact hpres₁ a ha

lemma interleaveDigits_inj {K₀ : ℕ} (hK₀ : 0 < K₀) :
    ∀ (k : ℕ) {P₁ Q₁ P₂ Q₂ : ℕ},
      P₁ < K₀ ^ k → Q₁ < K₀ ^ k → P₂ < K₀ ^ k → Q₂ < K₀ ^ k →
      interleaveDigits K₀ k P₁ Q₁ = interleaveDigits K₀ k P₂ Q₂ →
      P₁ = P₂ ∧ Q₁ = Q₂ := by
  intro k
  induction k with
  | zero =>
    intro P₁ Q₁ P₂ Q₂ hP₁ hQ₁ hP₂ hQ₂ _
    simp only [pow_zero] at hP₁ hQ₁ hP₂ hQ₂
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    intro P₁ Q₁ P₂ Q₂ hP₁ hQ₁ hP₂ hQ₂ heq
    simp only [interleaveDigits] at heq
    have hM₀ : 0 < K₀ * K₀ := Nat.mul_pos hK₀ hK₀
    have hd₁ : (P₁ % K₀) * K₀ + (Q₁ % K₀) < K₀ * K₀ := by
      have hp : P₁ % K₀ + 1 ≤ K₀ := Nat.mod_lt P₁ hK₀
      have hq : Q₁ % K₀ < K₀ := Nat.mod_lt Q₁ hK₀
      nlinarith
    have hd₂ : (P₂ % K₀) * K₀ + (Q₂ % K₀) < K₀ * K₀ := by
      have hp : P₂ % K₀ + 1 ≤ K₀ := Nat.mod_lt P₂ hK₀
      have hq : Q₂ % K₀ < K₀ := Nat.mod_lt Q₂ hK₀
      nlinarith
    have hlow : (P₁ % K₀) * K₀ + (Q₁ % K₀) = (P₂ % K₀) * K₀ + (Q₂ % K₀) := by
      have hm := congrArg (· % (K₀ * K₀)) heq
      rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd₁,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd₂] at hm
    have hhigh : interleaveDigits K₀ k (P₁ / K₀) (Q₁ / K₀) =
        interleaveDigits K₀ k (P₂ / K₀) (Q₂ / K₀) := by
      have hd := congrArg (· / (K₀ * K₀)) heq
      rwa [Nat.add_mul_div_left _ _ hM₀, Nat.div_eq_of_lt hd₁, zero_add,
        Nat.add_mul_div_left _ _ hM₀, Nat.div_eq_of_lt hd₂, zero_add] at hd
    have hqm : Q₁ % K₀ = Q₂ % K₀ := by
      have hm := congrArg (· % K₀) hlow
      rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt Q₁ hK₀),
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt Q₂ hK₀)] at hm
    have hpm : P₁ % K₀ = P₂ % K₀ := by
      have hd := congrArg (· / K₀) hlow
      rwa [Nat.add_comm (_ * K₀), Nat.add_mul_div_right _ _ hK₀,
        Nat.div_eq_of_lt (Nat.mod_lt Q₁ hK₀), zero_add,
        Nat.add_comm (_ * K₀), Nat.add_mul_div_right _ _ hK₀,
        Nat.div_eq_of_lt (Nat.mod_lt Q₂ hK₀), zero_add] at hd
    have hdiv_lt : ∀ {X : ℕ}, X < K₀ ^ (k + 1) → X / K₀ < K₀ ^ k := fun hX => by
      rwa [Nat.div_lt_iff_lt_mul hK₀, ← pow_succ]
    rcases ih (hdiv_lt hP₁) (hdiv_lt hQ₁) (hdiv_lt hP₂) (hdiv_lt hQ₂) hhigh with ⟨hpd, hqd⟩
    exact ⟨by rw [← Nat.mod_add_div P₁ K₀, ← Nat.mod_add_div P₂ K₀, hpm, hpd],
           by rw [← Nat.mod_add_div Q₁ K₀, ← Nat.mod_add_div Q₂ K₀, hqm, hqd]⟩

/-- Total straight-line memory transformer (agrees with `runStraightLine` on every non-branching,
non-halting instruction list). -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.StdInstr.isStraightLine : StdInstr → Bool
  | .bltz _ _ | .accept | .reject => false
  | _ => true

def slState {W : ℕ} : List StdInstr → (Int → BitVec W) → (Int → BitVec W)
  | [], m => m
  | ins :: rest, m =>
    match stepStraightLine ins m with
    | some m' => slState rest m'
    | none => m

lemma runStraightLine_eq_slState {W : ℕ} (B : List StdInstr)
    (hB : ∀ ins ∈ B, ins.isStraightLine = true) (m : Int → BitVec W) :
    runStraightLine B m = some (slState B m) := by
  induction B generalizing m with
  | nil => rfl
  | cons ins rest ih =>
    have hins : ins.isStraightLine = true := hB ins (.head _)
    have hrest : ∀ x ∈ rest, x.isStraightLine = true := fun x hx => hB x (.tail _ hx)
    cases ins <;> simp [StdInstr.isStraightLine] at hins <;>
      simp only [runStraightLine, slState, stepStraightLine] <;>
      exact ih hrest _

lemma slState_append {W : ℕ} (B₁ B₂ : List StdInstr)
    (h₁ : ∀ ins ∈ B₁, ins.isStraightLine = true) (m : Int → BitVec W) :
    slState (B₁ ++ B₂) m = slState B₂ (slState B₁ m) := by
  induction B₁ generalizing m with
  | nil => rfl
  | cons ins rest ih =>
    have hins : ins.isStraightLine = true := h₁ ins (.head _)
    have hrest : ∀ x ∈ rest, x.isStraightLine = true := fun x hx => h₁ x (.tail _ hx)
    cases ins <;> simp [StdInstr.isStraightLine] at hins <;>
      simp only [List.cons_append, slState, stepStraightLine] <;>
      exact ih hrest _

/-! ## Section 3: Uniform Sub-Linear / Cube-Root Word-Length `StdInstr` Matrix Multiplier -/

/-- Relocatable `k`-digit base-`K₀` interleaver computing
`rOut (-47) := interleaveDigits K₀ k P_val Q_val` from `rP (-48)`, `rQ (-49)`, and `rk (-7)`. -/
def interleaveProg (K₀ : ℕ) : RelocProg :=
  let init : List StdInstr :=
    [.add (-50) (-48) (-1),
     .add (-51) (-49) (-1),
     .const (-52) 1,
     .const (-47) 0,
     .const (-53) K₀]
  let step : List StdInstr :=
    [.udiv (-54) (-50) (-53),
     .mul (-55) (-54) (-53),
     .sub (-55) (-50) (-55),
     .add (-50) (-54) (-1),
     .udiv (-54) (-51) (-53),
     .mul (-56) (-54) (-53),
     .sub (-56) (-51) (-56),
     .add (-51) (-54) (-1),
     .mul (-55) (-55) (-53),
     .add (-55) (-55) (-56),
     .mul (-55) (-55) (-52),
     .add (-47) (-47) (-55),
     .const (-56) (K₀ * K₀),
     .mul (-52) (-52) (-56)]
  (RelocProg.sl init).seq
    (RelocProg.forLoopZeroOk (-1) (-2) (-3) (-34) (-7) (-36) (RelocProg.sl step))

def interleaveScratch : Finset Int :=
  {-34, -36, -47, -50, -51, -52, -53, -54, -55, -56}

lemma runs_interleaveProg {W K₀ k P_val Q_val : ℕ}
    (_hK₀ : 0 < K₀)
    (hkW : 2 * (k + 1) ≤ 2 ^ W)
    (hKW : K₀ * K₀ < 2 ^ W)
    (_hMW : (K₀ * K₀) ^ k < 2 ^ W)
    (hPW : P_val < 2 ^ W) (hQW : Q_val < 2 ^ W)
    (m₀ : Int → BitVec W)
    (hz : m₀ (-1) = BitVec.ofInt W 0)
    (ho : m₀ (-2) = BitVec.ofInt W 1)
    (hneg : (m₀ (-3)).toInt < 0)
    (hk_reg : m₀ (-7) = BitVec.ofInt W (k : Int))
    (hP_reg : m₀ (-48) = BitVec.ofNat W P_val)
    (hQ_reg : m₀ (-49) = BitVec.ofNat W Q_val) :
    RelocRunsWithin (interleaveProg K₀) (9 + 17 * k) m₀ fun m' =>
      m' (-47) = BitVec.ofNat W (interleaveDigits K₀ k P_val Q_val) ∧
      ∀ a : Int, a ∉ interleaveScratch → m' a = m₀ a := by
  unfold interleaveProg
  have hK_lt_W : K₀ < 2 ^ W := by
    have : K₀ ≤ K₀ * K₀ := Nat.le_mul_self K₀
    omega
  let init : List StdInstr :=
    [.add (-50) (-48) (-1), .add (-51) (-49) (-1), .const (-52) 1, .const (-47) 0, .const (-53) K₀]
  let step : List StdInstr :=
    [.udiv (-54) (-50) (-53), .mul (-55) (-54) (-53), .sub (-55) (-50) (-55), .add (-50) (-54) (-1),
     .udiv (-54) (-51) (-53), .mul (-56) (-54) (-53), .sub (-56) (-51) (-56), .add (-51) (-54) (-1),
     .mul (-55) (-55) (-53), .add (-55) (-55) (-56), .mul (-55) (-55) (-52), .add (-47) (-47) (-55),
     .const (-56) (K₀ * K₀), .mul (-52) (-52) (-56)]
  have hinit_sl : ∀ ins ∈ init, ins.isStraightLine = true := by
    simp [init, StdInstr.isStraightLine]
  have hstep_sl : ∀ ins ∈ step, ins.isStraightLine = true := by
    simp [step, StdInstr.isStraightLine]
  let accAt (t : ℕ) : ℕ :=
    interleaveDigits K₀ k P_val Q_val -
      (K₀ * K₀) ^ t * interleaveDigits K₀ (k - t) (P_val / K₀ ^ t) (Q_val / K₀ ^ t)
  have hacc_split : ∀ t ≤ k,
      ∃ acc_t : ℕ,
        acc_t + (K₀ * K₀) ^ t * interleaveDigits K₀ (k - t) (P_val / K₀ ^ t) (Q_val / K₀ ^ t) =
          interleaveDigits K₀ k P_val Q_val := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨0, by simp⟩
    | succ t ih =>
      rcases ih (by omega) with ⟨acc_t, hacc_t⟩
      let pt := P_val / K₀ ^ t
      let qt := Q_val / K₀ ^ t
      let dig := (pt % K₀) * K₀ + (qt % K₀)
      refine ⟨acc_t + dig * (K₀ * K₀) ^ t, ?_⟩
      have hrem : k - t = (k - (t + 1)) + 1 := by omega
      have hp_div : P_val / K₀ ^ (t + 1) = pt / K₀ := by
        dsimp [pt]; rw [pow_succ, Nat.div_div_eq_div_mul]
      have hq_div : Q_val / K₀ ^ (t + 1) = qt / K₀ := by
        dsimp [qt]; rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hrem, interleaveDigits] at hacc_t
      rw [hp_div, hq_div, pow_succ]
      dsimp [pt, qt, dig] at hacc_t ⊢
      linarith
  let Inv (t : ℕ) (m : Int → BitVec W) : Prop :=
    t ≤ k ∧
    ∃ acc_t : ℕ,
      acc_t + (K₀ * K₀) ^ t * interleaveDigits K₀ (k - t) (P_val / K₀ ^ t) (Q_val / K₀ ^ t) =
        interleaveDigits K₀ k P_val Q_val ∧
      m (-47) = BitVec.ofNat W acc_t ∧
      m (-50) = BitVec.ofNat W (P_val / K₀ ^ t) ∧
      m (-51) = BitVec.ofNat W (Q_val / K₀ ^ t) ∧
      m (-52) = BitVec.ofNat W ((K₀ * K₀) ^ t) ∧
      m (-53) = BitVec.ofNat W K₀ ∧
      (t < k → m (-34) = BitVec.ofInt W (t : Int)) ∧
      ∀ a : Int, a ∉ interleaveScratch → m a = m₀ a
  apply RelocRunsWithin.mono (T₁ := 5 + (4 + k * (14 + 3))) (by omega)
    (Post₁ := Inv k)
  · intro m' ⟨_, acc_k, hsum, hm47, _, _, _, _, _, hpres⟩
    have hzero : interleaveDigits K₀ (k - k) (P_val / K₀ ^ k) (Q_val / K₀ ^ k) = 0 := by
      rw [Nat.sub_self]; rfl
    rw [hzero, Nat.mul_zero, Nat.add_zero] at hsum
    subst hsum
    exact ⟨hm47, hpres⟩
  · refine RelocProg.runs_seq (Mid := fun m₁ =>
        m₁ (-47) = BitVec.ofNat W 0 ∧
        m₁ (-50) = BitVec.ofNat W P_val ∧
        m₁ (-51) = BitVec.ofNat W Q_val ∧
        m₁ (-52) = BitVec.ofNat W 1 ∧
        m₁ (-53) = BitVec.ofNat W K₀ ∧
        ∀ a : Int, a ∉ interleaveScratch → m₁ a = m₀ a) ?_ ?_
    · refine RelocProg.runs_sl init m₀ (slState init m₀)
        (runStraightLine_eq_slState init hinit_sl m₀) ?_
      have hz0 : m₀ (-1) = 0#W := hz
      refine ⟨rfl, ?_, ?_, rfl, rfl, ?_⟩
      · change m₀ (-48) + m₀ (-1) = BitVec.ofNat W P_val
        rw [hP_reg, hz0, BitVec.add_zero]
      · change m₀ (-49) + m₀ (-1) = BitVec.ofNat W Q_val
        rw [hQ_reg, hz0, BitVec.add_zero]
      · intro a ha
        have h1 : a ≠ -50 := fun h => ha (by subst h; decide)
        have h2 : a ≠ -51 := fun h => ha (by subst h; decide)
        have h3 : a ≠ -52 := fun h => ha (by subst h; decide)
        have h4 : a ≠ -47 := fun h => ha (by subst h; decide)
        have h5 : a ≠ -53 := fun h => ha (by subst h; decide)
        dsimp [init, slState, stepStraightLine]
        simp [h1, h2, h3, h4, h5]
    · intro m₁ ⟨hm47, hm50, hm51, hm52, hm53, hpres₁⟩
      have hm1_z : m₁ (-1) = BitVec.ofInt W 0 := (hpres₁ (-1) (by decide)).trans hz
      have hm1_o : m₁ (-2) = BitVec.ofInt W 1 := (hpres₁ (-2) (by decide)).trans ho
      have hm1_neg : (m₁ (-3)).toInt < 0 := by rw [hpres₁ (-3) (by decide)]; exact hneg
      have hm1_k : m₁ (-7) = BitVec.ofInt W (k : Int) := (hpres₁ (-7) (by decide)).trans hk_reg
      refine RelocProg.runs_forLoopZeroOk (-1) (-2) (-3) (-34) (-7) (-36) (RelocProg.sl step)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hkW Inv ?_ m₁ hm1_z hm1_o hm1_neg hm1_k ?_
      · intro t m ht ⟨_, acc_t, hsum_t, h47, h50, h51, h52, h53, h34_fn, hpres_m⟩
        have h34 : m (-34) = BitVec.ofInt W (t : Int) := h34_fn ht
        refine RelocProg.runs_sl step m (slState step m)
          (runStraightLine_eq_slState step hstep_sl m) ?_
        let pt := P_val / K₀ ^ t
        let qt := Q_val / K₀ ^ t
        have hpt_lt : pt < 2 ^ W := lt_of_le_of_lt (Nat.div_le_self _ _) hPW
        have hqt_lt : qt < 2 ^ W := lt_of_le_of_lt (Nat.div_le_self _ _) hQW
        have hm_z : m (-1) = 0#W := (hpres_m (-1) (by decide)).trans hz
        have hm_o : m (-2) = BitVec.ofInt W 1 := (hpres_m (-2) (by decide)).trans ho
        have hm_k : m (-7) = BitVec.ofInt W (k : Int) := (hpres_m (-7) (by decide)).trans hk_reg
        let ms := slState step m
        have hpres_ms : ∀ a : Int, a ∉ interleaveScratch → ms a = m₀ a := by
          intro a ha
          have hn54 : a ≠ -54 := fun h => ha (by subst h; decide)
          have hn55 : a ≠ -55 := fun h => ha (by subst h; decide)
          have hn50 : a ≠ -50 := fun h => ha (by subst h; decide)
          have hn56 : a ≠ -56 := fun h => ha (by subst h; decide)
          have hn51 : a ≠ -51 := fun h => ha (by subst h; decide)
          have hn47 : a ≠ -47 := fun h => ha (by subst h; decide)
          have hn52 : a ≠ -52 := fun h => ha (by subst h; decide)
          dsimp [ms, step, slState, stepStraightLine]
          simp only [hn54, hn55, hn50, hn56, hn51, hn47, hn52, ↓reduceIte]
          exact hpres_m a ha
        have hms_34 : ms (-34) = BitVec.ofInt W (t : Int) := by
          dsimp [ms, step, slState, stepStraightLine]; exact h34
        have htoNat_pt : (BitVec.ofNat W pt).toNat = pt := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpt_lt]
        have htoNat_qt : (BitVec.ofNat W qt).toNat = qt := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqt_lt]
        have htoNat_K : (BitVec.ofNat W K₀).toNat = K₀ := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK_lt_W]
        have hsub_bv : ∀ x y : ℕ, y ≤ x →
            BitVec.ofNat W x - BitVec.ofNat W y = BitVec.ofNat W (x - y) := by
          intro x y hyx
          apply sub_eq_iff_eq_add.mpr
          rw [← BitVec.ofNat_add, Nat.sub_add_cancel hyx]
        have hp_rem_bv :
            BitVec.ofNat W pt - BitVec.ofNat W (pt / K₀) * BitVec.ofNat W K₀ =
              BitVec.ofNat W (pt % K₀) := by
          rw [← BitVec.ofNat_mul, hsub_bv pt ((pt / K₀) * K₀) (Nat.div_mul_le_self pt K₀)]
          congr 1
          have hdm := Nat.div_add_mod pt K₀
          rw [mul_comm K₀] at hdm
          omega
        have hq_rem_bv :
            BitVec.ofNat W qt - BitVec.ofNat W (qt / K₀) * BitVec.ofNat W K₀ =
              BitVec.ofNat W (qt % K₀) := by
          rw [← BitVec.ofNat_mul, hsub_bv qt ((qt / K₀) * K₀) (Nat.div_mul_le_self qt K₀)]
          congr 1
          have hdm := Nat.div_add_mod qt K₀
          rw [mul_comm K₀] at hdm
          omega
        have hms_50 : ms (-50) = BitVec.ofNat W (P_val / K₀ ^ (t + 1)) := by
          change BitVec.ofNat W ((m (-50)).toNat / (m (-53)).toNat) + m (-1) = _
          rw [h50, h53, hm_z, BitVec.add_zero, htoNat_pt, htoNat_K]
          dsimp [pt]; rw [pow_succ, Nat.div_div_eq_div_mul]
        have hms_51 : ms (-51) = BitVec.ofNat W (Q_val / K₀ ^ (t + 1)) := by
          change BitVec.ofNat W ((m (-51)).toNat / (m (-53)).toNat) + m (-1) = _
          rw [h51, h53, hm_z, BitVec.add_zero, htoNat_qt, htoNat_K]
          dsimp [qt]; rw [pow_succ, Nat.div_div_eq_div_mul]
        have hms_52 : ms (-52) = BitVec.ofNat W ((K₀ * K₀) ^ (t + 1)) := by
          change m (-52) * BitVec.ofNat W (K₀ * K₀) = _
          rw [h52, ← BitVec.ofNat_mul, pow_succ]
        have hms_53 : ms (-53) = BitVec.ofNat W K₀ := h53
        let dig := (pt % K₀) * K₀ + (qt % K₀)
        have hms_47 : ms (-47) = BitVec.ofNat W (acc_t + dig * (K₀ * K₀) ^ t) := by
          change m (-47) +
            (((m (-50) - BitVec.ofNat W ((m (-50)).toNat / (m (-53)).toNat) * m (-53)) * m (-53) +
              (m (-51) - BitVec.ofNat W ((m (-51)).toNat / (m (-53)).toNat) * m (-53))) * m (-52)) = _
          rw [h47, h50, h51, h52, h53, htoNat_pt, htoNat_qt, htoNat_K, hp_rem_bv, hq_rem_bv,
            ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
        refine ⟨hms_34, (hpres_ms (-2) (by decide)).trans ho,
          (hpres_ms (-7) (by decide)).trans hk_reg, ?_⟩
        refine ⟨Nat.succ_le_of_lt ht, acc_t + dig * (K₀ * K₀) ^ t, ?_,
          hms_47, hms_50, hms_51, hms_52, hms_53, fun _ => rfl, ?_⟩
        · have hrem : k - t = (k - (t + 1)) + 1 := by omega
          have hp_div : P_val / K₀ ^ (t + 1) = pt / K₀ := by
            dsimp [pt]; rw [pow_succ, Nat.div_div_eq_div_mul]
          have hq_div : Q_val / K₀ ^ (t + 1) = qt / K₀ := by
            dsimp [qt]; rw [pow_succ, Nat.div_div_eq_div_mul]
          rw [hrem, interleaveDigits] at hsum_t
          rw [hp_div, hq_div, pow_succ]
          dsimp [pt, qt, dig] at hsum_t ⊢
          linarith
        · intro a ha
          have hn36 : a ≠ -36 := fun h => ha (by subst h; decide)
          have hn34 : a ≠ -34 := fun h => ha (by subst h; decide)
          simp only [hn36, hn34, ↓reduceIte]
          exact hpres_ms a ha
      · intro m' h0 hm'
        refine ⟨Nat.zero_le k, 0, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hm' (-47) (by decide) (by decide)]; exact hm47
        · rw [hm' (-50) (by decide) (by decide)]; simpa using hm50
        · rw [hm' (-51) (by decide) (by decide)]; simpa using hm51
        · rw [hm' (-52) (by decide) (by decide)]; simpa using hm52
        · rw [hm' (-53) (by decide) (by decide)]; exact hm53
        · exact h0
        · intro a ha
          have hn36 : a ≠ -36 := fun h => ha (by subst h; decide)
          have hn34 : a ≠ -34 := fun h => ha (by subst h; decide)
          rw [hm' a hn36 hn34]
          exact hpres₁ a ha

/-! ### Unrolled Yates butterfly stage kernel & `k`-stage `yatesProg` -/

/-- `20`-instruction straight-line dual-unsigned term accumulation for a single `(ρ, d₀)` entry
of a Yates butterfly matrix `Φ`. -/
def yatesTermInstrs (d_in : ℕ) (rBaseP rBaseM : Int) (c : ℤ) (d₀ : Fin d_in) : List StdInstr :=
  let cp := c.toNat
  let cm := (-c).toNat
  [.const (-50) d_in,
   .mul (-50) (-50) (-34),
   .const (-51) d₀.1,
   .add (-50) (-51) (-50),
   .mul (-50) (-40) (-50),
   .add (-50) (-32) (-50),
   .sub (-51) rBaseP (-50),
   .load (-52) (-51),
   .sub (-51) rBaseM (-50),
   .load (-53) (-51),
   .const (-54) cp,
   .const (-55) cm,
   .mul (-50) (-54) (-52),
   .mul (-51) (-55) (-53),
   .add (-50) (-50) (-51),
   .add (-44) (-44) (-50),
   .mul (-50) (-54) (-53),
   .mul (-51) (-55) (-52),
   .add (-50) (-50) (-51),
   .add (-45) (-45) (-50)]

def yatesDotList (d_in : ℕ) (rBaseP rBaseM : Int) (Φ_row : Fin d_in → ℤ) :
    List (Fin d_in) → List StdInstr
  | [] => []
  | d₀ :: rest => yatesTermInstrs d_in rBaseP rBaseM (Φ_row d₀) d₀ ++
      yatesDotList d_in rBaseP rBaseM Φ_row rest

def yatesStoreRowInstrs (d_out : ℕ) (ρ : Fin d_out) : List StdInstr :=
  [.const (-50) d_out,
   .mul (-50) (-50) (-34),
   .const (-51) ρ.1,
   .add (-50) (-51) (-50),
   .mul (-50) (-40) (-50),
   .add (-50) (-32) (-50),
   .sub (-51) (-27) (-50),
   .store (-51) (-44),
   .sub (-51) (-28) (-50),
   .store (-51) (-45)]

def yatesRowInstrs (d_out d_in : ℕ) (rBaseP rBaseM : Int)
    (Φ : Fin d_out → Fin d_in → ℤ) (ρ : Fin d_out) : List StdInstr :=
  [.const (-44) 0, .const (-45) 0] ++
    yatesDotList d_in rBaseP rBaseM (Φ ρ) (List.finRange d_in) ++
    yatesStoreRowInstrs d_out ρ

def yatesAllRowsList (d_out d_in : ℕ) (rBaseP rBaseM : Int)
    (Φ : Fin d_out → Fin d_in → ℤ) : List (Fin d_out) → List StdInstr
  | [] => []
  | ρ :: rest => yatesRowInstrs d_out d_in rBaseP rBaseM Φ ρ ++
      yatesAllRowsList d_out d_in rBaseP rBaseM Φ rest

def yatesCellKernel (d_out d_in : ℕ) (rBaseP rBaseM : Int)
    (Φ : Fin d_out → Fin d_in → ℤ) : List StdInstr :=
  yatesAllRowsList d_out d_in rBaseP rBaseM Φ (List.finRange d_out)

/-- Complete `k`-stage Yates tensor-power butterfly transforming the dual-unsigned heap buffer pair
`(rBaseP, rBaseM)` in-place via temporary buffer pair `(-27, -28)`. -/
def yatesProg (d_out d_in : ℕ) (Φ : Fin d_out → Fin d_in → ℤ)
    (rBaseP rBaseM rInPow : Int) : RelocProg :=
  let init : List StdInstr :=
    [.const (-40) 1, .const (-41) d_in, .udiv (-41) rInPow (-41)]
  let copyStep : List StdInstr :=
    [.sub (-50) (-27) (-32), .load (-51) (-50),
     .sub (-50) rBaseP (-32), .store (-50) (-51),
     .sub (-50) (-28) (-32), .load (-51) (-50),
     .sub (-50) rBaseM (-32), .store (-50) (-51)]
  let copyPrep : List StdInstr :=
    [.const (-46) d_out, .mul (-46) (-40) (-46), .mul (-46) (-46) (-41)]
  let stageAdvance : List StdInstr :=
    [.const (-50) d_out, .mul (-40) (-40) (-50),
     .const (-50) d_in, .udiv (-41) (-41) (-50)]
  let betaLoop :=
    RelocProg.forLoop (-34) (-2) (-41) (-36)
      (RelocProg.sl (yatesCellKernel d_out d_in rBaseP rBaseM Φ))
  let alphaLoop := RelocProg.forLoop (-32) (-2) (-40) (-36) betaLoop
  let copyLoop := RelocProg.forLoop (-32) (-2) (-46) (-36) (RelocProg.sl copyStep)
  let stageBody :=
    alphaLoop.seq ((RelocProg.sl copyPrep).seq (copyLoop.seq (RelocProg.sl stageAdvance)))
  let positiveBranch :=
    (RelocProg.sl init).seq (RelocProg.forLoop (-30) (-2) (-7) (-36) stageBody)
  RelocProg.ifLt (-1) (-7) (-36) (-3) positiveBranch (RelocProg.sl [])

/-- Phase 6 pointwise 4-way target-masked 3D Kronecker block multiplier over `α = 0 .. r₀^k - 1`
(`r_pow` in `-10`, `targetMask` in `-15`, `Up/Um/Vp/Vm/Zp/Zm` base pointers in `-21 .. -26`). -/
def phase6PointwiseMulProg : RelocProg :=
  let body : List StdInstr :=
    [.sub (-50) (-21) (-30), .load (-40) (-50),   -- up = Up[α]
     .sub (-50) (-22) (-30), .load (-41) (-50),   -- um = Um[α]
     .sub (-50) (-23) (-30), .load (-42) (-50),   -- vp = Vp[α]
     .sub (-50) (-24) (-30), .load (-43) (-50),   -- vm = Vm[α]
     .mul (-51) (-40) (-42), .bitAnd (-51) (-51) (-15),
     .mul (-52) (-41) (-43), .bitAnd (-52) (-52) (-15),
     .add (-44) (-51) (-52),                      -- zp
     .mul (-51) (-40) (-43), .bitAnd (-51) (-51) (-15),
     .mul (-52) (-41) (-42), .bitAnd (-52) (-52) (-15),
     .add (-45) (-51) (-52),                      -- zm
     .sub (-50) (-25) (-30), .store (-50) (-44),  -- Zp[α] := zp
     .sub (-50) (-26) (-30), .store (-50) (-45)]  -- Zm[α] := zm
  RelocProg.forLoop (-30) (-2) (-10) (-36) (RelocProg.sl body)

def yatesNorm {d_out d_in : ℕ} (Φ : Fin d_out → Fin d_in → ℤ) : ℕ :=
  1 + ∑ ρ : Fin d_out, ∑ d₀ : Fin d_in, (Φ ρ d₀).natAbs

def yatesRegScratch : Finset Int :=
  {-30, -32, -34, -36, -40, -41, -42, -43, -44, -45, -46, -50, -51, -52, -53, -54, -55}

private lemma yates_addr_toInt {W D_pow : ℕ} {base : Int} {off : ℕ}
    (hbase : base ≤ -100) (hoff : off < D_pow)
    (hW : 2 * ((-base).natAbs + D_pow + 2) ≤ 2 ^ W) :
    (BitVec.ofInt W base - BitVec.ofNat W off).toInt = base - (off : Int) := by
  rw [← BitVec.ofInt_natCast W off, ← bitvec_ofInt_sub]
  apply toInt_ofInt_of_two_mul_le
  have habs : (base - (off : Int)).natAbs ≤ (-base).natAbs + D_pow := by omega
  omega

private lemma length_yatesDotList (d_in : ℕ) (rBaseP rBaseM : Int)
    (Φ_row : Fin d_in → ℤ) (ds : List (Fin d_in)) :
    (yatesDotList d_in rBaseP rBaseM Φ_row ds).length = 20 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d₀ rest ih =>
    simp only [yatesDotList, List.length_append, ih, List.length_cons]
    dsimp [yatesTermInstrs]; omega

private lemma length_yatesAllRowsList (d_out d_in : ℕ) (rBaseP rBaseM : Int)
    (Φ : Fin d_out → Fin d_in → ℤ) (ρs : List (Fin d_out)) :
    (yatesAllRowsList d_out d_in rBaseP rBaseM Φ ρs).length =
      (20 * d_in + 12) * ρs.length := by
  induction ρs with
  | nil => rfl
  | cons ρ rest ih =>
    simp only [yatesAllRowsList, yatesRowInstrs, List.length_append, ih, List.length_cons,
      length_yatesDotList, List.length_finRange]
    dsimp [yatesStoreRowInstrs]; ring

lemma length_yatesCellKernel (d_out d_in : ℕ) (rBaseP rBaseM : Int)
    (Φ : Fin d_out → Fin d_in → ℤ) :
    (yatesCellKernel d_out d_in rBaseP rBaseM Φ).length = (20 * d_in + 12) * d_out := by
  simp [yatesCellKernel, length_yatesAllRowsList]

private lemma yatesDotList_isStraightLine (d_in : ℕ) (rBaseP rBaseM : Int)
    (Φ_row : Fin d_in → ℤ) (ds : List (Fin d_in)) :
    ∀ ins ∈ yatesDotList d_in rBaseP rBaseM Φ_row ds, ins.isStraightLine = true := by
  induction ds with
  | nil => intro _ h; cases h
  | cons d₀ rest ih =>
    intro ins hins
    rcases List.mem_append.mp hins with h1 | h2
    · simp [yatesTermInstrs, StdInstr.isStraightLine] at h1 ⊢
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact ih ins h2

private lemma yatesCellKernel_isStraightLine (d_out d_in : ℕ) (rBaseP rBaseM : Int)
    (Φ : Fin d_out → Fin d_in → ℤ) :
    ∀ ins ∈ yatesCellKernel d_out d_in rBaseP rBaseM Φ, ins.isStraightLine = true := by
  suffices h : ∀ ρs : List (Fin d_out),
      ∀ ins ∈ yatesAllRowsList d_out d_in rBaseP rBaseM Φ ρs, ins.isStraightLine = true from
    h (List.finRange d_out)
  intro ρs
  induction ρs with
  | nil => intro _ h; cases h
  | cons ρ rest ih =>
    intro ins hins
    simp only [yatesAllRowsList, yatesRowInstrs, List.mem_append] at hins
    rcases hins with ((h0 | hdot) | hst) | hrest
    · simp at h0; rcases h0 with rfl | rfl <;> rfl
    · exact yatesDotList_isStraightLine d_in rBaseP rBaseM (Φ ρ) _ ins hdot
    · simp [yatesStoreRowInstrs] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact ih ins hrest

private lemma slState_yatesDotList {W B d_out d_in s α β D_pow : ℕ}
    {pack : (Fin B → Fin B → ℕ) → ℕ}
    (hadd : ∀ U V, pack (fun i j => U i j + V i j) = pack U + pack V)
    (hsmul : ∀ c U, pack (fun i j => c * U i j) = c * pack U)
    {rBaseP rBaseM : Int} (hrP : -28 ≤ rBaseP ∧ rBaseP ≤ -21)
    (hrM : -28 ≤ rBaseM ∧ rBaseM ≤ -21)
    {baseP baseM : Int} (hbaseP : baseP ≤ -100) (hbaseM : baseM ≤ -100)
    (hW_P : 2 * ((-baseP).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_M : 2 * ((-baseM).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hoff_bound : ∀ d₀ : Fin d_in, α + d_out ^ s * (d₀.1 + d_in * β) < D_pow)
    {B_cur : ℕ} {Cur : ℕ → Fin B → Fin B → ℤ}
    (Φ_row : Fin d_in → ℤ)
    (ds : List (Fin d_in))
    (m : Int → BitVec W)
    (hm32 : m (-32) = BitVec.ofNat W α)
    (hm34 : m (-34) = BitVec.ofNat W β)
    (hm40 : m (-40) = BitVec.ofNat W (d_out ^ s))
    (hmBaseP : m rBaseP = BitVec.ofInt W baseP)
    (hmBaseM : m rBaseM = BitVec.ofInt W baseM)
    (hSrc : ∀ off < D_pow,
      ∃ wp wm : ℕ,
        m (baseP - (off : Int)) = BitVec.ofNat W wp ∧
        m (baseM - (off : Int)) = BitVec.ofNat W wm ∧
        DualPacked pack B_cur wp wm (Cur off))
    {B_acc accP accM : ℕ} {Acc : Fin B → Fin B → ℤ}
    (hm44 : m (-44) = BitVec.ofNat W accP)
    (hm45 : m (-45) = BitVec.ofNat W accM)
    (hAcc : DualPacked pack B_acc accP accM Acc) :
    let m' := slState (yatesDotList d_in rBaseP rBaseM Φ_row ds) m
    (∃ wp' wm' : ℕ,
      m' (-44) = BitVec.ofNat W wp' ∧
      m' (-45) = BitVec.ofNat W wm' ∧
      DualPacked pack
        (B_acc + (ds.map (fun d₀ => (Φ_row d₀).natAbs)).sum * B_cur)
        wp' wm'
        (fun i j => Acc i j +
          (ds.map (fun d₀ => Φ_row d₀ * Cur (α + d_out ^ s * (d₀.1 + d_in * β)) i j)).sum)) ∧
    ∀ a : Int, a ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) → m' a = m a := by
  induction ds generalizing m B_acc accP accM Acc with
  | nil =>
    dsimp [yatesDotList, slState]
    exact ⟨⟨accP, accM, hm44, hm45, by simpa using hAcc⟩, fun _ _ => rfl⟩
  | cons d₀ rest ih =>
    have hterm_sl : ∀ ins ∈ yatesTermInstrs d_in rBaseP rBaseM (Φ_row d₀) d₀,
        ins.isStraightLine = true := by
      intro ins hins
      exact yatesDotList_isStraightLine d_in rBaseP rBaseM Φ_row [d₀] ins
        (by simp [yatesDotList, hins])
    let m₁ := slState (yatesTermInstrs d_in rBaseP rBaseM (Φ_row d₀) d₀) m
    have hsplit : slState (yatesDotList d_in rBaseP rBaseM Φ_row (d₀ :: rest)) m =
        slState (yatesDotList d_in rBaseP rBaseM Φ_row rest) m₁ := by
      simp only [yatesDotList, slState_append _ _ hterm_sl]
      rfl
    have hpres₁ : ∀ a : Int,
        a ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) → m₁ a = m a := by
      intro a ha
      have h44 : a ≠ -44 := fun h => ha (by subst h; decide)
      have h45 : a ≠ -45 := fun h => ha (by subst h; decide)
      have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
      have h51 : a ≠ -51 := fun h => ha (by subst h; decide)
      have h52 : a ≠ -52 := fun h => ha (by subst h; decide)
      have h53 : a ≠ -53 := fun h => ha (by subst h; decide)
      have h54 : a ≠ -54 := fun h => ha (by subst h; decide)
      have h55 : a ≠ -55 := fun h => ha (by subst h; decide)
      dsimp [m₁, yatesTermInstrs, slState, stepStraightLine]
      simp [h44, h45, h50, h51, h52, h53, h54, h55]
    let off := α + d_out ^ s * (d₀.1 + d_in * β)
    rcases hSrc off (hoff_bound d₀) with ⟨wp, wm, hwp, hwm, hdp⟩
    let c := Φ_row d₀
    let cp := c.toNat
    let cm := (-c).toNat
    have hrP_not : rBaseP ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    have hrM_not : rBaseM ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    have hrP_ne50 : rBaseP ≠ -50 := by omega
    have hrP_ne51 : rBaseP ≠ -51 := by omega
    have hrM_ne50 : rBaseM ≠ -50 := by omega
    have hrM_ne51 : rBaseM ≠ -51 := by omega
    have hrM_ne52 : rBaseM ≠ -52 := by omega
    have hoff_bv :
        m (-32) + m (-40) * (BitVec.ofNat W d₀.1 + BitVec.ofNat W d_in * m (-34)) =
          BitVec.ofNat W off := by
      rw [hm32, hm34, hm40, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul,
        ← BitVec.ofNat_add]
    have haddrP : (m rBaseP - BitVec.ofNat W off).toInt = baseP - (off : Int) := by
      rw [hmBaseP]; exact yates_addr_toInt hbaseP (hoff_bound d₀) hW_P
    have haddrM : (m rBaseM - BitVec.ofNat W off).toInt = baseM - (off : Int) := by
      rw [hmBaseM]; exact yates_addr_toInt hbaseM (hoff_bound d₀) hW_M
    have hP50 : baseP - (off : Int) ≠ -50 := by omega
    have hP51 : baseP - (off : Int) ≠ -51 := by omega
    have hM50 : baseM - (off : Int) ≠ -50 := by omega
    have hM51 : baseM - (off : Int) ≠ -51 := by omega
    have hM52 : baseM - (off : Int) ≠ -52 := by omega
    have hm₁_44 : m₁ (-44) = BitVec.ofNat W (accP + cp * wp + cm * wm) := by
      dsimp [m₁, yatesTermInstrs, slState, stepStraightLine]
      simp [hrP_ne50, hrP_ne51, hrM_ne50, hrM_ne51, hrM_ne52, hoff_bv,
        haddrP, haddrM, hP50, hP51, hM50, hM51, hM52, hwp, hwm, hm44,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.add_assoc]
      rfl
    have hm₁_45 : m₁ (-45) = BitVec.ofNat W (accM + cp * wm + cm * wp) := by
      dsimp [m₁, yatesTermInstrs, slState, stepStraightLine]
      simp [hrP_ne50, hrP_ne51, hrM_ne50, hrM_ne51, hrM_ne52, hoff_bv,
        haddrP, haddrM, hP50, hP51, hM50, hM51, hM52, hwp, hwm, hm45,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.add_assoc]
      rfl
    have hdp₁ := dualPacked_add_smul pack hadd hsmul c hAcc hdp
    have hSrc₁ : ∀ off' < D_pow,
        ∃ wp wm : ℕ,
          m₁ (baseP - (off' : Int)) = BitVec.ofNat W wp ∧
          m₁ (baseM - (off' : Int)) = BitVec.ofNat W wm ∧
          DualPacked pack B_cur wp wm (Cur off') := by
      intro off' hoff'
      have hnotP : baseP - (off' : Int) ∉
          ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      have hnotM : baseM - (off' : Int) ∉
          ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      rw [hpres₁ _ hnotP, hpres₁ _ hnotM]
      exact hSrc off' hoff'
    rcases ih m₁
      ((hpres₁ (-32) (by decide)).trans hm32)
      ((hpres₁ (-34) (by decide)).trans hm34)
      ((hpres₁ (-40) (by decide)).trans hm40)
      ((hpres₁ rBaseP hrP_not).trans hmBaseP)
      ((hpres₁ rBaseM hrM_not).trans hmBaseM)
      hSrc₁ hm₁_44 hm₁_45 hdp₁ with ⟨⟨wp', wm', hwp', hwm', hdp'⟩, hpres_rest⟩
    rw [hsplit]
    refine ⟨⟨wp', wm', hwp', hwm', ?_⟩, fun a ha => (hpres_rest a ha).trans (hpres₁ a ha)⟩
    simp only [List.map_cons, List.sum_cons]
    have hb_eq : B_acc + c.natAbs * B_cur +
        (List.map (fun d₀ => (Φ_row d₀).natAbs) rest).sum * B_cur =
      B_acc + (c.natAbs + (List.map (fun d₀ => (Φ_row d₀).natAbs) rest).sum) * B_cur := by ring
    have hfn_eq : (fun i j => Acc i j + c * Cur off i j +
        (List.map (fun d => Φ_row d * Cur (α + d_out ^ s * (d.1 + d_in * β)) i j) rest).sum) =
      (fun i j => Acc i j + (c * Cur off i j +
        (List.map (fun d => Φ_row d * Cur (α + d_out ^ s * (d.1 + d_in * β)) i j) rest).sum)) := by
      funext i j; ring
    rw [← hb_eq, ← hfn_eq]
    exact hdp'

private lemma list_finRange_map_sum_nat {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ x : Fin n, f x := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; simp

private lemma list_finRange_map_sum_int {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ x : Fin n, f x := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; simp

private lemma slState_yatesStoreRowInstrs {W : ℕ} (d_out : ℕ) (ρ : Fin d_out)
    (m : Int → BitVec W)
    (haTp_28 : (m (-27) - (m (-32) + m (-40) *
      (BitVec.ofNat W ρ.1 + BitVec.ofNat W d_out * m (-34)))).toInt ≠ -28)
    (haTp_50 : (m (-27) - (m (-32) + m (-40) *
      (BitVec.ofNat W ρ.1 + BitVec.ofNat W d_out * m (-34)))).toInt ≠ -50)
    (haTp_45 : (m (-27) - (m (-32) + m (-40) *
      (BitVec.ofNat W ρ.1 + BitVec.ofNat W d_out * m (-34)))).toInt ≠ -45) :
    let v50 := m (-32) + m (-40) * (BitVec.ofNat W ρ.1 + BitVec.ofNat W d_out * m (-34))
    let aTp := (m (-27) - v50).toInt
    let aTm := (m (-28) - v50).toInt
    slState (yatesStoreRowInstrs d_out ρ) m = fun a =>
      if a = aTm then m (-45)
      else if a = -51 then m (-28) - v50
      else if a = aTp then m (-44)
      else if a = -50 then v50
      else m a := by
  dsimp only [yatesStoreRowInstrs, slState, stepStraightLine]
  funext a
  simp only [
    (by decide : (-34 : Int) ≠ -50),
    (by decide : (-50 : Int) ≠ -51),
    (by decide : (-40 : Int) ≠ -50), (by decide : (-40 : Int) ≠ -51),
    (by decide : (-32 : Int) ≠ -50), (by decide : (-32 : Int) ≠ -51),
    (by decide : (-27 : Int) ≠ -50), (by decide : (-27 : Int) ≠ -51),
    (by decide : (-44 : Int) ≠ -51), (by decide : (-44 : Int) ≠ -50),
    (by decide : (-28 : Int) ≠ -51), (by decide : (-28 : Int) ≠ -50),
    (by decide : (-45 : Int) ≠ -51), (by decide : (-45 : Int) ≠ -50),
    haTp_28.symm, haTp_50.symm, haTp_45.symm, ↓reduceIte]
  by_cases h1 : a = (m (-28) - (m (-32) + m (-40) *
      (BitVec.ofNat W ρ.1 + BitVec.ofNat W d_out * m (-34)))).toInt
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a = -51
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : a = (m (-27) - (m (-32) + m (-40) *
          (BitVec.ofNat W ρ.1 + BitVec.ofNat W d_out * m (-34)))).toInt
      · simp only [h3, ↓reduceIte]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : a = -50 <;> simp only [h4, ↓reduceIte]

private lemma slState_yatesAllRowsList {W B d_out d_in s α β D_pow : ℕ}
    (hd_out : 0 < d_out) (hα_lt : α < d_out ^ s)
    {pack : (Fin B → Fin B → ℕ) → ℕ}
    (hz_pack : pack (fun _ _ => 0) = 0)
    (hadd : ∀ U V, pack (fun i j => U i j + V i j) = pack U + pack V)
    (hsmul : ∀ c U, pack (fun i j => c * U i j) = c * pack U)
    {rBaseP rBaseM : Int} (hrP : -26 ≤ rBaseP ∧ rBaseP ≤ -21)
    (hrM : -26 ≤ rBaseM ∧ rBaseM ≤ -21)
    {baseP baseM baseTp baseTm : Int}
    (hbaseP : baseP ≤ -100) (hbaseM : baseM ≤ -100)
    (hbaseTp : baseTp ≤ -100) (hbaseTm : baseTm ≤ -100)
    (hdisj_PTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hdisj_PTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hdisj_MTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hdisj_MTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hdisj_TpTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseTp - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hW_P : 2 * ((-baseP).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_M : 2 * ((-baseM).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tp : 2 * ((-baseTp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tm : 2 * ((-baseTm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hoff_in_lt : ∀ d₀ : Fin d_in, α + d_out ^ s * (d₀.1 + d_in * β) < D_pow)
    (hoff_out_lt : ∀ ρ : Fin d_out, α + d_out ^ s * (ρ.1 + d_out * β) < D_pow)
    {B_cur : ℕ} {Cur : ℕ → Fin B → Fin B → ℤ}
    (Φ : Fin d_out → Fin d_in → ℤ)
    (ρs : List (Fin d_out)) (hρs_nodup : ρs.Nodup)
    (m : Int → BitVec W)
    (hm32 : m (-32) = BitVec.ofNat W α)
    (hm34 : m (-34) = BitVec.ofNat W β)
    (hm40 : m (-40) = BitVec.ofNat W (d_out ^ s))
    (hmBaseP : m rBaseP = BitVec.ofInt W baseP)
    (hmBaseM : m rBaseM = BitVec.ofInt W baseM)
    (hm27 : m (-27) = BitVec.ofInt W baseTp)
    (hm28 : m (-28) = BitVec.ofInt W baseTm)
    (hSrc : ∀ off < D_pow,
      ∃ wp wm : ℕ,
        m (baseP - (off : Int)) = BitVec.ofNat W wp ∧
        m (baseM - (off : Int)) = BitVec.ofNat W wm ∧
        DualPacked pack B_cur wp wm (Cur off)) :
    let m' := slState (yatesAllRowsList d_out d_in rBaseP rBaseM Φ ρs) m
    (∀ ρ ∈ ρs,
      let outOff := α + d_out ^ s * (ρ.1 + d_out * β)
      ∃ wp' wm' : ℕ,
        m' (baseTp - (outOff : Int)) = BitVec.ofNat W wp' ∧
        m' (baseTm - (outOff : Int)) = BitVec.ofNat W wm' ∧
        DualPacked pack (yatesNorm Φ * B_cur) wp' wm'
          (fun i j => yatesSingleStage d_out d_in hd_out Φ s (fun idx => Cur idx i j) outOff)) ∧
    ∀ a : Int,
      a ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) →
      (∀ ρ ∈ ρs, a ≠ baseTp - ((α + d_out ^ s * (ρ.1 + d_out * β) : ℕ) : Int) ∧
                 a ≠ baseTm - ((α + d_out ^ s * (ρ.1 + d_out * β) : ℕ) : Int)) →
      m' a = m a := by
  dsimp only
  revert hρs_nodup
  induction ρs generalizing m with
  | nil =>
    intro _
    dsimp only [yatesAllRowsList, slState]
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ _ => rfl⟩
  | cons ρ rest ih =>
    intro hρs_nodup
    have hρ_not_mem : ρ ∉ rest := (List.nodup_cons.mp hρs_nodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hρs_nodup).2
    let zInit : List StdInstr := [.const (-44) 0, .const (-45) 0]
    let dotCode := yatesDotList d_in rBaseP rBaseM (Φ ρ) (List.finRange d_in)
    let stCode := yatesStoreRowInstrs d_out ρ
    have hz_sl : ∀ ins ∈ zInit, ins.isStraightLine = true := by decide
    have hdot_sl : ∀ ins ∈ dotCode, ins.isStraightLine = true :=
      yatesDotList_isStraightLine d_in rBaseP rBaseM (Φ ρ) _
    have hst_sl : ∀ ins ∈ stCode, ins.isStraightLine = true := by
      intro ins hins
      simp [stCode, yatesStoreRowInstrs] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hrow_sl : ∀ ins ∈ yatesRowInstrs d_out d_in rBaseP rBaseM Φ ρ,
        ins.isStraightLine = true := by
      intro ins hins
      simp only [yatesRowInstrs, List.mem_append] at hins
      rcases hins with (h1 | h2) | h3
      · exact hz_sl ins h1
      · exact hdot_sl ins h2
      · exact hst_sl ins h3
    let m₀ := slState zInit m
    let m₁ := slState dotCode m₀
    let m₂ := slState stCode m₁
    have hrow_eq : yatesRowInstrs d_out d_in rBaseP rBaseM Φ ρ = (zInit ++ dotCode) ++ stCode := by
      simp [yatesRowInstrs, zInit, dotCode, stCode]
    have hsplit : slState (yatesAllRowsList d_out d_in rBaseP rBaseM Φ (ρ :: rest)) m =
        slState (yatesAllRowsList d_out d_in rBaseP rBaseM Φ rest) m₂ := by
      simp only [yatesAllRowsList, slState_append _ _ hrow_sl]
      dsimp only [m₂, m₁, m₀]
      rw [hrow_eq, slState_append _ _ (by
        intro ins hins; rcases List.mem_append.mp hins with h1 | h2
        · exact hz_sl ins h1
        · exact hdot_sl ins h2),
        slState_append _ _ hz_sl]
    have hpres₀ : ∀ a : Int, a ≠ -44 → a ≠ -45 → m₀ a = m a := by
      intro a h44 h45; dsimp [m₀, zInit, slState, stepStraightLine]; simp [h44, h45]
    have hrP_b : -28 ≤ rBaseP ∧ rBaseP ≤ -21 := ⟨by omega, hrP.2⟩
    have hrM_b : -28 ≤ rBaseM ∧ rBaseM ≤ -21 := ⟨by omega, hrM.2⟩
    have hSrc₀ : ∀ off < D_pow,
        ∃ wp wm : ℕ,
          m₀ (baseP - (off : Int)) = BitVec.ofNat W wp ∧
          m₀ (baseM - (off : Int)) = BitVec.ofNat W wm ∧
          DualPacked pack B_cur wp wm (Cur off) := by
      intro off hoff
      rw [hpres₀ _ (by omega) (by omega), hpres₀ _ (by omega) (by omega)]
      exact hSrc off hoff
    rcases slState_yatesDotList hadd hsmul hrP_b hrM_b hbaseP hbaseM hW_P hW_M hoff_in_lt
      (Φ ρ) (List.finRange d_in) m₀
      ((hpres₀ (-32) (by decide) (by decide)).trans hm32)
      ((hpres₀ (-34) (by decide) (by decide)).trans hm34)
      ((hpres₀ (-40) (by decide) (by decide)).trans hm40)
      ((hpres₀ rBaseP (by omega) (by omega)).trans hmBaseP)
      ((hpres₀ rBaseM (by omega) (by omega)).trans hmBaseM)
      hSrc₀ (rfl : m₀ (-44) = BitVec.ofNat W 0) (rfl : m₀ (-45) = BitVec.ofNat W 0)
      (dualPacked_zero pack hz_pack) with ⟨⟨wp_ρ, wm_ρ, hwp_ρ, hwm_ρ, hdp_ρ⟩, hpres₁⟩
    let outOff := α + d_out ^ s * (ρ.1 + d_out * β)
    have hout_lt : outOff < D_pow := hoff_out_lt ρ
    have hm₁_32 : m₁ (-32) = BitVec.ofNat W α :=
      (hpres₁ (-32) (by decide)).trans ((hpres₀ (-32) (by decide) (by decide)).trans hm32)
    have hm₁_34 : m₁ (-34) = BitVec.ofNat W β :=
      (hpres₁ (-34) (by decide)).trans ((hpres₀ (-34) (by decide) (by decide)).trans hm34)
    have hm₁_40 : m₁ (-40) = BitVec.ofNat W (d_out ^ s) :=
      (hpres₁ (-40) (by decide)).trans ((hpres₀ (-40) (by decide) (by decide)).trans hm40)
    have hm₁_27 : m₁ (-27) = BitVec.ofInt W baseTp :=
      (hpres₁ (-27) (by decide)).trans ((hpres₀ (-27) (by decide) (by decide)).trans hm27)
    have hm₁_28 : m₁ (-28) = BitVec.ofInt W baseTm :=
      (hpres₁ (-28) (by decide)).trans ((hpres₀ (-28) (by decide) (by decide)).trans hm28)
    have hout_bv :
        m₁ (-32) + m₁ (-40) * (BitVec.ofNat W ρ.1 + BitVec.ofNat W d_out * m₁ (-34)) =
          BitVec.ofNat W outOff := by
      rw [hm₁_32, hm₁_34, hm₁_40, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    have haddrTp : (m₁ (-27) - BitVec.ofNat W outOff).toInt = baseTp - (outOff : Int) := by
      rw [hm₁_27]; exact yates_addr_toInt hbaseTp hout_lt hW_Tp
    have haddrTm : (m₁ (-28) - BitVec.ofNat W outOff).toInt = baseTm - (outOff : Int) := by
      rw [hm₁_28]; exact yates_addr_toInt hbaseTm hout_lt hW_Tm
    have hTp_ne_Tm : baseTp - (outOff : Int) ≠ baseTm - (outOff : Int) :=
      hdisj_TpTm outOff hout_lt outOff hout_lt
    have hTp_regs : baseTp - (outOff : Int) ≠ -28 ∧ baseTp - (outOff : Int) ≠ -50 ∧
        baseTp - (outOff : Int) ≠ -51 ∧ baseTp - (outOff : Int) ≠ -45 := by omega
    have hm₂_closed : ∀ a : Int,
        m₂ a =
          if a = baseTm - (outOff : Int) then m₁ (-45)
          else if a = -51 then m₁ (-28) - BitVec.ofNat W outOff
          else if a = baseTp - (outOff : Int) then m₁ (-44)
          else if a = -50 then BitVec.ofNat W outOff
          else m₁ a := by
      intro a
      have hc := congrFun (slState_yatesStoreRowInstrs d_out ρ m₁
        (by rw [hout_bv, haddrTp]; exact hTp_regs.1)
        (by rw [hout_bv, haddrTp]; exact hTp_regs.2.1)
        (by rw [hout_bv, haddrTp]; exact hTp_regs.2.2.2)) a
      change slState (yatesStoreRowInstrs d_out ρ) m₁ a = _
      rw [hc]
      simp only [hout_bv, haddrTp, haddrTm]
    have hm₂_Tp : m₂ (baseTp - (outOff : Int)) = BitVec.ofNat W wp_ρ := by
      rw [hm₂_closed]
      simp only [hTp_ne_Tm, hTp_regs.2.2.1, ↓reduceIte]
      exact hwp_ρ
    have hm₂_Tm : m₂ (baseTm - (outOff : Int)) = BitVec.ofNat W wm_ρ := by
      rw [hm₂_closed]
      simp only [↓reduceIte]
      exact hwm_ρ
    have hpres₂ : ∀ a : Int,
        a ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) →
        a ≠ baseTp - (outOff : Int) → a ≠ baseTm - (outOff : Int) → m₂ a = m a := by
      intro a ha hneTp hneTm
      have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
      have h51 : a ≠ -51 := fun h => ha (by subst h; decide)
      have h44 : a ≠ -44 := fun h => ha (by subst h; decide)
      have h45 : a ≠ -45 := fun h => ha (by subst h; decide)
      have hm₂_m₁ : m₂ a = m₁ a := by
        rw [hm₂_closed]
        simp only [hneTm, h51, hneTp, h50, ↓reduceIte]
      exact hm₂_m₁.trans ((hpres₁ a ha).trans (hpres₀ a h44 h45))
    have hSrc₂ : ∀ off < D_pow,
        ∃ wp wm : ℕ,
          m₂ (baseP - (off : Int)) = BitVec.ofNat W wp ∧
          m₂ (baseM - (off : Int)) = BitVec.ofNat W wm ∧
          DualPacked pack B_cur wp wm (Cur off) := by
      intro off hoff
      have hnotP : baseP - (off : Int) ∉
          ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      have hnotM : baseM - (off : Int) ∉
          ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      rw [hpres₂ _ hnotP (hdisj_PTp off hoff outOff hout_lt) (hdisj_PTm off hoff outOff hout_lt),
          hpres₂ _ hnotM (hdisj_MTp off hoff outOff hout_lt) (hdisj_MTm off hoff outOff hout_lt)]
      exact hSrc off hoff
    have hrP_out : rBaseP ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    have hrM_out : rBaseM ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    rcases ih m₂
      ((hpres₂ (-32) (by decide) (by omega) (by omega)).trans hm32)
      ((hpres₂ (-34) (by decide) (by omega) (by omega)).trans hm34)
      ((hpres₂ (-40) (by decide) (by omega) (by omega)).trans hm40)
      ((hpres₂ rBaseP hrP_out (by omega) (by omega)).trans hmBaseP)
      ((hpres₂ rBaseM hrM_out (by omega) (by omega)).trans hmBaseM)
      ((hpres₂ (-27) (by decide) (by omega) (by omega)).trans hm27)
      ((hpres₂ (-28) (by decide) (by omega) (by omega)).trans hm28)
      hSrc₂ hrest_nodup with ⟨hrows_rest, hpres_rest⟩
    rw [hsplit]
    refine ⟨?_, ?_⟩
    · intro ρ' hρ'
      rcases List.mem_cons.mp hρ' with h_eq | hmem_rest
      · -- `ρ' = ρ`: untouched by `rest` because `ρ ∉ rest` and `outOff` is injective in `ρ`!
        rw [h_eq]
        have hout_disj : ∀ ρ₂ ∈ rest,
            baseTp - (outOff : Int) ≠
              baseTp - ((α + d_out ^ s * (ρ₂.1 + d_out * β) : ℕ) : Int) ∧
            baseTp - (outOff : Int) ≠
              baseTm - ((α + d_out ^ s * (ρ₂.1 + d_out * β) : ℕ) : Int) ∧
            baseTm - (outOff : Int) ≠
              baseTp - ((α + d_out ^ s * (ρ₂.1 + d_out * β) : ℕ) : Int) ∧
            baseTm - (outOff : Int) ≠
              baseTm - ((α + d_out ^ s * (ρ₂.1 + d_out * β) : ℕ) : Int) := by
          intro ρ₂ hρ₂
          have hne_ρ : ρ.1 ≠ ρ₂.1 := fun h => hρ_not_mem (Fin.ext h ▸ hρ₂)
          have hpow_pos : 0 < d_out ^ s := Nat.pow_pos hd_out
          have hne_off : outOff ≠ α + d_out ^ s * (ρ₂.1 + d_out * β) := by
            intro heq
            have hmul : d_out ^ s * (ρ.1 + d_out * β) = d_out ^ s * (ρ₂.1 + d_out * β) := by
              dsimp [outOff] at heq; omega
            have hlin := Nat.eq_of_mul_eq_mul_left hpow_pos hmul
            omega
          exact ⟨by omega, hdisj_TpTm outOff hout_lt _ (hoff_out_lt ρ₂),
            (hdisj_TpTm _ (hoff_out_lt ρ₂) outOff hout_lt).symm, by omega⟩
        have hTp_not : baseTp - (outOff : Int) ∉
            ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
          intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
        have hTm_not : baseTm - (outOff : Int) ∉
            ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
          intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
        refine ⟨wp_ρ, wm_ρ,
          (hpres_rest _ hTp_not (fun ρ₂ h2 => ⟨(hout_disj ρ₂ h2).1, (hout_disj ρ₂ h2).2.1⟩)).trans
            hm₂_Tp,
          (hpres_rest _ hTm_not (fun ρ₂ h2 =>
            ⟨(hout_disj ρ₂ h2).2.2.1, (hout_disj ρ₂ h2).2.2.2⟩)).trans hm₂_Tm, ?_⟩
        rw [list_finRange_map_sum_nat, zero_add] at hdp_ρ
        have hval_eq : (fun i j => (0 : ℤ) +
            (List.map (fun d₀ => Φ ρ d₀ * Cur (α + d_out ^ s * (d₀.1 + d_in * β)) i j)
              (List.finRange d_in)).sum) =
          (fun i j => yatesSingleStage d_out d_in hd_out Φ s (fun idx => Cur idx i j) outOff) := by
          funext i j
          rw [zero_add, list_finRange_map_sum_int]
          exact (yatesSingleStage_apply hd_out Φ s (fun idx => Cur idx i j) β hα_lt ρ).symm
        rw [hval_eq] at hdp_ρ
        refine dualPacked_mono ?_ hdp_ρ
        refine Nat.mul_le_mul_right B_cur ?_
        unfold yatesNorm
        have hle := Finset.single_le_sum
          (f := fun r : Fin d_out => ∑ d₀ : Fin d_in, (Φ r d₀).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ)
        omega
      · exact hrows_rest ρ' hmem_rest
    · intro a ha hdisj_all
      have h0 := hdisj_all ρ (.head _)
      have hrest_d : ∀ ρ₂ ∈ rest,
          a ≠ baseTp - ((α + d_out ^ s * (ρ₂.1 + d_out * β) : ℕ) : Int) ∧
          a ≠ baseTm - ((α + d_out ^ s * (ρ₂.1 + d_out * β) : ℕ) : Int) :=
        fun ρ₂ h2 => hdisj_all ρ₂ (.tail _ h2)
      exact (hpres_rest a ha hrest_d).trans (hpres₂ a ha h0.1 h0.2)

/-! ### Verification of `phase6PointwiseMulProg` and `yatesProg` -/

private lemma slState_sub_load {W : ℕ} (rTmp rDst rBase rOff : Int) (rest : List StdInstr)
    (m : Int → BitVec W) (addr : Int)
    (haddr : (m rBase - m rOff).toInt = addr) (hne : addr ≠ rTmp) :
    slState (.sub rTmp rBase rOff :: .load rDst rTmp :: rest) m =
      slState rest (fun x =>
        if x = rDst then m addr else if x = rTmp then m rBase - m rOff else m x) := by
  dsimp only [slState, stepStraightLine]
  congr 1; funext x
  by_cases hx : x = rDst
  · subst hx; simp only [↓reduceIte, haddr, hne]
  · simp only [hx, ↓reduceIte]

private lemma slState_sub_store {W : ℕ} (rTmp rBase rOff rVal : Int) (rest : List StdInstr)
    (m : Int → BitVec W) (addr : Int)
    (haddr : (m rBase - m rOff).toInt = addr) (hVal : rVal ≠ rTmp) :
    slState (.sub rTmp rBase rOff :: .store rTmp rVal :: rest) m =
      slState rest (fun x =>
        if x = addr then m rVal else if x = rTmp then m rBase - m rOff else m x) := by
  dsimp only [slState, stepStraightLine]
  congr 1; funext x
  simp only [haddr, hVal, ↓reduceIte]

private def phase6ArithInstrs : List StdInstr :=
  [.mul (-51) (-40) (-42), .bitAnd (-51) (-51) (-15),
   .mul (-52) (-41) (-43), .bitAnd (-52) (-52) (-15),
   .add (-44) (-51) (-52),
   .mul (-51) (-40) (-43), .bitAnd (-51) (-51) (-15),
   .mul (-52) (-41) (-42), .bitAnd (-52) (-52) (-15),
   .add (-45) (-51) (-52)]

private lemma slState_phase6ArithInstrs {W : ℕ} (m : Int → BitVec W) :
    slState phase6ArithInstrs m (-44) =
      ((m (-40) * m (-42)) &&& m (-15)) + ((m (-41) * m (-43)) &&& m (-15)) ∧
    slState phase6ArithInstrs m (-45) =
      ((m (-40) * m (-43)) &&& m (-15)) + ((m (-41) * m (-42)) &&& m (-15)) ∧
    ∀ a : Int, a ∉ ({-44, -45, -51, -52} : Finset Int) →
      slState phase6ArithInstrs m a = m a := by
  refine ⟨by dsimp [phase6ArithInstrs, slState, stepStraightLine],
          by dsimp [phase6ArithInstrs, slState, stepStraightLine], ?_⟩
  intro a ha
  have h44 : a ≠ -44 := fun h => ha (by subst h; decide)
  have h45 : a ≠ -45 := fun h => ha (by subst h; decide)
  have h51 : a ≠ -51 := fun h => ha (by subst h; decide)
  have h52 : a ≠ -52 := fun h => ha (by subst h; decide)
  dsimp only [phase6ArithInstrs, slState, stepStraightLine]
  simp only [h45, h52, h51, h44, ↓reduceIte]

private def phase6BodyInstrs : List StdInstr :=
  [.sub (-50) (-21) (-30), .load (-40) (-50),
   .sub (-50) (-22) (-30), .load (-41) (-50),
   .sub (-50) (-23) (-30), .load (-42) (-50),
   .sub (-50) (-24) (-30), .load (-43) (-50),
   .mul (-51) (-40) (-42), .bitAnd (-51) (-51) (-15),
   .mul (-52) (-41) (-43), .bitAnd (-52) (-52) (-15),
   .add (-44) (-51) (-52),
   .mul (-51) (-40) (-43), .bitAnd (-51) (-51) (-15),
   .mul (-52) (-41) (-42), .bitAnd (-52) (-52) (-15),
   .add (-45) (-51) (-52),
   .sub (-50) (-25) (-30), .store (-50) (-44),
   .sub (-50) (-26) (-30), .store (-50) (-45)]

private lemma slState_phase6BodyInstrs {W : ℕ} (m : Int → BitVec W)
    {aUp aUm aVp aVm aZp aZm : Int}
    (hbUp : aUp ≤ -100) (hbUm : aUm ≤ -100) (hbVp : aVp ≤ -100)
    (hbVm : aVm ≤ -100) (hbZp : aZp ≤ -100)
    (hUp : (m (-21) - m (-30)).toInt = aUp)
    (hUm : (m (-22) - m (-30)).toInt = aUm)
    (hVp : (m (-23) - m (-30)).toInt = aVp)
    (hVm : (m (-24) - m (-30)).toInt = aVm)
    (hZp : (m (-25) - m (-30)).toInt = aZp)
    (hZm : (m (-26) - m (-30)).toInt = aZm) :
    let m' := slState phase6BodyInstrs m
    m' aZm = ((m aUp * m aVm) &&& m (-15)) + ((m aUm * m aVp) &&& m (-15)) ∧
    (aZp ≠ aZm → m' aZp = ((m aUp * m aVp) &&& m (-15)) + ((m aUm * m aVm) &&& m (-15))) ∧
    ∀ a : Int,
      a ∉ ({-40, -41, -42, -43, -44, -45, -50, -51, -52} : Finset Int) →
      a ≠ aZp → a ≠ aZm → m' a = m a := by
  let load4 : List StdInstr :=
    [.sub (-50) (-21) (-30), .load (-40) (-50),
     .sub (-50) (-22) (-30), .load (-41) (-50),
     .sub (-50) (-23) (-30), .load (-42) (-50),
     .sub (-50) (-24) (-30), .load (-43) (-50)]
  let store2 : List StdInstr :=
    [.sub (-50) (-25) (-30), .store (-50) (-44),
     .sub (-50) (-26) (-30), .store (-50) (-45)]
  have hbody_eq : phase6BodyInstrs = (load4 ++ phase6ArithInstrs) ++ store2 := rfl
  have hl4_sl : ∀ ins ∈ load4, ins.isStraightLine = true := by decide
  have har_sl : ∀ ins ∈ phase6ArithInstrs, ins.isStraightLine = true := by decide
  have hla_sl : ∀ ins ∈ load4 ++ phase6ArithInstrs, ins.isStraightLine = true := by
    intro ins h; rcases List.mem_append.mp h with h1 | h2
    · exact hl4_sl ins h1
    · exact har_sl ins h2
  let mL := slState load4 m
  let mA := slState phase6ArithInstrs mL
  have hsplit : slState phase6BodyInstrs m = slState store2 mA := by
    rw [hbody_eq, slState_append _ _ hla_sl, slState_append _ _ hl4_sl]
  -- Evaluate `mL` via 4 `slState_sub_load` steps!
  have hmL_raw : ∀ x : Int,
      mL x =
        if x = -43 then m aVm
        else if x = -50 then m (-24) - m (-30)
        else if x = -42 then m aVp
        else if x = -41 then m aUm
        else if x = -40 then m aUp
        else m x := by
    let f1 : Int → BitVec W := fun x =>
      if x = -40 then m aUp else if x = -50 then m (-21) - m (-30) else m x
    let f2 : Int → BitVec W := fun x =>
      if x = -41 then f1 aUm else if x = -50 then f1 (-22) - f1 (-30) else f1 x
    let f3 : Int → BitVec W := fun x =>
      if x = -42 then f2 aVp else if x = -50 then f2 (-23) - f2 (-30) else f2 x
    let f4 : Int → BitVec W := fun x =>
      if x = -43 then f3 aVm else if x = -50 then f3 (-24) - f3 (-30) else f3 x
    have hf1 : ∀ r : Int, r ≠ -40 → r ≠ -50 → f1 r = m r := fun r h1 h2 => by
      dsimp only [f1]; simp only [h1, h2, ↓reduceIte]
    have hf2 : ∀ r : Int, r ≠ -41 → r ≠ -40 → r ≠ -50 → f2 r = m r := fun r h1 h2 h3 => by
      dsimp only [f2]; simp only [h1, h3, ↓reduceIte]; exact hf1 r h2 h3
    have hf3 : ∀ r : Int, r ≠ -42 → r ≠ -41 → r ≠ -40 → r ≠ -50 → f3 r = m r :=
      fun r h1 h2 h3 h4 => by
        dsimp only [f3]; simp only [h1, h4, ↓reduceIte]; exact hf2 r h2 h3 h4
    have hstep : mL = f4 := by
      dsimp only [mL, load4]
      rw [slState_sub_load (-50) (-40) (-21) (-30) _ m aUp hUp (by omega)]
      change slState _ f1 = f4
      rw [slState_sub_load (-50) (-41) (-22) (-30) _ f1 aUm
        (by rw [hf1 (-22) (by decide) (by decide), hf1 (-30) (by decide) (by decide)]; exact hUm)
        (by omega)]
      change slState _ f2 = f4
      rw [slState_sub_load (-50) (-42) (-23) (-30) _ f2 aVp
        (by rw [hf2 (-23) (by decide) (by decide) (by decide),
                hf2 (-30) (by decide) (by decide) (by decide)]; exact hVp)
        (by omega)]
      change slState _ f3 = f4
      rw [slState_sub_load (-50) (-43) (-24) (-30) [] f3 aVm
        (by rw [hf3 (-24) (by decide) (by decide) (by decide) (by decide),
                hf3 (-30) (by decide) (by decide) (by decide) (by decide)]; exact hVm)
        (by omega)]
      rfl
    intro x
    rw [hstep]
    dsimp only [f4]
    rw [hf3 aVm (by omega) (by omega) (by omega) (by omega),
        hf3 (-24) (by decide) (by decide) (by decide) (by decide),
        hf3 (-30) (by decide) (by decide) (by decide) (by decide)]
    by_cases hx43 : x = -43
    · simp only [hx43, ↓reduceIte]
    · simp only [hx43, ↓reduceIte]
      by_cases hx50 : x = -50
      · simp only [hx50, ↓reduceIte]
      · simp only [hx50, ↓reduceIte]
        dsimp only [f3]
        rw [hf2 aVp (by omega) (by omega) (by omega)]
        simp only [hx50, ↓reduceIte]
        by_cases hx42 : x = -42
        · simp only [hx42, ↓reduceIte]
        · simp only [hx42, ↓reduceIte]
          dsimp only [f2]
          rw [hf1 aUm (by omega) (by omega)]
          simp only [hx50, ↓reduceIte]
          by_cases hx41 : x = -41
          · simp only [hx41, ↓reduceIte]
          · simp only [hx41, ↓reduceIte]
            dsimp only [f1]
            simp only [hx50, ↓reduceIte]
  have hmL_eq : mL = fun x =>
      if x = -43 then m aVm
      else if x = -50 then m (-24) - m (-30)
      else if x = -42 then m aVp
      else if x = -41 then m aUm
      else if x = -40 then m aUp
      else m x := funext hmL_raw
  rcases slState_phase6ArithInstrs mL with ⟨hmA44, hmA45, hmA_pres⟩
  have hmL_vals : mL (-40) = m aUp ∧ mL (-41) = m aUm ∧ mL (-42) = m aVp ∧
      mL (-43) = m aVm ∧ mL (-15) = m (-15) ∧ mL (-25) = m (-25) ∧
      mL (-26) = m (-26) ∧ mL (-30) = m (-30) := by
    rw [hmL_eq]; simp
  have hmA_25 : mA (-25) = m (-25) := (hmA_pres (-25) (by decide)).trans hmL_vals.2.2.2.2.2.1
  have hmA_26 : mA (-26) = m (-26) := (hmA_pres (-26) (by decide)).trans hmL_vals.2.2.2.2.2.2.1
  have hmA_30 : mA (-30) = m (-30) := (hmA_pres (-30) (by decide)).trans hmL_vals.2.2.2.2.2.2.2
  -- Evaluate `slState store2 mA` via 2 `slState_sub_store` steps!
  have hst_eq : slState store2 mA = fun x =>
      if x = aZm then mA (-45)
      else if x = -50 then m (-26) - m (-30)
      else if x = aZp then mA (-44)
      else mA x := by
    let g1 : Int → BitVec W := fun x =>
      if x = aZp then mA (-44) else if x = -50 then mA (-25) - mA (-30) else mA x
    have hg1 : ∀ r : Int, r ≠ aZp → r ≠ -50 → g1 r = mA r := fun r h1 h2 => by
      dsimp only [g1]; simp only [h1, h2, ↓reduceIte]
    dsimp only [store2]
    rw [slState_sub_store (-50) (-25) (-30) (-44) _ mA aZp
      (by rw [hmA_25, hmA_30]; exact hZp) (by decide)]
    change slState _ g1 = _
    rw [slState_sub_store (-50) (-26) (-30) (-45) [] g1 aZm
      (by rw [hg1 (-26) (by omega) (by decide), hg1 (-30) (by omega) (by decide),
              hmA_26, hmA_30]; exact hZm)
      (by decide)]
    dsimp only [slState]
    funext x
    rw [hg1 (-45) (by omega) (by decide),
        hg1 (-26) (by omega) (by decide), hg1 (-30) (by omega) (by decide),
        hmA_26, hmA_30]
    by_cases h1 : x = aZm
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x = -50
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        dsimp only [g1]; simp only [h2, ↓reduceIte]
  dsimp only; rw [hsplit, hst_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [↓reduceIte]
    dsimp only [mA]
    rw [hmA45, hmL_vals.1, hmL_vals.2.1, hmL_vals.2.2.1, hmL_vals.2.2.2.1, hmL_vals.2.2.2.2.1]
  · intro hne
    have hZp50 : aZp ≠ -50 := by omega
    simp only [hne, hZp50, ↓reduceIte]
    dsimp only [mA]
    rw [hmA44, hmL_vals.1, hmL_vals.2.1, hmL_vals.2.2.1, hmL_vals.2.2.2.1, hmL_vals.2.2.2.2.1]
  · intro a ha hneZp hneZm
    have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
    have h43 : a ≠ -43 := fun h => ha (by subst h; decide)
    have h42 : a ≠ -42 := fun h => ha (by subst h; decide)
    have h41 : a ≠ -41 := fun h => ha (by subst h; decide)
    have h40 : a ≠ -40 := fun h => ha (by subst h; decide)
    have haA : a ∉ ({-44, -45, -51, -52} : Finset Int) := fun h => ha (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    simp only [hneZm, h50, hneZp, ↓reduceIte]
    dsimp only [mA]
    rw [hmA_pres a haA, hmL_eq]
    simp only [h43, h50, h42, h41, h40, ↓reduceIte]

theorem runs_phase6PointwiseMulProg {W B S r_pow D_pow M_U M_V : ℕ}
    (hB : 0 < B) (hS : 0 < S) (hr_pos : 0 < r_pow) (hr_le : r_pow ≤ D_pow)
    (hR : B * (max M_U M_V) ^ 2 < 2 ^ S)
    (hW_pack : B * B * (2 * B - 1) * S ≤ W)
    {baseUp baseUm baseVp baseVm baseZp baseZm : Int}
    (hbUp : baseUp ≤ -100) (hbUm : baseUm ≤ -100)
    (hbVp : baseVp ≤ -100) (hbVm : baseVm ≤ -100)
    (hbZp : baseZp ≤ -100) (hbZm : baseZm ≤ -100)
    (hW_Up : 2 * ((-baseUp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Um : 2 * ((-baseUm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Vp : 2 * ((-baseVp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Vm : 2 * ((-baseVm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Zp : 2 * ((-baseZp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Zm : 2 * ((-baseZm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hd_Zp_U : ∀ o₁ < D_pow, ∀ o₂ < D_pow,
      baseZp - (o₁ : Int) ≠ baseUp - (o₂ : Int) ∧
      baseZp - (o₁ : Int) ≠ baseUm - (o₂ : Int) ∧
      baseZp - (o₁ : Int) ≠ baseVp - (o₂ : Int) ∧
      baseZp - (o₁ : Int) ≠ baseVm - (o₂ : Int))
    (hd_Zm_U : ∀ o₁ < D_pow, ∀ o₂ < D_pow,
      baseZm - (o₁ : Int) ≠ baseUp - (o₂ : Int) ∧
      baseZm - (o₁ : Int) ≠ baseUm - (o₂ : Int) ∧
      baseZm - (o₁ : Int) ≠ baseVp - (o₂ : Int) ∧
      baseZm - (o₁ : Int) ≠ baseVm - (o₂ : Int))
    (hd_ZpZm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseZp - (o₁ : Int) ≠ baseZm - (o₂ : Int))
    {U_arr V_arr : ℕ → Fin B → Fin B → ℤ}
    (m₀ : Int → BitVec W)
    (ho : m₀ (-2) = BitVec.ofInt W 1)
    (hr_reg : m₀ (-10) = BitVec.ofInt W (r_pow : Int))
    (hmask_reg : m₀ (-15) = BitVec.ofNat W (targetMaskNat B B B S))
    (hm21 : m₀ (-21) = BitVec.ofInt W baseUp)
    (hm22 : m₀ (-22) = BitVec.ofInt W baseUm)
    (hm23 : m₀ (-23) = BitVec.ofInt W baseVp)
    (hm24 : m₀ (-24) = BitVec.ofInt W baseVm)
    (hm25 : m₀ (-25) = BitVec.ofInt W baseZp)
    (hm26 : m₀ (-26) = BitVec.ofInt W baseZm)
    (hU : ∀ α < r_pow,
      ∃ up um : ℕ,
        m₀ (baseUp - (α : Int)) = BitVec.ofNat W up ∧
        m₀ (baseUm - (α : Int)) = BitVec.ofNat W um ∧
        DualPacked (packLeft (2 ^ S)) M_U up um (U_arr α))
    (hV : ∀ α < r_pow,
      ∃ vp vm : ℕ,
        m₀ (baseVp - (α : Int)) = BitVec.ofNat W vp ∧
        m₀ (baseVm - (α : Int)) = BitVec.ofNat W vm ∧
        DualPacked (packRight (2 ^ S) B) M_V vp vm (V_arr α)) :
    RelocRunsWithin phase6PointwiseMulProg (1 + 25 * r_pow) m₀ fun m' =>
      (∀ α < r_pow,
        ∃ zp zm : ℕ,
          m' (baseZp - (α : Int)) = BitVec.ofNat W zp ∧
          m' (baseZm - (α : Int)) = BitVec.ofNat W zm ∧
          DualPacked (packTarget (2 ^ S) B B) (2 * B * M_U * M_V) zp zm
            (fun i j => ∑ l : Fin B, U_arr α i l * V_arr α l j)) ∧
      ∀ a : Int,
        a ∉ ({-30, -36, -40, -41, -42, -43, -44, -45, -50, -51, -52} : Finset Int) →
        (∀ α < r_pow, a ≠ baseZp - (α : Int) ∧ a ≠ baseZm - (α : Int)) →
        m' a = m₀ a := by
  unfold phase6PointwiseMulProg
  have hrW : 2 * (r_pow + 1) ≤ 2 ^ W := by omega
  let scratch6 : Finset Int := {-30, -36, -40, -41, -42, -43, -44, -45, -50, -51, -52}
  let Inv : ℕ → (Int → BitVec W) → Prop := fun lim m =>
    (lim < r_pow → m (-30) = BitVec.ofInt W (lim : Int)) ∧
    (∀ α < lim,
      ∃ zp zm : ℕ,
        m (baseZp - (α : Int)) = BitVec.ofNat W zp ∧
        m (baseZm - (α : Int)) = BitVec.ofNat W zm ∧
        DualPacked (packTarget (2 ^ S) B B) (2 * B * M_U * M_V) zp zm
          (fun i j => ∑ l : Fin B, U_arr α i l * V_arr α l j)) ∧
    ∀ a : Int, a ∉ scratch6 →
      (∀ α < lim, a ≠ baseZp - (α : Int) ∧ a ≠ baseZm - (α : Int)) → m a = m₀ a
  apply RelocRunsWithin.mono (T₁ := 1 + r_pow * (22 + 3)) (by omega)
    (Post₁ := Inv r_pow) (fun m' h => ⟨h.2.1, h.2.2⟩)
  refine RelocProg.runs_forLoop (-30) (-2) (-10) (-36) (RelocProg.sl phase6BodyInstrs)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hr_pos hrW Inv ?_ m₀ ho ?_
  · intro α m hα ⟨hm30_int, hZ_prev, hpres⟩
    have hm30 : m (-30) = BitVec.ofNat W α := by
      rw [hm30_int hα, BitVec.ofInt_natCast]
    have hαD : α < D_pow := lt_of_lt_of_le hα hr_le
    have hreg : ∀ r : Int, -26 ≤ r → r ≤ -2 → m r = m₀ r := fun r h1 h2 => by
      apply hpres
      · intro h; simp only [scratch6, Finset.mem_insert, Finset.mem_singleton] at h; omega
      · intro _ _; exact ⟨by omega, by omega⟩
    have haUp : (m (-21) - m (-30)).toInt = baseUp - (α : Int) := by
      rw [hreg (-21) (by omega) (by omega), hm21, hm30]; exact yates_addr_toInt hbUp hαD hW_Up
    have haUm : (m (-22) - m (-30)).toInt = baseUm - (α : Int) := by
      rw [hreg (-22) (by omega) (by omega), hm22, hm30]; exact yates_addr_toInt hbUm hαD hW_Um
    have haVp : (m (-23) - m (-30)).toInt = baseVp - (α : Int) := by
      rw [hreg (-23) (by omega) (by omega), hm23, hm30]; exact yates_addr_toInt hbVp hαD hW_Vp
    have haVm : (m (-24) - m (-30)).toInt = baseVm - (α : Int) := by
      rw [hreg (-24) (by omega) (by omega), hm24, hm30]; exact yates_addr_toInt hbVm hαD hW_Vm
    have haZp : (m (-25) - m (-30)).toInt = baseZp - (α : Int) := by
      rw [hreg (-25) (by omega) (by omega), hm25, hm30]; exact yates_addr_toInt hbZp hαD hW_Zp
    have haZm : (m (-26) - m (-30)).toInt = baseZm - (α : Int) := by
      rw [hreg (-26) (by omega) (by omega), hm26, hm30]; exact yates_addr_toInt hbZm hαD hW_Zm
    have hb_sl : ∀ ins ∈ phase6BodyInstrs, ins.isStraightLine = true := by decide
    let m' := slState phase6BodyInstrs m
    rcases slState_phase6BodyInstrs m
      (by omega : baseUp - (α : Int) ≤ -100) (by omega : baseUm - (α : Int) ≤ -100)
      (by omega : baseVp - (α : Int) ≤ -100) (by omega : baseVm - (α : Int) ≤ -100)
      (by omega : baseZp - (α : Int) ≤ -100) haUp haUm haVp haVm haZp haZm with
      ⟨hm'_Zm, hm'_Zp, hm'_pres⟩
    rcases hU α hα with ⟨up, um, hup₀, hum₀, hdpU⟩
    rcases hV α hα with ⟨vp, vm, hvp₀, hvm₀, hdpV⟩
    have hm_Up : m (baseUp - (α : Int)) = BitVec.ofNat W up := by
      rw [hpres _ (by intro h; simp only [scratch6, Finset.mem_insert, Finset.mem_singleton] at h; omega)
        (fun α' hα' => ⟨fun h => (hd_Zp_U α' (by omega) α hαD).1 h.symm,
                        fun h => (hd_Zm_U α' (by omega) α hαD).1 h.symm⟩)]
      exact hup₀
    have hm_Um : m (baseUm - (α : Int)) = BitVec.ofNat W um := by
      rw [hpres _ (by intro h; simp only [scratch6, Finset.mem_insert, Finset.mem_singleton] at h; omega)
        (fun α' hα' => ⟨fun h => (hd_Zp_U α' (by omega) α hαD).2.1 h.symm,
                        fun h => (hd_Zm_U α' (by omega) α hαD).2.1 h.symm⟩)]
      exact hum₀
    have hm_Vp : m (baseVp - (α : Int)) = BitVec.ofNat W vp := by
      rw [hpres _ (by intro h; simp only [scratch6, Finset.mem_insert, Finset.mem_singleton] at h; omega)
        (fun α' hα' => ⟨fun h => (hd_Zp_U α' (by omega) α hαD).2.2.1 h.symm,
                        fun h => (hd_Zm_U α' (by omega) α hαD).2.2.1 h.symm⟩)]
      exact hvp₀
    have hm_Vm : m (baseVm - (α : Int)) = BitVec.ofNat W vm := by
      rw [hpres _ (by intro h; simp only [scratch6, Finset.mem_insert, Finset.mem_singleton] at h; omega)
        (fun α' hα' => ⟨fun h => (hd_Zp_U α' (by omega) α hαD).2.2.2 h.symm,
                        fun h => (hd_Zm_U α' (by omega) α hαD).2.2.2 h.symm⟩)]
      exact hvm₀
    have hm_15 : m (-15) = BitVec.ofNat W (targetMaskNat B B B S) := by
      rw [hreg (-15) (by omega) (by omega)]; exact hmask_reg
    rcases dualPacked_fourWay_targetMul hB hS hR hW_pack hdpU hdpV with ⟨zp, zm, hdpZ, hzp_eq, hzm_eq⟩
    refine RelocProg.runs_sl phase6BodyInstrs m m' (runStraightLine_eq_slState _ hb_sl m) ?_
    refine ⟨(hm'_pres (-30) (by decide) (by omega) (by omega)).trans (hm30_int hα),
      (hm'_pres (-2) (by decide) (by omega) (by omega)).trans ((hreg (-2) (by omega) (by omega)).trans ho),
      (hm'_pres (-10) (by decide) (by omega) (by omega)).trans ((hreg (-10) (by omega) (by omega)).trans hr_reg),
      fun _ => by simp, ?_, ?_⟩
    · intro α' hα'
      have hne36_Zp : baseZp - (α' : Int) ≠ -36 := by omega
      have hne30_Zp : baseZp - (α' : Int) ≠ -30 := by omega
      have hne36_Zm : baseZm - (α' : Int) ≠ -36 := by omega
      have hne30_Zm : baseZm - (α' : Int) ≠ -30 := by omega
      simp only [hne36_Zp, hne30_Zp, hne36_Zm, hne30_Zm, ↓reduceIte]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hα') with hlt | h_eq
      · have hα'D : α' < D_pow := by omega
        have hnotZp : baseZp - (α' : Int) ∉
            ({-40, -41, -42, -43, -44, -45, -50, -51, -52} : Finset Int) := by
          intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
        have hnotZm : baseZm - (α' : Int) ∉
            ({-40, -41, -42, -43, -44, -45, -50, -51, -52} : Finset Int) := by
          intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
        dsimp only [m']
        rw [hm'_pres _ hnotZp (by omega) (hd_ZpZm α' hα'D α hαD),
            hm'_pres _ hnotZm (hd_ZpZm α hαD α' hα'D).symm (by omega)]
        exact hZ_prev α' hlt
      · rw [h_eq]
        refine ⟨zp, zm, ?_, ?_, hdpZ⟩
        · dsimp only [m']; rw [hm'_Zp (hd_ZpZm α hαD α hαD), hm_Up, hm_Um, hm_Vp, hm_Vm, hm_15, hzp_eq]
        · dsimp only [m']; rw [hm'_Zm, hm_Up, hm_Um, hm_Vp, hm_Vm, hm_15, hzm_eq]
    · intro a ha hdisj
      have hne36 : a ≠ -36 := fun h => ha (by subst h; decide)
      have hne30 : a ≠ -30 := fun h => ha (by subst h; decide)
      have ha_sub : a ∉ ({-40, -41, -42, -43, -44, -45, -50, -51, -52} : Finset Int) := by
        intro h
        apply ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        simp only [scratch6, Finset.mem_insert, Finset.mem_singleton]
        omega
      simp only [hne36, hne30, ↓reduceIte]
      have hdα := hdisj α (Nat.lt_succ_self α)
      dsimp only [m']
      rw [hm'_pres a ha_sub hdα.1 hdα.2]
      exact hpres a ha (fun α' hα' => hdisj α' (Nat.lt_succ_of_lt hα'))
  · refine ⟨fun _ => by simp, fun _ h => by omega, fun a ha _ => ?_⟩
    have hne30 : a ≠ -30 := fun h => ha (by subst h; decide)
    simp [hne30]

private def yatesCopyStepInstrs (rBaseP rBaseM : Int) : List StdInstr :=
  [.sub (-50) (-27) (-32), .load (-51) (-50),
   .sub (-50) rBaseP (-32), .store (-50) (-51),
   .sub (-50) (-28) (-32), .load (-51) (-50),
   .sub (-50) rBaseM (-32), .store (-50) (-51)]

private lemma slState_yatesCopyStepInstrs {W : ℕ} {rBaseP rBaseM : Int}
    (hrP : -26 ≤ rBaseP ∧ rBaseP ≤ -21)
    (hrM : -26 ≤ rBaseM ∧ rBaseM ≤ -21)
    (m : Int → BitVec W)
    {aTp aTm aP aM : Int}
    (hbTp : aTp ≤ -100) (hbTm : aTm ≤ -100) (hbP : aP ≤ -100)
    (hP_ne_Tm : aP ≠ aTm)
    (hTp : (m (-27) - m (-32)).toInt = aTp)
    (hTm : (m (-28) - m (-32)).toInt = aTm)
    (hP : (m rBaseP - m (-32)).toInt = aP)
    (hM : (m rBaseM - m (-32)).toInt = aM) :
    let m' := slState (yatesCopyStepInstrs rBaseP rBaseM) m
    m' aM = m aTm ∧
    (aP ≠ aM → m' aP = m aTp) ∧
    ∀ a : Int, a ∉ ({-50, -51} : Finset Int) → a ≠ aP → a ≠ aM → m' a = m a := by
  have hm'_eq : slState (yatesCopyStepInstrs rBaseP rBaseM) m = fun x =>
      if x = aM then m aTm
      else if x = -50 then m rBaseM - m (-32)
      else if x = -51 then m aTm
      else if x = aP then m aTp
      else m x := by
    let c1 : Int → BitVec W := fun x =>
      if x = -51 then m aTp else if x = -50 then m (-27) - m (-32) else m x
    let c2 : Int → BitVec W := fun x =>
      if x = aP then c1 (-51) else if x = -50 then c1 rBaseP - c1 (-32) else c1 x
    let c3 : Int → BitVec W := fun x =>
      if x = -51 then c2 aTm else if x = -50 then c2 (-28) - c2 (-32) else c2 x
    have hc1 : ∀ r : Int, r ≠ -51 → r ≠ -50 → c1 r = m r := fun r h1 h2 => by
      dsimp only [c1]; simp only [h1, h2, ↓reduceIte]
    have hc2 : ∀ r : Int, r ≠ aP → r ≠ -51 → r ≠ -50 → c2 r = m r := fun r h1 h2 h3 => by
      dsimp only [c2]; simp only [h1, h3, ↓reduceIte]; exact hc1 r h2 h3
    have hc3 : ∀ r : Int, r ≠ -51 → r ≠ -50 → r ≠ aP → c3 r = m r := fun r h1 h2 h3 => by
      dsimp only [c3]; simp only [h1, h2, ↓reduceIte]; exact hc2 r h3 h1 h2
    dsimp only [yatesCopyStepInstrs]
    rw [slState_sub_load (-50) (-51) (-27) (-32) _ m aTp hTp (by omega)]
    change slState _ c1 = _
    rw [slState_sub_store (-50) rBaseP (-32) (-51) _ c1 aP
      (by rw [hc1 rBaseP (by omega) (by omega), hc1 (-32) (by decide) (by decide)]; exact hP)
      (by decide)]
    change slState _ c2 = _
    rw [slState_sub_load (-50) (-51) (-28) (-32) _ c2 aTm
      (by rw [hc2 (-28) (by omega) (by decide) (by decide),
              hc2 (-32) (by omega) (by decide) (by decide)]; exact hTm)
      (by omega)]
    change slState _ c3 = _
    rw [slState_sub_store (-50) rBaseM (-32) (-51) [] c3 aM
      (by rw [hc3 rBaseM (by omega) (by omega) (by omega),
              hc3 (-32) (by decide) (by decide) (by omega)]; exact hM)
      (by decide)]
    dsimp only [slState]
    funext x
    have hc3_51 : c3 (-51) = m aTm := by
      dsimp only [c3]; simp only [↓reduceIte]; exact hc2 aTm hP_ne_Tm.symm (by omega) (by omega)
    have hc2_51 : c1 (-51) = m aTp := by dsimp only [c1]; simp only [↓reduceIte]
    rw [hc3_51, hc3 rBaseM (by omega) (by omega) (by omega),
        hc3 (-32) (by decide) (by decide) (by omega)]
    by_cases h1 : x = aM
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x = -50
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        dsimp only [c3]
        rw [hc2 aTm hP_ne_Tm.symm (by omega) (by omega)]
        simp only [h2, ↓reduceIte]
        by_cases h3 : x = -51
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte]
          dsimp only [c2]
          rw [hc2_51, hc1 x h3 h2]
          simp only [h2, ↓reduceIte]
  dsimp only; rw [hm'_eq]
  refine ⟨by simp only [↓reduceIte], fun hne => ?_, ?_⟩
  · have hP50 : aP ≠ -50 := by omega
    have hP51 : aP ≠ -51 := by omega
    simp only [hne, hP50, hP51, ↓reduceIte]
  · intro a ha hneP hneM
    have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
    have h51 : a ≠ -51 := fun h => ha (by subst h; decide)
    simp only [hneM, h50, h51, hneP, ↓reduceIte]

private def yatesBetaScratch : Finset Int :=
  {-34, -36, -44, -45, -50, -51, -52, -53, -54, -55}

private def yatesAlphaScratch : Finset Int :=
  {-32, -34, -36, -44, -45, -50, -51, -52, -53, -54, -55}

private def yatesCopyScratch : Finset Int :=
  {-32, -36, -50, -51}

private lemma runs_yatesBetaLoop {W B d_out d_in s α N_β D_pow B_cur : ℕ}
    (hd_out : 0 < d_out) (hα_lt : α < d_out ^ s)
    (hN_β_pos : 0 < N_β) (hN_β_le : N_β ≤ D_pow)
    {pack : (Fin B → Fin B → ℕ) → ℕ}
    (hz_pack : pack (fun _ _ => 0) = 0)
    (hadd : ∀ U V, pack (fun i j => U i j + V i j) = pack U + pack V)
    (hsmul : ∀ c U, pack (fun i j => c * U i j) = c * pack U)
    (Φ : Fin d_out → Fin d_in → ℤ)
    {rBaseP rBaseM : Int} (hrP : -26 ≤ rBaseP ∧ rBaseP ≤ -21) (hrM : -26 ≤ rBaseM ∧ rBaseM ≤ -21)
    {baseP baseM baseTp baseTm : Int}
    (hbP : baseP ≤ -100) (hbM : baseM ≤ -100) (hbTp : baseTp ≤ -100) (hbTm : baseTm ≤ -100)
    (hW_P : 2 * ((-baseP).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_M : 2 * ((-baseM).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tp : 2 * ((-baseTp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tm : 2 * ((-baseTm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hd_PTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_PTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_MTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_MTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_TpTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseTp - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hoff_in_D : ∀ β < N_β, ∀ d₀ : Fin d_in, α + d_out ^ s * (d₀.1 + d_in * β) < D_pow)
    (hoff_out_D : ∀ β < N_β, ∀ ρ : Fin d_out, α + d_out ^ s * (ρ.1 + d_out * β) < D_pow)
    {Cur : ℕ → Fin B → Fin B → ℤ}
    (m_α : Int → BitVec W)
    (hm_one : m_α (-2) = BitVec.ofInt W 1)
    (hm32 : m_α (-32) = BitVec.ofNat W α)
    (hm40 : m_α (-40) = BitVec.ofNat W (d_out ^ s))
    (hm41 : m_α (-41) = BitVec.ofNat W N_β)
    (hmBaseP : m_α rBaseP = BitVec.ofInt W baseP)
    (hmBaseM : m_α rBaseM = BitVec.ofInt W baseM)
    (hm27 : m_α (-27) = BitVec.ofInt W baseTp)
    (hm28 : m_α (-28) = BitVec.ofInt W baseTm)
    (hSrc : ∀ off < D_pow,
      ∃ wp wm : ℕ,
        m_α (baseP - (off : Int)) = BitVec.ofNat W wp ∧
        m_α (baseM - (off : Int)) = BitVec.ofNat W wm ∧
        DualPacked pack B_cur wp wm (Cur off)) :
    let T_cell := (20 * d_in + 12) * d_out
    RelocRunsWithin
      (RelocProg.forLoop (-34) (-2) (-41) (-36)
        (RelocProg.sl (yatesCellKernel d_out d_in rBaseP rBaseM Φ)))
      (1 + N_β * (T_cell + 3)) m_α fun m_b =>
      (∀ β < N_β, ∀ ρ : Fin d_out,
        let outOff := α + d_out ^ s * (ρ.1 + d_out * β)
        ∃ wp' wm' : ℕ,
          m_b (baseTp - (outOff : Int)) = BitVec.ofNat W wp' ∧
          m_b (baseTm - (outOff : Int)) = BitVec.ofNat W wm' ∧
          DualPacked pack (yatesNorm Φ * B_cur) wp' wm'
            (fun i j => yatesSingleStage d_out d_in hd_out Φ s (fun idx => Cur idx i j) outOff)) ∧
      ∀ a : Int, a ∉ yatesBetaScratch →
        (∀ β < N_β, ∀ ρ : Fin d_out,
          a ≠ baseTp - ((α + d_out ^ s * (ρ.1 + d_out * β) : ℕ) : Int) ∧
          a ≠ baseTm - ((α + d_out ^ s * (ρ.1 + d_out * β) : ℕ) : Int)) →
        m_b a = m_α a := by
  intro T_cell
  let InvBeta : ℕ → (Int → BitVec W) → Prop := fun β_lim m_b =>
    (β_lim < N_β → m_b (-34) = BitVec.ofInt W (β_lim : Int)) ∧
    (∀ β < β_lim, ∀ ρ : Fin d_out,
      let outOff := α + d_out ^ s * (ρ.1 + d_out * β)
      ∃ wp' wm' : ℕ,
        m_b (baseTp - (outOff : Int)) = BitVec.ofNat W wp' ∧
        m_b (baseTm - (outOff : Int)) = BitVec.ofNat W wm' ∧
        DualPacked pack (yatesNorm Φ * B_cur) wp' wm'
          (fun i j => yatesSingleStage d_out d_in hd_out Φ s (fun idx => Cur idx i j) outOff)) ∧
    ∀ a : Int, a ∉ yatesBetaScratch →
      (∀ β < β_lim, ∀ ρ : Fin d_out,
        a ≠ baseTp - ((α + d_out ^ s * (ρ.1 + d_out * β) : ℕ) : Int) ∧
        a ≠ baseTm - ((α + d_out ^ s * (ρ.1 + d_out * β) : ℕ) : Int)) →
      m_b a = m_α a
  apply RelocRunsWithin.mono
    (T₁ := 1 + N_β * ((yatesCellKernel d_out d_in rBaseP rBaseM Φ).length + 3))
    (by rw [length_yatesCellKernel])
    (Post₁ := InvBeta N_β)
    (fun _ h => ⟨h.2.1, h.2.2⟩)
  refine RelocProg.runs_forLoop (-34) (-2) (-41) (-36)
    (RelocProg.sl (yatesCellKernel d_out d_in rBaseP rBaseM Φ))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN_β_pos (by omega) InvBeta ?_ m_α hm_one
    ⟨fun _ => by simp, fun _ h => by omega, fun a ha _ => by
      have : a ≠ -34 := fun h => ha (by subst h; decide)
      simp [this]⟩
  intro β m_β hβ ⟨hm34_β, hTp_prev_β, hpres_β⟩
  let m_cell := slState (yatesCellKernel d_out d_in rBaseP rBaseM Φ) m_β
  have hcell_run := runStraightLine_eq_slState _
    (yatesCellKernel_isStraightLine d_out d_in rBaseP rBaseM Φ) m_β
  have hm_β_32 : m_β (-32) = BitVec.ofNat W α :=
    (hpres_β (-32) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans hm32
  have hm_β_34 : m_β (-34) = BitVec.ofNat W β := by
    rw [hm34_β hβ, BitVec.ofInt_natCast]
  have hm_β_40 : m_β (-40) = BitVec.ofNat W (d_out ^ s) :=
    (hpres_β (-40) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans hm40
  have hm_β_41 : m_β (-41) = BitVec.ofNat W N_β :=
    (hpres_β (-41) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans hm41
  have hm_β_one : m_β (-2) = BitVec.ofInt W 1 :=
    (hpres_β (-2) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans hm_one
  have hrP_nb : rBaseP ∉ yatesBetaScratch := fun h => by
    simp only [yatesBetaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
  have hrM_nb : rBaseM ∉ yatesBetaScratch := fun h => by
    simp only [yatesBetaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
  have hm_β_P : m_β rBaseP = BitVec.ofInt W baseP :=
    (hpres_β rBaseP hrP_nb (fun _ _ _ => ⟨by omega, by omega⟩)).trans hmBaseP
  have hm_β_M : m_β rBaseM = BitVec.ofInt W baseM :=
    (hpres_β rBaseM hrM_nb (fun _ _ _ => ⟨by omega, by omega⟩)).trans hmBaseM
  have hm_β_27 : m_β (-27) = BitVec.ofInt W baseTp :=
    (hpres_β (-27) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans hm27
  have hm_β_28 : m_β (-28) = BitVec.ofInt W baseTm :=
    (hpres_β (-28) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans hm28
  have hSrc_β : ∀ off < D_pow,
      ∃ wp wm : ℕ,
        m_β (baseP - (off : Int)) = BitVec.ofNat W wp ∧
        m_β (baseM - (off : Int)) = BitVec.ofNat W wm ∧
        DualPacked pack B_cur wp wm (Cur off) := by
    intro off hoff
    have hP_nb : baseP - (off : Int) ∉ yatesBetaScratch := fun h => by
      simp only [yatesBetaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
    have hM_nb : baseM - (off : Int) ∉ yatesBetaScratch := fun h => by
      simp only [yatesBetaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
    rw [hpres_β _ hP_nb (fun β' hβ' ρ' =>
          ⟨hd_PTp off hoff _ (hoff_out_D β' (lt_trans hβ' hβ) ρ'),
           hd_PTm off hoff _ (hoff_out_D β' (lt_trans hβ' hβ) ρ')⟩),
        hpres_β _ hM_nb (fun β' hβ' ρ' =>
          ⟨hd_MTp off hoff _ (hoff_out_D β' (lt_trans hβ' hβ) ρ'),
           hd_MTm off hoff _ (hoff_out_D β' (lt_trans hβ' hβ) ρ')⟩)]
    exact hSrc off hoff
  rcases slState_yatesAllRowsList hd_out hα_lt hz_pack hadd hsmul hrP hrM
    hbP hbM hbTp hbTm hd_PTp hd_PTm hd_MTp hd_MTm hd_TpTm
    hW_P hW_M hW_Tp hW_Tm
    (hoff_in_D β hβ) (hoff_out_D β hβ)
    Φ (List.finRange d_out) (List.nodup_finRange d_out)
    m_β hm_β_32 hm_β_34 hm_β_40 hm_β_P hm_β_M hm_β_27 hm_β_28 hSrc_β with
    ⟨hrows_cell, hpres_cell⟩
  refine RelocProg.runs_sl _ m_β m_cell hcell_run ?_
  have hm_cell_34 : m_cell (-34) = BitVec.ofInt W (β : Int) :=
    (hpres_cell (-34) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans (hm34_β hβ)
  have hm_cell_2 : m_cell (-2) = BitVec.ofInt W 1 :=
    (hpres_cell (-2) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans hm_β_one
  have hm_cell_41 : m_cell (-41) = BitVec.ofInt W (N_β : Int) := by
    dsimp only [m_cell, yatesCellKernel]
    rw [(hpres_cell (-41) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans hm_β_41,
      BitVec.ofInt_natCast]
  refine ⟨hm_cell_34, hm_cell_2, hm_cell_41, fun _ => by simp, ?_, ?_⟩
  · intro β' hβ' ρ'
    have hne36_p : baseTp - ((α + d_out ^ s * (ρ'.1 + d_out * β') : ℕ) : Int) ≠ -36 := by omega
    have hne34_p : baseTp - ((α + d_out ^ s * (ρ'.1 + d_out * β') : ℕ) : Int) ≠ -34 := by omega
    have hne36_m : baseTm - ((α + d_out ^ s * (ρ'.1 + d_out * β') : ℕ) : Int) ≠ -36 := by omega
    have hne34_m : baseTm - ((α + d_out ^ s * (ρ'.1 + d_out * β') : ℕ) : Int) ≠ -34 := by omega
    simp only [hne36_p, hne34_p, hne36_m, hne34_m, ↓reduceIte]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hβ') with hlt | h_eq
    · have hN_α_pos : 0 < d_out ^ s := Nat.pow_pos hd_out
      have hne_off : ∀ ρ₂ : Fin d_out,
          α + d_out ^ s * (ρ'.1 + d_out * β') ≠ α + d_out ^ s * (ρ₂.1 + d_out * β) := by
        intro ρ₂ heq
        have hd1 := congrArg (fun x => (x / d_out ^ s) / d_out) heq
        rw [Nat.add_mul_div_left _ _ hN_α_pos, Nat.div_eq_of_lt hα_lt, zero_add,
          Nat.add_mul_div_left _ _ hd_out, Nat.div_eq_of_lt ρ'.2, zero_add,
          Nat.add_mul_div_left _ _ hN_α_pos, Nat.div_eq_of_lt hα_lt, zero_add,
          Nat.add_mul_div_left _ _ hd_out, Nat.div_eq_of_lt ρ₂.2, zero_add] at hd1
        omega
      have hnot_p : baseTp - ((α + d_out ^ s * (ρ'.1 + d_out * β') : ℕ) : Int) ∉
          ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      have hnot_m : baseTm - ((α + d_out ^ s * (ρ'.1 + d_out * β') : ℕ) : Int) ∉
          ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      have ho1 := hoff_out_D β' (lt_trans hlt hβ) ρ'
      dsimp only [m_cell, yatesCellKernel]
      rw [hpres_cell _ hnot_p (fun ρ₂ _ => by
            have := hne_off ρ₂; exact ⟨by omega, hd_TpTm _ ho1 _ (hoff_out_D β hβ ρ₂)⟩),
          hpres_cell _ hnot_m (fun ρ₂ _ => by
            have := hne_off ρ₂; exact ⟨(hd_TpTm _ (hoff_out_D β hβ ρ₂) _ ho1).symm, by omega⟩)]
      exact hTp_prev_β β' hlt ρ'
    · rw [h_eq]; exact hrows_cell ρ' (List.mem_finRange ρ')
  · intro a ha hdisj
    have hne36 : a ≠ -36 := fun h => ha (by subst h; decide)
    have hne34 : a ≠ -34 := fun h => ha (by subst h; decide)
    have ha_c : a ∉ ({-44, -45, -50, -51, -52, -53, -54, -55} : Finset Int) := fun h => ha (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      simp only [yatesBetaScratch, Finset.mem_insert, Finset.mem_singleton]; omega)
    simp only [hne36, hne34, ↓reduceIte]
    dsimp only [m_cell, yatesCellKernel]
    rw [hpres_cell a ha_c (fun ρ₂ _ => hdisj β (Nat.lt_succ_self β) ρ₂)]
    exact hpres_β a ha (fun β' hβ' => hdisj β' (Nat.lt_succ_of_lt hβ'))

private lemma runs_yatesAlphaLoop {W B d_out d_in s N_β D_pow B_cur : ℕ}
    (hd_out : 0 < d_out) (hN_β_pos : 0 < N_β)
    (hαβ_le : d_out ^ s * N_β ≤ D_pow)
    (hL_le : d_out ^ (s + 1) * N_β ≤ D_pow)
    {pack : (Fin B → Fin B → ℕ) → ℕ}
    (hz_pack : pack (fun _ _ => 0) = 0)
    (hadd : ∀ U V, pack (fun i j => U i j + V i j) = pack U + pack V)
    (hsmul : ∀ c U, pack (fun i j => c * U i j) = c * pack U)
    (Φ : Fin d_out → Fin d_in → ℤ)
    {rBaseP rBaseM : Int} (hrP : -26 ≤ rBaseP ∧ rBaseP ≤ -21) (hrM : -26 ≤ rBaseM ∧ rBaseM ≤ -21)
    {baseP baseM baseTp baseTm : Int}
    (hbP : baseP ≤ -100) (hbM : baseM ≤ -100) (hbTp : baseTp ≤ -100) (hbTm : baseTm ≤ -100)
    (hW_P : 2 * ((-baseP).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_M : 2 * ((-baseM).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tp : 2 * ((-baseTp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tm : 2 * ((-baseTm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hd_PTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_PTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_MTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_MTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_TpTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseTp - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hoff_in_D : ∀ α < d_out ^ s, ∀ β < N_β, ∀ d₀ : Fin d_in,
      α + d_out ^ s * (d₀.1 + d_in * β) < D_pow)
    {Cur : ℕ → Fin B → Fin B → ℤ}
    (m_s : Int → BitVec W)
    (hm_one : m_s (-2) = BitVec.ofInt W 1)
    (hm40 : m_s (-40) = BitVec.ofNat W (d_out ^ s))
    (hm41 : m_s (-41) = BitVec.ofNat W N_β)
    (hmBaseP : m_s rBaseP = BitVec.ofInt W baseP)
    (hmBaseM : m_s rBaseM = BitVec.ofInt W baseM)
    (hm27 : m_s (-27) = BitVec.ofInt W baseTp)
    (hm28 : m_s (-28) = BitVec.ofInt W baseTm)
    (hSrc : ∀ off < D_pow,
      ∃ wp wm : ℕ,
        m_s (baseP - (off : Int)) = BitVec.ofNat W wp ∧
        m_s (baseM - (off : Int)) = BitVec.ofNat W wm ∧
        DualPacked pack B_cur wp wm (Cur off)) :
    let T_cell := (20 * d_in + 12) * d_out
    RelocRunsWithin
      (RelocProg.forLoop (-32) (-2) (-40) (-36)
        (RelocProg.forLoop (-34) (-2) (-41) (-36)
          (RelocProg.sl (yatesCellKernel d_out d_in rBaseP rBaseM Φ))))
      (1 + D_pow * (T_cell + 7)) m_s fun m_a =>
      (∀ addr < d_out ^ (s + 1) * N_β,
        ∃ wp' wm' : ℕ,
          m_a (baseTp - (addr : Int)) = BitVec.ofNat W wp' ∧
          m_a (baseTm - (addr : Int)) = BitVec.ofNat W wm' ∧
          DualPacked pack (yatesNorm Φ * B_cur) wp' wm'
            (fun i j => yatesSingleStage d_out d_in hd_out Φ s (fun idx => Cur idx i j) addr)) ∧
      ∀ a : Int, a ∉ yatesAlphaScratch →
        (∀ off < D_pow, a ≠ baseTp - (off : Int) ∧ a ≠ baseTm - (off : Int)) →
        m_a a = m_s a := by
  intro T_cell
  let N_α := d_out ^ s
  let L_s := d_out ^ (s + 1) * N_β
  have hN_α_pos : 0 < N_α := Nat.pow_pos hd_out
  have hN_α_le : N_α ≤ D_pow := le_trans (Nat.le_mul_of_pos_right N_α hN_β_pos) hαβ_le
  have hN_β_le : N_β ≤ D_pow := le_trans (Nat.le_mul_of_pos_left N_β hN_α_pos) hαβ_le
  have hoff_out_L : ∀ α < N_α, ∀ β < N_β, ∀ ρ : Fin d_out,
      α + N_α * (ρ.1 + d_out * β) < L_s := by
    intro α hα β hβ ρ
    have h1 : ρ.1 + d_out * β + 1 ≤ d_out * N_β := by
      have hr1 : ρ.1 + 1 ≤ d_out := ρ.2; have hb1 : β + 1 ≤ N_β := hβ; nlinarith
    have h2 : α + 1 ≤ N_α := hα
    have hL : L_s = N_α * (d_out * N_β) := by dsimp [L_s, N_α]; rw [pow_succ]; ring
    rw [hL]; nlinarith
  let InvAlpha : ℕ → (Int → BitVec W) → Prop := fun α_lim m_a =>
    (α_lim < N_α → m_a (-32) = BitVec.ofInt W (α_lim : Int)) ∧
    (∀ α < α_lim, ∀ β < N_β, ∀ ρ : Fin d_out,
      let outOff := α + N_α * (ρ.1 + d_out * β)
      ∃ wp' wm' : ℕ,
        m_a (baseTp - (outOff : Int)) = BitVec.ofNat W wp' ∧
        m_a (baseTm - (outOff : Int)) = BitVec.ofNat W wm' ∧
        DualPacked pack (yatesNorm Φ * B_cur) wp' wm'
          (fun i j => yatesSingleStage d_out d_in hd_out Φ s (fun idx => Cur idx i j) outOff)) ∧
    ∀ a : Int, a ∉ yatesAlphaScratch →
      (∀ α < α_lim, ∀ β < N_β, ∀ ρ : Fin d_out,
        a ≠ baseTp - ((α + N_α * (ρ.1 + d_out * β) : ℕ) : Int) ∧
        a ≠ baseTm - ((α + N_α * (ρ.1 + d_out * β) : ℕ) : Int)) →
      m_a a = m_s a
  have hT_alpha : 1 + N_α * ((1 + N_β * (T_cell + 3)) + 3) ≤ 1 + D_pow * (T_cell + 7) := by
    have hrew : 1 + N_α * ((1 + N_β * (T_cell + 3)) + 3) =
        1 + 4 * N_α + (N_α * N_β) * (T_cell + 3) := by ring
    have hrew2 : 1 + D_pow * (T_cell + 7) = 1 + 4 * D_pow + D_pow * (T_cell + 3) := by ring
    rw [hrew, hrew2]
    exact Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hN_α_le) 1)
      (Nat.mul_le_mul_right (T_cell + 3) hαβ_le)
  apply RelocRunsWithin.mono hT_alpha
    (Post₁ := InvAlpha N_α)
    (fun m_a ⟨_, hTp_all, hpres_all⟩ => ⟨fun addr haddr => by
      let α := addr % N_α
      have hα : α < N_α := Nat.mod_lt addr hN_α_pos
      let q := addr / N_α
      let ρ : Fin d_out := ⟨q % d_out, Nat.mod_lt q hd_out⟩
      let β := q / d_out
      have hβ : β < N_β := by
        have hq_lt : q < d_out * N_β := by
          rw [Nat.div_lt_iff_lt_mul hN_α_pos]
          have hL : L_s = d_out * N_β * N_α := by dsimp [L_s, N_α]; rw [pow_succ]; ring
          rwa [← hL]
        rwa [Nat.div_lt_iff_lt_mul hd_out, mul_comm _ d_out]
      have haddr_eq : addr = α + N_α * (ρ.1 + d_out * β) := by
        have h1 := (Nat.mod_add_div addr N_α).symm
        have h2 := (Nat.mod_add_div q d_out).symm
        dsimp [α, q, ρ, β] at h1 h2 ⊢
        rw [h2] at h1; exact h1
      rcases hTp_all α hα β hβ ρ with ⟨wp', wm', hwp', hwm', hdp'⟩
      rw [← haddr_eq] at hwp' hwm' hdp'
      exact ⟨wp', wm', hwp', hwm', hdp'⟩,
      fun a ha hdisj => hpres_all a ha (fun α hα β hβ ρ =>
        hdisj _ (lt_of_lt_of_le (hoff_out_L α hα β hβ ρ) hL_le))⟩)
  refine RelocProg.runs_forLoop (-32) (-2) (-40) (-36) _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hN_α_pos (by omega) InvAlpha ?_ m_s hm_one
    ⟨fun _ => by simp, fun _ h => by omega, fun a ha _ => by
      have : a ≠ -32 := fun h => ha (by subst h; decide)
      simp [this]⟩
  intro α m_α hα ⟨hm32_α, hTp_prev_α, hpres_α⟩
  have hm_α_one : m_α (-2) = BitVec.ofInt W 1 :=
    (hpres_α (-2) (by decide) (fun _ _ _ _ _ => ⟨by omega, by omega⟩)).trans hm_one
  have hm_α_32 : m_α (-32) = BitVec.ofNat W α := by
    rw [hm32_α hα, BitVec.ofInt_natCast]
  have hm_α_40 : m_α (-40) = BitVec.ofNat W N_α :=
    (hpres_α (-40) (by decide) (fun _ _ _ _ _ => ⟨by omega, by omega⟩)).trans hm40
  have hm_α_41 : m_α (-41) = BitVec.ofNat W N_β :=
    (hpres_α (-41) (by decide) (fun _ _ _ _ _ => ⟨by omega, by omega⟩)).trans hm41
  have hrP_na : rBaseP ∉ yatesAlphaScratch := fun h => by
    simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
  have hrM_na : rBaseM ∉ yatesAlphaScratch := fun h => by
    simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
  have hm_α_P : m_α rBaseP = BitVec.ofInt W baseP :=
    (hpres_α rBaseP hrP_na (fun _ _ _ _ _ => ⟨by omega, by omega⟩)).trans hmBaseP
  have hm_α_M : m_α rBaseM = BitVec.ofInt W baseM :=
    (hpres_α rBaseM hrM_na (fun _ _ _ _ _ => ⟨by omega, by omega⟩)).trans hmBaseM
  have hm_α_27 : m_α (-27) = BitVec.ofInt W baseTp :=
    (hpres_α (-27) (by decide) (fun _ _ _ _ _ => ⟨by omega, by omega⟩)).trans hm27
  have hm_α_28 : m_α (-28) = BitVec.ofInt W baseTm :=
    (hpres_α (-28) (by decide) (fun _ _ _ _ _ => ⟨by omega, by omega⟩)).trans hm28
  have hSrc_α : ∀ off < D_pow,
      ∃ wp wm : ℕ,
        m_α (baseP - (off : Int)) = BitVec.ofNat W wp ∧
        m_α (baseM - (off : Int)) = BitVec.ofNat W wm ∧
        DualPacked pack B_cur wp wm (Cur off) := by
    intro off hoff
    have hP_na : baseP - (off : Int) ∉ yatesAlphaScratch := fun h => by
      simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
    have hM_na : baseM - (off : Int) ∉ yatesAlphaScratch := fun h => by
      simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
    rw [hpres_α _ hP_na (fun α' hα' β' hβ' ρ' =>
          ⟨hd_PTp off hoff _ (lt_of_lt_of_le (hoff_out_L α' (lt_trans hα' hα) β' hβ' ρ') hL_le),
           hd_PTm off hoff _ (lt_of_lt_of_le (hoff_out_L α' (lt_trans hα' hα) β' hβ' ρ') hL_le)⟩),
        hpres_α _ hM_na (fun α' hα' β' hβ' ρ' =>
          ⟨hd_MTp off hoff _ (lt_of_lt_of_le (hoff_out_L α' (lt_trans hα' hα) β' hβ' ρ') hL_le),
           hd_MTm off hoff _ (lt_of_lt_of_le (hoff_out_L α' (lt_trans hα' hα) β' hβ' ρ') hL_le)⟩)]
    exact hSrc off hoff
  apply RelocRunsWithin.mono le_rfl
    (h := runs_yatesBetaLoop hd_out hα hN_β_pos hN_β_le hz_pack hadd hsmul Φ hrP hrM
      hbP hbM hbTp hbTm hW_P hW_M hW_Tp hW_Tm hd_PTp hd_PTm hd_MTp hd_MTm hd_TpTm
      (hoff_in_D α hα) (fun β hβ ρ => lt_of_lt_of_le (hoff_out_L α hα β hβ ρ) hL_le)
      m_α hm_α_one hm_α_32 hm_α_40 hm_α_41 hm_α_P hm_α_M hm_α_27 hm_α_28 hSrc_α)
  intro m_b ⟨hTp_β, hpres_β⟩
  have hm_b_32 : m_b (-32) = BitVec.ofInt W (α : Int) :=
    (hpres_β (-32) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans (hm32_α hα)
  have hm_b_2 : m_b (-2) = BitVec.ofInt W 1 :=
    (hpres_β (-2) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans hm_α_one
  have hm_b_40 : m_b (-40) = BitVec.ofInt W (N_α : Int) := by
    rw [(hpres_β (-40) (by decide) (fun _ _ _ => ⟨by omega, by omega⟩)).trans hm_α_40,
      BitVec.ofInt_natCast]
  refine ⟨hm_b_32, hm_b_2, hm_b_40, fun _ => by simp, ?_, ?_⟩
  · intro α' hα' β' hβ' ρ'
    have hne36_p : baseTp - ((α' + N_α * (ρ'.1 + d_out * β') : ℕ) : Int) ≠ -36 := by omega
    have hne32_p : baseTp - ((α' + N_α * (ρ'.1 + d_out * β') : ℕ) : Int) ≠ -32 := by omega
    have hne36_m : baseTm - ((α' + N_α * (ρ'.1 + d_out * β') : ℕ) : Int) ≠ -36 := by omega
    have hne32_m : baseTm - ((α' + N_α * (ρ'.1 + d_out * β') : ℕ) : Int) ≠ -32 := by omega
    simp only [hne36_p, hne32_p, hne36_m, hne32_m, ↓reduceIte]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hα') with hlt | h_eq
    · have hne_off : ∀ β₂ < N_β, ∀ ρ₂ : Fin d_out,
          α' + N_α * (ρ'.1 + d_out * β') ≠ α + N_α * (ρ₂.1 + d_out * β₂) := by
        intro β₂ _ ρ₂ heq
        have hm := congrArg (· % N_α) heq
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_trans hlt hα),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hα] at hm
        omega
      have hnot_p : baseTp - ((α' + N_α * (ρ'.1 + d_out * β') : ℕ) : Int) ∉ yatesBetaScratch := by
        intro h; simp only [yatesBetaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
      have hnot_m : baseTm - ((α' + N_α * (ρ'.1 + d_out * β') : ℕ) : Int) ∉ yatesBetaScratch := by
        intro h; simp only [yatesBetaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
      have ho1 := lt_of_lt_of_le (hoff_out_L α' (lt_trans hlt hα) β' hβ' ρ') hL_le
      rw [hpres_β _ hnot_p (fun β₂ hβ₂ ρ₂ => by
            have hne2 := hne_off β₂ hβ₂ ρ₂
            dsimp only [N_α] at hne2 ⊢
            exact ⟨by omega, hd_TpTm _ ho1 _ (lt_of_lt_of_le (hoff_out_L α hα β₂ hβ₂ ρ₂) hL_le)⟩),
          hpres_β _ hnot_m (fun β₂ hβ₂ ρ₂ => by
            have hne2 := hne_off β₂ hβ₂ ρ₂
            dsimp only [N_α] at hne2 ⊢
            exact ⟨(hd_TpTm _ (lt_of_lt_of_le (hoff_out_L α hα β₂ hβ₂ ρ₂) hL_le) _ ho1).symm, by omega⟩)]
      exact hTp_prev_α α' hlt β' hβ' ρ'
    · rw [h_eq]; exact hTp_β β' hβ' ρ'
  · intro a ha hdisj
    have hne36 : a ≠ -36 := fun h => ha (by subst h; decide)
    have hne32 : a ≠ -32 := fun h => ha (by subst h; decide)
    have ha_b : a ∉ yatesBetaScratch := fun h => ha (by
      simp only [yatesBetaScratch, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton]; omega)
    simp only [hne36, hne32, ↓reduceIte]
    rw [hpres_β a ha_b (fun β₂ hβ₂ ρ₂ => hdisj α (Nat.lt_succ_self α) β₂ hβ₂ ρ₂)]
    exact hpres_α a ha (fun α' hα' => hdisj α' (Nat.lt_succ_of_lt hα'))

private lemma runs_yatesCopyLoop {W L_s D_pow : ℕ}
    (hL_pos : 0 < L_s) (hL_le : L_s ≤ D_pow)
    {rBaseP rBaseM : Int} (hrP : -26 ≤ rBaseP ∧ rBaseP ≤ -21) (hrM : -26 ≤ rBaseM ∧ rBaseM ≤ -21)
    {baseP baseM baseTp baseTm : Int}
    (hbP : baseP ≤ -100) (hbM : baseM ≤ -100) (hbTp : baseTp ≤ -100) (hbTm : baseTm ≤ -100)
    (hW_P : 2 * ((-baseP).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_M : 2 * ((-baseM).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tp : 2 * ((-baseTp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tm : 2 * ((-baseTm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hd_PM : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseM - (o₂ : Int))
    (hd_PTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_PTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_MTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_MTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (m_cp : Int → BitVec W)
    (hm_one : m_cp (-2) = BitVec.ofInt W 1)
    (hm46 : m_cp (-46) = BitVec.ofNat W L_s)
    (hmBaseP : m_cp rBaseP = BitVec.ofInt W baseP)
    (hmBaseM : m_cp rBaseM = BitVec.ofInt W baseM)
    (hm27 : m_cp (-27) = BitVec.ofInt W baseTp)
    (hm28 : m_cp (-28) = BitVec.ofInt W baseTm) :
    RelocRunsWithin
      (RelocProg.forLoop (-32) (-2) (-46) (-36)
        (RelocProg.sl (yatesCopyStepInstrs rBaseP rBaseM)))
      (1 + D_pow * 11) m_cp fun m_c =>
      (∀ off < L_s,
        m_c (baseP - (off : Int)) = m_cp (baseTp - (off : Int)) ∧
        m_c (baseM - (off : Int)) = m_cp (baseTm - (off : Int))) ∧
      ∀ a : Int, a ∉ yatesCopyScratch →
        (∀ off < L_s, a ≠ baseP - (off : Int) ∧ a ≠ baseM - (off : Int)) →
        m_c a = m_cp a := by
  let InvCopy : ℕ → (Int → BitVec W) → Prop := fun c_lim m_c =>
    (c_lim < L_s → m_c (-32) = BitVec.ofInt W (c_lim : Int)) ∧
    (∀ off < c_lim,
      m_c (baseP - (off : Int)) = m_cp (baseTp - (off : Int)) ∧
      m_c (baseM - (off : Int)) = m_cp (baseTm - (off : Int))) ∧
    ∀ a : Int, a ∉ yatesCopyScratch →
      (∀ off < c_lim, a ≠ baseP - (off : Int) ∧ a ≠ baseM - (off : Int)) →
      m_c a = m_cp a
  apply RelocRunsWithin.mono
    (T₁ := 1 + L_s * (8 + 3))
    (by have := Nat.mul_le_mul_right 11 hL_le; omega)
    (Post₁ := InvCopy L_s)
    (fun _ h => ⟨h.2.1, h.2.2⟩)
  refine RelocProg.runs_forLoop (-32) (-2) (-46) (-36)
    (RelocProg.sl (yatesCopyStepInstrs rBaseP rBaseM))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hL_pos (by omega) InvCopy ?_ m_cp hm_one
    ⟨fun _ => by simp, fun _ h => by omega, fun a ha _ => by
      have : a ≠ -32 := fun h => ha (by subst h; decide)
      simp [this]⟩
  intro idx m_c hidx ⟨hm32_c, hPM_prev, hpres_c⟩
  have hidxD : idx < D_pow := lt_of_lt_of_le hidx hL_le
  have hm32_nat : m_c (-32) = BitVec.ofNat W idx := by
    rw [hm32_c hidx, BitVec.ofInt_natCast]
  have hc_reg : ∀ r : Int, r ∉ yatesCopyScratch → -50 ≤ r → m_c r = m_cp r := fun r hr hge =>
    hpres_c r hr (fun _ _ => ⟨by omega, by omega⟩)
  have hrP_nc : rBaseP ∉ yatesCopyScratch := fun h => by
    simp only [yatesCopyScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
  have hrM_nc : rBaseM ∉ yatesCopyScratch := fun h => by
    simp only [yatesCopyScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
  have haTp : (m_c (-27) - m_c (-32)).toInt = baseTp - (idx : Int) := by
    rw [hc_reg (-27) (by decide) (by omega), hm27, hm32_nat]; exact yates_addr_toInt hbTp hidxD hW_Tp
  have haTm : (m_c (-28) - m_c (-32)).toInt = baseTm - (idx : Int) := by
    rw [hc_reg (-28) (by decide) (by omega), hm28, hm32_nat]; exact yates_addr_toInt hbTm hidxD hW_Tm
  have haP : (m_c rBaseP - m_c (-32)).toInt = baseP - (idx : Int) := by
    rw [hc_reg rBaseP hrP_nc (by omega), hmBaseP, hm32_nat]; exact yates_addr_toInt hbP hidxD hW_P
  have haM : (m_c rBaseM - m_c (-32)).toInt = baseM - (idx : Int) := by
    rw [hc_reg rBaseM hrM_nc (by omega), hmBaseM, hm32_nat]; exact yates_addr_toInt hbM hidxD hW_M
  have hcstep_sl : ∀ ins ∈ yatesCopyStepInstrs rBaseP rBaseM, ins.isStraightLine = true := by
    intro ins h
    simp only [yatesCopyStepInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let m_c' := slState (yatesCopyStepInstrs rBaseP rBaseM) m_c
  rcases slState_yatesCopyStepInstrs hrP hrM m_c
    (by omega : baseTp - (idx : Int) ≤ -100)
    (by omega : baseTm - (idx : Int) ≤ -100)
    (by omega : baseP - (idx : Int) ≤ -100)
    (hd_PTm idx hidxD idx hidxD) haTp haTm haP haM with
    ⟨hm_c'_M, hm_c'_P, hm_c'_pres⟩
  have hm_c_Tp : m_c (baseTp - (idx : Int)) = m_cp (baseTp - (idx : Int)) :=
    hpres_c _ (by intro h; simp only [yatesCopyScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega)
      (fun off hoff =>
        ⟨(hd_PTp off (lt_of_lt_of_le (lt_trans hoff hidx) hL_le) idx hidxD).symm,
         (hd_MTp off (lt_of_lt_of_le (lt_trans hoff hidx) hL_le) idx hidxD).symm⟩)
  have hm_c_Tm : m_c (baseTm - (idx : Int)) = m_cp (baseTm - (idx : Int)) :=
    hpres_c _ (by intro h; simp only [yatesCopyScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega)
      (fun off hoff =>
        ⟨(hd_PTm off (lt_of_lt_of_le (lt_trans hoff hidx) hL_le) idx hidxD).symm,
         (hd_MTm off (lt_of_lt_of_le (lt_trans hoff hidx) hL_le) idx hidxD).symm⟩)
  refine RelocProg.runs_sl _ m_c m_c' (runStraightLine_eq_slState _ hcstep_sl m_c) ?_
  have hm_c'_46 : m_c' (-46) = BitVec.ofInt W (L_s : Int) := by
    dsimp only [m_c']
    rw [hm_c'_pres (-46) (by decide) (by omega) (by omega),
        hc_reg (-46) (by decide) (by omega), hm46, BitVec.ofInt_natCast]
  refine ⟨(hm_c'_pres (-32) (by decide) (by omega) (by omega)).trans (hm32_c hidx),
    (hm_c'_pres (-2) (by decide) (by omega) (by omega)).trans ((hc_reg (-2) (by decide) (by omega)).trans hm_one),
    hm_c'_46, fun _ => by simp, ?_, ?_⟩
  · intro off hoff
    have hne36_p : baseP - (off : Int) ≠ -36 := by omega
    have hne32_p : baseP - (off : Int) ≠ -32 := by omega
    have hne36_m : baseM - (off : Int) ≠ -36 := by omega
    have hne32_m : baseM - (off : Int) ≠ -32 := by omega
    simp only [hne36_p, hne32_p, hne36_m, hne32_m, ↓reduceIte]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hoff) with hlt | h_eq
    · have hoffD : off < D_pow := lt_of_lt_of_le (lt_trans hlt hidx) hL_le
      dsimp only [m_c']
      rw [hm_c'_pres _ (by intro h; simp at h; omega) (by omega) (hd_PM off hoffD idx hidxD),
          hm_c'_pres _ (by intro h; simp at h; omega) (hd_PM idx hidxD off hoffD).symm (by omega)]
      exact hPM_prev off hlt
    · rw [h_eq]
      exact ⟨(hm_c'_P (hd_PM idx hidxD idx hidxD)).trans hm_c_Tp, hm_c'_M.trans hm_c_Tm⟩
  · intro a ha hdisj
    have hne36 : a ≠ -36 := fun h => ha (by subst h; decide)
    have hne32 : a ≠ -32 := fun h => ha (by subst h; decide)
    have ha_sub : a ∉ ({-50, -51} : Finset Int) := fun h => ha (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      simp only [yatesCopyScratch, Finset.mem_insert, Finset.mem_singleton]; omega)
    simp only [hne36, hne32, ↓reduceIte]
    have hd_i := hdisj idx (Nat.lt_succ_self idx)
    dsimp only [m_c']
    rw [hm_c'_pres a ha_sub hd_i.1 hd_i.2]
    exact hpres_c a ha (fun off hoff => hdisj off (Nat.lt_succ_of_lt hoff))

private def yatesStageBodyProg (d_out d_in : ℕ)
    (Φ : Fin d_out → Fin d_in → ℤ) (rBaseP rBaseM : Int) : RelocProg :=
  (RelocProg.forLoop (-32) (-2) (-40) (-36)
    (RelocProg.forLoop (-34) (-2) (-41) (-36)
      (RelocProg.sl (yatesCellKernel d_out d_in rBaseP rBaseM Φ)))).seq
    ((RelocProg.sl [.const (-46) d_out, .mul (-46) (-40) (-46), .mul (-46) (-46) (-41)]).seq
      ((RelocProg.forLoop (-32) (-2) (-46) (-36)
        (RelocProg.sl (yatesCopyStepInstrs rBaseP rBaseM))).seq
        (RelocProg.sl [.const (-50) d_out, .mul (-40) (-40) (-50),
          .const (-50) d_in, .udiv (-41) (-41) (-50)])))

private def yatesStageInv {W B d_out d_in : ℕ} (hd_out : 0 < d_out)
    (k D_pow B₀ : ℕ) (pack : (Fin B → Fin B → ℕ) → ℕ)
    (Φ : Fin d_out → Fin d_in → ℤ) (baseP baseM baseTp baseTm : Int)
    (Init : ℕ → Fin B → Fin B → ℤ) (m₀ : Int → BitVec W)
    (s : ℕ) (m : Int → BitVec W) : Prop :=
  s ≤ k ∧
  (s < k → m (-30) = BitVec.ofInt W (s : Int)) ∧
  m (-40) = BitVec.ofNat W (d_out ^ s) ∧
  (s < k → m (-41) = BitVec.ofNat W (d_in ^ (k - 1 - s))) ∧
  (∃ Cur : ℕ → Fin B → Fin B → ℤ,
    (∀ off < D_pow,
      ∃ wp wm : ℕ,
        m (baseP - (off : Int)) = BitVec.ofNat W wp ∧
        m (baseM - (off : Int)) = BitVec.ofNat W wm ∧
        DualPacked pack ((yatesNorm Φ) ^ s * B₀) wp wm (Cur off)) ∧
    (∀ addr < d_out ^ s * d_in ^ (k - s),
      Cur addr = fun i j => yatesRun d_out d_in hd_out Φ s (fun x => Init x i j) addr)) ∧
  ∀ a : Int,
    a ∉ yatesRegScratch →
    (∀ off < D_pow,
      a ≠ baseP - (off : Int) ∧ a ≠ baseM - (off : Int) ∧
      a ≠ baseTp - (off : Int) ∧ a ≠ baseTm - (off : Int)) →
    m a = m₀ a

private lemma runs_yatesStageBody {W B d_out d_in k D_pow B₀ : ℕ}
    (hd_out : 0 < d_out) (hd_in : 0 < d_in)
    (hstage_prod_le : ∀ a b : ℕ, a + b ≤ k → d_out ^ a * d_in ^ b ≤ D_pow)
    {pack : (Fin B → Fin B → ℕ) → ℕ}
    (hz_pack : pack (fun _ _ => 0) = 0)
    (hadd : ∀ U V, pack (fun i j => U i j + V i j) = pack U + pack V)
    (hsmul : ∀ c U, pack (fun i j => c * U i j) = c * pack U)
    (Φ : Fin d_out → Fin d_in → ℤ)
    {rBaseP rBaseM : Int}
    (hrP : -26 ≤ rBaseP ∧ rBaseP ≤ -21)
    (hrM : -26 ≤ rBaseM ∧ rBaseM ≤ -21)
    {baseP baseM baseTp baseTm : Int}
    (hbP : baseP ≤ -100) (hbM : baseM ≤ -100)
    (hbTp : baseTp ≤ -100) (hbTm : baseTm ≤ -100)
    (hd_in_lt_W : d_in < 2 ^ W)
    (hW_P : 2 * ((-baseP).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_M : 2 * ((-baseM).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tp : 2 * ((-baseTp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tm : 2 * ((-baseTm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hd_PM : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseM - (o₂ : Int))
    (hd_PTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_PTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_MTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_MTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_TpTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseTp - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    {Init : ℕ → Fin B → Fin B → ℤ}
    (m₀ : Int → BitVec W)
    (ho_reg : m₀ (-2) = BitVec.ofInt W 1)
    (hk_reg : m₀ (-7) = BitVec.ofInt W (k : Int))
    (hmBaseP : m₀ rBaseP = BitVec.ofInt W baseP)
    (hmBaseM : m₀ rBaseM = BitVec.ofInt W baseM)
    (hm27 : m₀ (-27) = BitVec.ofInt W baseTp)
    (hm28 : m₀ (-28) = BitVec.ofInt W baseTm)
    (s : ℕ) (m_s : Int → BitVec W) (hs : s < k)
    (hInv : yatesStageInv hd_out k D_pow B₀ pack Φ baseP baseM baseTp baseTm Init m₀ s m_s) :
    RelocRunsWithin (yatesStageBodyProg d_out d_in Φ rBaseP rBaseM)
      (9 + D_pow * ((20 * d_in + 12) * d_out + 18)) m_s fun m_b =>
        m_b (-30) = BitVec.ofInt W (s : Int) ∧
        m_b (-2) = BitVec.ofInt W 1 ∧
        m_b (-7) = BitVec.ofInt W (k : Int) ∧
        yatesStageInv hd_out k D_pow B₀ pack Φ baseP baseM baseTp baseTm Init m₀ (s + 1)
          (fun x =>
            if x = -36 then BitVec.ofInt W (((s + 1 : ℕ) : Int) - (k : Int))
            else if x = -30 then BitVec.ofInt W ((s + 1 : ℕ) : Int)
            else m_b x) := by
  rcases hInv with ⟨_, hm30_s, hm40_s, hm41_s, ⟨Cur, hCurP, hCurEq⟩, hpres_s⟩
  unfold yatesStageBodyProg
  let T_cell := (20 * d_in + 12) * d_out
  let N_α := d_out ^ s
  let N_β := d_in ^ (k - 1 - s)
  let L_s := d_out ^ (s + 1) * N_β
  have hN_β_pos : 0 < N_β := Nat.pow_pos hd_in
  have hL_s_pos : 0 < L_s := Nat.mul_pos (Nat.pow_pos hd_out) hN_β_pos
  have hαβ_le : N_α * N_β ≤ D_pow := hstage_prod_le s (k - 1 - s) (by omega)
  have hL_s_le : L_s ≤ D_pow := hstage_prod_le (s + 1) (k - 1 - s) (by omega)
  have hs_reg : ∀ r : Int, -28 ≤ r → r ≤ -1 → m_s r = m₀ r := fun r h1 h2 => by
    apply hpres_s
    · intro h; simp only [yatesRegScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega
    · intro _ _; exact ⟨by omega, by omega, by omega, by omega⟩
  have hoff_in_bound : ∀ α < N_α, ∀ β < N_β, ∀ d₀ : Fin d_in,
      α + N_α * (d₀.1 + d_in * β) < d_out ^ s * d_in ^ (k - s) := by
    intro α hα β hβ d₀
    have h1 : d₀.1 + d_in * β + 1 ≤ d_in ^ (k - s) := by
      have hks : k - s = (k - 1 - s) + 1 := by omega
      rw [hks, pow_succ']
      have hd1 : d₀.1 + 1 ≤ d_in := d₀.2; have hb1 : β + 1 ≤ N_β := hβ
      dsimp [N_β] at hb1; nlinarith
    have h2 : α + 1 ≤ N_α := hα
    dsimp [N_α] at h2 ⊢; nlinarith
  have hT_st_eq : (1 + D_pow * (T_cell + 7)) + (3 + ((1 + D_pow * 11) + 4)) ≤
      9 + D_pow * (T_cell + 18) := by
    linarith
  apply RelocRunsWithin.mono hT_st_eq (fun _ h => h)
  refine RelocProg.runs_seq
    (runs_yatesAlphaLoop hd_out hN_β_pos hαβ_le hL_s_le hz_pack hadd hsmul Φ hrP hrM
      hbP hbM hbTp hbTm hW_P hW_M hW_Tp hW_Tm hd_PTp hd_PTm hd_MTp hd_MTm hd_TpTm
      (fun α hα β hβ d₀ =>
        lt_of_lt_of_le (hoff_in_bound α hα β hβ d₀) (hstage_prod_le s (k - s) (by omega)))
      m_s ((hs_reg (-2) (by omega) (by omega)).trans ho_reg) hm40_s (hm41_s hs)
      ((hs_reg rBaseP (by omega) (by omega)).trans hmBaseP)
      ((hs_reg rBaseM (by omega) (by omega)).trans hmBaseM)
      ((hs_reg (-27) (by omega) (by omega)).trans hm27)
      ((hs_reg (-28) (by omega) (by omega)).trans hm28) hCurP)
    ?_
  intro m_a ⟨hTp_a, hpres_a⟩
  let copyPrepInstrs : List StdInstr :=
    [.const (-46) d_out, .mul (-46) (-40) (-46), .mul (-46) (-46) (-41)]
  have hcp_sl : ∀ ins ∈ copyPrepInstrs, ins.isStraightLine = true := by
    intro ins h
    simp only [copyPrepInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  let m_cp := slState copyPrepInstrs m_a
  have hm_a_40 : m_a (-40) = BitVec.ofNat W N_α :=
    (hpres_a (-40) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans hm40_s
  have hm_a_41 : m_a (-41) = BitVec.ofNat W N_β :=
    (hpres_a (-41) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans (hm41_s hs)
  have hm_cp_46 : m_cp (-46) = BitVec.ofNat W L_s := by
    dsimp only [m_cp, copyPrepInstrs, slState, stepStraightLine]
    change (m_a (-40) * BitVec.ofNat W d_out) * m_a (-41) = BitVec.ofNat W L_s
    rw [hm_a_40, hm_a_41, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
    rfl
  have hm_cp_pres : ∀ a : Int, a ≠ -46 → m_cp a = m_a a := by
    intro a ha
    dsimp only [m_cp, copyPrepInstrs, slState, stepStraightLine]
    simp only [ha, ↓reduceIte]
  refine RelocProg.runs_seq
    (Mid := fun m => m = m_cp)
    (RelocProg.runs_sl copyPrepInstrs m_a m_cp (runStraightLine_eq_slState _ hcp_sl m_a) rfl)
    ?_
  intro m_cp' hm_cp'; subst hm_cp'
  have hm_cp_reg : ∀ r : Int, -28 ≤ r → r ≤ -2 → m_cp r = m₀ r := fun r h1 h2 => by
    rw [hm_cp_pres r (by omega),
        hpres_a r (by intro h; simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega)
          (fun _ _ => ⟨by omega, by omega⟩),
        hs_reg r h1 (by omega)]
  refine RelocProg.runs_seq
    (runs_yatesCopyLoop hL_s_pos hL_s_le hrP hrM hbP hbM hbTp hbTm
      hW_P hW_M hW_Tp hW_Tm hd_PM hd_PTp hd_PTm hd_MTp hd_MTm m_cp
      ((hm_cp_reg (-2) (by omega) (by omega)).trans ho_reg) hm_cp_46
      ((hm_cp_reg rBaseP (by omega) (by omega)).trans hmBaseP)
      ((hm_cp_reg rBaseM (by omega) (by omega)).trans hmBaseM)
      ((hm_cp_reg (-27) (by omega) (by omega)).trans hm27)
      ((hm_cp_reg (-28) (by omega) (by omega)).trans hm28))
    ?_
  intro m_c ⟨hPM_copied, hpres_c⟩
  let advInstrs : List StdInstr :=
    [.const (-50) d_out, .mul (-40) (-40) (-50),
     .const (-50) d_in, .udiv (-41) (-41) (-50)]
  have hadv_sl : ∀ ins ∈ advInstrs, ins.isStraightLine = true := by
    intro ins h
    simp only [advInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  let m_adv := slState advInstrs m_c
  have hm_c_40 : m_c (-40) = BitVec.ofNat W N_α :=
    (hpres_c (-40) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans
      ((hm_cp_pres (-40) (by decide)).trans hm_a_40)
  have hm_c_41 : m_c (-41) = BitVec.ofNat W N_β :=
    (hpres_c (-41) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans
      ((hm_cp_pres (-41) (by decide)).trans hm_a_41)
  have hm_adv_40 : m_adv (-40) = BitVec.ofNat W (d_out ^ (s + 1)) := by
    dsimp only [m_adv, advInstrs, slState, stepStraightLine]
    change m_c (-40) * BitVec.ofNat W d_out = BitVec.ofNat W (d_out ^ (s + 1))
    rw [hm_c_40, ← BitVec.ofNat_mul]
    rfl
  have hm_adv_41 : s + 1 < k → m_adv (-41) = BitVec.ofNat W (d_in ^ (k - 1 - (s + 1))) := by
    intro hs1
    have hN_β_lt_W : N_β < 2 ^ W := by
      have : N_β ≤ D_pow := le_trans (Nat.le_mul_of_pos_left N_β (Nat.pow_pos hd_out)) hαβ_le
      omega
    dsimp only [m_adv, advInstrs, slState, stepStraightLine]
    change BitVec.ofNat W ((m_c (-41)).toNat / (BitVec.ofNat W d_in).toNat) = _
    rw [hm_c_41, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN_β_lt_W,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_in_lt_W]
    congr 1
    have hpow_eq : N_β = d_in ^ (k - 1 - (s + 1)) * d_in := by
      dsimp only [N_β]
      have hsub : k - 1 - s = (k - 1 - (s + 1)) + 1 := by omega
      rw [hsub, pow_succ]
    rw [hpow_eq, Nat.mul_div_cancel _ hd_in]
  have hm_adv_pres : ∀ a : Int, a ∉ ({-40, -41, -50} : Finset Int) → m_adv a = m_c a := by
    intro a ha
    have h40 : a ≠ -40 := fun h => ha (by subst h; decide)
    have h41 : a ≠ -41 := fun h => ha (by subst h; decide)
    have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
    dsimp only [m_adv, advInstrs, slState, stepStraightLine]
    simp only [h40, h41, h50, ↓reduceIte]
  refine RelocProg.runs_sl advInstrs m_c m_adv (runStraightLine_eq_slState _ hadv_sl m_c) ?_
  have hm_adv_30 : m_adv (-30) = BitVec.ofInt W (s : Int) :=
    (hm_adv_pres (-30) (by decide)).trans
      ((hpres_c (-30) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans
        ((hm_cp_pres (-30) (by decide)).trans
          ((hpres_a (-30) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans (hm30_s hs))))
  have hm_adv_2 : m_adv (-2) = BitVec.ofInt W 1 :=
    (hm_adv_pres (-2) (by decide)).trans
      ((hpres_c (-2) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans
        ((hm_cp_reg (-2) (by omega) (by omega)).trans ho_reg))
  have hm_adv_7 : m_adv (-7) = BitVec.ofInt W (k : Int) :=
    (hm_adv_pres (-7) (by decide)).trans
      ((hpres_c (-7) (by decide) (fun _ _ => ⟨by omega, by omega⟩)).trans
        ((hm_cp_reg (-7) (by omega) (by omega)).trans hk_reg))
  refine ⟨hm_adv_30, hm_adv_2, hm_adv_7, Nat.succ_le_of_lt hs, fun _ => by simp,
    by simp [hm_adv_40], fun hs1 => by simp [hm_adv_41 hs1], ?_, ?_⟩
  · let Cur' : ℕ → Fin B → Fin B → ℤ := fun off =>
      if off < L_s then
        fun i j => yatesRun d_out d_in hd_out Φ (s + 1) (fun x => Init x i j) off
      else Cur off
    refine ⟨Cur', ?_, ?_⟩
    · intro off hoff
      have hne36_p : baseP - (off : Int) ≠ -36 := by omega
      have hne30_p : baseP - (off : Int) ≠ -30 := by omega
      have hne36_m : baseM - (off : Int) ≠ -36 := by omega
      have hne30_m : baseM - (off : Int) ≠ -30 := by omega
      simp only [hne36_p, hne30_p, hne36_m, hne30_m, ↓reduceIte]
      rw [hm_adv_pres _ (by intro h; simp at h; omega),
          hm_adv_pres _ (by intro h; simp at h; omega)]
      dsimp [Cur']
      by_cases hlt_L : off < L_s
      · simp only [hlt_L, ↓reduceIte]
        rcases hPM_copied off hlt_L with ⟨h1, h2⟩
        rw [h1, h2, hm_cp_pres _ (by omega), hm_cp_pres _ (by omega)]
        rcases hTp_a off hlt_L with ⟨wp', wm', hwp', hwm', hdp'⟩
        have hpow_n : yatesNorm Φ * ((yatesNorm Φ) ^ s * B₀) = (yatesNorm Φ) ^ (s + 1) * B₀ := by
          rw [pow_succ]; ring
        have hfn_eq : (fun i j => yatesSingleStage d_out d_in hd_out Φ s (fun idx => Cur idx i j) off) =
            (fun i j => yatesRun d_out d_in hd_out Φ (s + 1) (fun x => Init x i j) off) := by
          funext i j
          have hN_α_pos : 0 < N_α := Nat.pow_pos hd_out
          let α := off % N_α
          have hα : α < N_α := Nat.mod_lt off hN_α_pos
          let q := off / N_α
          let ρ : Fin d_out := ⟨q % d_out, Nat.mod_lt q hd_out⟩
          let β := q / d_out
          have hβ : β < N_β := by
            have hq_lt : q < d_out * N_β := by
              rw [Nat.div_lt_iff_lt_mul hN_α_pos]
              have hL : L_s = d_out * N_β * N_α := by dsimp [L_s, N_α]; rw [pow_succ]; ring
              rwa [← hL]
            rwa [Nat.div_lt_iff_lt_mul hd_out, mul_comm _ d_out]
          have hoff_eq : off = α + N_α * (ρ.1 + d_out * β) := by
            have h1 := (Nat.mod_add_div off N_α).symm
            have h2 := (Nat.mod_add_div q d_out).symm
            dsimp [α, q, ρ, β] at h1 h2 ⊢; rw [h2] at h1; exact h1
          rw [hoff_eq, yatesRun,
            yatesSingleStage_apply hd_out Φ s _ β hα ρ,
            yatesSingleStage_apply hd_out Φ s _ β hα ρ]
          refine Finset.sum_congr rfl fun d₀ _ => ?_
          rw [hCurEq _ (hoff_in_bound α hα β hβ d₀)]
        rw [hpow_n, hfn_eq] at hdp'
        exact ⟨wp', wm', hwp', hwm', hdp'⟩
      · simp only [hlt_L, ↓reduceIte]
        rw [hpres_c _ (by intro h; simp only [yatesCopyScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega)
              (fun o2 ho2 => ⟨by omega, hd_PM off hoff o2 (lt_of_lt_of_le ho2 hL_s_le)⟩),
            hm_cp_pres _ (by omega),
            hpres_a _ (by intro h; simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega)
              (fun o2 ho2 => ⟨hd_PTp off hoff o2 ho2, hd_PTm off hoff o2 ho2⟩),
            hpres_c _ (by intro h; simp only [yatesCopyScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega)
              (fun o2 ho2 => ⟨(hd_PM o2 (lt_of_lt_of_le ho2 hL_s_le) off hoff).symm, by omega⟩),
            hm_cp_pres _ (by omega),
            hpres_a _ (by intro h; simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega)
              (fun o2 ho2 => ⟨hd_MTp off hoff o2 ho2, hd_MTm off hoff o2 ho2⟩)]
        rcases hCurP off hoff with ⟨wp, wm, hwp, hwm, hdp⟩
        refine ⟨wp, wm, hwp, hwm, dualPacked_mono ?_ hdp⟩
        have hnorm_pos : 1 ≤ yatesNorm Φ := by unfold yatesNorm; omega
        calc (yatesNorm Φ) ^ s * B₀
            = ((yatesNorm Φ) ^ s * 1) * B₀ := by ring
          _ ≤ ((yatesNorm Φ) ^ s * yatesNorm Φ) * B₀ :=
              Nat.mul_le_mul_right B₀ (Nat.mul_le_mul_left _ hnorm_pos)
          _ = (yatesNorm Φ) ^ (s + 1) * B₀ := by rw [pow_succ]
    · intro addr haddr
      have hL_eq : d_out ^ (s + 1) * d_in ^ (k - (s + 1)) = L_s := by
        dsimp [L_s, N_β]; congr 2; omega
      rw [hL_eq] at haddr
      dsimp [Cur']; simp [haddr]
  · intro a ha hdisj
    have hne36 : a ≠ -36 := fun h => ha (by subst h; decide)
    have hne30 : a ≠ -30 := fun h => ha (by subst h; decide)
    have ha_adv : a ∉ ({-40, -41, -50} : Finset Int) := fun h => ha (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      simp only [yatesRegScratch, Finset.mem_insert, Finset.mem_singleton]; omega)
    have ha_cp : a ∉ yatesCopyScratch := fun h => ha (by
      simp only [yatesCopyScratch, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [yatesRegScratch, Finset.mem_insert, Finset.mem_singleton]; omega)
    have ha_46 : a ≠ -46 := fun h => ha (by subst h; decide)
    have ha_al : a ∉ yatesAlphaScratch := fun h => ha (by
      simp only [yatesAlphaScratch, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [yatesRegScratch, Finset.mem_insert, Finset.mem_singleton]; omega)
    simp only [hne36, hne30, ↓reduceIte]
    rw [hm_adv_pres a ha_adv,
        hpres_c a ha_cp (fun off hoff =>
          ⟨(hdisj off (lt_of_lt_of_le hoff hL_s_le)).1,
           (hdisj off (lt_of_lt_of_le hoff hL_s_le)).2.1⟩),
        hm_cp_pres a ha_46,
        hpres_a a ha_al (fun off hoff => ⟨(hdisj off hoff).2.2.1, (hdisj off hoff).2.2.2⟩)]
    exact hpres_s a ha hdisj

/-- Full verification of the `k`-stage iterative Yates tensor-power butterfly `yatesProg` on
dual-unsigned packed `B × B` block arrays in time `O(k * D_pow)`. -/
theorem runs_yatesProg {W B d_out d_in k D_pow B₀ : ℕ}
    (hd_out : 0 < d_out) (hd_in : 0 < d_in)
    (hD_pow : (max d_out d_in) ^ k ≤ D_pow)
    {pack : (Fin B → Fin B → ℕ) → ℕ}
    (hz_pack : pack (fun _ _ => 0) = 0)
    (hadd : ∀ U V, pack (fun i j => U i j + V i j) = pack U + pack V)
    (hsmul : ∀ c U, pack (fun i j => c * U i j) = c * pack U)
    (Φ : Fin d_out → Fin d_in → ℤ)
    {rBaseP rBaseM rInPow : Int}
    (hrP : -26 ≤ rBaseP ∧ rBaseP ≤ -21)
    (hrM : -26 ≤ rBaseM ∧ rBaseM ≤ -21)
    (hrIn : -20 ≤ rInPow ∧ rInPow ≤ -8)
    {baseP baseM baseTp baseTm : Int}
    (hbP : baseP ≤ -100) (hbM : baseM ≤ -100)
    (hbTp : baseTp ≤ -100) (hbTm : baseTm ≤ -100)
    (hW_k : 2 * (k + 2) ≤ 2 ^ W)
    (hW_d : 2 * (max d_out d_in + 2) ≤ 2 ^ W)
    (hW_P : 2 * ((-baseP).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_M : 2 * ((-baseM).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tp : 2 * ((-baseTp).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hW_Tm : 2 * ((-baseTm).natAbs + D_pow + 2) ≤ 2 ^ W)
    (hd_PM : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseM - (o₂ : Int))
    (hd_PTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_PTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseP - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_MTp : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTp - (o₂ : Int))
    (hd_MTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseM - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    (hd_TpTm : ∀ o₁ < D_pow, ∀ o₂ < D_pow, baseTp - (o₁ : Int) ≠ baseTm - (o₂ : Int))
    {Init : ℕ → Fin B → Fin B → ℤ}
    (m₀ : Int → BitVec W)
    (hz_reg : m₀ (-1) = BitVec.ofInt W 0)
    (ho_reg : m₀ (-2) = BitVec.ofInt W 1)
    (hneg_reg : (m₀ (-3)).toInt < 0)
    (hk_reg : m₀ (-7) = BitVec.ofInt W (k : Int))
    (hIn_reg : m₀ rInPow = BitVec.ofNat W (d_in ^ k))
    (hmBaseP : m₀ rBaseP = BitVec.ofInt W baseP)
    (hmBaseM : m₀ rBaseM = BitVec.ofInt W baseM)
    (hm27 : m₀ (-27) = BitVec.ofInt W baseTp)
    (hm28 : m₀ (-28) = BitVec.ofInt W baseTm)
    (hInit : ∀ off < D_pow,
      ∃ wp wm : ℕ,
        m₀ (baseP - (off : Int)) = BitVec.ofNat W wp ∧
        m₀ (baseM - (off : Int)) = BitVec.ofNat W wm ∧
        DualPacked pack B₀ wp wm (Init off)) :
    let T_cell := (20 * d_in + 12) * d_out
    RelocRunsWithin (yatesProg d_out d_in Φ rBaseP rBaseM rInPow)
      (8 + k * (12 + D_pow * (T_cell + 18))) m₀ fun m' =>
      (∀ addr < d_out ^ k,
        ∃ wp wm : ℕ,
          m' (baseP - (addr : Int)) = BitVec.ofNat W wp ∧
          m' (baseM - (addr : Int)) = BitVec.ofNat W wm ∧
          DualPacked pack ((yatesNorm Φ) ^ k * B₀) wp wm
            (fun i j => yatesRun d_out d_in hd_out Φ k (fun x => Init x i j) addr)) ∧
      ∀ a : Int,
        a ∉ yatesRegScratch →
        (∀ off < D_pow,
          a ≠ baseP - (off : Int) ∧ a ≠ baseM - (off : Int) ∧
          a ≠ baseTp - (off : Int) ∧ a ≠ baseTm - (off : Int)) →
        m' a = m₀ a := by
  intro T_cell
  unfold yatesProg
  have hD_pos : 0 < D_pow :=
    lt_of_lt_of_le (Nat.pow_pos (lt_of_lt_of_le hd_out (le_max_left _ _))) hD_pow
  have hsub_k : (m₀ (-1) - m₀ (-7)).toInt = -((k : ℕ) : Int) := by
    rw [hz_reg, hk_reg, ← bitvec_ofInt_sub, zero_sub]
    apply toInt_ofInt_of_two_mul_le
    rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hnot : ¬ ((m₀ (-1) - m₀ (-7)).toInt < 0) := by rw [hsub_k]; omega
    apply RelocRunsWithin.mono (T₁ := 3 + max 0 0) (by omega) (fun _ h => h)
    refine RelocProg.runs_ifLt_false (-1) (-7) (-36) (-3) _ (RelocProg.sl []) hnot ?_
    refine RelocProg.runs_sl [] _ _ rfl ⟨?_, ?_, ?_⟩
    · simp only [(by decide : (-3 : Int) ≠ -36), ↓reduceIte]; exact hneg_reg
    · intro addr haddr
      have ha0 : addr = 0 := by simpa using haddr
      subst ha0
      have hneP : baseP - ((0 : ℕ) : Int) ≠ -36 := by omega
      have hneM : baseM - ((0 : ℕ) : Int) ≠ -36 := by omega
      simp only [hneP, hneM, ↓reduceIte, pow_zero, one_mul, yatesRun]
      exact hInit 0 hD_pos
    · intro a ha _
      have hne36 : a ≠ -36 := fun h => ha (by subst h; decide)
      simp [hne36]
  · have hlt_k : (m₀ (-1) - m₀ (-7)).toInt < 0 := by rw [hsub_k]; omega
    have hstage_prod_le : ∀ a b : ℕ, a + b ≤ k → d_out ^ a * d_in ^ b ≤ D_pow := by
      intro a b hab
      calc d_out ^ a * d_in ^ b
          ≤ (max d_out d_in) ^ a * (max d_out d_in) ^ b :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) a)
              (Nat.pow_le_pow_left (le_max_right _ _) b)
        _ = (max d_out d_in) ^ (a + b) := (pow_add _ a b).symm
        _ ≤ (max d_out d_in) ^ k :=
            Nat.pow_le_pow_right (lt_of_lt_of_le hd_out (le_max_left _ _)) hab
        _ ≤ D_pow := hD_pow
    let T_stage : ℕ := 9 + D_pow * (T_cell + 18)
    have hT_top : 3 + max (3 + (1 + k * (T_stage + 3))) 0 ≤
        8 + k * (12 + D_pow * (T_cell + 18)) := by
      rw [Nat.max_eq_left (Nat.zero_le _)]; dsimp [T_stage]; nlinarith
    apply RelocRunsWithin.mono hT_top (fun _ h => h)
    refine RelocProg.runs_ifLt_true (-1) (-7) (-36) (-3) _ (RelocProg.sl []) hlt_k ?_
    let m_if : Int → BitVec W := fun x => if x = -36 then m₀ (-1) - m₀ (-7) else m₀ x
    let initInstrs : List StdInstr :=
      [.const (-40) 1, .const (-41) d_in, .udiv (-41) rInPow (-41)]
    have hinit_sl : ∀ ins ∈ initInstrs, ins.isStraightLine = true := by
      intro ins h
      simp only [initInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl
    let m_init := slState initInstrs m_if
    have hd_in_lt_W : d_in < 2 ^ W := by
      have : d_in ≤ max d_out d_in := le_max_right _ _; omega
    have hd_ink_lt_W : d_in ^ k < 2 ^ W := by
      have : d_in ^ k ≤ D_pow := by simpa using hstage_prod_le 0 k (by omega)
      omega
    have hrIn_ne : rInPow ≠ -41 ∧ rInPow ≠ -40 ∧ rInPow ≠ -36 := by omega
    have hm_init_40 : m_init (-40) = BitVec.ofNat W (d_out ^ 0) := by
      dsimp [m_init, initInstrs, slState, stepStraightLine]
    have hm_init_41 : m_init (-41) = BitVec.ofNat W (d_in ^ (k - 1)) := by
      dsimp [m_init, initInstrs, slState, stepStraightLine, m_if]
      simp only [hrIn_ne.1, hrIn_ne.2.1, hrIn_ne.2.2,
        ↓reduceIte, hIn_reg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_ink_lt_W,
        Nat.mod_eq_of_lt hd_in_lt_W]
      congr 1
      have hpow_eq : d_in ^ k = d_in ^ (k - 1) * d_in := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos), pow_succ]
      rw [hpow_eq, Nat.mul_div_cancel _ hd_in]
    have hm_init_pres : ∀ a : Int, a ∉ ({-36, -40, -41} : Finset Int) → m_init a = m₀ a := by
      intro a ha
      have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
      have h40 : a ≠ -40 := fun h => ha (by subst h; decide)
      have h41 : a ≠ -41 := fun h => ha (by subst h; decide)
      dsimp [m_init, initInstrs, slState, stepStraightLine, m_if]
      simp [h36, h40, h41]
    let InvStage := yatesStageInv hd_out k D_pow B₀ pack Φ baseP baseM baseTp baseTm Init m₀
    refine RelocProg.runs_seq
      (Mid := fun m => m = m_init)
      (RelocProg.runs_sl initInstrs m_if m_init
        (runStraightLine_eq_slState _ hinit_sl m_if) rfl)
      ?_
    intro m_i hm_i; subst hm_i
    apply RelocRunsWithin.mono (T₁ := 1 + k * (T_stage + 3)) le_rfl
      (Post₁ := InvStage k)
      (fun m' ⟨_, _, _, _, ⟨Cur, hCurP, hCurEq⟩, hpres_all⟩ => ⟨fun addr haddr => by
        have haddr' : addr < d_out ^ k * d_in ^ (k - k) := by simpa using haddr
        have hD_lt : addr < D_pow :=
          lt_of_lt_of_le haddr (by simpa using hstage_prod_le k 0 (by omega))
        rcases hCurP addr hD_lt with ⟨wp, wm, hwp, hwm, hdp⟩
        rw [hCurEq addr haddr'] at hdp
        exact ⟨wp, wm, hwp, hwm, hdp⟩, hpres_all⟩)
    refine RelocProg.runs_forLoop (-30) (-2) (-7) (-36)
      (yatesStageBodyProg d_out d_in Φ rBaseP rBaseM)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hk_pos (by omega) InvStage
      (runs_yatesStageBody hd_out hd_in hstage_prod_le hz_pack hadd hsmul Φ hrP hrM
        hbP hbM hbTp hbTm hd_in_lt_W hW_P hW_M hW_Tp hW_Tm
        hd_PM hd_PTp hd_PTm hd_MTp hd_MTm hd_TpTm
        m₀ ho_reg hk_reg hmBaseP hmBaseM hm27 hm28)
      m_init ((hm_init_pres (-2) (by decide)).trans ho_reg) ?_
    refine ⟨Nat.zero_le k, fun _ => by simp, by simp [hm_init_40],
      fun _ => by simp [hm_init_41], ⟨Init, ?_, fun _ _ => rfl⟩, ?_⟩
    · intro off hoff
      have hne30_p : baseP - (off : Int) ≠ -30 := by omega
      have hne30_m : baseM - (off : Int) ≠ -30 := by omega
      simp only [hne30_p, hne30_m, ↓reduceIte, pow_zero, one_mul]
      rw [hm_init_pres _ (by intro h; simp at h; omega),
          hm_init_pres _ (by intro h; simp at h; omega)]
      exact hInit off hoff
    · intro a ha _
      have hne30 : a ≠ -30 := fun h => ha (by subst h; decide)
      have ha_i : a ∉ ({-36, -40, -41} : Finset Int) := fun h => ha (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        simp only [yatesRegScratch, Finset.mem_insert, Finset.mem_singleton]; omega)
      simp only [hne30, ↓reduceIte]
      exact hm_init_pres a ha_i

/-! ### Phases 1–3: Runtime parameter discovery (`L`, `B`, `k`), `targetMask`, and 8-array heap setup -/

lemma bitvec_ofNat_shl_eq (W a sh : ℕ) :
    (BitVec.ofNat W a) <<< sh = BitVec.ofNat W (a * 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod (a % 2 ^ W), Nat.mod_mod, ← Nat.mul_mod]

/-- Persistent register invariant across Phases 4–8 (`-1 .. -28`). -/
structure SetupRegs (W n K₀ r₀ scale B k S : ℕ) (m : Int → BitVec W) : Prop where
  rZero : m (-1) = BitVec.ofInt W 0
  rOne : m (-2) = BitVec.ofInt W 1
  rNeg : m (-3) = BitVec.ofInt W (-1)
  rN : m (-4) = BitVec.ofNat W n
  rL : m (-5) = BitVec.ofNat W (Nat.log2 n + 1)
  rB : m (-6) = BitVec.ofNat W B
  rk : m (-7) = BitVec.ofInt W (k : Int)
  rNblk : m (-8) = BitVec.ofNat W (K₀ ^ k)
  rMpow : m (-9) = BitVec.ofNat W ((K₀ * K₀) ^ k)
  rRpow : m (-10) = BitVec.ofNat W (r₀ ^ k)
  rDpow : m (-11) = BitVec.ofNat W ((max (K₀ * K₀) (max r₀ 2)) ^ k)
  rScale : m (-12) = BitVec.ofNat W (scale ^ k)
  rS : m (-13) = BitVec.ofNat W S
  rSlotMask : m (-14) = BitVec.ofNat W (2 ^ S - 1)
  rTargetMask : m (-15) = BitVec.ofNat W (targetMaskNat B B B S)
  rN2 : m (-16) = BitVec.ofNat W (n * n)
  rBaseB : m (-17) = BitVec.ofNat W (1 + n * n)
  rBaseOut : m (-18) = BitVec.ofNat W (1 + 2 * (n * n))
  rTwoB1 : m (-19) = BitVec.ofNat W (2 * B - 1)
  rNB : m (-20) = BitVec.ofNat W (K₀ ^ k * B)
  rHeap : ∀ j : ℕ, j < 8 →
    m (-(21 + (j : Int))) =
      BitVec.ofInt W (-100 - (j : Int) * (((max (K₀ * K₀) (max r₀ 2)) ^ k : ℕ) : Int))

lemma SetupRegs.of_eq {W n K₀ r₀ scale B k S : ℕ} {m₁ m₂ : Int → BitVec W}
    (h : SetupRegs W n K₀ r₀ scale B k S m₁)
    (heq : ∀ a : Int, -28 ≤ a → a ≤ -1 → m₂ a = m₁ a) :
    SetupRegs W n K₀ r₀ scale B k S m₂ where
  rZero := (heq (-1) (by omega) (by omega)).trans h.rZero
  rOne := (heq (-2) (by omega) (by omega)).trans h.rOne
  rNeg := (heq (-3) (by omega) (by omega)).trans h.rNeg
  rN := (heq (-4) (by omega) (by omega)).trans h.rN
  rL := (heq (-5) (by omega) (by omega)).trans h.rL
  rB := (heq (-6) (by omega) (by omega)).trans h.rB
  rk := (heq (-7) (by omega) (by omega)).trans h.rk
  rNblk := (heq (-8) (by omega) (by omega)).trans h.rNblk
  rMpow := (heq (-9) (by omega) (by omega)).trans h.rMpow
  rRpow := (heq (-10) (by omega) (by omega)).trans h.rRpow
  rDpow := (heq (-11) (by omega) (by omega)).trans h.rDpow
  rScale := (heq (-12) (by omega) (by omega)).trans h.rScale
  rS := (heq (-13) (by omega) (by omega)).trans h.rS
  rSlotMask := (heq (-14) (by omega) (by omega)).trans h.rSlotMask
  rTargetMask := (heq (-15) (by omega) (by omega)).trans h.rTargetMask
  rN2 := (heq (-16) (by omega) (by omega)).trans h.rN2
  rBaseB := (heq (-17) (by omega) (by omega)).trans h.rBaseB
  rBaseOut := (heq (-18) (by omega) (by omega)).trans h.rBaseOut
  rTwoB1 := (heq (-19) (by omega) (by omega)).trans h.rTwoB1
  rNB := (heq (-20) (by omega) (by omega)).trans h.rNB
  rHeap := fun j hj => (heq (-(21 + (j : Int))) (by omega) (by omega)).trans (h.rHeap j hj)

/-- Stepwise block-size search `max { b ∈ [1, t] | b ^ (3 * q_γ) ≤ n ^ p_γ }` (defaulting to `1`). -/
def optBlockStep (p_γ q_γ n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if (t + 1) ^ (3 * q_γ) ≤ n ^ p_γ then t + 1 else optBlockStep p_γ q_γ n t

lemma optBlockStep_spec {p_γ q_γ n : ℕ} (hn : 0 < n) :
    ∀ t : ℕ,
      1 ≤ optBlockStep p_γ q_γ n t ∧
      optBlockStep p_γ q_γ n t ≤ max 1 t ∧
      (optBlockStep p_γ q_γ n t) ^ (3 * q_γ) ≤ n ^ p_γ ∧
      ∀ m : ℕ, optBlockStep p_γ q_γ n t < m → m ≤ t → n ^ p_γ < m ^ (3 * q_γ)
  | 0 => ⟨le_rfl, le_rfl, by
      simp only [optBlockStep, one_pow]
      exact Nat.succ_le_of_lt (Nat.pow_pos hn),
      fun m h1 h2 => by omega⟩
  | t + 1 => by
    rcases optBlockStep_spec hn t with ⟨h1, h2, h3, h4⟩
    simp only [optBlockStep]
    split_ifs with hle
    · exact ⟨by omega, by omega, hle, fun m hm1 hm2 => by omega⟩
    · refine ⟨h1, le_trans h2 (by omega), h3, fun m hm1 hm2 => ?_⟩
      rcases Nat.lt_or_eq_of_le hm2 with hlt | rfl
      · exact h4 m hm1 (Nat.le_of_lt_succ hlt)
      · exact Nat.lt_of_not_ge hle

/-- Stepwise Yates depth search `min { j ∈ [0, t] | n ≤ K₀ ^ j * B }` (clamped at `t`). -/
def optDepthStep (K₀ B n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    let k := optDepthStep K₀ B n t
    if K₀ ^ k * B < n then k + 1 else k

lemma optDepthStep_spec (K₀ B n : ℕ) :
    ∀ t : ℕ,
      optDepthStep K₀ B n t ≤ t ∧
      (0 < optDepthStep K₀ B n t → K₀ ^ (optDepthStep K₀ B n t - 1) * B < n) ∧
      (n ≤ K₀ ^ (optDepthStep K₀ B n t) * B ∨ optDepthStep K₀ B n t = t)
  | 0 => ⟨le_rfl, fun h => by simp [optDepthStep] at h, Or.inr rfl⟩
  | t + 1 => by
    rcases optDepthStep_spec K₀ B n t with ⟨h1, h2, h3⟩
    dsimp only [optDepthStep]
    split_ifs with hlt
    · exact ⟨by omega, fun _ => by simpa using hlt,
        Or.inr (by rcases h3 with hge | heq <;> omega)⟩
    · exact ⟨by omega, h2, Or.inl (Nat.le_of_not_lt hlt)⟩

/-- Phase 1: computes `L = Nat.log2 n + 1` into `-5` in `O(n)` steps (`n ≥ 1`). -/
def phase1LogProg : RelocProg :=
  (RelocProg.sl [.const (-5) 1, .const (-40) 2]).seq
    (RelocProg.forLoop (-30) (-2) (-4) (-36)
      (RelocProg.ifLt (-4) (-40) (-36) (-3)
        (RelocProg.sl [])
        (RelocProg.sl [.add (-5) (-5) (-2), .add (-40) (-40) (-40)])))

private lemma runs_phase1LogProg {W n : ℕ} (hn : 0 < n)
    (hW : 2 * (2 * n + 4) ≤ 2 ^ W)
    (m₀ : Int → BitVec W)
    (ho : m₀ (-2) = BitVec.ofInt W 1)
    (hneg : (m₀ (-3)).toInt < 0)
    (hN : m₀ (-4) = BitVec.ofNat W n) :
    RelocRunsWithin phase1LogProg (3 + 8 * n) m₀ fun m' =>
      m' (-5) = BitVec.ofNat W (Nat.log2 n + 1) ∧
      ∀ a : Int, a ∉ ({-5, -30, -36, -40} : Finset Int) → m' a = m₀ a := by
  unfold phase1LogProg
  let L₀ := Nat.log2 n + 1
  have h2_le_n : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hn_lt_2L : n < 2 ^ L₀ := Nat.lt_log2_self
  have hL₀_le_n : L₀ ≤ n := by
    have hlt : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    dsimp [L₀]; omega
  have h2L_le_2n : 2 ^ L₀ ≤ 2 * n := by
    dsimp [L₀]; rw [pow_succ]; omega
  let init : List StdInstr := [.const (-5) 1, .const (-40) 2]
  let m_i := slState init m₀
  let sc : Finset Int := {-5, -30, -36, -40}
  let Inv : ℕ → (Int → BitVec W) → Prop := fun t m =>
    (t < n → m (-30) = BitVec.ofInt W (t : Int)) ∧
    m (-5) = BitVec.ofNat W (min (t + 1) L₀) ∧
    m (-40) = BitVec.ofNat W (2 ^ (min (t + 1) L₀)) ∧
    ∀ a : Int, a ∉ sc → m a = m₀ a
  have hT : 2 + (1 + n * ((3 + max 0 2) + 3)) ≤ 3 + 8 * n := by
    have : max 0 2 = 2 := by decide
    rw [this]; omega
  apply RelocRunsWithin.mono hT (fun _ h => h)
  refine RelocProg.runs_seq (Mid := fun m => m = m_i)
    (RelocProg.runs_sl init m₀ m_i (runStraightLine_eq_slState _ (by decide) m₀) rfl) ?_
  intro m₁ hm₁; subst m₁
  apply RelocRunsWithin.mono le_rfl
    (Post₁ := Inv n)
    (fun m' ⟨_, h5, _, hp⟩ => ⟨by rwa [Nat.min_eq_right (by omega)] at h5, hp⟩)
  refine RelocProg.runs_forLoop (-30) (-2) (-4) (-36) _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hn (by omega) Inv ?_ m_i (by dsimp [m_i, init, slState, stepStraightLine]; exact ho) ?_
  · intro t m ht ⟨hm30, hm5, hm40, hpres⟩
    let l_t := min (t + 1) L₀
    have hl_le : l_t ≤ L₀ := Nat.min_le_right _ _
    obtain ⟨p_t, hp_def, h2lt_le⟩ : ∃ p_t : ℕ, p_t = 2 ^ l_t ∧ p_t ≤ 2 * n :=
      ⟨2 ^ l_t, rfl, le_trans (Nat.pow_le_pow_right (by omega) hl_le) h2L_le_2n⟩
    have hm4 : m (-4) = BitVec.ofInt W (n : Int) := by
      rw [hpres (-4) (by decide), hN, BitVec.ofInt_natCast]
    have hm2 : m (-2) = BitVec.ofInt W 1 := (hpres (-2) (by decide)).trans ho
    have hm3 : (m (-3)).toInt < 0 := by rw [hpres (-3) (by decide)]; exact hneg
    have hm40' : m (-40) = BitVec.ofNat W p_t := by rw [hp_def]; exact hm40
    have hsub : (m (-4) - m (-40)).toInt = (n : Int) - (p_t : Int) := by
      rw [hm4, hm40', ← BitVec.ofInt_natCast W p_t, ← bitvec_ofInt_sub]
      apply toInt_ofInt_of_two_mul_le
      have : ((n : Int) - (p_t : Int)).natAbs ≤ 2 * n := by omega
      omega
    rcases Nat.lt_or_eq_of_le hl_le with hlt_L | heq_L
    · have ht_lt : t + 1 < L₀ := by dsimp [l_t] at hlt_L; omega
      have hl_eq : l_t = t + 1 := Nat.min_eq_left (Nat.le_of_lt ht_lt)
      have hpow_le_n : p_t ≤ n := by
        have hle_log : l_t ≤ Nat.log2 n := by dsimp [L₀] at ht_lt; omega
        rw [hp_def]; exact le_trans (Nat.pow_le_pow_right (by omega) hle_log) h2_le_n
      have hnot : ¬ ((m (-4) - m (-40)).toInt < 0) := by rw [hsub]; omega
      refine RelocProg.runs_ifLt_false (-4) (-40) (-36) (-3) _ _ hnot ?_
      let updI : List StdInstr := [.add (-5) (-5) (-2), .add (-40) (-40) (-40)]
      let m_if : Int → BitVec W := fun x => if x = -36 then m (-4) - m (-40) else m x
      let m_u := slState updI m_if
      refine RelocProg.runs_sl updI m_if m_u (runStraightLine_eq_slState _ (by decide) m_if) ?_
      have hmin_next : min (t + 2) L₀ = l_t + 1 := by rw [hl_eq]; omega
      refine ⟨by dsimp [m_u, updI, slState, stepStraightLine, m_if]; exact hm3,
        by dsimp [m_u, updI, slState, stepStraightLine, m_if]; exact hm30 ht,
        by dsimp [m_u, updI, slState, stepStraightLine, m_if]; exact hm2,
        by dsimp [m_u, updI, slState, stepStraightLine, m_if]; exact hm4,
        fun _ => by simp, ?_, ?_, ?_⟩
      · simp only [(by decide : (-5 : Int) ≠ -36), (by decide : (-5 : Int) ≠ -30), ↓reduceIte]
        dsimp [m_u, updI, slState, stepStraightLine, m_if]
        change m (-5) + m (-2) = BitVec.ofNat W (min (t + 2) L₀)
        rw [hm5, hm2, show BitVec.ofInt W 1 = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add,
          hmin_next]
      · simp only [(by decide : (-40 : Int) ≠ -36), (by decide : (-40 : Int) ≠ -30), ↓reduceIte]
        dsimp [m_u, updI, slState, stepStraightLine, m_if]
        change m (-40) + m (-40) = BitVec.ofNat W (2 ^ min (t + 2) L₀)
        rw [hm40', ← BitVec.ofNat_add, hmin_next, pow_succ, hp_def]
        congr 1; omega
      · intro a ha
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
        have h5 : a ≠ -5 := fun h => ha (by subst h; decide)
        have h40 : a ≠ -40 := fun h => ha (by subst h; decide)
        simp only [h36, h30, ↓reduceIte]
        dsimp [m_u, updI, slState, stepStraightLine, m_if]
        simp only [h40, h5, h36, ↓reduceIte]
        exact hpres a ha
    · have hp_eq : p_t = 2 ^ L₀ := by rw [hp_def, heq_L]
      have hlt : (m (-4) - m (-40)).toInt < 0 := by
        rw [hsub, hp_eq]
        have : (n : Int) < ((2 ^ L₀ : ℕ) : Int) := Int.ofNat_lt.mpr hn_lt_2L
        omega
      refine RelocProg.runs_ifLt_true (-4) (-40) (-36) (-3) _ _ hlt ?_
      let m_if : Int → BitVec W := fun x => if x = -36 then m (-4) - m (-40) else m x
      refine RelocProg.runs_sl [] m_if m_if rfl ?_
      have hmin_cur : min (t + 1) L₀ = L₀ := heq_L
      have hmin_next : min (t + 2) L₀ = L₀ := by
        have : L₀ ≤ t + 1 := by omega
        omega
      refine ⟨by dsimp [m_if]; exact hm30 ht,
        by dsimp [m_if]; exact hm2,
        by dsimp [m_if]; exact hm4,
        fun _ => by simp,
        by simp only [(by decide : (-5 : Int) ≠ -36), (by decide : (-5 : Int) ≠ -30),
            ↓reduceIte, m_if, hm5, hmin_cur, hmin_next],
        by simp only [(by decide : (-40 : Int) ≠ -36), (by decide : (-40 : Int) ≠ -30),
            ↓reduceIte, m_if, hm40, hmin_cur, hmin_next],
        fun a ha => ?_⟩
      have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
      have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      simp only [h36, h30, ↓reduceIte, m_if]
      exact hpres a ha
  · have hmin0 : min 1 L₀ = 1 := Nat.min_eq_left (by dsimp [L₀]; omega)
    refine ⟨fun _ => by simp, ?_, ?_, ?_⟩
    · simp only [(by decide : (-5 : Int) ≠ -30), ↓reduceIte, hmin0]
      dsimp [m_i, init, slState, stepStraightLine]
    · simp only [(by decide : (-40 : Int) ≠ -30), ↓reduceIte, hmin0]
      dsimp [m_i, init, slState, stepStraightLine]
    · intro a ha
      have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      have h5 : a ≠ -5 := fun h => ha (by subst h; decide)
      have h40 : a ≠ -40 := fun h => ha (by subst h; decide)
      simp only [h30, ↓reduceIte]
      dsimp [m_i, init, slState, stepStraightLine]
      simp [h40, h5]

/-- Phase 2: computes `B = optBlockStep p_γ q_γ n n` into `-6` in `O(n)` steps (`n ≥ 1`). -/
def phase2BlockSizeProg (p_γ q_γ : ℕ) : RelocProg :=
  (RelocProg.sl (unrollPowInstrs (-41) (-4) (-1) (-2) p_γ ++ [.const (-6) 1])).seq
    (RelocProg.forLoop (-30) (-2) (-4) (-36)
      ((RelocProg.sl ([.add (-42) (-30) (-2)] ++
          unrollPowInstrs (-43) (-42) (-1) (-2) (3 * q_γ))).seq
        (RelocProg.ifLt (-41) (-43) (-36) (-3)
          (RelocProg.sl [])
          (RelocProg.sl [.add (-6) (-42) (-1)]))))

private lemma runs_phase2BlockSizeProg {W n : ℕ} (p_γ q_γ : ℕ) (hn : 0 < n)
    (hW_p : 2 * (n ^ p_γ + 4) ≤ 2 ^ W)
    (hW_q : 2 * (n ^ (3 * q_γ) + 4) ≤ 2 ^ W)
    (hW_n : 2 * (n + 4) ≤ 2 ^ W)
    (m₀ : Int → BitVec W)
    (hz : m₀ (-1) = BitVec.ofInt W 0)
    (ho : m₀ (-2) = BitVec.ofInt W 1)
    (hneg : (m₀ (-3)).toInt < 0)
    (hN : m₀ (-4) = BitVec.ofNat W n) :
    RelocRunsWithin (phase2BlockSizeProg p_γ q_γ)
      (p_γ + 3 + n * (3 * q_γ + 9)) m₀ fun m' =>
      m' (-6) = BitVec.ofNat W (optBlockStep p_γ q_γ n n) ∧
      ∀ a : Int, a ∉ ({-6, -30, -36, -41, -42, -43} : Finset Int) → m' a = m₀ a := by
  unfold phase2BlockSizeProg
  rcases runStraightLine_unrollPowInstrs (-41) (-4) (-1) (-2) (by decide) p_γ n m₀
    hz ho hN with ⟨m_p, hrun_p, hm_p_41, hpres_p⟩
  let m_i : Int → BitVec W := fun x => if x = -6 then BitVec.ofNat W 1 else m_p x
  have hrun_init : runStraightLine (unrollPowInstrs (-41) (-4) (-1) (-2) p_γ ++ [StdInstr.const (-6) 1]) m₀ =
      some m_i := by
    rw [runStraightLine_append, hrun_p]; rfl
  have hlen_init : (unrollPowInstrs (-41) (-4) (-1) (-2) p_γ ++ [StdInstr.const (-6) 1]).length =
      p_γ + 2 := by simp
  let sc : Finset Int := {-6, -30, -36, -41, -42, -43}
  let Inv : ℕ → (Int → BitVec W) → Prop := fun t m =>
    (t < n → m (-30) = BitVec.ofInt W (t : Int)) ∧
    m (-41) = BitVec.ofNat W (n ^ p_γ) ∧
    m (-6) = BitVec.ofNat W (optBlockStep p_γ q_γ n t) ∧
    ∀ a : Int, a ∉ sc → m a = m₀ a
  have hT : (p_γ + 2) + (1 + n * (((3 * q_γ + 2) + (3 + max 0 1)) + 3)) ≤
      p_γ + 3 + n * (3 * q_γ + 9) := by
    have : max 0 1 = 1 := by decide
    rw [this]; nlinarith
  apply RelocRunsWithin.mono hT
    (Post₁ := Inv n) (fun m' ⟨_, _, h6, hp⟩ => ⟨h6, hp⟩)
  rw [← hlen_init]
  refine RelocProg.runs_seq (Mid := fun m => m = m_i)
    (RelocProg.runs_sl _ m₀ m_i hrun_init rfl) ?_
  intro m₁ hm₁; subst m₁
  refine RelocProg.runs_forLoop (-30) (-2) (-4) (-36) _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hn (by omega) Inv ?_ m_i
    (by dsimp [m_i]; exact (hpres_p (-2) (by decide)).trans ho) ?_
  · intro t m ht ⟨hm30, hm41, hm6, hpres⟩
    have hm1 : m (-1) = BitVec.ofInt W 0 := (hpres (-1) (by decide)).trans hz
    have hm2 : m (-2) = BitVec.ofInt W 1 := (hpres (-2) (by decide)).trans ho
    have hm3 : (m (-3)).toInt < 0 := by rw [hpres (-3) (by decide)]; exact hneg
    have hm4 : m (-4) = BitVec.ofInt W (n : Int) := by
      rw [hpres (-4) (by decide), hN, BitVec.ofInt_natCast]
    let m_c : Int → BitVec W := fun x => if x = -42 then m (-30) + m (-2) else m x
    have hm_c_42 : m_c (-42) = BitVec.ofNat W (t + 1) := by
      dsimp [m_c]; simp only [hm30 ht, hm2]
      change BitVec.ofNat W t + BitVec.ofNat W 1 = BitVec.ofNat W (t + 1)
      rw [← BitVec.ofNat_add]
    rcases runStraightLine_unrollPowInstrs (-43) (-42) (-1) (-2) (by decide) (3 * q_γ) (t + 1) m_c
      (by dsimp [m_c]; exact hm1) (by dsimp [m_c]; exact hm2) hm_c_42 with
      ⟨m_q, hrun_q, hm_q_43, hpres_q⟩
    have hrun_b1 : runStraightLine
        ([StdInstr.add (-42) (-30) (-2)] ++ unrollPowInstrs (-43) (-42) (-1) (-2) (3 * q_γ)) m =
        some m_q := by
      rw [runStraightLine_append]; exact hrun_q
    have hlen_b1 : ([StdInstr.add (-42) (-30) (-2)] ++
        unrollPowInstrs (-43) (-42) (-1) (-2) (3 * q_γ)).length = 3 * q_γ + 2 := by
      simp
    rw [← hlen_b1]
    refine RelocProg.runs_seq (Mid := fun x => x = m_q)
      (RelocProg.runs_sl _ m m_q hrun_b1 rfl) ?_
    intro m_q' hmq'; subst m_q'
    have hcand_pow_le : (t + 1) ^ (3 * q_γ) ≤ n ^ (3 * q_γ) :=
      Nat.pow_le_pow_left (by omega) _
    have hm_q_41 : m_q (-41) = BitVec.ofNat W (n ^ p_γ) := by
      rw [hpres_q (-41) (by decide)]; dsimp [m_c]; simp [hm41]
    have hsub : (m_q (-41) - m_q (-43)).toInt =
        ((n ^ p_γ : ℕ) : Int) - (((t + 1) ^ (3 * q_γ) : ℕ) : Int) := by
      rw [hm_q_41, hm_q_43, ← BitVec.ofInt_natCast W (n ^ p_γ),
        ← BitVec.ofInt_natCast W ((t + 1) ^ (3 * q_γ)), ← bitvec_ofInt_sub]
      apply toInt_ofInt_of_two_mul_le
      have : (((n ^ p_γ : ℕ) : Int) - (((t + 1) ^ (3 * q_γ) : ℕ) : Int)).natAbs ≤
          max (n ^ p_γ) (n ^ (3 * q_γ)) := by omega
      rcases max_choice (n ^ p_γ) (n ^ (3 * q_γ)) with hmx | hmx <;> omega
    have hmq_pres : ∀ a : Int, a ≠ -42 → a ≠ -43 → m_q a = m a := fun a h42 h43 => by
      rw [hpres_q a h43]; dsimp [m_c]; simp [h42]
    by_cases hle : (t + 1) ^ (3 * q_γ) ≤ n ^ p_γ
    · have hnot : ¬ ((m_q (-41) - m_q (-43)).toInt < 0) := by rw [hsub]; omega
      refine RelocProg.runs_ifLt_false (-41) (-43) (-36) (-3) _ _ hnot ?_
      let m_if : Int → BitVec W := fun x => if x = -36 then m_q (-41) - m_q (-43) else m_q x
      let m_u : Int → BitVec W := fun x => if x = -6 then m_if (-42) + m_if (-1) else m_if x
      refine RelocProg.runs_sl [StdInstr.add (-6) (-42) (-1)] m_if m_u rfl ?_
      refine ⟨by dsimp [m_u, m_if]; simp [hmq_pres (-3) (by decide) (by decide), hm3],
        by dsimp [m_u, m_if]; simp [hmq_pres (-30) (by decide) (by decide), hm30 ht],
        by dsimp [m_u, m_if]; simp [hmq_pres (-2) (by decide) (by decide), hm2],
        by dsimp [m_u, m_if]; simp [hmq_pres (-4) (by decide) (by decide), hm4],
        fun _ => by simp,
        by simp [m_u, m_if, hm_q_41],
        ?_, ?_⟩
      · simp only [(by decide : (-6 : Int) ≠ -36), (by decide : (-6 : Int) ≠ -30), ↓reduceIte,
          optBlockStep, hle]
        dsimp [m_u, m_if]
        rw [hpres_q (-42) (by decide), hm_c_42,
          hmq_pres (-1) (by decide) (by decide), hm1]
        change BitVec.ofNat W (t + 1) + BitVec.ofNat W 0 = BitVec.ofNat W (t + 1)
        rw [← BitVec.ofNat_add, Nat.add_zero]
      · intro a ha
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
        have h6 : a ≠ -6 := fun h => ha (by subst h; decide)
        have h42 : a ≠ -42 := fun h => ha (by subst h; decide)
        have h43 : a ≠ -43 := fun h => ha (by subst h; decide)
        simp only [h36, h30, ↓reduceIte, m_u, m_if, h6]
        rw [hmq_pres a h42 h43]; exact hpres a ha
    · have hlt : (m_q (-41) - m_q (-43)).toInt < 0 := by rw [hsub]; omega
      refine RelocProg.runs_ifLt_true (-41) (-43) (-36) (-3) _ _ hlt ?_
      let m_if : Int → BitVec W := fun x => if x = -36 then m_q (-41) - m_q (-43) else m_q x
      refine RelocProg.runs_sl [] m_if m_if rfl ?_
      refine ⟨by dsimp [m_if]; simp [hmq_pres (-30) (by decide) (by decide), hm30 ht],
        by dsimp [m_if]; simp [hmq_pres (-2) (by decide) (by decide), hm2],
        by dsimp [m_if]; simp [hmq_pres (-4) (by decide) (by decide), hm4],
        fun _ => by simp,
        by simp [m_if, hm_q_41],
        by simp [m_if, optBlockStep, hle, hmq_pres (-6) (by decide) (by decide), hm6],
        fun a ha => ?_⟩
      have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
      have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      have h42 : a ≠ -42 := fun h => ha (by subst h; decide)
      have h43 : a ≠ -43 := fun h => ha (by subst h; decide)
      simp only [h36, h30, ↓reduceIte, m_if]
      rw [hmq_pres a h42 h43]; exact hpres a ha
  · refine ⟨fun _ => by simp, ?_, ?_, ?_⟩
    · simp only [(by decide : (-41 : Int) ≠ -30), ↓reduceIte]
      dsimp [m_i]; exact hm_p_41
    · simp only [(by decide : (-6 : Int) ≠ -30), ↓reduceIte, optBlockStep]
      dsimp [m_i]
    · intro a ha
      have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      have h6 : a ≠ -6 := fun h => ha (by subst h; decide)
      have h41 : a ≠ -41 := fun h => ha (by subst h; decide)
      simp only [h30, ↓reduceIte, m_i, h6]
      exact hpres_p a h41

/-- Phase 3a: computes Yates depth `k` and `(K₀^k, (K₀*K₀)^k, r₀^k, D₀^k, scale^k, K₀^k * B)`
into `-7 .. -12` and `-20` in `O(L)` steps. -/
def phase3DepthProg (K₀ r₀ scale : ℕ) : RelocProg :=
  let D₀ := max (K₀ * K₀) (max r₀ 2)
  let init : List StdInstr :=
    [.const (-7) 0, .const (-8) 1, .const (-9) 1, .const (-10) 1,
     .const (-11) 1, .const (-12) 1, .add (-20) (-6) (-1)]
  let inc : List StdInstr :=
    [.add (-7) (-7) (-2),
     .const (-50) K₀, .mul (-8) (-8) (-50), .mul (-20) (-20) (-50),
     .const (-50) (K₀ * K₀), .mul (-9) (-9) (-50),
     .const (-50) r₀, .mul (-10) (-10) (-50),
     .const (-50) D₀, .mul (-11) (-11) (-50),
     .const (-50) scale, .mul (-12) (-12) (-50)]
  (RelocProg.sl init).seq
    (RelocProg.forLoop (-30) (-2) (-5) (-36)
      (RelocProg.ifLt (-20) (-4) (-36) (-3) (RelocProg.sl inc) (RelocProg.sl [])))

private lemma runs_phase3DepthProg {W n L B : ℕ} (K₀ r₀ scale : ℕ)
    (hL_pos : 0 < L)
    (hW_L : 2 * (L + 2) ≤ 2 ^ W)
    (hW_NB : 2 * (max n (K₀ * n) + B + 4) ≤ 2 ^ W)
    (m₀ : Int → BitVec W)
    (hz : m₀ (-1) = BitVec.ofInt W 0)
    (ho : m₀ (-2) = BitVec.ofInt W 1)
    (hneg : (m₀ (-3)).toInt < 0)
    (hN : m₀ (-4) = BitVec.ofNat W n)
    (hL : m₀ (-5) = BitVec.ofNat W L)
    (hB : m₀ (-6) = BitVec.ofNat W B) :
    let k := optDepthStep K₀ B n L
    let D₀ := max (K₀ * K₀) (max r₀ 2)
    RelocRunsWithin (phase3DepthProg K₀ r₀ scale) (8 + 18 * L) m₀ fun m' =>
      m' (-7) = BitVec.ofInt W (k : Int) ∧
      m' (-8) = BitVec.ofNat W (K₀ ^ k) ∧
      m' (-9) = BitVec.ofNat W ((K₀ * K₀) ^ k) ∧
      m' (-10) = BitVec.ofNat W (r₀ ^ k) ∧
      m' (-11) = BitVec.ofNat W (D₀ ^ k) ∧
      m' (-12) = BitVec.ofNat W (scale ^ k) ∧
      m' (-20) = BitVec.ofNat W (K₀ ^ k * B) ∧
      ∀ a : Int, a ∉ ({-7, -8, -9, -10, -11, -12, -20, -30, -36, -50} : Finset Int) →
        m' a = m₀ a := by
  intro k D₀
  unfold phase3DepthProg
  let init : List StdInstr :=
    [.const (-7) 0, .const (-8) 1, .const (-9) 1, .const (-10) 1,
     .const (-11) 1, .const (-12) 1, .add (-20) (-6) (-1)]
  let inc : List StdInstr :=
    [.add (-7) (-7) (-2),
     .const (-50) K₀, .mul (-8) (-8) (-50), .mul (-20) (-20) (-50),
     .const (-50) (K₀ * K₀), .mul (-9) (-9) (-50),
     .const (-50) r₀, .mul (-10) (-10) (-50),
     .const (-50) D₀, .mul (-11) (-11) (-50),
     .const (-50) scale, .mul (-12) (-12) (-50)]
  let m_i := slState init m₀
  let sc : Finset Int := {-7, -8, -9, -10, -11, -12, -20, -30, -36, -50}
  let Inv : ℕ → (Int → BitVec W) → Prop := fun t m =>
    (t < L → m (-30) = BitVec.ofInt W (t : Int)) ∧
    m (-7) = BitVec.ofInt W ((optDepthStep K₀ B n t : ℕ) : Int) ∧
    m (-8) = BitVec.ofNat W (K₀ ^ optDepthStep K₀ B n t) ∧
    m (-9) = BitVec.ofNat W ((K₀ * K₀) ^ optDepthStep K₀ B n t) ∧
    m (-10) = BitVec.ofNat W (r₀ ^ optDepthStep K₀ B n t) ∧
    m (-11) = BitVec.ofNat W (D₀ ^ optDepthStep K₀ B n t) ∧
    m (-12) = BitVec.ofNat W (scale ^ optDepthStep K₀ B n t) ∧
    m (-20) = BitVec.ofNat W (K₀ ^ optDepthStep K₀ B n t * B) ∧
    ∀ a : Int, a ∉ sc → m a = m₀ a
  have hT : 7 + (1 + L * ((3 + max 12 0) + 3)) ≤ 8 + 18 * L := by
    have : max 12 0 = 12 := by decide
    rw [this]; omega
  apply RelocRunsWithin.mono hT
    (Post₁ := Inv L) (fun m' h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)
  refine RelocProg.runs_seq (Mid := fun m => m = m_i)
    (RelocProg.runs_sl init m₀ m_i (runStraightLine_eq_slState _ (by decide) m₀) rfl) ?_
  intro m₁ hm₁; subst m₁
  refine RelocProg.runs_forLoop (-30) (-2) (-5) (-36) _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hL_pos (by omega) Inv ?_ m_i
    (by dsimp [m_i, init, slState, stepStraightLine]; exact ho) ?_
  · intro t m ht ⟨hm30, hm7, hm8, hm9, hm10, hm11, hm12, hm20, hpres⟩
    let kt := optDepthStep K₀ B n t
    have hNB_bound : K₀ ^ kt * B ≤ max n (K₀ * n) + B := by
      rcases Nat.eq_zero_or_pos kt with h0 | hpos
      · rw [h0, pow_zero, one_mul]; omega
      · have hprev := (optDepthStep_spec K₀ B n t).2.1 hpos
        have hpow : K₀ ^ kt * B = K₀ * (K₀ ^ (kt - 1) * B) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hpos), pow_succ']
          ring
        have hlt : K₀ ^ kt * B ≤ K₀ * n := by rw [hpow]; exact Nat.mul_le_mul_left K₀ (le_of_lt hprev)
        have : K₀ * n ≤ max n (K₀ * n) := le_max_right _ _
        omega
    have hm2 : m (-2) = BitVec.ofInt W 1 := (hpres (-2) (by decide)).trans ho
    have hm3 : (m (-3)).toInt < 0 := by rw [hpres (-3) (by decide)]; exact hneg
    have hm4 : m (-4) = BitVec.ofNat W n := (hpres (-4) (by decide)).trans hN
    have hm5 : m (-5) = BitVec.ofInt W (L : Int) := by
      rw [hpres (-5) (by decide), hL, BitVec.ofInt_natCast]
    have hsub : (m (-20) - m (-4)).toInt = ((K₀ ^ kt * B : ℕ) : Int) - (n : Int) := by
      rw [hm20, hm4, ← BitVec.ofInt_natCast W (K₀ ^ kt * B),
        ← BitVec.ofInt_natCast W n, ← bitvec_ofInt_sub]
      apply toInt_ofInt_of_two_mul_le
      have hn_le : n ≤ max n (K₀ * n) := le_max_left _ _
      have : (((K₀ ^ kt * B : ℕ) : Int) - (n : Int)).natAbs ≤ max n (K₀ * n) + B := by omega
      omega
    by_cases hlt_n : K₀ ^ kt * B < n
    · have hlt : (m (-20) - m (-4)).toInt < 0 := by rw [hsub]; omega
      refine RelocProg.runs_ifLt_true (-20) (-4) (-36) (-3) _ _ hlt ?_
      let m_if : Int → BitVec W := fun x => if x = -36 then m (-20) - m (-4) else m x
      let m_u := slState inc m_if
      have hinc_sl : ∀ ins ∈ inc, ins.isStraightLine = true := by
        intro ins h
        simp only [inc, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      refine RelocProg.runs_sl inc m_if m_u (runStraightLine_eq_slState _ hinc_sl m_if) ?_
      have hkt_next : optDepthStep K₀ B n (t + 1) = kt + 1 := by
        change (if K₀ ^ kt * B < n then kt + 1 else kt) = kt + 1
        simp only [hlt_n, ↓reduceIte]
      have hm_u_pres : ∀ a : Int, a ∉ ({-7, -8, -9, -10, -11, -12, -20, -36, -50} : Finset Int) →
          m_u a = m a := by
        intro a ha
        have h7 : a ≠ -7 := fun h => ha (by subst h; decide)
        have h8 : a ≠ -8 := fun h => ha (by subst h; decide)
        have h9 : a ≠ -9 := fun h => ha (by subst h; decide)
        have h10 : a ≠ -10 := fun h => ha (by subst h; decide)
        have h11 : a ≠ -11 := fun h => ha (by subst h; decide)
        have h12 : a ≠ -12 := fun h => ha (by subst h; decide)
        have h20 : a ≠ -20 := fun h => ha (by subst h; decide)
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
        dsimp only [m_u, inc, slState, stepStraightLine, m_if]
        simp only [h12, h50, h11, h10, h9, h20, h8, h7, h36, ↓reduceIte]
      refine ⟨(hm_u_pres (-30) (by decide)).trans (hm30 ht),
        (hm_u_pres (-2) (by decide)).trans hm2,
        (hm_u_pres (-5) (by decide)).trans hm5,
        fun _ => by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [(by decide : (-7 : Int) ≠ -36), (by decide : (-7 : Int) ≠ -30), ↓reduceIte, hkt_next]
        dsimp only [m_u, inc, slState, stepStraightLine, m_if]
        change m (-7) + m (-2) = BitVec.ofInt W ((kt + 1 : ℕ) : Int)
        rw [hm7, hm2, ← BitVec.ofInt_add]; push_cast; rfl
      · simp only [(by decide : (-8 : Int) ≠ -36), (by decide : (-8 : Int) ≠ -30), ↓reduceIte, hkt_next]
        dsimp only [m_u, inc, slState, stepStraightLine, m_if]
        change m (-8) * BitVec.ofNat W K₀ = BitVec.ofNat W (K₀ ^ (kt + 1))
        rw [hm8, ← BitVec.ofNat_mul, pow_succ]
      · simp only [(by decide : (-9 : Int) ≠ -36), (by decide : (-9 : Int) ≠ -30), ↓reduceIte, hkt_next]
        dsimp only [m_u, inc, slState, stepStraightLine, m_if]
        change m (-9) * BitVec.ofNat W (K₀ * K₀) = BitVec.ofNat W ((K₀ * K₀) ^ (kt + 1))
        rw [hm9, ← BitVec.ofNat_mul, pow_succ]
      · simp only [(by decide : (-10 : Int) ≠ -36), (by decide : (-10 : Int) ≠ -30), ↓reduceIte, hkt_next]
        dsimp only [m_u, inc, slState, stepStraightLine, m_if]
        change m (-10) * BitVec.ofNat W r₀ = BitVec.ofNat W (r₀ ^ (kt + 1))
        rw [hm10, ← BitVec.ofNat_mul, pow_succ]
      · simp only [(by decide : (-11 : Int) ≠ -36), (by decide : (-11 : Int) ≠ -30), ↓reduceIte, hkt_next]
        dsimp only [m_u, inc, slState, stepStraightLine, m_if]
        change m (-11) * BitVec.ofNat W D₀ = BitVec.ofNat W (D₀ ^ (kt + 1))
        rw [hm11, ← BitVec.ofNat_mul, pow_succ]
      · simp only [(by decide : (-12 : Int) ≠ -36), (by decide : (-12 : Int) ≠ -30), ↓reduceIte, hkt_next]
        dsimp only [m_u, inc, slState, stepStraightLine, m_if]
        change m (-12) * BitVec.ofNat W scale = BitVec.ofNat W (scale ^ (kt + 1))
        rw [hm12, ← BitVec.ofNat_mul, pow_succ]
      · simp only [(by decide : (-20 : Int) ≠ -36), (by decide : (-20 : Int) ≠ -30), ↓reduceIte, hkt_next]
        dsimp only [m_u, inc, slState, stepStraightLine, m_if]
        change m (-20) * BitVec.ofNat W K₀ = BitVec.ofNat W (K₀ ^ (kt + 1) * B)
        rw [hm20, ← BitVec.ofNat_mul, pow_succ]; congr 1; ring
      · intro a ha
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
        have ha' : a ∉ ({-7, -8, -9, -10, -11, -12, -20, -36, -50} : Finset Int) := fun h => ha (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          simp only [sc, Finset.mem_insert, Finset.mem_singleton]; omega)
        simp only [h36, h30, ↓reduceIte]
        rw [hm_u_pres a ha']; exact hpres a ha
    · have hnot : ¬ ((m (-20) - m (-4)).toInt < 0) := by rw [hsub]; omega
      refine RelocProg.runs_ifLt_false (-20) (-4) (-36) (-3) _ _ hnot ?_
      let m_if : Int → BitVec W := fun x => if x = -36 then m (-20) - m (-4) else m x
      refine RelocProg.runs_sl [] m_if m_if rfl ?_
      have hkt_next : optDepthStep K₀ B n (t + 1) = kt := by
        change (if K₀ ^ kt * B < n then kt + 1 else kt) = kt
        simp only [hlt_n, ↓reduceIte]
      refine ⟨by dsimp [m_if]; exact hm3,
        by dsimp [m_if]; exact hm30 ht,
        by dsimp [m_if]; exact hm2,
        by dsimp [m_if]; exact hm5,
        fun _ => by simp,
        by simp only [(by decide : (-7 : Int) ≠ -36), (by decide : (-7 : Int) ≠ -30),
            ↓reduceIte, hkt_next, m_if]; exact hm7,
        by simp only [(by decide : (-8 : Int) ≠ -36), (by decide : (-8 : Int) ≠ -30),
            ↓reduceIte, hkt_next, m_if]; exact hm8,
        by simp only [(by decide : (-9 : Int) ≠ -36), (by decide : (-9 : Int) ≠ -30),
            ↓reduceIte, hkt_next, m_if]; exact hm9,
        by simp only [(by decide : (-10 : Int) ≠ -36), (by decide : (-10 : Int) ≠ -30),
            ↓reduceIte, hkt_next, m_if]; exact hm10,
        by simp only [(by decide : (-11 : Int) ≠ -36), (by decide : (-11 : Int) ≠ -30),
            ↓reduceIte, hkt_next, m_if]; exact hm11,
        by simp only [(by decide : (-12 : Int) ≠ -36), (by decide : (-12 : Int) ≠ -30),
            ↓reduceIte, hkt_next, m_if]; exact hm12,
        by simp only [(by decide : (-20 : Int) ≠ -36), (by decide : (-20 : Int) ≠ -30),
            ↓reduceIte, hkt_next, m_if]; exact hm20,
        fun a ha => ?_⟩
      have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
      have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      simp only [h36, h30, ↓reduceIte, m_if]; exact hpres a ha
  · refine ⟨fun _ => by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [m_i, init, slState, stepStraightLine, optDepthStep]
    · dsimp [m_i, init, slState, stepStraightLine, optDepthStep]
    · dsimp [m_i, init, slState, stepStraightLine, optDepthStep]
    · dsimp [m_i, init, slState, stepStraightLine, optDepthStep]
    · dsimp [m_i, init, slState, stepStraightLine, optDepthStep]
    · dsimp [m_i, init, slState, stepStraightLine, optDepthStep]
    · simp only [(by decide : (-20 : Int) ≠ -30), ↓reduceIte, optDepthStep, pow_zero, one_mul]
      dsimp [m_i, init, slState, stepStraightLine]
      rw [hB, hz, show BitVec.ofInt W 0 = BitVec.ofNat W 0 from rfl, ← BitVec.ofNat_add, Nat.add_zero]
    · intro a ha
      have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      have h7 : a ≠ -7 := fun h => ha (by subst h; decide)
      have h8 : a ≠ -8 := fun h => ha (by subst h; decide)
      have h9 : a ≠ -9 := fun h => ha (by subst h; decide)
      have h10 : a ≠ -10 := fun h => ha (by subst h; decide)
      have h11 : a ≠ -11 := fun h => ha (by subst h; decide)
      have h12 : a ≠ -12 := fun h => ha (by subst h; decide)
      have h20 : a ≠ -20 := fun h => ha (by subst h; decide)
      simp only [h30, ↓reduceIte]
      dsimp [m_i, init, slState, stepStraightLine]
      simp [h20, h12, h11, h10, h9, h8, h7]

/-- Phase 3b: computes `(S, slotMask, n², baseB, baseOut, 2B - 1, baseUp .. baseTm)`, zeros all
`8 * D_pow` heap words, and constructs `targetMask = targetMaskNat B B B S` in `-15`. -/
def phase3MasksAndHeapProg (c_S : ℕ) : RelocProg :=
  let prep : List StdInstr :=
    [.const (-50) c_S, .mul (-13) (-50) (-5), .const (-50) 4, .add (-13) (-13) (-50),
     .shl (-14) (-2) (-13), .sub (-14) (-14) (-2),
     .const (-15) 0,
     .mul (-16) (-4) (-4),
     .add (-17) (-2) (-16),
     .add (-18) (-17) (-16),
     .add (-19) (-6) (-6), .sub (-19) (-19) (-2),
     .const (-50) 100, .sub (-21) (-1) (-50),
     .sub (-22) (-21) (-11),
     .sub (-23) (-22) (-11),
     .sub (-24) (-23) (-11),
     .sub (-25) (-24) (-11),
     .sub (-26) (-25) (-11),
     .sub (-27) (-26) (-11),
     .sub (-28) (-27) (-11),
     .const (-50) 8, .mul (-40) (-50) (-11),
     .sub (-41) (-6) (-2)]
  let zeroHeap :=
    RelocProg.forLoop (-30) (-2) (-40) (-36)
      (RelocProg.sl
        [.const (-50) 100, .add (-50) (-50) (-30), .sub (-50) (-1) (-50), .store (-50) (-1)])
  let maskStep : List StdInstr :=
    [.mul (-50) (-31) (-6),
     .add (-50) (-50) (-30),
     .mul (-50) (-50) (-19),
     .add (-50) (-50) (-41),
     .mul (-50) (-50) (-13),
     .shl (-51) (-14) (-50),
     .add (-15) (-15) (-51)]
  let maskLoops :=
    RelocProg.forLoop (-30) (-2) (-6) (-36)
      (RelocProg.forLoop (-31) (-2) (-6) (-36) (RelocProg.sl maskStep))
  (RelocProg.sl prep).seq (zeroHeap.seq maskLoops)

private lemma runs_phase3MasksAndHeapProg {W n K₀ r₀ scale B k : ℕ} (c_S : ℕ)
    (hB_pos : 0 < B)
    (hSW : (c_S * (Nat.log2 n + 1) + 4) + 2 ≤ W)
    (hpackW : B * B * (2 * B - 1) * (c_S * (Nat.log2 n + 1) + 4) ≤ W)
    (hBW : 2 * (B + 2) ≤ 2 ^ W)
    (hDW : 2 * (100 + 8 * ((max (K₀ * K₀) (max r₀ 2)) ^ k) + 4) ≤ 2 ^ W)
    (m₀ : Int → BitVec W)
    (hz : m₀ (-1) = BitVec.ofInt W 0)
    (ho : m₀ (-2) = BitVec.ofInt W 1)
    (hneg : m₀ (-3) = BitVec.ofInt W (-1))
    (hN : m₀ (-4) = BitVec.ofNat W n)
    (hL : m₀ (-5) = BitVec.ofNat W (Nat.log2 n + 1))
    (hB : m₀ (-6) = BitVec.ofNat W B)
    (hk : m₀ (-7) = BitVec.ofInt W (k : Int))
    (hNblk : m₀ (-8) = BitVec.ofNat W (K₀ ^ k))
    (hMpow : m₀ (-9) = BitVec.ofNat W ((K₀ * K₀) ^ k))
    (hRpow : m₀ (-10) = BitVec.ofNat W (r₀ ^ k))
    (hDpow : m₀ (-11) = BitVec.ofNat W ((max (K₀ * K₀) (max r₀ 2)) ^ k))
    (hScale : m₀ (-12) = BitVec.ofNat W (scale ^ k))
    (hNB : m₀ (-20) = BitVec.ofNat W (K₀ ^ k * B)) :
    let D_pow := (max (K₀ * K₀) (max r₀ 2)) ^ k
    let S := c_S * (Nat.log2 n + 1) + 4
    RelocRunsWithin (phase3MasksAndHeapProg c_S)
      (26 + 56 * D_pow + B * (4 + 10 * B)) m₀ fun m' =>
      SetupRegs W n K₀ r₀ scale B k S m' ∧
      (∀ idx < 8 * D_pow, m' (-100 - (idx : Int)) = BitVec.ofNat W 0) ∧
      ∀ a : Int, 0 ≤ a → m' a = m₀ a := by
  intro D_pow S
  unfold phase3MasksAndHeapProg
  have hD_pos : 0 < D_pow := Nat.pow_pos (by omega)
  have hS_lt_2W : S < 2 ^ W := lt_trans (by omega : S < W) Nat.lt_two_pow_self
  have h2S_pos : 0 < 2 ^ S := Nat.pow_pos (by omega)
  let prep : List StdInstr :=
    [.const (-50) c_S, .mul (-13) (-50) (-5), .const (-50) 4, .add (-13) (-13) (-50),
     .shl (-14) (-2) (-13), .sub (-14) (-14) (-2),
     .const (-15) 0,
     .mul (-16) (-4) (-4),
     .add (-17) (-2) (-16),
     .add (-18) (-17) (-16),
     .add (-19) (-6) (-6), .sub (-19) (-19) (-2),
     .const (-50) 100, .sub (-21) (-1) (-50),
     .sub (-22) (-21) (-11),
     .sub (-23) (-22) (-11),
     .sub (-24) (-23) (-11),
     .sub (-25) (-24) (-11),
     .sub (-26) (-25) (-11),
     .sub (-27) (-26) (-11),
     .sub (-28) (-27) (-11),
     .const (-50) 8, .mul (-40) (-50) (-11),
     .sub (-41) (-6) (-2)]
  have hprep_sl : ∀ ins ∈ prep, ins.isStraightLine = true := by
    intro ins h
    simp only [prep, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let m_p := slState prep m₀
  have hm_p_13 : m_p (-13) = BitVec.ofNat W S := by
    dsimp only [m_p, prep, slState, stepStraightLine]
    change BitVec.ofNat W c_S * m₀ (-5) + BitVec.ofNat W 4 = BitVec.ofNat W S
    rw [hL, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have hm_p_14 : m_p (-14) = BitVec.ofNat W (2 ^ S - 1) := by
    dsimp only [m_p, prep, slState, stepStraightLine]
    change (m₀ (-2) <<< (BitVec.ofNat W c_S * m₀ (-5) + BitVec.ofNat W 4).toNat) - m₀ (-2) = _
    rw [hL, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ho,
      show BitVec.ofInt W 1 = BitVec.ofNat W 1 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS_lt_2W, bitvec_ofNat_shl_eq, one_mul]
    rw [← BitVec.ofInt_natCast W (2 ^ S), ← BitVec.ofInt_natCast W 1, ← bitvec_ofInt_sub]
    have hsub_nat : ((2 ^ S : ℕ) : Int) - ((1 : ℕ) : Int) = ((2 ^ S - 1 : ℕ) : Int) := by omega
    rw [hsub_nat, BitVec.ofInt_natCast]
  have hm_p_15 : m_p (-15) = BitVec.ofNat W 0 := rfl
  have hm_p_16 : m_p (-16) = BitVec.ofNat W (n * n) := by
    dsimp only [m_p, prep, slState, stepStraightLine]
    change m₀ (-4) * m₀ (-4) = _; rw [hN, ← BitVec.ofNat_mul]
  have hm_p_17 : m_p (-17) = BitVec.ofNat W (1 + n * n) := by
    dsimp only [m_p, prep, slState, stepStraightLine]
    change m₀ (-2) + m₀ (-4) * m₀ (-4) = _
    rw [ho, hN, show BitVec.ofInt W 1 = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have hm_p_18 : m_p (-18) = BitVec.ofNat W (1 + 2 * (n * n)) := by
    dsimp only [m_p, prep, slState, stepStraightLine]
    change (m₀ (-2) + m₀ (-4) * m₀ (-4)) + m₀ (-4) * m₀ (-4) = _
    rw [ho, hN, show BitVec.ofInt W 1 = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; ring
  have hm_p_19 : m_p (-19) = BitVec.ofNat W (2 * B - 1) := by
    dsimp only [m_p, prep, slState, stepStraightLine]
    change (m₀ (-6) + m₀ (-6)) - m₀ (-2) = _
    rw [hB, ho, show BitVec.ofInt W 1 = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofInt_natCast W (B + B), ← BitVec.ofInt_natCast W 1, ← bitvec_ofInt_sub]
    have : ((B + B : ℕ) : Int) - ((1 : ℕ) : Int) = ((2 * B - 1 : ℕ) : Int) := by omega
    rw [this, BitVec.ofInt_natCast]
  have hm_p_40 : m_p (-40) = BitVec.ofNat W (8 * D_pow) := by
    dsimp only [m_p, prep, slState, stepStraightLine]
    change BitVec.ofNat W 8 * m₀ (-11) = _; rw [hDpow, ← BitVec.ofNat_mul]
  have hm_p_41 : m_p (-41) = BitVec.ofNat W (B - 1) := by
    dsimp only [m_p, prep, slState, stepStraightLine]
    change m₀ (-6) - m₀ (-2) = _
    rw [hB, ho, show BitVec.ofInt W 1 = BitVec.ofNat W 1 from rfl,
      ← BitVec.ofInt_natCast W B, ← BitVec.ofInt_natCast W 1, ← bitvec_ofInt_sub]
    have : ((B : ℕ) : Int) - ((1 : ℕ) : Int) = ((B - 1 : ℕ) : Int) := by omega
    rw [this, BitVec.ofInt_natCast]
  have hm_p_heap : ∀ j : ℕ, j < 8 →
      m_p (-(21 + (j : Int))) = BitVec.ofInt W (-100 - (j : Int) * (D_pow : Int)) := by
    have hd : m₀ (-11) = BitVec.ofInt W (D_pow : Int) := by rw [hDpow, BitVec.ofInt_natCast]
    have h100 : BitVec.ofNat W 100 = BitVec.ofInt W 100 := rfl
    have h21 : m_p (-21) = BitVec.ofInt W (-100) := by
      change m₀ (-1) - BitVec.ofNat W 100 = _; rw [hz, h100, ← bitvec_ofInt_sub]; rfl
    have h22 : m_p (-22) = BitVec.ofInt W (-100 - 1 * (D_pow : Int)) := by
      change (m₀ (-1) - BitVec.ofNat W 100) - m₀ (-11) = _
      rw [hz, h100, hd, ← bitvec_ofInt_sub, ← bitvec_ofInt_sub]; exact congrArg _ (by ring)
    have h23 : m_p (-23) = BitVec.ofInt W (-100 - 2 * (D_pow : Int)) := by
      change ((m₀ (-1) - BitVec.ofNat W 100) - m₀ (-11)) - m₀ (-11) = _
      rw [hz, h100, hd]; simp only [← bitvec_ofInt_sub]; exact congrArg _ (by ring)
    have h24 : m_p (-24) = BitVec.ofInt W (-100 - 3 * (D_pow : Int)) := by
      change (((m₀ (-1) - BitVec.ofNat W 100) - m₀ (-11)) - m₀ (-11)) - m₀ (-11) = _
      rw [hz, h100, hd]; simp only [← bitvec_ofInt_sub]; exact congrArg _ (by ring)
    have h25 : m_p (-25) = BitVec.ofInt W (-100 - 4 * (D_pow : Int)) := by
      change ((((m₀ (-1) - BitVec.ofNat W 100) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11) = _
      rw [hz, h100, hd]; simp only [← bitvec_ofInt_sub]; exact congrArg _ (by ring)
    have h26 : m_p (-26) = BitVec.ofInt W (-100 - 5 * (D_pow : Int)) := by
      change (((((m₀ (-1) - BitVec.ofNat W 100) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11) = _
      rw [hz, h100, hd]; simp only [← bitvec_ofInt_sub]; exact congrArg _ (by ring)
    have h27 : m_p (-27) = BitVec.ofInt W (-100 - 6 * (D_pow : Int)) := by
      change ((((((m₀ (-1) - BitVec.ofNat W 100) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11) = _
      rw [hz, h100, hd]; simp only [← bitvec_ofInt_sub]; exact congrArg _ (by ring)
    have h28 : m_p (-28) = BitVec.ofInt W (-100 - 7 * (D_pow : Int)) := by
      change (((((((m₀ (-1) - BitVec.ofNat W 100) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11)) - m₀ (-11) = _
      rw [hz, h100, hd]; simp only [← bitvec_ofInt_sub]; exact congrArg _ (by ring)
    intro j hj
    interval_cases j
    · simpa using h21
    · simpa using h22
    · simpa using h23
    · simpa using h24
    · simpa using h25
    · simpa using h26
    · simpa using h27
    · simpa using h28
  have hm_p_pres : ∀ a : Int,
      a ∉ ({-13, -14, -15, -16, -17, -18, -19, -21, -22, -23, -24, -25, -26, -27, -28,
            -40, -41, -50} : Finset Int) → m_p a = m₀ a := by
    intro a ha
    have hne : ∀ r ∈ ({-13, -14, -15, -16, -17, -18, -19, -21, -22, -23, -24, -25, -26, -27, -28,
        -40, -41, -50} : Finset Int), a ≠ r := fun r hr h => ha (h ▸ hr)
    dsimp only [m_p, prep, slState, stepStraightLine]
    simp only [hne (-41) (by decide), hne (-40) (by decide), hne (-50) (by decide),
      hne (-28) (by decide), hne (-27) (by decide), hne (-26) (by decide), hne (-25) (by decide),
      hne (-24) (by decide), hne (-23) (by decide), hne (-22) (by decide), hne (-21) (by decide),
      hne (-19) (by decide), hne (-18) (by decide), hne (-17) (by decide), hne (-16) (by decide),
      hne (-15) (by decide), hne (-14) (by decide), hne (-13) (by decide), ↓reduceIte]
  have hT_all : 24 + ((1 + (8 * D_pow) * (4 + 3)) + (1 + B * ((1 + B * (7 + 3)) + 3))) ≤
      26 + 56 * D_pow + B * (4 + 10 * B) := by nlinarith
  apply RelocRunsWithin.mono hT_all (fun _ h => h)
  refine RelocProg.runs_seq (Mid := fun m => m = m_p)
    (RelocProg.runs_sl prep m₀ m_p (runStraightLine_eq_slState _ hprep_sl m₀) rfl) ?_
  intro m₁ hm₁; subst hm₁
  let zBody : List StdInstr :=
    [.const (-50) 100, .add (-50) (-50) (-30), .sub (-50) (-1) (-50), .store (-50) (-1)]
  let InvZ : ℕ → (Int → BitVec W) → Prop := fun lim m =>
    (lim < 8 * D_pow → m (-30) = BitVec.ofInt W (lim : Int)) ∧
    (∀ idx < lim, m (-100 - (idx : Int)) = BitVec.ofNat W 0) ∧
    ∀ a : Int, a ∉ ({-30, -36, -50} : Finset Int) →
      (∀ idx < lim, a ≠ -100 - (idx : Int)) → m a = m_p a
  refine RelocProg.runs_seq
    (Mid := fun m =>
      (∀ idx < 8 * D_pow, m (-100 - (idx : Int)) = BitVec.ofNat W 0) ∧
      ∀ a : Int, a ∉ ({-30, -36, -50} : Finset Int) →
        (∀ idx < 8 * D_pow, a ≠ -100 - (idx : Int)) → m a = m_p a)
    ?_ ?_
  · apply RelocRunsWithin.mono le_rfl (Post₁ := InvZ (8 * D_pow)) (fun _ h => ⟨h.2.1, h.2.2⟩)
    refine RelocProg.runs_forLoop (-30) (-2) (-40) (-36) (RelocProg.sl zBody)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega : 0 < 8 * D_pow) (by omega) InvZ ?_ m_p
      ((hm_p_pres (-2) (by decide)).trans ho) ?_
    · intro idx m hidx ⟨hm30, hzero, hpres⟩
      have hm1 : m (-1) = BitVec.ofInt W 0 :=
        (hpres (-1) (by decide) (fun _ _ => by omega)).trans ((hm_p_pres (-1) (by decide)).trans hz)
      have hm2 : m (-2) = BitVec.ofInt W 1 :=
        (hpres (-2) (by decide) (fun _ _ => by omega)).trans ((hm_p_pres (-2) (by decide)).trans ho)
      have hm40 : m (-40) = BitVec.ofInt W ((8 * D_pow : ℕ) : Int) := by
        rw [hpres (-40) (by decide) (fun _ _ => by omega), hm_p_40, BitVec.ofInt_natCast]
      let m_z := slState zBody m
      have haddr : (BitVec.ofInt W 0 - (BitVec.ofNat W 100 + m (-30))).toInt = -100 - (idx : Int) := by
        rw [hm30 hidx, ← BitVec.ofInt_natCast W 100, ← BitVec.ofInt_add, ← bitvec_ofInt_sub]
        have heq : (0 : Int) - (((100 : ℕ) : Int) + (idx : Int)) = -100 - (idx : Int) := by
          push_cast; ring
        rw [heq]
        apply toInt_ofInt_of_two_mul_le
        have : (-100 - (idx : Int)).natAbs = 100 + idx := by omega
        omega
      refine RelocProg.runs_sl zBody m m_z (runStraightLine_eq_slState _ (by decide) m) ?_
      have hm_z_eq : ∀ x : Int,
          m_z x = if x = -100 - (idx : Int) then BitVec.ofNat W 0
                  else if x = -50 then BitVec.ofInt W 0 - (BitVec.ofNat W 100 + m (-30))
                  else m x := by
        intro x
        dsimp only [m_z, zBody, slState, stepStraightLine]
        simp only [(by decide : (-30 : Int) ≠ -50), (by decide : (-1 : Int) ≠ -50),
          ↓reduceIte, hm1]
        rw [haddr]
        by_cases hx1 : x = -100 - (idx : Int)
        · subst hx1; simp only [↓reduceIte]; rfl
        · simp only [hx1, ↓reduceIte]
          by_cases hx2 : x = -50
          · subst hx2; rfl
          · simp [hx2]
      have h30_ne : (-30 : Int) ≠ -100 - (idx : Int) := by omega
      have h2_ne : (-2 : Int) ≠ -100 - (idx : Int) := by omega
      have h40_ne : (-40 : Int) ≠ -100 - (idx : Int) := by omega
      refine ⟨by rw [hm_z_eq (-30)]; simp [h30_ne, hm30 hidx],
        by rw [hm_z_eq (-2)]; simp [h2_ne, hm2],
        by rw [hm_z_eq (-40)]; simp [h40_ne, hm40],
        fun _ => by simp, ?_, ?_⟩
      · intro j hj
        have h36 : -100 - (j : Int) ≠ -36 := by omega
        have h30 : -100 - (j : Int) ≠ -30 := by omega
        have h50 : -100 - (j : Int) ≠ -50 := by omega
        simp only [h36, h30, ↓reduceIte, hm_z_eq, h50]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | h_eq
        · have hne_j : -100 - (j : Int) ≠ -100 - (idx : Int) := by omega
          simp only [hne_j, ↓reduceIte]; exact hzero j hlt
        · rw [h_eq]; simp
      · intro a ha hdisj
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
        have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
        have hcur : a ≠ -100 - (idx : Int) := hdisj idx (Nat.lt_succ_self idx)
        simp only [h36, h30, ↓reduceIte, hm_z_eq, hcur, h50]
        exact hpres a ha (fun j hj => hdisj j (Nat.lt_succ_of_lt hj))
    · refine ⟨fun _ => by simp, fun _ h => by omega, fun a ha _ => ?_⟩
      have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      simp [h30]
  intro m_z ⟨hzero_all, hpres_z⟩
  let maskStep : List StdInstr :=
    [.mul (-50) (-31) (-6), .add (-50) (-50) (-30), .mul (-50) (-50) (-19),
     .add (-50) (-50) (-41), .mul (-50) (-50) (-13), .shl (-51) (-14) (-50),
     .add (-15) (-15) (-51)]
  let termAt (i j : ℕ) : ℕ :=
    (2 ^ S - 1) * (2 ^ S) ^ ((j * B + i) * (2 * B - 1) + (B - 1))
  let scM : Finset Int := {-15, -30, -31, -36, -50, -51}
  have hmz_p : ∀ r : Int, -45 ≤ r → r ≤ -1 → r ∉ ({-30, -36} : Finset Int) → m_z r = m_p r :=
    fun r h1 h2 hr => hpres_z r
      (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h hr; omega)
      (fun _ _ => by omega)
  let InvOuter : ℕ → (Int → BitVec W) → Prop := fun iLim m =>
    (iLim < B → m (-30) = BitVec.ofInt W (iLim : Int)) ∧
    m (-15) = BitVec.ofNat W (∑ i ∈ Finset.range iLim, ∑ j ∈ Finset.range B, termAt i j) ∧
    ∀ a : Int, a ∉ scM → m a = m_z a
  apply RelocRunsWithin.mono le_rfl (Post₁ := InvOuter B)
    (fun m' ⟨_, hm15, hpres_m⟩ => by
      have hm'_p : ∀ r : Int, -28 ≤ r → r ≤ -1 → r ≠ -15 → m' r = m_p r := fun r h1 h2 hr => by
        rw [hpres_m r (by intro h; simp only [scM, Finset.mem_insert, Finset.mem_singleton] at h; omega)]
        exact hmz_p r (by omega) h2 (by intro h; simp at h; omega)
      have hmask_eq : (∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, termAt i j) =
          targetMaskNat B B B S := by
        unfold targetMaskNat targetSlot
        rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range B, termAt i j) B]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Fin.sum_univ_eq_sum_range (fun j => termAt i.1 j) B]
      refine ⟨{
        rZero := (hm'_p (-1) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-1) (by decide)).trans hz)
        rOne := (hm'_p (-2) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-2) (by decide)).trans ho)
        rNeg := (hm'_p (-3) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-3) (by decide)).trans hneg)
        rN := (hm'_p (-4) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-4) (by decide)).trans hN)
        rL := (hm'_p (-5) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-5) (by decide)).trans hL)
        rB := (hm'_p (-6) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-6) (by decide)).trans hB)
        rk := (hm'_p (-7) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-7) (by decide)).trans hk)
        rNblk := (hm'_p (-8) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-8) (by decide)).trans hNblk)
        rMpow := (hm'_p (-9) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-9) (by decide)).trans hMpow)
        rRpow := (hm'_p (-10) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-10) (by decide)).trans hRpow)
        rDpow := (hm'_p (-11) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-11) (by decide)).trans hDpow)
        rScale := (hm'_p (-12) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-12) (by decide)).trans hScale)
        rS := (hm'_p (-13) (by omega) (by omega) (by decide)).trans hm_p_13
        rSlotMask := (hm'_p (-14) (by omega) (by omega) (by decide)).trans hm_p_14
        rTargetMask := by rwa [hmask_eq] at hm15
        rN2 := (hm'_p (-16) (by omega) (by omega) (by decide)).trans hm_p_16
        rBaseB := (hm'_p (-17) (by omega) (by omega) (by decide)).trans hm_p_17
        rBaseOut := (hm'_p (-18) (by omega) (by omega) (by decide)).trans hm_p_18
        rTwoB1 := (hm'_p (-19) (by omega) (by omega) (by decide)).trans hm_p_19
        rNB := (hm'_p (-20) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-20) (by decide)).trans hNB)
        rHeap := fun j hj => (hm'_p (-(21 + (j : Int))) (by omega) (by omega) (by omega)).trans (hm_p_heap j hj)
      }, fun idx hidx => by
        rw [hpres_m _ (by intro h; simp only [scM, Finset.mem_insert, Finset.mem_singleton] at h; omega)]
        exact hzero_all idx hidx,
      fun a ha => by
        rw [hpres_m a (by intro h; simp only [scM, Finset.mem_insert, Finset.mem_singleton] at h; omega),
            hpres_z a (by intro h; simp at h; omega) (fun _ _ => by omega)]
        exact hm_p_pres a (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega)⟩)
  refine RelocProg.runs_forLoop (-30) (-2) (-6) (-36) _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hB_pos (by omega) InvOuter ?_ m_z
    ((hmz_p (-2) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-2) (by decide)).trans ho)) ?_
  · intro i m_o hi ⟨hm30_o, hm15_o, hpres_o⟩
    let baseAcc := ∑ i' ∈ Finset.range i, ∑ j ∈ Finset.range B, termAt i' j
    let scIn : Finset Int := {-15, -31, -36, -50, -51}
    let InvInner : ℕ → (Int → BitVec W) → Prop := fun jLim m =>
      (jLim < B → m (-31) = BitVec.ofInt W (jLim : Int)) ∧
      m (-15) = BitVec.ofNat W (baseAcc + ∑ j ∈ Finset.range jLim, termAt i j) ∧
      ∀ a : Int, a ∉ scIn → m a = m_o a
    have hmo_2 : m_o (-2) = BitVec.ofInt W 1 :=
      (hpres_o (-2) (by decide)).trans
        ((hmz_p (-2) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-2) (by decide)).trans ho))
    have hmo_6 : m_o (-6) = BitVec.ofInt W (B : Int) := by
      rw [hpres_o (-6) (by decide), hmz_p (-6) (by omega) (by omega) (by decide),
        hm_p_pres (-6) (by decide), hB, BitVec.ofInt_natCast]
    apply RelocRunsWithin.mono le_rfl (Post₁ := InvInner B)
      (fun m_e ⟨_, hm15_e, hpres_e⟩ =>
        ⟨(hpres_e (-30) (by decide)).trans (hm30_o hi),
         (hpres_e (-2) (by decide)).trans hmo_2,
         (hpres_e (-6) (by decide)).trans hmo_6,
         fun _ => by simp,
         by simp only [(by decide : (-15 : Int) ≠ -36), (by decide : (-15 : Int) ≠ -30),
              ↓reduceIte, Finset.sum_range_succ]; exact hm15_e,
         fun a ha => by
           have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
           have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
           have ha_in : a ∉ scIn := fun h => ha (by
             simp only [scIn, Finset.mem_insert, Finset.mem_singleton] at h
             simp only [scM, Finset.mem_insert, Finset.mem_singleton]; omega)
           simp only [h36, h30, ↓reduceIte]
           exact (hpres_e a ha_in).trans (hpres_o a ha)⟩)
    refine RelocProg.runs_forLoop (-31) (-2) (-6) (-36) (RelocProg.sl maskStep)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hB_pos (by omega) InvInner ?_ m_o hmo_2 ?_
    · intro j m hj ⟨hm31, hm15, hpres_in⟩
      let m_s := slState maskStep m
      have hm_o_p : ∀ r : Int, -45 ≤ r → r ≤ -1 → r ∉ scM → m r = m_p r := fun r h1 h2 hr => by
        rw [hpres_in r (by intro h; simp only [scIn, Finset.mem_insert, Finset.mem_singleton] at h
                           exact hr (by simp only [scM, Finset.mem_insert, Finset.mem_singleton]; omega)),
            hpres_o r hr]
        exact hmz_p r h1 h2 (by intro h; simp at h; exact hr (by simp only [scM, Finset.mem_insert, Finset.mem_singleton]; omega))
      have hm30 : m (-30) = BitVec.ofNat W i := by
        rw [hpres_in (-30) (by decide), hm30_o hi, BitVec.ofInt_natCast]
      have hm31' : m (-31) = BitVec.ofNat W j := by
        rw [hm31 hj, BitVec.ofInt_natCast]
      have hm6 : m (-6) = BitVec.ofNat W B :=
        (hm_o_p (-6) (by omega) (by omega) (by decide)).trans ((hm_p_pres (-6) (by decide)).trans hB)
      have hm19 : m (-19) = BitVec.ofNat W (2 * B - 1) :=
        (hm_o_p (-19) (by omega) (by omega) (by decide)).trans hm_p_19
      have hm41 : m (-41) = BitVec.ofNat W (B - 1) :=
        (hm_o_p (-41) (by omega) (by omega) (by decide)).trans hm_p_41
      have hm13 : m (-13) = BitVec.ofNat W S :=
        (hm_o_p (-13) (by omega) (by omega) (by decide)).trans hm_p_13
      have hm14 : m (-14) = BitVec.ofNat W (2 ^ S - 1) :=
        (hm_o_p (-14) (by omega) (by omega) (by decide)).trans hm_p_14
      have hslot_lt : ((j * B + i) * (2 * B - 1) + (B - 1)) * S < 2 ^ W := by
        have hts : (j * B + i) * (2 * B - 1) + (B - 1) < B * B * (2 * B - 1) :=
          targetSlot_lt hB_pos (⟨i, hi⟩ : Fin B) (⟨j, hj⟩ : Fin B)
        have hleW : ((j * B + i) * (2 * B - 1) + (B - 1)) * S ≤ W :=
          le_trans (Nat.mul_le_mul_right S (le_of_lt hts)) hpackW
        exact lt_of_le_of_lt hleW Nat.lt_two_pow_self
      refine RelocProg.runs_sl maskStep m m_s (runStraightLine_eq_slState _ (by decide) m) ?_
      have hms_pres : ∀ a : Int, a ∉ ({-15, -50, -51} : Finset Int) → m_s a = m a := by
        intro a ha
        have h15 : a ≠ -15 := fun h => ha (by subst h; decide)
        have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
        have h51 : a ≠ -51 := fun h => ha (by subst h; decide)
        dsimp only [m_s, maskStep, slState, stepStraightLine]
        simp only [h15, h51, h50, ↓reduceIte]
      refine ⟨(hms_pres (-31) (by decide)).trans (hm31 hj),
        (hms_pres (-2) (by decide)).trans ((hpres_in (-2) (by decide)).trans hmo_2),
        (hms_pres (-6) (by decide)).trans ((hpres_in (-6) (by decide)).trans hmo_6),
        fun _ => by simp, ?_, ?_⟩
      · simp only [(by decide : (-15 : Int) ≠ -36), (by decide : (-15 : Int) ≠ -31), ↓reduceIte]
        dsimp only [m_s, maskStep, slState, stepStraightLine]
        change m (-15) + (m (-14) <<< ((((m (-31) * m (-6) + m (-30)) * m (-19) + m (-41)) * m (-13)).toNat)) = _
        rw [hm15, hm14, hm31', hm6, hm30, hm19, hm41, hm13]
        simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt, bitvec_ofNat_shl_eq,
          ← BitVec.ofNat_add, Finset.sum_range_succ, Nat.add_assoc]
        congr 2
        dsimp [termAt]
        rw [mul_comm _ S, pow_mul]
      · intro a ha
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        have h31 : a ≠ -31 := fun h => ha (by subst h; decide)
        have ha_s : a ∉ ({-15, -50, -51} : Finset Int) := fun h => ha (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          simp only [scIn, Finset.mem_insert, Finset.mem_singleton]; omega)
        simp only [h36, h31, ↓reduceIte]
        exact (hms_pres a ha_s).trans (hpres_in a ha)
    · refine ⟨fun _ => by simp, ?_, fun a ha => ?_⟩
      · simp only [(by decide : (-15 : Int) ≠ -31), ↓reduceIte, Finset.sum_range_zero, Nat.add_zero]
        exact hm15_o
      · have h31 : a ≠ -31 := fun h => ha (by subst h; decide)
        simp [h31]
  · refine ⟨fun _ => by simp, ?_, fun a ha => ?_⟩
    · simp only [(by decide : (-15 : Int) ≠ -30), ↓reduceIte, Finset.sum_range_zero]
      exact (hmz_p (-15) (by omega) (by omega) (by decide)).trans hm_p_15
    · have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      simp [h30]

/-- Combined Phases 1–3 setup program (`n ≥ 1`, after prefix sets `-1 = 0`, `-2 = 1`, `-4 = n`). -/
def phase1to3SetupProg (p_γ q_γ K₀ r₀ scale c_S : ℕ) : RelocProg :=
  (RelocProg.sl [StdInstr.sub (-3) (-1) (-2)]).seq
    (phase1LogProg.seq
      ((phase2BlockSizeProg p_γ q_γ).seq
        ((phase3DepthProg K₀ r₀ scale).seq (phase3MasksAndHeapProg c_S))))

theorem runs_phase1to3SetupProg {W n : ℕ} (p_γ q_γ K₀ r₀ scale c_S : ℕ)
    (hn : 0 < n)
    (hW_n : 2 * (max (2 * n) (K₀ * n) + n + 8) ≤ 2 ^ W)
    (hW_p : 2 * (n ^ p_γ + 4) ≤ 2 ^ W)
    (hW_q : 2 * (n ^ (3 * q_γ) + 4) ≤ 2 ^ W)
    (hSW : (c_S * (Nat.log2 n + 1) + 4) + 2 ≤ W)
    (hpackW :
      let B := optBlockStep p_γ q_γ n n
      B * B * (2 * B - 1) * (c_S * (Nat.log2 n + 1) + 4) ≤ W)
    (hDW :
      let B := optBlockStep p_γ q_γ n n
      let k := optDepthStep K₀ B n (Nat.log2 n + 1)
      2 * (100 + 8 * ((max (K₀ * K₀) (max r₀ 2)) ^ k) + 4) ≤ 2 ^ W)
    (m₀ : Int → BitVec W)
    (hz : m₀ (-1) = BitVec.ofInt W 0)
    (ho : m₀ (-2) = BitVec.ofInt W 1)
    (hN : m₀ (-4) = BitVec.ofNat W n) :
    let L := Nat.log2 n + 1
    let B := optBlockStep p_γ q_γ n n
    let k := optDepthStep K₀ B n L
    let D_pow := (max (K₀ * K₀) (max r₀ 2)) ^ k
    let S := c_S * L + 4
    RelocRunsWithin (phase1to3SetupProg p_γ q_γ K₀ r₀ scale c_S)
      (42 + p_γ + n * (3 * q_γ + 17) + 18 * L + 56 * D_pow + B * (4 + 10 * B)) m₀ fun m' =>
      SetupRegs W n K₀ r₀ scale B k S m' ∧
      (∀ idx < 8 * D_pow, m' (-100 - (idx : Int)) = BitVec.ofNat W 0) ∧
      ∀ a : Int, 0 ≤ a → m' a = m₀ a := by
  intro L B k D_pow S
  unfold phase1to3SetupProg
  have hB_spec := optBlockStep_spec (p_γ := p_γ) (q_γ := q_γ) hn n
  have hB_pos : 0 < B := hB_spec.1
  have hB_le_n : B ≤ n := by have := hB_spec.2.1; omega
  have hL_pos : 0 < L := by dsimp [L]; omega
  have hL_le_n : L ≤ n := by
    have : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    have : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    dsimp [L]; omega
  let m₁ : Int → BitVec W := fun x => if x = -3 then m₀ (-1) - m₀ (-2) else m₀ x
  have hm₁_3 : m₁ (-3) = BitVec.ofInt W (-1) := by
    dsimp [m₁]; simp only [hz, ho, ← bitvec_ofInt_sub]; rfl
  have hm₁_neg : (m₁ (-3)).toInt < 0 := by
    rw [hm₁_3, toInt_ofInt_of_two_mul_le (by simp; omega)]; omega
  have hT : 1 + ((3 + 8 * n) + ((p_γ + 3 + n * (3 * q_γ + 9)) +
      ((8 + 18 * L) + (26 + 56 * D_pow + B * (4 + 10 * B))))) ≤
      42 + p_γ + n * (3 * q_γ + 17) + 18 * L + 56 * D_pow + B * (4 + 10 * B) := by nlinarith
  apply RelocRunsWithin.mono hT (fun _ h => h)
  refine RelocProg.runs_seq (Mid := fun m => m = m₁)
    (RelocProg.runs_sl [StdInstr.sub (-3) (-1) (-2)] m₀ m₁ rfl rfl) ?_
  intro m₁' hm₁'; subst m₁'
  refine RelocProg.runs_seq
    (runs_phase1LogProg hn (by have := le_max_left (2 * n) (K₀ * n); omega) m₁
      (by dsimp [m₁]; simp [ho]) hm₁_neg (by dsimp [m₁]; simp [hN])) ?_
  intro m₂ ⟨hm₂_5, hpres₂⟩
  have hm₂_base : ∀ r : Int, r ∉ ({-3, -5, -30, -36, -40} : Finset Int) → m₂ r = m₀ r :=
    fun r hr => by
      rw [hpres₂ r (by intro h; simp at h; exact hr (by simp; omega))]
      dsimp [m₁]; simp [show r ≠ -3 from fun h => hr (by subst h; decide)]
  have hm₂_3 : m₂ (-3) = BitVec.ofInt W (-1) := (hpres₂ (-3) (by decide)).trans hm₁_3
  refine RelocProg.runs_seq
    (runs_phase2BlockSizeProg p_γ q_γ hn hW_p hW_q
      (by have := le_max_left (2 * n) (K₀ * n); omega) m₂
      ((hm₂_base (-1) (by decide)).trans hz)
      ((hm₂_base (-2) (by decide)).trans ho)
      (by rw [hm₂_3]; rw [← hm₁_3]; exact hm₁_neg)
      ((hm₂_base (-4) (by decide)).trans hN)) ?_
  intro m₃ ⟨hm₃_6, hpres₃⟩
  have hm₃_base : ∀ r : Int, r ∉ ({-3, -5, -6, -30, -36, -40, -41, -42, -43} : Finset Int) →
      m₃ r = m₀ r := fun r hr => by
    rw [hpres₃ r (by intro h; simp at h; exact hr (by simp; omega))]
    exact hm₂_base r (by intro h; simp at h; exact hr (by simp; omega))
  have hm₃_3 : m₃ (-3) = BitVec.ofInt W (-1) := (hpres₃ (-3) (by decide)).trans hm₂_3
  have hm₃_5 : m₃ (-5) = BitVec.ofNat W L := (hpres₃ (-5) (by decide)).trans hm₂_5
  refine RelocProg.runs_seq
    (runs_phase3DepthProg K₀ r₀ scale hL_pos
      (by have := le_max_left (2 * n) (K₀ * n); omega)
      (by
        have h1 : n ≤ 2 * n := by omega
        have h2 : max n (K₀ * n) ≤ max (2 * n) (K₀ * n) := max_le_max h1 le_rfl
        omega)
      m₃
      ((hm₃_base (-1) (by decide)).trans hz)
      ((hm₃_base (-2) (by decide)).trans ho)
      (by rw [hm₃_3, ← hm₁_3]; exact hm₁_neg)
      ((hm₃_base (-4) (by decide)).trans hN)
      hm₃_5 hm₃_6) ?_
  intro m₄ ⟨hm₄_7, hm₄_8, hm₄_9, hm₄_10, hm₄_11, hm₄_12, hm₄_20, hpres₄⟩
  have hm₄_3 : m₄ (-3) = BitVec.ofInt W (-1) := (hpres₄ (-3) (by decide)).trans hm₃_3
  have hm₄_5 : m₄ (-5) = BitVec.ofNat W L := (hpres₄ (-5) (by decide)).trans hm₃_5
  have hm₄_6 : m₄ (-6) = BitVec.ofNat W B := (hpres₄ (-6) (by decide)).trans hm₃_6
  have hm₄_1 : m₄ (-1) = BitVec.ofInt W 0 :=
    (hpres₄ (-1) (by decide)).trans ((hm₃_base (-1) (by decide)).trans hz)
  have hm₄_2 : m₄ (-2) = BitVec.ofInt W 1 :=
    (hpres₄ (-2) (by decide)).trans ((hm₃_base (-2) (by decide)).trans ho)
  have hm₄_4 : m₄ (-4) = BitVec.ofNat W n :=
    (hpres₄ (-4) (by decide)).trans ((hm₃_base (-4) (by decide)).trans hN)
  apply RelocRunsWithin.mono le_rfl
    (Post₁ := fun m' =>
      SetupRegs W n K₀ r₀ scale B k S m' ∧
      (∀ idx < 8 * D_pow, m' (-100 - (idx : Int)) = BitVec.ofNat W 0) ∧
      ∀ a : Int, 0 ≤ a → m' a = m₄ a)
    (fun m' ⟨hs, hz_all, hp⟩ => ⟨hs, hz_all, fun a ha => by
      rw [hp a ha,
          hpres₄ a (by intro h; simp at h; omega),
          hm₃_base a (by intro h; simp at h; omega)]⟩)
  exact runs_phase3MasksAndHeapProg c_S hB_pos hSW hpackW
    (by have := le_max_left (2 * n) (K₀ * n); omega) hDW m₄
    hm₄_1 hm₄_2 hm₄_3 hm₄_4 hm₄_5 hm₄_6 hm₄_7 hm₄_8 hm₄_9 hm₄_10 hm₄_11 hm₄_12 hm₄_20

/-! ### Phase 4: Dual-unsigned 3D Kronecker block packing into `(Up, Um)` and `(Vp, Vm)` -/

/-- Zero-padded `(P_blk, Q_blk)` `B × B` block entry of an `n × n` integer matrix `M`. -/
def paddedMatEntry {n : ℕ} (M : Fin n → Fin n → ℤ) (B P_blk Q_blk : ℕ) (r c : Fin B) : ℤ :=
  if h : P_blk * B + r.1 < n ∧ Q_blk * B + c.1 < n then
    M ⟨P_blk * B + r.1, h.1⟩ ⟨Q_blk * B + c.1, h.2⟩
  else 0

/-- Block array indexed by interleaved digit address `off`, zero outside `Fin (K₀^k) × Fin (K₀^k)`. -/
noncomputable def blockGridAt {n : ℕ} (M : Fin n → Fin n → ℤ) (K₀ k B off : ℕ) :
    Fin B → Fin B → ℤ :=
  if h : ∃ p : Fin (K₀ ^ k) × Fin (K₀ ^ k), interleaveDigits K₀ k p.1.1 p.2.1 = off then
    paddedMatEntry M B (Classical.choose h).1.1 (Classical.choose h).2.1
  else fun _ _ => 0

lemma blockGridAt_interleave {n K₀ k B : ℕ} (hK₀ : 0 < K₀) (M : Fin n → Fin n → ℤ)
    {P_blk Q_blk : ℕ} (hP : P_blk < K₀ ^ k) (hQ : Q_blk < K₀ ^ k) :
    blockGridAt M K₀ k B (interleaveDigits K₀ k P_blk Q_blk) =
      paddedMatEntry M B P_blk Q_blk := by
  unfold blockGridAt
  have hex : ∃ p : Fin (K₀ ^ k) × Fin (K₀ ^ k),
      interleaveDigits K₀ k p.1.1 p.2.1 = interleaveDigits K₀ k P_blk Q_blk :=
    ⟨(⟨P_blk, hP⟩, ⟨Q_blk, hQ⟩), rfl⟩
  simp only [hex, ↓reduceDIte]
  have hp := Classical.choose_spec hex
  rcases interleaveDigits_inj hK₀ k (Classical.choose hex).1.2 (Classical.choose hex).2.2
    hP hQ hp with ⟨heq1, heq2⟩
  rw [heq1, heq2]

lemma paddedMatEntry_natAbs_le {n κ : ℕ} {M : Fin n → Fin n → ℤ}
    (hM : ∀ i j, (M i j).natAbs ≤ n ^ κ) (B P_blk Q_blk : ℕ) (r c : Fin B) :
    (paddedMatEntry M B P_blk Q_blk r c).natAbs ≤ n ^ κ := by
  unfold paddedMatEntry
  split_ifs with h
  · exact hM _ _
  · simp

/-- Single `(r, c)` entry step inside Phase 4 (`P_blk` in `-30`, `Q_blk` in `-31`, `r` in `-32`,
`c` in `-33`, `B - 1` in `-38`, accumulators `accUp .. accVm` in `-40 .. -43`). -/
def phase4CellProg : RelocProg :=
  let coord : List StdInstr :=
    [.mul (-44) (-30) (-6), .add (-44) (-44) (-32),
     .mul (-45) (-31) (-6), .add (-45) (-45) (-33)]
  let shL_blk : List StdInstr :=
    [.mul (-46) (-32) (-19), .add (-46) (-46) (-33), .mul (-46) (-46) (-13)]
  let shR_blk : List StdInstr :=
    [.mul (-47) (-33) (-6), .mul (-47) (-47) (-19),
     .sub (-50) (-38) (-32), .add (-47) (-47) (-50), .mul (-47) (-47) (-13)]
  let idx_blk : List StdInstr :=
    [.mul (-48) (-44) (-4), .add (-48) (-48) (-45)]
  let loadA_blk : List StdInstr :=
    [.add (-50) (-2) (-48), .load (-51) (-50)]
  let loadB_blk : List StdInstr :=
    [.add (-50) (-17) (-48), .load (-52) (-50)]
  let splitA :=
    RelocProg.ifLt (-51) (-1) (-36) (-3)
      (RelocProg.sl [.sub (-50) (-1) (-51), .shl (-50) (-50) (-46), .add (-41) (-41) (-50)])
      (RelocProg.sl [.shl (-50) (-51) (-46), .add (-40) (-40) (-50)])
  let splitB :=
    RelocProg.ifLt (-52) (-1) (-36) (-3)
      (RelocProg.sl [.sub (-50) (-1) (-52), .shl (-50) (-50) (-47), .add (-43) (-43) (-50)])
      (RelocProg.sl [.shl (-50) (-52) (-47), .add (-42) (-42) (-50)])
  let inBounds :=
    (RelocProg.sl shL_blk).seq
      ((RelocProg.sl shR_blk).seq
        ((RelocProg.sl idx_blk).seq
          ((RelocProg.sl loadA_blk).seq
            ((RelocProg.sl loadB_blk).seq (splitA.seq splitB)))))
  (RelocProg.sl coord).seq
    (RelocProg.ifLt (-44) (-4) (-36) (-3)
      (RelocProg.ifLt (-45) (-4) (-36) (-3) inBounds (RelocProg.sl []))
      (RelocProg.sl []))

/-- Phase 4: packs all `(P_blk, Q_blk) < K₀^k × K₀^k` blocks of `A` and `B` into dual-unsigned
heap buffers `(Up, Um)` and `(Vp, Vm)`. -/
def phase4PackProg (K₀ : ℕ) : RelocProg :=
  let preInter : List StdInstr := [.add (-48) (-30) (-1), .add (-49) (-31) (-1)]
  let initAcc : List StdInstr :=
    [.add (-37) (-47) (-1), .sub (-38) (-6) (-2),
     .const (-40) 0, .const (-41) 0, .const (-42) 0, .const (-43) 0]
  let rcLoops :=
    RelocProg.forLoop (-32) (-2) (-6) (-36)
      (RelocProg.forLoop (-33) (-2) (-6) (-36) phase4CellProg)
  let storeAll :=
    (RelocProg.sl [.sub (-50) (-21) (-37), .store (-50) (-40)]).seq
      ((RelocProg.sl [.sub (-50) (-22) (-37), .store (-50) (-41)]).seq
        ((RelocProg.sl [.sub (-50) (-23) (-37), .store (-50) (-42)]).seq
          (RelocProg.sl [.sub (-50) (-24) (-37), .store (-50) (-43)])))
  let blockBody :=
    (RelocProg.sl preInter).seq
      ((interleaveProg K₀).seq
        ((RelocProg.sl initAcc).seq (rcLoops.seq storeAll)))
  RelocProg.forLoop (-30) (-2) (-8) (-36)
    (RelocProg.forLoop (-31) (-2) (-8) (-36) blockBody)

private def phase4CellScratch : Finset Int :=
  {-36, -40, -41, -42, -43, -44, -45, -46, -47, -48, -50, -51, -52}

private lemma runs_phase4CellProg {W n K₀ r₀ scale B k S κ : ℕ}
    (hB_pos : 0 < B)
    (hpackW : B * B * (2 * B - 1) * S ≤ W)
    (hW_coord : 2 * (K₀ ^ k * B + B + n + 4) ≤ 2 ^ W)
    (hW_mem : 2 * (1 + 3 * (n * n) + 4) ≤ 2 ^ W)
    (hW_val : 2 * (n ^ κ + 4) ≤ 2 ^ W)
    (A B_mat : Fin n → Fin n → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ n ^ κ)
    (hB : ∀ i j, (B_mat i j).natAbs ≤ n ^ κ)
    {P_blk Q_blk r c accUp accUm accVp accVm : ℕ}
    (hP : P_blk < K₀ ^ k) (hQ : Q_blk < K₀ ^ k) (hr : r < B) (hc : c < B)
    (m₀ : Int → BitVec W)
    (hSetup : SetupRegs W n K₀ r₀ scale B k S m₀)
    (hMemA : ∀ u v : Fin n, m₀ (((1 + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (A u v))
    (hMemB : ∀ u v : Fin n, m₀ (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (B_mat u v))
    (hm30 : m₀ (-30) = BitVec.ofNat W P_blk)
    (hm31 : m₀ (-31) = BitVec.ofNat W Q_blk)
    (hm32 : m₀ (-32) = BitVec.ofNat W r)
    (hm33 : m₀ (-33) = BitVec.ofNat W c)
    (hm38 : m₀ (-38) = BitVec.ofNat W (B - 1))
    (hm40 : m₀ (-40) = BitVec.ofNat W accUp)
    (hm41 : m₀ (-41) = BitVec.ofNat W accUm)
    (hm42 : m₀ (-42) = BitVec.ofNat W accVp)
    (hm43 : m₀ (-43) = BitVec.ofNat W accVm) :
    let aVal := paddedMatEntry A B P_blk Q_blk ⟨r, hr⟩ ⟨c, hc⟩
    let bVal := paddedMatEntry B_mat B P_blk Q_blk ⟨r, hr⟩ ⟨c, hc⟩
    let sL := leftSlot B (⟨r, hr⟩ : Fin B) ⟨c, hc⟩
    let sR := rightSlot B B (⟨r, hr⟩ : Fin B) ⟨c, hc⟩
    RelocRunsWithin phase4CellProg 36 m₀ fun m' =>
      m' (-40) = BitVec.ofNat W (accUp + aVal.toNat * (2 ^ S) ^ sL) ∧
      m' (-41) = BitVec.ofNat W (accUm + (-aVal).toNat * (2 ^ S) ^ sL) ∧
      m' (-42) = BitVec.ofNat W (accVp + bVal.toNat * (2 ^ S) ^ sR) ∧
      m' (-43) = BitVec.ofNat W (accVm + (-bVal).toNat * (2 ^ S) ^ sR) ∧
      ∀ a : Int, a ∉ phase4CellScratch → m' a = m₀ a := by
  intro aVal bVal sL sR
  unfold phase4CellProg
  have hneg_toInt : (BitVec.ofInt W (-1)).toInt < 0 := by
    rw [toInt_ofInt_of_two_mul_le (by simp; omega)]; omega
  let coord : List StdInstr :=
    [.mul (-44) (-30) (-6), .add (-44) (-44) (-32),
     .mul (-45) (-31) (-6), .add (-45) (-45) (-33)]
  let m_c := slState coord m₀
  let row := P_blk * B + r
  let col := Q_blk * B + c
  have hrow_le : row ≤ K₀ ^ k * B + B := by
    have : P_blk ≤ K₀ ^ k := le_of_lt hP; dsimp [row]; nlinarith
  have hcol_le : col ≤ K₀ ^ k * B + B := by
    have : Q_blk ≤ K₀ ^ k := le_of_lt hQ; dsimp [col]; nlinarith
  have hmc_44 : m_c (-44) = BitVec.ofNat W row := by
    dsimp only [m_c, coord, slState, stepStraightLine]
    change m₀ (-30) * m₀ (-6) + m₀ (-32) = _
    rw [hm30, hSetup.rB, hm32, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have hmc_45 : m_c (-45) = BitVec.ofNat W col := by
    dsimp only [m_c, coord, slState, stepStraightLine]
    change m₀ (-31) * m₀ (-6) + m₀ (-33) = _
    rw [hm31, hSetup.rB, hm33, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have hmc_pres : ∀ a : Int, a ≠ -44 → a ≠ -45 → m_c a = m₀ a := fun a h44 h45 => by
    dsimp only [m_c, coord, slState, stepStraightLine]; simp only [h45, h44, ↓reduceIte]
  have hsub_row : (m_c (-44) - m_c (-4)).toInt = (row : Int) - (n : Int) := by
    rw [hmc_44, hmc_pres (-4) (by decide) (by decide), hSetup.rN,
      ← BitVec.ofInt_natCast W row, ← BitVec.ofInt_natCast W n, ← bitvec_ofInt_sub]
    apply toInt_ofInt_of_two_mul_le
    have : ((row : Int) - (n : Int)).natAbs ≤ K₀ ^ k * B + B + n := by omega
    omega
  have hT_top : 4 + (3 + max (3 + max (3 + (5 + (2 + (2 + (2 + ((3 + max 3 2) + (3 + max 3 2))))))) 0) 0) ≤ 36 := by
    decide
  apply RelocRunsWithin.mono hT_top (fun _ h => h)
  refine RelocProg.runs_seq (Mid := fun m => m = m_c)
    (RelocProg.runs_sl coord m₀ m_c (runStraightLine_eq_slState _ (by decide) m₀) rfl) ?_
  intro mc' hmc'; subst mc'
  by_cases hrow : row < n
  · have hlt_r : (m_c (-44) - m_c (-4)).toInt < 0 := by rw [hsub_row]; omega
    refine RelocProg.runs_ifLt_true (-44) (-4) (-36) (-3) _ _ hlt_r ?_
    let m_r : Int → BitVec W := fun x => if x = -36 then m_c (-44) - m_c (-4) else m_c x
    have hmr_pres : ∀ a : Int, a ≠ -36 → a ≠ -44 → a ≠ -45 → m_r a = m₀ a := fun a h36 h44 h45 => by
      dsimp [m_r]; simp only [h36, ↓reduceIte]; exact hmc_pres a h44 h45
    have hsub_col : (m_r (-45) - m_r (-4)).toInt = (col : Int) - (n : Int) := by
      dsimp [m_r]
      rw [hmc_45, hmc_pres (-4) (by decide) (by decide), hSetup.rN,
        ← BitVec.ofInt_natCast W col, ← BitVec.ofInt_natCast W n, ← bitvec_ofInt_sub]
      apply toInt_ofInt_of_two_mul_le
      have : ((col : Int) - (n : Int)).natAbs ≤ K₀ ^ k * B + B + n := by omega
      omega
    by_cases hcol : col < n
    · have hlt_c : (m_r (-45) - m_r (-4)).toInt < 0 := by rw [hsub_col]; omega
      refine RelocProg.runs_ifLt_true (-45) (-4) (-36) (-3) _ _ hlt_c ?_
      let m_rc : Int → BitVec W := fun x => if x = -36 then m_r (-45) - m_r (-4) else m_r x
      have hmrc_pres : ∀ a : Int, a ≠ -36 → a ≠ -44 → a ≠ -45 → m_rc a = m₀ a :=
        fun a h36 h44 h45 => by dsimp [m_rc]; simp only [h36, ↓reduceIte]; exact hmr_pres a h36 h44 h45
      have haVal_eq : aVal = A ⟨row, hrow⟩ ⟨col, hcol⟩ := by
        dsimp [aVal, paddedMatEntry]
        simp only [show P_blk * B + r < n ∧ Q_blk * B + c < n from ⟨hrow, hcol⟩]
        rfl
      have hbVal_eq : bVal = B_mat ⟨row, hrow⟩ ⟨col, hcol⟩ := by
        dsimp [bVal, paddedMatEntry]
        simp only [show P_blk * B + r < n ∧ Q_blk * B + c < n from ⟨hrow, hcol⟩]
        rfl
      -- Execute the 5 tiny straight-line blocks `shL_blk`, `shR_blk`, `idx_blk`, `loadA_blk`, `loadB_blk`
      let shL_blk : List StdInstr :=
        [.mul (-46) (-32) (-19), .add (-46) (-46) (-33), .mul (-46) (-46) (-13)]
      let shR_blk : List StdInstr :=
        [.mul (-47) (-33) (-6), .mul (-47) (-47) (-19),
         .sub (-50) (-38) (-32), .add (-47) (-47) (-50), .mul (-47) (-47) (-13)]
      let idx_blk : List StdInstr :=
        [.mul (-48) (-44) (-4), .add (-48) (-48) (-45)]
      let loadA_blk : List StdInstr :=
        [.add (-50) (-2) (-48), .load (-51) (-50)]
      let loadB_blk : List StdInstr :=
        [.add (-50) (-17) (-48), .load (-52) (-50)]
      let m1 := slState shL_blk m_rc
      let m2 := slState shR_blk m1
      let m3 := slState idx_blk m2
      let m4 := slState loadA_blk m3
      let m5 := slState loadB_blk m4
      have hm1_46 : m1 (-46) = BitVec.ofNat W (sL * S) := by
        dsimp only [m1, shL_blk, slState, stepStraightLine]
        change (m_rc (-32) * m_rc (-19) + m_rc (-33)) * m_rc (-13) = _
        rw [hmrc_pres (-32) (by decide) (by decide) (by decide), hm32,
            hmrc_pres (-19) (by decide) (by decide) (by decide), hSetup.rTwoB1,
            hmrc_pres (-33) (by decide) (by decide) (by decide), hm33,
            hmrc_pres (-13) (by decide) (by decide) (by decide), hSetup.rS]
        simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; rfl
      have hm1_p : ∀ a : Int, a ≠ -46 → m1 a = m_rc a := fun a h => by
        dsimp only [m1, shL_blk, slState, stepStraightLine]; simp only [h, ↓reduceIte]
      have hm2_47 : m2 (-47) = BitVec.ofNat W (sR * S) := by
        dsimp only [m2, shR_blk, slState, stepStraightLine]
        change (m1 (-33) * m1 (-6) * m1 (-19) + (m1 (-38) - m1 (-32))) * m1 (-13) = _
        rw [hm1_p (-33) (by decide), hmrc_pres (-33) (by decide) (by decide) (by decide), hm33,
            hm1_p (-6) (by decide), hmrc_pres (-6) (by decide) (by decide) (by decide), hSetup.rB,
            hm1_p (-19) (by decide), hmrc_pres (-19) (by decide) (by decide) (by decide), hSetup.rTwoB1,
            hm1_p (-38) (by decide), hmrc_pres (-38) (by decide) (by decide) (by decide), hm38,
            hm1_p (-32) (by decide), hmrc_pres (-32) (by decide) (by decide) (by decide), hm32,
            hm1_p (-13) (by decide), hmrc_pres (-13) (by decide) (by decide) (by decide), hSetup.rS]
        have hsub_r : BitVec.ofNat W (B - 1) - BitVec.ofNat W r = BitVec.ofNat W (B - 1 - r) := by
          rw [← BitVec.ofInt_natCast W (B - 1), ← BitVec.ofInt_natCast W r, ← bitvec_ofInt_sub]
          have : ((B - 1 : ℕ) : Int) - (r : Int) = ((B - 1 - r : ℕ) : Int) := by omega
          rw [this, BitVec.ofInt_natCast]
        rw [hsub_r]; simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; rfl
      have hm2_p : ∀ a : Int, a ≠ -47 → a ≠ -50 → m2 a = m1 a := fun a h47 h50 => by
        dsimp only [m2, shR_blk, slState, stepStraightLine]; simp only [h47, h50, ↓reduceIte]
      have hm3_48 : m3 (-48) = BitVec.ofNat W (row * n + col) := by
        dsimp only [m3, idx_blk, slState, stepStraightLine]
        change m2 (-44) * m2 (-4) + m2 (-45) = _
        have h44 : m2 (-44) = BitVec.ofNat W row := by
          rw [hm2_p (-44) (by decide) (by decide), hm1_p (-44) (by decide)]
          dsimp [m_rc, m_r]; exact hmc_44
        have h45 : m2 (-45) = BitVec.ofNat W col := by
          rw [hm2_p (-45) (by decide) (by decide), hm1_p (-45) (by decide)]
          dsimp [m_rc, m_r]; exact hmc_45
        have h4 : m2 (-4) = BitVec.ofNat W n := by
          rw [hm2_p (-4) (by decide) (by decide), hm1_p (-4) (by decide),
            hmrc_pres (-4) (by decide) (by decide) (by decide), hSetup.rN]
        rw [h44, h4, h45, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      have hm3_p : ∀ a : Int, a ≠ -48 → m3 a = m2 a := fun a h => by
        dsimp only [m3, idx_blk, slState, stepStraightLine]; simp only [h, ↓reduceIte]
      have hrc_lt : row * n + col < n * n := by
        have : row + 1 ≤ n := hrow; nlinarith
      have hm4_51 : m4 (-51) = BitVec.ofInt W aVal := by
        dsimp only [m4, loadA_blk, slState, stepStraightLine]
        have h2 : m3 (-2) = BitVec.ofNat W 1 := by
          rw [hm3_p (-2) (by decide), hm2_p (-2) (by decide) (by decide), hm1_p (-2) (by decide),
            hmrc_pres (-2) (by decide) (by decide) (by decide), hSetup.rOne]; rfl
        have haddrA : (m3 (-2) + m3 (-48)).toInt = ((1 + (row * n + col) : ℕ) : Int) := by
          rw [h2, hm3_48, ← BitVec.ofNat_add, ← BitVec.ofInt_natCast]
          exact toInt_ofInt_of_two_mul_le (by rw [Int.natAbs_natCast]; omega)
        change (if (-51 : Int) = -51 then _ else _) = _
        simp only [↓reduceIte, haddrA]
        have hpos_ne : ((1 + (row * n + col) : ℕ) : Int) ≠ -50 := by omega
        simp only [hpos_ne, ↓reduceIte]
        rw [hm3_p _ (by omega), hm2_p _ (by omega) (by omega), hm1_p _ (by omega),
            hmrc_pres _ (by omega) (by omega) (by omega), haVal_eq]
        exact hMemA ⟨row, hrow⟩ ⟨col, hcol⟩
      have hm4_p : ∀ a : Int, a ≠ -50 → a ≠ -51 → m4 a = m3 a := fun a h50 h51 => by
        dsimp only [m4, loadA_blk, slState, stepStraightLine]; simp only [h51, h50, ↓reduceIte]
      have hm5_52 : m5 (-52) = BitVec.ofInt W bVal := by
        dsimp only [m5, loadB_blk, slState, stepStraightLine]
        have h17 : m4 (-17) = BitVec.ofNat W (1 + n * n) := by
          rw [hm4_p (-17) (by decide) (by decide), hm3_p (-17) (by decide),
            hm2_p (-17) (by decide) (by decide), hm1_p (-17) (by decide),
            hmrc_pres (-17) (by decide) (by decide) (by decide), hSetup.rBaseB]
        have h48 : m4 (-48) = BitVec.ofNat W (row * n + col) :=
          (hm4_p (-48) (by decide) (by decide)).trans hm3_48
        have haddrB : (m4 (-17) + m4 (-48)).toInt = ((1 + n * n + (row * n + col) : ℕ) : Int) := by
          rw [h17, h48, ← BitVec.ofNat_add, ← BitVec.ofInt_natCast]
          exact toInt_ofInt_of_two_mul_le (by rw [Int.natAbs_natCast]; omega)
        change (if (-52 : Int) = -52 then _ else _) = _
        simp only [↓reduceIte, haddrB]
        have hpos_ne : ((1 + n * n + (row * n + col) : ℕ) : Int) ≠ -50 := by omega
        simp only [hpos_ne, ↓reduceIte]
        rw [hm4_p _ (by omega) (by omega), hm3_p _ (by omega), hm2_p _ (by omega) (by omega),
            hm1_p _ (by omega), hmrc_pres _ (by omega) (by omega) (by omega), hbVal_eq]
        exact hMemB ⟨row, hrow⟩ ⟨col, hcol⟩
      have hm5_p : ∀ a : Int, a ≠ -50 → a ≠ -52 → m5 a = m4 a := fun a h50 h52 => by
        dsimp only [m5, loadB_blk, slState, stepStraightLine]; simp only [h52, h50, ↓reduceIte]
      have hm5_base : ∀ a : Int, a ∉ ({-36, -44, -45, -46, -47, -48, -50, -51, -52} : Finset Int) →
          m5 a = m₀ a := fun a ha => by
        have hne : ∀ r ∈ ({-36, -44, -45, -46, -47, -48, -50, -51, -52} : Finset Int), a ≠ r :=
          fun r hr h => ha (h ▸ hr)
        rw [hm5_p a (hne (-50) (by decide)) (hne (-52) (by decide)),
            hm4_p a (hne (-50) (by decide)) (hne (-51) (by decide)),
            hm3_p a (hne (-48) (by decide)),
            hm2_p a (hne (-47) (by decide)) (hne (-50) (by decide)),
            hm1_p a (hne (-46) (by decide)),
            hmrc_pres a (hne (-36) (by decide)) (hne (-44) (by decide)) (hne (-45) (by decide))]
      refine RelocProg.runs_seq (Mid := fun x => x = m1)
        (RelocProg.runs_sl shL_blk m_rc m1 (runStraightLine_eq_slState _ (by decide) m_rc) rfl) ?_
      intro x1 hx1; subst x1
      refine RelocProg.runs_seq (Mid := fun x => x = m2)
        (RelocProg.runs_sl shR_blk m1 m2 (runStraightLine_eq_slState _ (by decide) m1) rfl) ?_
      intro x2 hx2; subst x2
      refine RelocProg.runs_seq (Mid := fun x => x = m3)
        (RelocProg.runs_sl idx_blk m2 m3 (runStraightLine_eq_slState _ (by decide) m2) rfl) ?_
      intro x3 hx3; subst x3
      refine RelocProg.runs_seq (Mid := fun x => x = m4)
        (RelocProg.runs_sl loadA_blk m3 m4 (runStraightLine_eq_slState _ (by decide) m3) rfl) ?_
      intro x4 hx4; subst x4
      refine RelocProg.runs_seq (Mid := fun x => x = m5)
        (RelocProg.runs_sl loadB_blk m4 m5 (runStraightLine_eq_slState _ (by decide) m4) rfl) ?_
      intro x5 hx5; subst x5
      have hsL_lt : sL * S < 2 ^ W := by
        have h1 : sL < B * B * (2 * B - 1) := by
          have := leftSlot_add_rightSlot_lt (B₃ := B) (⟨r, hr⟩ : Fin B) ⟨c, hc⟩ ⟨c, hc⟩ ⟨0, hB_pos⟩
          dsimp [sL]; omega
        exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right S (le_of_lt h1)) hpackW) Nat.lt_two_pow_self
      have hsR_lt : sR * S < 2 ^ W := by
        have h1 : sR < B * B * (2 * B - 1) := by
          have := leftSlot_add_rightSlot_lt (B₁ := B) ⟨0, hB_pos⟩ ⟨0, hB_pos⟩ (⟨r, hr⟩ : Fin B) ⟨c, hc⟩
          dsimp [sR]; omega
        exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right S (le_of_lt h1)) hpackW) Nat.lt_two_pow_self
      have hm5_46 : m5 (-46) = BitVec.ofNat W (sL * S) := by
        rw [hm5_p (-46) (by decide) (by decide), hm4_p (-46) (by decide) (by decide),
            hm3_p (-46) (by decide), hm2_p (-46) (by decide) (by decide)]; exact hm1_46
      have hm5_47 : m5 (-47) = BitVec.ofNat W (sR * S) := by
        rw [hm5_p (-47) (by decide) (by decide), hm4_p (-47) (by decide) (by decide),
            hm3_p (-47) (by decide)]; exact hm2_47
      have hm5_51 : m5 (-51) = BitVec.ofInt W aVal :=
        (hm5_p (-51) (by decide) (by decide)).trans hm4_51
      have ha_abs : aVal.natAbs ≤ n ^ κ := paddedMatEntry_natAbs_le hA B P_blk Q_blk _ _
      have hb_abs : bVal.natAbs ≤ n ^ κ := paddedMatEntry_natAbs_le hB B P_blk Q_blk _ _
      -- `splitA`
      refine RelocProg.runs_seq
        (Mid := fun mA =>
          mA (-40) = BitVec.ofNat W (accUp + aVal.toNat * (2 ^ S) ^ sL) ∧
          mA (-41) = BitVec.ofNat W (accUm + (-aVal).toNat * (2 ^ S) ^ sL) ∧
          ∀ a : Int, a ∉ ({-36, -40, -41, -50} : Finset Int) → mA a = m5 a)
        ?_ ?_
      · have hsubA : (m5 (-51) - m5 (-1)).toInt = aVal := by
          rw [hm5_51, hm5_base (-1) (by decide), hSetup.rZero, ← bitvec_ofInt_sub, sub_zero]
          exact toInt_ofInt_of_two_mul_le (by omega)
        by_cases ha_neg : aVal < 0
        · have hltA : (m5 (-51) - m5 (-1)).toInt < 0 := by rw [hsubA]; exact ha_neg
          refine RelocProg.runs_ifLt_true (-51) (-1) (-36) (-3) _ _ hltA ?_
          let m_if : Int → BitVec W := fun x => if x = -36 then m5 (-51) - m5 (-1) else m5 x
          let br : List StdInstr :=
            [.sub (-50) (-1) (-51), .shl (-50) (-50) (-46), .add (-41) (-41) (-50)]
          let mA := slState br m_if
          refine RelocProg.runs_sl br m_if mA (runStraightLine_eq_slState _ (by decide) m_if) ?_
          have hap0 : aVal.toNat = 0 := by omega
          have ham_cast : ((-aVal).toNat : Int) = -aVal := by omega
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [mA, br, slState, stepStraightLine, m_if]
            simp only [(by decide : (-40 : Int) ≠ -41), (by decide : (-40 : Int) ≠ -50),
              (by decide : (-40 : Int) ≠ -36), ↓reduceIte, hap0, zero_mul, add_zero]
            exact (hm5_base (-40) (by decide)).trans hm40
          · dsimp only [mA, br, slState, stepStraightLine, m_if]
            change m5 (-41) + ((m5 (-1) - m5 (-51)) <<< (m5 (-46)).toNat) = _
            have hneg_bv : m5 (-1) - m5 (-51) = BitVec.ofNat W (-aVal).toNat := by
              rw [hm5_base (-1) (by decide), hSetup.rZero, hm5_51, ← bitvec_ofInt_sub, zero_sub]
              exact (congrArg (BitVec.ofInt W) ham_cast.symm).trans (BitVec.ofInt_natCast W _)
            rw [hm5_base (-41) (by decide), hm41, hneg_bv, hm5_46,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsL_lt, bitvec_ofNat_shl_eq,
              ← BitVec.ofNat_add, mul_comm sL S, pow_mul]
          · intro a ha
            have h41 : a ≠ -41 := fun h => ha (by subst h; decide)
            have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
            have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
            dsimp only [mA, br, slState, stepStraightLine, m_if]
            simp only [h41, h50, h36, ↓reduceIte]
        · have hnotA : ¬ ((m5 (-51) - m5 (-1)).toInt < 0) := by rw [hsubA]; exact ha_neg
          refine RelocProg.runs_ifLt_false (-51) (-1) (-36) (-3) _ _ hnotA ?_
          let m_if : Int → BitVec W := fun x => if x = -36 then m5 (-51) - m5 (-1) else m5 x
          let br : List StdInstr := [.shl (-50) (-51) (-46), .add (-40) (-40) (-50)]
          let mA := slState br m_if
          refine RelocProg.runs_sl br m_if mA (runStraightLine_eq_slState _ (by decide) m_if) ?_
          have ham0 : (-aVal).toNat = 0 := by omega
          have hap_cast : (aVal.toNat : Int) = aVal := by omega
          refine ⟨by dsimp [mA, br, slState, stepStraightLine, m_if]
                     rw [hm5_base (-3) (by decide), hSetup.rNeg]; exact hneg_toInt,
            ?_, ?_, ?_⟩
          · dsimp only [mA, br, slState, stepStraightLine, m_if]
            change m5 (-40) + (m5 (-51) <<< (m5 (-46)).toNat) = _
            have hpos_bv : m5 (-51) = BitVec.ofNat W aVal.toNat := by
              rw [hm5_51]
              exact (congrArg (BitVec.ofInt W) hap_cast.symm).trans (BitVec.ofInt_natCast W _)
            rw [hm5_base (-40) (by decide), hm40, hpos_bv,
              hm5_46, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsL_lt, bitvec_ofNat_shl_eq,
              ← BitVec.ofNat_add, mul_comm sL S, pow_mul]
          · dsimp only [mA, br, slState, stepStraightLine, m_if]
            simp only [(by decide : (-41 : Int) ≠ -40), (by decide : (-41 : Int) ≠ -50),
              (by decide : (-41 : Int) ≠ -36), ↓reduceIte, ham0, zero_mul, add_zero]
            exact (hm5_base (-41) (by decide)).trans hm41
          · intro a ha
            have h40 : a ≠ -40 := fun h => ha (by subst h; decide)
            have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
            have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
            dsimp only [mA, br, slState, stepStraightLine, m_if]
            simp only [h40, h50, h36, ↓reduceIte]
      -- `splitB`
      intro mA ⟨hmA_40, hmA_41, hmA_p⟩
      have hmA_52 : mA (-52) = BitVec.ofInt W bVal := (hmA_p (-52) (by decide)).trans hm5_52
      have hmA_47 : mA (-47) = BitVec.ofNat W (sR * S) := (hmA_p (-47) (by decide)).trans hm5_47
      have hmA_1 : mA (-1) = BitVec.ofInt W 0 :=
        (hmA_p (-1) (by decide)).trans ((hm5_base (-1) (by decide)).trans hSetup.rZero)
      have hmA_3 : mA (-3) = BitVec.ofInt W (-1) :=
        (hmA_p (-3) (by decide)).trans ((hm5_base (-3) (by decide)).trans hSetup.rNeg)
      have hmA_42 : mA (-42) = BitVec.ofNat W accVp :=
        (hmA_p (-42) (by decide)).trans ((hm5_base (-42) (by decide)).trans hm42)
      have hmA_43 : mA (-43) = BitVec.ofNat W accVm :=
        (hmA_p (-43) (by decide)).trans ((hm5_base (-43) (by decide)).trans hm43)
      have hsubB : (mA (-52) - mA (-1)).toInt = bVal := by
        rw [hmA_52, hmA_1, ← bitvec_ofInt_sub, sub_zero]
        exact toInt_ofInt_of_two_mul_le (by omega)
      by_cases hb_neg : bVal < 0
      · have hltB : (mA (-52) - mA (-1)).toInt < 0 := by rw [hsubB]; exact hb_neg
        refine RelocProg.runs_ifLt_true (-52) (-1) (-36) (-3) _ _ hltB ?_
        let m_if : Int → BitVec W := fun x => if x = -36 then mA (-52) - mA (-1) else mA x
        let br : List StdInstr :=
          [.sub (-50) (-1) (-52), .shl (-50) (-50) (-47), .add (-43) (-43) (-50)]
        let mB := slState br m_if
        refine RelocProg.runs_sl br m_if mB (runStraightLine_eq_slState _ (by decide) m_if) ?_
        have hbp0 : bVal.toNat = 0 := by omega
        have hbm_cast : ((-bVal).toNat : Int) = -bVal := by omega
        have hmB_p : ∀ a : Int, a ∉ ({-36, -43, -50} : Finset Int) → mB a = mA a := fun a ha => by
          have h43 : a ≠ -43 := fun h => ha (by subst h; decide)
          have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
          have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
          dsimp only [mB, br, slState, stepStraightLine, m_if]
          simp only [h43, h50, h36, ↓reduceIte]
        refine ⟨(hmB_p (-40) (by decide)).trans hmA_40,
          (hmB_p (-41) (by decide)).trans hmA_41,
          by rw [hmB_p (-42) (by decide), hbp0, zero_mul, add_zero]; exact hmA_42,
          ?_, ?_⟩
        · dsimp only [mB, br, slState, stepStraightLine, m_if]
          change mA (-43) + ((mA (-1) - mA (-52)) <<< (mA (-47)).toNat) = _
          have hneg_bv : mA (-1) - mA (-52) = BitVec.ofNat W (-bVal).toNat := by
            rw [hmA_1, hmA_52, ← bitvec_ofInt_sub, zero_sub]
            exact (congrArg (BitVec.ofInt W) hbm_cast.symm).trans (BitVec.ofInt_natCast W _)
          rw [hmA_43, hneg_bv, hmA_47, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsR_lt,
            bitvec_ofNat_shl_eq, ← BitVec.ofNat_add, mul_comm sR S, pow_mul]
        · intro a ha
          rw [hmB_p a (by intro h; simp at h; exact ha (by simp [phase4CellScratch]; omega)),
              hmA_p a (by intro h; simp at h; exact ha (by simp [phase4CellScratch]; omega)),
              hm5_base a (by intro h; simp at h; exact ha (by simp [phase4CellScratch]; omega))]
      · have hnotB : ¬ ((mA (-52) - mA (-1)).toInt < 0) := by rw [hsubB]; exact hb_neg
        refine RelocProg.runs_ifLt_false (-52) (-1) (-36) (-3) _ _ hnotB ?_
        let m_if : Int → BitVec W := fun x => if x = -36 then mA (-52) - mA (-1) else mA x
        let br : List StdInstr := [.shl (-50) (-52) (-47), .add (-42) (-42) (-50)]
        let mB := slState br m_if
        refine RelocProg.runs_sl br m_if mB (runStraightLine_eq_slState _ (by decide) m_if) ?_
        have hbm0 : (-bVal).toNat = 0 := by omega
        have hbp_cast : (bVal.toNat : Int) = bVal := by omega
        have hmB_p : ∀ a : Int, a ∉ ({-36, -42, -50} : Finset Int) → mB a = mA a := fun a ha => by
          have h42 : a ≠ -42 := fun h => ha (by subst h; decide)
          have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
          have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
          dsimp only [mB, br, slState, stepStraightLine, m_if]
          simp only [h42, h50, h36, ↓reduceIte]
        refine ⟨by rw [hmB_p (-3) (by decide), hmA_3]; exact hneg_toInt,
          (hmB_p (-40) (by decide)).trans hmA_40,
          (hmB_p (-41) (by decide)).trans hmA_41,
          ?_,
          by rw [hmB_p (-43) (by decide), hbm0, zero_mul, add_zero]; exact hmA_43,
          ?_⟩
        · dsimp only [mB, br, slState, stepStraightLine, m_if]
          change mA (-42) + (mA (-52) <<< (mA (-47)).toNat) = _
          have hpos_bv : mA (-52) = BitVec.ofNat W bVal.toNat := by
            rw [hmA_52]
            exact (congrArg (BitVec.ofInt W) hbp_cast.symm).trans (BitVec.ofInt_natCast W _)
          rw [hmA_42, hpos_bv, hmA_47,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsR_lt, bitvec_ofNat_shl_eq,
            ← BitVec.ofNat_add, mul_comm sR S, pow_mul]
        · intro a ha
          rw [hmB_p a (by intro h; simp at h; exact ha (by simp [phase4CellScratch]; omega)),
              hmA_p a (by intro h; simp at h; exact ha (by simp [phase4CellScratch]; omega)),
              hm5_base a (by intro h; simp at h; exact ha (by simp [phase4CellScratch]; omega))]
    · -- `col ≥ n`
      have hnot_c : ¬ ((m_r (-45) - m_r (-4)).toInt < 0) := by rw [hsub_col]; omega
      refine RelocProg.runs_ifLt_false (-45) (-4) (-36) (-3) _ _ hnot_c ?_
      let m_rc : Int → BitVec W := fun x => if x = -36 then m_r (-45) - m_r (-4) else m_r x
      refine RelocProg.runs_sl [] m_rc m_rc rfl ?_
      have ha0 : aVal = 0 := by dsimp [aVal, paddedMatEntry]; simp [show ¬ (Q_blk * B + c < n) from hcol]
      have hb0 : bVal = 0 := by dsimp [bVal, paddedMatEntry]; simp [show ¬ (Q_blk * B + c < n) from hcol]
      have hmrc_p : ∀ a : Int, a ≠ -36 → a ≠ -44 → a ≠ -45 → m_rc a = m₀ a :=
        fun a h36 h44 h45 => by dsimp [m_rc]; simp only [h36, ↓reduceIte]; exact hmr_pres a h36 h44 h45
      refine ⟨by rw [hmrc_p (-3) (by decide) (by decide) (by decide), hSetup.rNeg]; exact hneg_toInt,
        by rw [ha0]; simp [hmrc_p (-40) (by decide) (by decide) (by decide), hm40],
        by rw [ha0]; simp [hmrc_p (-41) (by decide) (by decide) (by decide), hm41],
        by rw [hb0]; simp [hmrc_p (-42) (by decide) (by decide) (by decide), hm42],
        by rw [hb0]; simp [hmrc_p (-43) (by decide) (by decide) (by decide), hm43],
        fun a ha => hmrc_p a
          (fun h => ha (by subst h; decide))
          (fun h => ha (by subst h; decide))
          (fun h => ha (by subst h; decide))⟩
  · -- `row ≥ n`
    have hnot_r : ¬ ((m_c (-44) - m_c (-4)).toInt < 0) := by rw [hsub_row]; omega
    refine RelocProg.runs_ifLt_false (-44) (-4) (-36) (-3) _ _ hnot_r ?_
    let m_r : Int → BitVec W := fun x => if x = -36 then m_c (-44) - m_c (-4) else m_c x
    refine RelocProg.runs_sl [] m_r m_r rfl ?_
    have ha0 : aVal = 0 := by
      dsimp [aVal, paddedMatEntry]
      have hnr : ¬ (P_blk * B + r < n) := hrow
      simp [hnr]
    have hb0 : bVal = 0 := by
      dsimp [bVal, paddedMatEntry]
      have hnr : ¬ (P_blk * B + r < n) := hrow
      simp [hnr]
    have hmr_p : ∀ a : Int, a ≠ -36 → a ≠ -44 → a ≠ -45 → m_r a = m₀ a :=
      fun a h36 h44 h45 => by dsimp [m_r]; simp only [h36, ↓reduceIte]; exact hmc_pres a h44 h45
    refine ⟨by rw [hmr_p (-3) (by decide) (by decide) (by decide), hSetup.rNeg]; exact hneg_toInt,
      by rw [ha0]; simp [hmr_p (-40) (by decide) (by decide) (by decide), hm40],
      by rw [ha0]; simp [hmr_p (-41) (by decide) (by decide) (by decide), hm41],
      by rw [hb0]; simp [hmr_p (-42) (by decide) (by decide) (by decide), hm42],
      by rw [hb0]; simp [hmr_p (-43) (by decide) (by decide) (by decide), hm43],
      fun a ha => hmr_p a
        (fun h => ha (by subst h; decide))
        (fun h => ha (by subst h; decide))
        (fun h => ha (by subst h; decide))⟩

private def phase4RcScratch : Finset Int :=
  {-32, -33, -36, -40, -41, -42, -43, -44, -45, -46, -47, -48, -50, -51, -52}

private lemma runs_phase4RcLoops {W n K₀ r₀ scale B k S κ : ℕ}
    (hB_pos : 0 < B)
    (hBW : 2 * (B + 2) ≤ 2 ^ W)
    (hpackW : B * B * (2 * B - 1) * S ≤ W)
    (hW_coord : 2 * (K₀ ^ k * B + B + n + 4) ≤ 2 ^ W)
    (hW_mem : 2 * (1 + 3 * (n * n) + 4) ≤ 2 ^ W)
    (hW_val : 2 * (n ^ κ + 4) ≤ 2 ^ W)
    (A B_mat : Fin n → Fin n → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ n ^ κ)
    (hB : ∀ i j, (B_mat i j).natAbs ≤ n ^ κ)
    {P_blk Q_blk : ℕ} (hP : P_blk < K₀ ^ k) (hQ : Q_blk < K₀ ^ k)
    (m₀ : Int → BitVec W)
    (hSetup : SetupRegs W n K₀ r₀ scale B k S m₀)
    (hMemA : ∀ u v : Fin n, m₀ (((1 + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (A u v))
    (hMemB : ∀ u v : Fin n, m₀ (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (B_mat u v))
    (hm30 : m₀ (-30) = BitVec.ofNat W P_blk)
    (hm31 : m₀ (-31) = BitVec.ofNat W Q_blk)
    (hm38 : m₀ (-38) = BitVec.ofNat W (B - 1))
    (hm40 : m₀ (-40) = BitVec.ofNat W 0)
    (hm41 : m₀ (-41) = BitVec.ofNat W 0)
    (hm42 : m₀ (-42) = BitVec.ofNat W 0)
    (hm43 : m₀ (-43) = BitVec.ofNat W 0) :
    let rcLoops :=
      RelocProg.forLoop (-32) (-2) (-6) (-36)
        (RelocProg.forLoop (-33) (-2) (-6) (-36) phase4CellProg)
    RelocRunsWithin rcLoops (1 + B * (4 + 39 * B)) m₀ fun m' =>
      (∃ wp wm : ℕ,
        m' (-40) = BitVec.ofNat W wp ∧
        m' (-41) = BitVec.ofNat W wm ∧
        DualPacked (packLeft (2 ^ S)) (n ^ κ) wp wm (paddedMatEntry A B P_blk Q_blk)) ∧
      (∃ vp vm : ℕ,
        m' (-42) = BitVec.ofNat W vp ∧
        m' (-43) = BitVec.ofNat W vm ∧
        DualPacked (packRight (2 ^ S) B) (n ^ κ) vp vm (paddedMatEntry B_mat B P_blk Q_blk)) ∧
      ∀ a : Int, a ∉ phase4RcScratch → m' a = m₀ a := by
  intro rcLoops
  let tUp (r c : ℕ) : ℕ :=
    if h : r < B ∧ c < B then
      (paddedMatEntry A B P_blk Q_blk ⟨r, h.1⟩ ⟨c, h.2⟩).toNat *
        (2 ^ S) ^ leftSlot B (⟨r, h.1⟩ : Fin B) ⟨c, h.2⟩
    else 0
  let tUm (r c : ℕ) : ℕ :=
    if h : r < B ∧ c < B then
      (-paddedMatEntry A B P_blk Q_blk ⟨r, h.1⟩ ⟨c, h.2⟩).toNat *
        (2 ^ S) ^ leftSlot B (⟨r, h.1⟩ : Fin B) ⟨c, h.2⟩
    else 0
  let tVp (r c : ℕ) : ℕ :=
    if h : r < B ∧ c < B then
      (paddedMatEntry B_mat B P_blk Q_blk ⟨r, h.1⟩ ⟨c, h.2⟩).toNat *
        (2 ^ S) ^ rightSlot B B (⟨r, h.1⟩ : Fin B) ⟨c, h.2⟩
    else 0
  let tVm (r c : ℕ) : ℕ :=
    if h : r < B ∧ c < B then
      (-paddedMatEntry B_mat B P_blk Q_blk ⟨r, h.1⟩ ⟨c, h.2⟩).toNat *
        (2 ^ S) ^ rightSlot B B (⟨r, h.1⟩ : Fin B) ⟨c, h.2⟩
    else 0
  let InvR : ℕ → (Int → BitVec W) → Prop := fun rLim m =>
    (rLim < B → m (-32) = BitVec.ofInt W (rLim : Int)) ∧
    m (-40) = BitVec.ofNat W (∑ r ∈ Finset.range rLim, ∑ c ∈ Finset.range B, tUp r c) ∧
    m (-41) = BitVec.ofNat W (∑ r ∈ Finset.range rLim, ∑ c ∈ Finset.range B, tUm r c) ∧
    m (-42) = BitVec.ofNat W (∑ r ∈ Finset.range rLim, ∑ c ∈ Finset.range B, tVp r c) ∧
    m (-43) = BitVec.ofNat W (∑ r ∈ Finset.range rLim, ∑ c ∈ Finset.range B, tVm r c) ∧
    ∀ a : Int, a ∉ phase4RcScratch → m a = m₀ a
  have hT : 1 + B * ((1 + B * (36 + 3)) + 3) ≤ 1 + B * (4 + 39 * B) := by nlinarith
  apply RelocRunsWithin.mono hT (Post₁ := InvR B) (fun m' ⟨_, h40, h41, h42, h43, hp⟩ => by
    let Ap : Fin B → Fin B → ℕ := fun r c => (paddedMatEntry A B P_blk Q_blk r c).toNat
    let Am : Fin B → Fin B → ℕ := fun r c => (-paddedMatEntry A B P_blk Q_blk r c).toNat
    let Bp : Fin B → Fin B → ℕ := fun r c => (paddedMatEntry B_mat B P_blk Q_blk r c).toNat
    let Bm : Fin B → Fin B → ℕ := fun r c => (-paddedMatEntry B_mat B P_blk Q_blk r c).toNat
    have heqUp : (∑ r ∈ Finset.range B, ∑ c ∈ Finset.range B, tUp r c) = packLeft (2 ^ S) Ap := by
      unfold packLeft
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ c ∈ Finset.range B, tUp r c) B]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun c => tUp r.1 c) B]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [tUp, Ap]; simp [r.2, c.2]
    have heqUm : (∑ r ∈ Finset.range B, ∑ c ∈ Finset.range B, tUm r c) = packLeft (2 ^ S) Am := by
      unfold packLeft
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ c ∈ Finset.range B, tUm r c) B]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun c => tUm r.1 c) B]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [tUm, Am]; simp [r.2, c.2]
    have heqVp : (∑ r ∈ Finset.range B, ∑ c ∈ Finset.range B, tVp r c) = packRight (2 ^ S) B Bp := by
      unfold packRight
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ c ∈ Finset.range B, tVp r c) B]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun c => tVp r.1 c) B]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [tVp, Bp]; simp [r.2, c.2]
    have heqVm : (∑ r ∈ Finset.range B, ∑ c ∈ Finset.range B, tVm r c) = packRight (2 ^ S) B Bm := by
      unfold packRight
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ c ∈ Finset.range B, tVm r c) B]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun c => tVm r.1 c) B]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [tVm, Bm]; simp [r.2, c.2]
    refine ⟨⟨packLeft (2 ^ S) Ap, packLeft (2 ^ S) Am, heqUp ▸ h40, heqUm ▸ h41,
      ⟨Ap, Am, rfl, rfl, fun r c => by
        have habs := paddedMatEntry_natAbs_le hA B P_blk Q_blk r c
        dsimp [Ap, Am]; omega,
       fun r c => by dsimp [Ap, Am]; omega⟩⟩,
      ⟨packRight (2 ^ S) B Bp, packRight (2 ^ S) B Bm, heqVp ▸ h42, heqVm ▸ h43,
      ⟨Bp, Bm, rfl, rfl, fun r c => by
        have habs := paddedMatEntry_natAbs_le hB B P_blk Q_blk r c
        dsimp [Bp, Bm]; omega,
       fun r c => by dsimp [Bp, Bm]; omega⟩⟩, hp⟩)
  refine RelocProg.runs_forLoop (-32) (-2) (-6) (-36) _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hB_pos (by omega) InvR ?_ m₀ hSetup.rOne ?_
  · intro r m_r hr ⟨hm32_r, hm40_r, hm41_r, hm42_r, hm43_r, hpres_r⟩
    let bUp := ∑ r' ∈ Finset.range r, ∑ c ∈ Finset.range B, tUp r' c
    let bUm := ∑ r' ∈ Finset.range r, ∑ c ∈ Finset.range B, tUm r' c
    let bVp := ∑ r' ∈ Finset.range r, ∑ c ∈ Finset.range B, tVp r' c
    let bVm := ∑ r' ∈ Finset.range r, ∑ c ∈ Finset.range B, tVm r' c
    let scC : Finset Int := insert (-33) phase4CellScratch
    let InvC : ℕ → (Int → BitVec W) → Prop := fun cLim m =>
      (cLim < B → m (-33) = BitVec.ofInt W (cLim : Int)) ∧
      m (-40) = BitVec.ofNat W (bUp + ∑ c ∈ Finset.range cLim, tUp r c) ∧
      m (-41) = BitVec.ofNat W (bUm + ∑ c ∈ Finset.range cLim, tUm r c) ∧
      m (-42) = BitVec.ofNat W (bVp + ∑ c ∈ Finset.range cLim, tVp r c) ∧
      m (-43) = BitVec.ofNat W (bVm + ∑ c ∈ Finset.range cLim, tVm r c) ∧
      ∀ a : Int, a ∉ scC → m a = m_r a
    have hmr_2 : m_r (-2) = BitVec.ofInt W 1 := (hpres_r (-2) (by decide)).trans hSetup.rOne
    have hmr_6 : m_r (-6) = BitVec.ofInt W (B : Int) := by
      rw [hpres_r (-6) (by decide), hSetup.rB, BitVec.ofInt_natCast]
    apply RelocRunsWithin.mono le_rfl (Post₁ := InvC B)
      (fun m_e ⟨_, h40_e, h41_e, h42_e, h43_e, hp_e⟩ =>
        ⟨(hp_e (-32) (by decide)).trans (hm32_r hr),
         (hp_e (-2) (by decide)).trans hmr_2,
         (hp_e (-6) (by decide)).trans hmr_6,
         fun _ => by simp,
         by simp only [(by decide : (-40 : Int) ≠ -36), (by decide : (-40 : Int) ≠ -32),
              ↓reduceIte, Finset.sum_range_succ]; exact h40_e,
         by simp only [(by decide : (-41 : Int) ≠ -36), (by decide : (-41 : Int) ≠ -32),
              ↓reduceIte, Finset.sum_range_succ]; exact h41_e,
         by simp only [(by decide : (-42 : Int) ≠ -36), (by decide : (-42 : Int) ≠ -32),
              ↓reduceIte, Finset.sum_range_succ]; exact h42_e,
         by simp only [(by decide : (-43 : Int) ≠ -36), (by decide : (-43 : Int) ≠ -32),
              ↓reduceIte, Finset.sum_range_succ]; exact h43_e,
         fun a ha => by
           have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
           have h32 : a ≠ -32 := fun h => ha (by subst h; decide)
           have ha_c : a ∉ scC := fun h => ha (by
             simp only [scC, phase4CellScratch, Finset.mem_insert, Finset.mem_singleton] at h
             simp only [phase4RcScratch, Finset.mem_insert, Finset.mem_singleton]; omega)
           simp only [h36, h32, ↓reduceIte]
           exact (hp_e a ha_c).trans (hpres_r a ha)⟩)
    refine RelocProg.runs_forLoop (-33) (-2) (-6) (-36) phase4CellProg
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hB_pos (by omega) InvC ?_ m_r hmr_2 ?_
    · intro c m hc ⟨hm33_c, hm40_c, hm41_c, hm42_c, hm43_c, hpres_c⟩
      have hm_base : ∀ a : Int, a ∉ phase4RcScratch → m a = m₀ a := fun a ha => by
        rw [hpres_c a (by intro h; simp only [scC, phase4CellScratch, Finset.mem_insert,
            Finset.mem_singleton] at h; exact ha (by simp only [phase4RcScratch,
            Finset.mem_insert, Finset.mem_singleton]; omega))]
        exact hpres_r a ha
      have hSetup_m : SetupRegs W n K₀ r₀ scale B k S m :=
        hSetup.of_eq fun a h1 h2 => hm_base a (by
          intro h; simp only [phase4RcScratch, Finset.mem_insert, Finset.mem_singleton] at h; omega)
      have hMemA_m : ∀ u v : Fin n, m (((1 + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (A u v) :=
        fun u v => (hm_base _ (by intro h; simp only [phase4RcScratch, Finset.mem_insert,
          Finset.mem_singleton] at h; omega)).trans (hMemA u v)
      have hMemB_m : ∀ u v : Fin n, m (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (B_mat u v) :=
        fun u v => (hm_base _ (by intro h; simp only [phase4RcScratch, Finset.mem_insert,
          Finset.mem_singleton] at h; omega)).trans (hMemB u v)
      have htUp_eq : tUp r c = (paddedMatEntry A B P_blk Q_blk ⟨r, hr⟩ ⟨c, hc⟩).toNat *
          (2 ^ S) ^ leftSlot B (⟨r, hr⟩ : Fin B) ⟨c, hc⟩ := by
        dsimp [tUp]; simp [hr, hc]
      have htUm_eq : tUm r c = (-paddedMatEntry A B P_blk Q_blk ⟨r, hr⟩ ⟨c, hc⟩).toNat *
          (2 ^ S) ^ leftSlot B (⟨r, hr⟩ : Fin B) ⟨c, hc⟩ := by
        dsimp [tUm]; simp [hr, hc]
      have htVp_eq : tVp r c = (paddedMatEntry B_mat B P_blk Q_blk ⟨r, hr⟩ ⟨c, hc⟩).toNat *
          (2 ^ S) ^ rightSlot B B (⟨r, hr⟩ : Fin B) ⟨c, hc⟩ := by
        dsimp [tVp]; simp [hr, hc]
      have htVm_eq : tVm r c = (-paddedMatEntry B_mat B P_blk Q_blk ⟨r, hr⟩ ⟨c, hc⟩).toNat *
          (2 ^ S) ^ rightSlot B B (⟨r, hr⟩ : Fin B) ⟨c, hc⟩ := by
        dsimp [tVm]; simp [hr, hc]
      refine (runs_phase4CellProg hB_pos hpackW hW_coord hW_mem hW_val A B_mat hA hB hP hQ hr hc m
        hSetup_m hMemA_m hMemB_m
        ((hm_base (-30) (by decide)).trans hm30)
        ((hm_base (-31) (by decide)).trans hm31)
        (by rw [hpres_c (-32) (by decide), hm32_r hr, BitVec.ofInt_natCast])
        (by rw [hm33_c hc, BitVec.ofInt_natCast])
        ((hm_base (-38) (by decide)).trans hm38)
        hm40_c hm41_c hm42_c hm43_c).mono le_rfl ?_
      rintro m_b ⟨hq40, hq41, hq42, hq43, hp_b⟩
      refine ⟨(hp_b (-33) (by decide)).trans (hm33_c hc),
        (hp_b (-2) (by decide)).trans hSetup_m.rOne,
        (hp_b (-6) (by decide)).trans (by rw [hSetup_m.rB, BitVec.ofInt_natCast]),
        fun _ => by simp,
        by simp only [(by decide : (-40 : Int) ≠ -36), (by decide : (-40 : Int) ≠ -33),
             ↓reduceIte, Finset.sum_range_succ, ← Nat.add_assoc, htUp_eq]; exact hq40,
        by simp only [(by decide : (-41 : Int) ≠ -36), (by decide : (-41 : Int) ≠ -33),
             ↓reduceIte, Finset.sum_range_succ, ← Nat.add_assoc, htUm_eq]; exact hq41,
        by simp only [(by decide : (-42 : Int) ≠ -36), (by decide : (-42 : Int) ≠ -33),
             ↓reduceIte, Finset.sum_range_succ, ← Nat.add_assoc, htVp_eq]; exact hq42,
        by simp only [(by decide : (-43 : Int) ≠ -36), (by decide : (-43 : Int) ≠ -33),
             ↓reduceIte, Finset.sum_range_succ, ← Nat.add_assoc, htVm_eq]; exact hq43,
        fun a ha => by
          have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
          have h33 : a ≠ -33 := fun h => ha (by subst h; decide)
          have ha_b : a ∉ phase4CellScratch := fun h => ha (Finset.mem_insert_of_mem h)
          simp only [h36, h33, ↓reduceIte]
          exact (hp_b a ha_b).trans (hpres_c a ha)⟩
    · refine ⟨fun _ => by simp,
        by simp [hm40_r, bUp],
        by simp [hm41_r, bUm],
        by simp [hm42_r, bVp],
        by simp [hm43_r, bVm],
        fun a ha => by
          have h33 : a ≠ -33 := fun h => ha (by subst h; decide)
          simp [h33]⟩
  · refine ⟨fun _ => by simp,
      by simp [hm40],
      by simp [hm41],
      by simp [hm42],
      by simp [hm43],
      fun a ha => by
        have h32 : a ≠ -32 := fun h => ha (by subst h; decide)
        simp [h32]⟩

private def phase4AllScratch : Finset Int :=
  {-30, -31, -32, -33, -34, -36, -37, -38, -40, -41, -42, -43, -44, -45, -46, -47, -48, -49,
   -50, -51, -52, -53, -54, -55, -56}

private lemma not_mem_phase4AllScratch {a : Int} (ha : a ≤ -100 ∨ -29 ≤ a) :
    a ∉ phase4AllScratch := by
  intro h
  simp only [phase4AllScratch, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private lemma mem_phase4AllScratch_of_rc {a : Int} (h : a ∈ phase4RcScratch) :
    a ∈ phase4AllScratch := by
  revert a; decide

private lemma mem_phase4AllScratch_of_m3 {a : Int}
    (h : a ∈ ({-34, -36, -37, -38, -40, -41, -42, -43, -47, -48, -49,
               -50, -51, -52, -53, -54, -55, -56} : Finset Int)) :
    a ∈ phase4AllScratch := by
  revert a; decide

/-- Full verification of Phase 4 (`phase4PackProg K₀`) packing all `K₀^k × K₀^k` blocks of `A` and
`B` into `(Up, Um)` and `(Vp, Vm)` in `O(M_pow * (k + B²))` steps. -/
theorem runs_phase4PackProg {W n K₀ r₀ scale B k S κ : ℕ}
    (hK₀ : 0 < K₀) (hB_pos : 0 < B)
    (hKW : K₀ * K₀ < 2 ^ W)
    (hkW : 2 * (k + 2) ≤ 2 ^ W)
    (hBW : 2 * (B + 2) ≤ 2 ^ W)
    (hpackW : B * B * (2 * B - 1) * S ≤ W)
    (hW_coord : 2 * (K₀ ^ k * B + B + n + 4) ≤ 2 ^ W)
    (hW_mem : 2 * (1 + 3 * (n * n) + 4) ≤ 2 ^ W)
    (hW_val : 2 * (n ^ κ + 4) ≤ 2 ^ W)
    (hDW : 2 * (100 + 8 * ((max (K₀ * K₀) (max r₀ 2)) ^ k) + 4) ≤ 2 ^ W)
    (A B_mat : Fin n → Fin n → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ n ^ κ)
    (hB : ∀ i j, (B_mat i j).natAbs ≤ n ^ κ)
    (m₀ : Int → BitVec W)
    (hSetup : SetupRegs W n K₀ r₀ scale B k S m₀)
    (hZeroHeap : ∀ idx < 8 * ((max (K₀ * K₀) (max r₀ 2)) ^ k),
      m₀ (-100 - (idx : Int)) = BitVec.ofNat W 0)
    (hMemA : ∀ u v : Fin n, m₀ (((1 + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (A u v))
    (hMemB : ∀ u v : Fin n, m₀ (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (B_mat u v)) :
    let D_pow := (max (K₀ * K₀) (max r₀ 2)) ^ k
    let N_blk := K₀ ^ k
    let T_blk := 26 + 17 * k + B * (4 + 39 * B)
    RelocRunsWithin (phase4PackProg K₀)
      (1 + N_blk * (4 + N_blk * (T_blk + 3))) m₀ fun m' =>
      SetupRegs W n K₀ r₀ scale B k S m' ∧
      (∀ off < D_pow,
        ∃ up um : ℕ,
          m' (-100 - (off : Int)) = BitVec.ofNat W up ∧
          m' (-100 - (D_pow : Int) - (off : Int)) = BitVec.ofNat W um ∧
          DualPacked (packLeft (2 ^ S)) (n ^ κ) up um (blockGridAt A K₀ k B off)) ∧
      (∀ off < D_pow,
        ∃ vp vm : ℕ,
          m' (-100 - 2 * (D_pow : Int) - (off : Int)) = BitVec.ofNat W vp ∧
          m' (-100 - 3 * (D_pow : Int) - (off : Int)) = BitVec.ofNat W vm ∧
          DualPacked (packRight (2 ^ S) B) (n ^ κ) vp vm (blockGridAt B_mat K₀ k B off)) ∧
      (∀ idx : ℕ, 4 * D_pow ≤ idx → idx < 8 * D_pow →
        m' (-100 - (idx : Int)) = BitVec.ofNat W 0) ∧
      ∀ a : Int, 0 ≤ a → m' a = m₀ a := by
  intro D_pow N_blk T_blk
  unfold phase4PackProg
  have hNblk_pos : 0 < N_blk := Nat.pow_pos hK₀
  have hM_le_D : (K₀ * K₀) ^ k ≤ D_pow :=
    Nat.pow_le_pow_left (le_max_left _ _) k
  have hNblk_le_D : N_blk ≤ D_pow :=
    le_trans (Nat.pow_le_pow_left (Nat.le_mul_self K₀) k) hM_le_D
  have hneg_toInt : (BitVec.ofInt W (-1)).toInt < 0 := by
    rw [toInt_ofInt_of_two_mul_le (by simp; omega)]; omega
  let vis (P_lim Q_lim P Q : ℕ) : Prop :=
    P < P_lim ∨ (P = P_lim ∧ Q < Q_lim)
  let heapInv (P_lim Q_lim : ℕ) (m : Int → BitVec W) : Prop :=
    (∀ off < D_pow,
      (∀ P < N_blk, ∀ Q < N_blk, vis P_lim Q_lim P Q → interleaveDigits K₀ k P Q = off →
        (∃ up um : ℕ,
          m (-100 - (off : Int)) = BitVec.ofNat W up ∧
          m (-100 - (D_pow : Int) - (off : Int)) = BitVec.ofNat W um ∧
          DualPacked (packLeft (2 ^ S)) (n ^ κ) up um (paddedMatEntry A B P Q)) ∧
        (∃ vp vm : ℕ,
          m (-100 - 2 * (D_pow : Int) - (off : Int)) = BitVec.ofNat W vp ∧
          m (-100 - 3 * (D_pow : Int) - (off : Int)) = BitVec.ofNat W vm ∧
          DualPacked (packRight (2 ^ S) B) (n ^ κ) vp vm (paddedMatEntry B_mat B P Q))) ∧
      ((¬ ∃ P < N_blk, ∃ Q < N_blk, vis P_lim Q_lim P Q ∧ interleaveDigits K₀ k P Q = off) →
        m (-100 - (off : Int)) = BitVec.ofNat W 0 ∧
        m (-100 - (D_pow : Int) - (off : Int)) = BitVec.ofNat W 0 ∧
        m (-100 - 2 * (D_pow : Int) - (off : Int)) = BitVec.ofNat W 0 ∧
        m (-100 - 3 * (D_pow : Int) - (off : Int)) = BitVec.ofNat W 0)) ∧
    ∀ a : Int, a ∉ phase4AllScratch →
      (∀ idx < 4 * D_pow, a ≠ -100 - (idx : Int)) →
      m a = m₀ a
  let InvP : ℕ → (Int → BitVec W) → Prop := fun P_lim m =>
    (P_lim < N_blk → m (-30) = BitVec.ofInt W (P_lim : Int)) ∧
    heapInv P_lim 0 m
  have hT_all :
      1 + N_blk * ((1 + N_blk * ((2 + ((9 + 17 * k) + (6 + ((1 + B * (4 + 39 * B)) + (2 + (2 + (2 + 2))))))) + 3)) + 3) ≤
      1 + N_blk * (4 + N_blk * (T_blk + 3)) := by
    dsimp [T_blk]; nlinarith
  apply RelocRunsWithin.mono hT_all (Post₁ := InvP N_blk) (fun m' ⟨_, hHeap, hpres⟩ => by
    have hSetup' : SetupRegs W n K₀ r₀ scale B k S m' :=
      hSetup.of_eq fun a _ h2 => hpres a (not_mem_phase4AllScratch (Or.inr (by omega)))
        (fun _ _ => by omega)
    refine ⟨hSetup', ?_, ?_, ?_, ?_⟩
    · intro off hoff
      by_cases hex : ∃ p : Fin N_blk × Fin N_blk, interleaveDigits K₀ k p.1.1 p.2.1 = off
      · rcases hex with ⟨⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩, hPQ⟩
        dsimp only at hPQ
        have hblk := blockGridAt_interleave (B := B) hK₀ A hP hQ
        rw [hPQ] at hblk
        rw [hblk]
        exact ((hHeap off hoff).1 P hP Q hQ (Or.inl hP) hPQ).1
      · have hnot : ¬ ∃ P < N_blk, ∃ Q < N_blk, vis N_blk 0 P Q ∧ interleaveDigits K₀ k P Q = off := by
          rintro ⟨P, hP, Q, hQ, _, hPQ⟩; exact hex ⟨(⟨P, hP⟩, ⟨Q, hQ⟩), hPQ⟩
        rcases (hHeap off hoff).2 hnot with ⟨h0, h1, _, _⟩
        have hbg0 : blockGridAt A K₀ k B off = fun _ _ => 0 := by
          unfold blockGridAt; dsimp [N_blk] at hex; simp [hex]
        rw [hbg0]
        exact ⟨0, 0, h0, h1, dualPacked_mono (Nat.zero_le _) (dualPacked_zero _ (packLeft_zero _ _ _))⟩
    · intro off hoff
      by_cases hex : ∃ p : Fin N_blk × Fin N_blk, interleaveDigits K₀ k p.1.1 p.2.1 = off
      · rcases hex with ⟨⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩, hPQ⟩
        dsimp only at hPQ
        have hblk := blockGridAt_interleave (B := B) hK₀ B_mat hP hQ
        rw [hPQ] at hblk
        rw [hblk]
        exact ((hHeap off hoff).1 P hP Q hQ (Or.inl hP) hPQ).2
      · have hnot : ¬ ∃ P < N_blk, ∃ Q < N_blk, vis N_blk 0 P Q ∧ interleaveDigits K₀ k P Q = off := by
          rintro ⟨P, hP, Q, hQ, _, hPQ⟩; exact hex ⟨(⟨P, hP⟩, ⟨Q, hQ⟩), hPQ⟩
        rcases (hHeap off hoff).2 hnot with ⟨_, _, h2, h3⟩
        have hbg0 : blockGridAt B_mat K₀ k B off = fun _ _ => 0 := by
          unfold blockGridAt; dsimp [N_blk] at hex; simp [hex]
        rw [hbg0]
        exact ⟨0, 0, h2, h3, dualPacked_mono (Nat.zero_le _) (dualPacked_zero _ (packRight_zero _ _ _ _))⟩
    · intro idx hge hlt
      rw [hpres (-100 - (idx : Int))
        (not_mem_phase4AllScratch (Or.inl (by omega)))
        (fun idx' hidx' => by omega)]
      exact hZeroHeap idx hlt
    · intro a ha
      exact hpres a (not_mem_phase4AllScratch (Or.inr (by omega))) (fun _ _ => by omega))
  refine RelocProg.runs_forLoop (-30) (-2) (-8) (-36) _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hNblk_pos (by omega) InvP ?_ m₀ hSetup.rOne ?_
  · intro P_blk m_P hP ⟨hm30_P, hHeap_P, hpres_P⟩
    let InvQ : ℕ → (Int → BitVec W) → Prop := fun Q_lim m =>
      (Q_lim < N_blk → m (-31) = BitVec.ofInt W (Q_lim : Int)) ∧
      m (-30) = BitVec.ofInt W (P_blk : Int) ∧
      heapInv P_blk Q_lim m
    have hmP_2 : m_P (-2) = BitVec.ofInt W 1 :=
      (hpres_P (-2) (by decide) (fun _ _ => by omega)).trans hSetup.rOne
    have hmP_8 : m_P (-8) = BitVec.ofInt W (N_blk : Int) := by
      rw [hpres_P (-8) (by decide) (fun _ _ => by omega), hSetup.rNblk, BitVec.ofInt_natCast]
    apply RelocRunsWithin.mono le_rfl (Post₁ := InvQ N_blk)
      (fun m_e ⟨_, hm30_e, hH_e, hp_e⟩ => by
        have hvis_eq : ∀ P < N_blk, ∀ Q < N_blk,
            vis (P_blk + 1) 0 P Q ↔ vis P_blk N_blk P Q := fun P _ Q hQ => by
          dsimp [vis]; omega
        refine ⟨hm30_e,
          (hp_e (-2) (by decide) (fun _ _ => by omega)).trans hSetup.rOne,
          by rw [hp_e (-8) (by decide) (fun _ _ => by omega), hSetup.rNblk, BitVec.ofInt_natCast],
          fun _ => by simp, ?_⟩
        have hm_step : ∀ (v1 v2 : BitVec W) (x : Int), x ≠ -36 → x ≠ -30 →
            (if x = -36 then v1 else if x = -30 then v2 else m_e x) = m_e x :=
          fun _ _ _ h1 h2 => by simp only [h1, h2, ↓reduceIte]
        refine ⟨fun off hoff => ?_, fun a ha hdisj => ?_⟩
        · dsimp only
          rw [hm_step _ _ (-100 - (off : Int)) (by omega) (by omega),
              hm_step _ _ (-100 - (D_pow : Int) - (off : Int)) (by omega) (by omega),
              hm_step _ _ (-100 - 2 * (D_pow : Int) - (off : Int)) (by omega) (by omega),
              hm_step _ _ (-100 - 3 * (D_pow : Int) - (off : Int)) (by omega) (by omega)]
          refine ⟨fun P hP' Q hQ' hv hPQ =>
            (hH_e off hoff).1 P hP' Q hQ' ((hvis_eq P hP' Q hQ').mp hv) hPQ,
            fun hnot => (hH_e off hoff).2 fun ⟨P, hP', Q, hQ', hv, hPQ⟩ =>
              hnot ⟨P, hP', Q, hQ', (hvis_eq P hP' Q hQ').mpr hv, hPQ⟩⟩
        · dsimp only
          rw [hm_step _ _ a (fun h => ha (by subst h; decide)) (fun h => ha (by subst h; decide))]
          exact hp_e a ha hdisj)
    refine RelocProg.runs_forLoop (-31) (-2) (-8) (-36) _
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hNblk_pos (by omega) InvQ ?_ m_P hmP_2 ?_
    · intro Q_blk m hQ ⟨hm31_Q, hm30_Q, hHeap_Q, hpres_Q⟩
      have hSetup_m : SetupRegs W n K₀ r₀ scale B k S m :=
        hSetup.of_eq fun a h1 _ => hpres_Q a (not_mem_phase4AllScratch (Or.inr (by omega)))
          (fun _ _ => by omega)
      -- 1. `preInter`
      let preInter : List StdInstr := [.add (-48) (-30) (-1), .add (-49) (-31) (-1)]
      let m1 := slState preInter m
      have hm1_48 : m1 (-48) = BitVec.ofNat W P_blk := by
        dsimp only [m1, preInter, slState, stepStraightLine]
        change m (-30) + m (-1) = _
        rw [hm30_Q, hSetup_m.rZero, ← BitVec.ofInt_add, add_zero, BitVec.ofInt_natCast]
      have hm1_49 : m1 (-49) = BitVec.ofNat W Q_blk := by
        dsimp only [m1, preInter, slState, stepStraightLine]
        change m (-31) + m (-1) = _
        rw [hm31_Q hQ, hSetup_m.rZero, ← BitVec.ofInt_add, add_zero, BitVec.ofInt_natCast]
      have hm1_p : ∀ a : Int, a ≠ -48 → a ≠ -49 → m1 a = m a := fun a h48 h49 => by
        dsimp only [m1, preInter, slState, stepStraightLine]; simp only [h49, h48, ↓reduceIte]
      refine RelocProg.runs_seq (Mid := fun x => x = m1)
        (RelocProg.runs_sl preInter m m1 (runStraightLine_eq_slState _ (by decide) m) rfl) ?_
      intro x1 hx1; subst x1
      -- 2. `interleaveProg K₀`
      let addr := interleaveDigits K₀ k P_blk Q_blk
      have haddr_lt_M : addr < (K₀ * K₀) ^ k := interleaveDigits_lt hK₀ k P_blk Q_blk
      have haddr_lt_D : addr < D_pow := lt_of_lt_of_le haddr_lt_M hM_le_D
      refine RelocProg.runs_seq
        (runs_interleaveProg hK₀ (by omega) hKW (by omega) (by omega) (by omega) m1
          ((hm1_p (-1) (by decide) (by decide)).trans hSetup_m.rZero)
          ((hm1_p (-2) (by decide) (by decide)).trans hSetup_m.rOne)
          (by rw [hm1_p (-3) (by decide) (by decide), hSetup_m.rNeg]; exact hneg_toInt)
          ((hm1_p (-7) (by decide) (by decide)).trans hSetup_m.rk)
          hm1_48 hm1_49) ?_
      intro m2 ⟨hm2_47, hm2_p⟩
      have hm2_m : ∀ a : Int, a ∉ insert (-48) (insert (-49) interleaveScratch) → m2 a = m a :=
        fun a ha => by
          rw [hm2_p a (by intro h; exact ha (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))),
              hm1_p a (fun h => ha (by subst h; decide)) (fun h => ha (by subst h; decide))]
      -- 3. `initAcc`
      let initAcc : List StdInstr :=
        [.add (-37) (-47) (-1), .sub (-38) (-6) (-2),
         .const (-40) 0, .const (-41) 0, .const (-42) 0, .const (-43) 0]
      let m3 := slState initAcc m2
      have hm3_37 : m3 (-37) = BitVec.ofNat W addr := by
        dsimp only [m3, initAcc, slState, stepStraightLine]
        change m2 (-47) + m2 (-1) = _
        rw [hm2_47, hm2_m (-1) (by decide), hSetup_m.rZero,
          show BitVec.ofInt W 0 = BitVec.ofNat W 0 from rfl, ← BitVec.ofNat_add, Nat.add_zero]
      have hm3_38 : m3 (-38) = BitVec.ofNat W (B - 1) := by
        dsimp only [m3, initAcc, slState, stepStraightLine]
        change m2 (-6) - m2 (-2) = _
        rw [hm2_m (-6) (by decide), hSetup_m.rB, hm2_m (-2) (by decide), hSetup_m.rOne,
          ← BitVec.ofInt_natCast W B, ← bitvec_ofInt_sub]
        have : (B : Int) - 1 = ((B - 1 : ℕ) : Int) := by omega
        rw [this, BitVec.ofInt_natCast]
      have hm3_p : ∀ a : Int, a ∉ ({-37, -38, -40, -41, -42, -43} : Finset Int) → m3 a = m2 a :=
        fun a ha => by
          have h37 : a ≠ -37 := fun h => ha (by subst h; decide)
          have h38 : a ≠ -38 := fun h => ha (by subst h; decide)
          have h40 : a ≠ -40 := fun h => ha (by subst h; decide)
          have h41 : a ≠ -41 := fun h => ha (by subst h; decide)
          have h42 : a ≠ -42 := fun h => ha (by subst h; decide)
          have h43 : a ≠ -43 := fun h => ha (by subst h; decide)
          dsimp only [m3, initAcc, slState, stepStraightLine]
          simp only [h43, h42, h41, h40, h38, h37, ↓reduceIte]
      have hm3_m : ∀ a : Int,
          a ∉ ({-34, -36, -37, -38, -40, -41, -42, -43, -47, -48, -49,
                -50, -51, -52, -53, -54, -55, -56} : Finset Int) → m3 a = m a := fun a ha => by
        rw [hm3_p a (by intro h; simp at h; exact ha (by simp; omega)),
            hm2_m a (by intro h; simp [interleaveScratch] at h; exact ha (by simp; omega))]
      refine RelocProg.runs_seq (Mid := fun x => x = m3)
        (RelocProg.runs_sl initAcc m2 m3 (runStraightLine_eq_slState _ (by decide) m2) rfl) ?_
      intro x3 hx3; subst x3
      -- 4. `rcLoops`
      have hSetup_m3 : SetupRegs W n K₀ r₀ scale B k S m3 :=
        hSetup_m.of_eq fun a h1 h2 => hm3_m a (by intro h; simp at h; omega)
      have hMemA_m3 : ∀ u v : Fin n, m3 (((1 + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (A u v) :=
        fun u v => by
          set idxA : Int := ((1 + (u.1 * n + v.1) : ℕ) : Int)
          have hnn : 0 ≤ idxA := Int.natCast_nonneg _
          exact (hm3_m idxA (fun h => not_mem_phase4AllScratch (Or.inr (by omega)) (mem_phase4AllScratch_of_m3 h))).trans
            ((hpres_Q idxA (not_mem_phase4AllScratch (Or.inr (by omega)))
              (fun _ _ => by omega)).trans (hMemA u v))
      have hMemB_m3 : ∀ u v : Fin n, m3 (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (B_mat u v) :=
        fun u v => by
          set idxB : Int := ((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)
          have hnn : 0 ≤ idxB := Int.natCast_nonneg _
          exact (hm3_m idxB (fun h => not_mem_phase4AllScratch (Or.inr (by omega)) (mem_phase4AllScratch_of_m3 h))).trans
            ((hpres_Q idxB (not_mem_phase4AllScratch (Or.inr (by omega)))
              (fun _ _ => by omega)).trans (hMemB u v))
      refine RelocProg.runs_seq
        (runs_phase4RcLoops hB_pos hBW hpackW hW_coord hW_mem hW_val A B_mat hA hB hP hQ m3
          hSetup_m3 hMemA_m3 hMemB_m3
          (by rw [hm3_m (-30) (by decide), hm30_Q, BitVec.ofInt_natCast])
          (by rw [hm3_m (-31) (by decide), hm31_Q hQ, BitVec.ofInt_natCast])
          hm3_38 rfl rfl rfl rfl) ?_
      intro m4 ⟨⟨up, um, hm4_40, hm4_41, hdpU⟩, ⟨vp, vm, hm4_42, hm4_43, hdpV⟩, hm4_p⟩
      have hm4_37 : m4 (-37) = BitVec.ofNat W addr := (hm4_p (-37) (by decide)).trans hm3_37
      have hm4_m : ∀ a : Int, a ∉ phase4AllScratch → m4 a = m a := fun a ha =>
        (hm4_p a (fun h => ha (mem_phase4AllScratch_of_rc h))).trans
          (hm3_m a (fun h => ha (mem_phase4AllScratch_of_m3 h)))
      have hSetup_m4 : SetupRegs W n K₀ r₀ scale B k S m4 :=
        hSetup_m.of_eq fun a h1 _ => hm4_m a (not_mem_phase4AllScratch (Or.inr (by omega)))
      -- 5. `storeAll` (four opaque 2-instruction stores)
      let st0 : List StdInstr := [.sub (-50) (-21) (-37), .store (-50) (-40)]
      let st1 : List StdInstr := [.sub (-50) (-22) (-37), .store (-50) (-41)]
      let st2 : List StdInstr := [.sub (-50) (-23) (-37), .store (-50) (-42)]
      let st3 : List StdInstr := [.sub (-50) (-24) (-37), .store (-50) (-43)]
      have ha0 : (m4 (-21) - m4 (-37)).toInt = -100 - (addr : Int) := by
        have h21 := hSetup_m4.rHeap 0 (by omega)
        simp only [Nat.cast_zero, zero_mul, sub_zero] at h21
        rw [show (-(21 + (0 : Int)) : Int) = -21 by omega] at h21
        rw [h21, hm4_37]
        exact yates_addr_toInt (D_pow := D_pow) (by omega) haddr_lt_D (by omega)
      obtain ⟨s0, hrun0, hs0_val, hs0_p⟩ : ∃ s0, runStraightLine st0 m4 = some s0 ∧
          s0 (-100 - (addr : Int)) = BitVec.ofNat W up ∧
          ∀ x : Int, x ≠ -100 - (addr : Int) → x ≠ -50 → s0 x = m4 x := by
        refine ⟨slState st0 m4, runStraightLine_eq_slState _ (by decide) m4, ?_, fun x h1 h2 => ?_⟩
        · dsimp only [st0, slState, stepStraightLine]
          simp only [(by decide : (-40 : Int) ≠ -50), ↓reduceIte, ha0, hm4_40]
        · dsimp only [st0, slState, stepStraightLine]
          simp only [ha0, h1, h2, ↓reduceIte]
      have ha1 : (s0 (-22) - s0 (-37)).toInt = -100 - (D_pow : Int) - (addr : Int) := by
        have h22 := hSetup_m4.rHeap 1 (by omega)
        simp only [Nat.cast_one, one_mul] at h22
        rw [show (-(21 + (1 : Int)) : Int) = -22 by omega] at h22
        rw [hs0_p (-22) (by omega) (by decide), hs0_p (-37) (by omega) (by decide), h22, hm4_37]
        exact yates_addr_toInt (D_pow := D_pow) (by omega) haddr_lt_D (by omega)
      obtain ⟨s1, hrun1, hs1_val, hs1_p⟩ : ∃ s1, runStraightLine st1 s0 = some s1 ∧
          s1 (-100 - (D_pow : Int) - (addr : Int)) = BitVec.ofNat W um ∧
          ∀ x : Int, x ≠ -100 - (D_pow : Int) - (addr : Int) → x ≠ -50 → s1 x = s0 x := by
        refine ⟨slState st1 s0, runStraightLine_eq_slState _ (by decide) s0, ?_, fun x h1 h2 => ?_⟩
        · dsimp only [st1, slState, stepStraightLine]
          have h41 : s0 (-41) = BitVec.ofNat W um :=
            (hs0_p (-41) (by omega) (by decide)).trans hm4_41
          simp only [(by decide : (-41 : Int) ≠ -50), ↓reduceIte, ha1, h41]
        · dsimp only [st1, slState, stepStraightLine]
          simp only [ha1, h1, h2, ↓reduceIte]
      have ha2 : (s1 (-23) - s1 (-37)).toInt = -100 - 2 * (D_pow : Int) - (addr : Int) := by
        have h23 := hSetup_m4.rHeap 2 (by omega)
        rw [show (-(21 + ((2 : ℕ) : Int)) : Int) = -23 by omega,
            show (((2 : ℕ) : Int)) = 2 from rfl] at h23
        rw [hs1_p (-23) (by omega) (by decide), hs0_p (-23) (by omega) (by decide),
            hs1_p (-37) (by omega) (by decide), hs0_p (-37) (by omega) (by decide), h23, hm4_37]
        exact yates_addr_toInt (D_pow := D_pow) (by omega) haddr_lt_D (by omega)
      obtain ⟨s2, hrun2, hs2_val, hs2_p⟩ : ∃ s2, runStraightLine st2 s1 = some s2 ∧
          s2 (-100 - 2 * (D_pow : Int) - (addr : Int)) = BitVec.ofNat W vp ∧
          ∀ x : Int, x ≠ -100 - 2 * (D_pow : Int) - (addr : Int) → x ≠ -50 → s2 x = s1 x := by
        refine ⟨slState st2 s1, runStraightLine_eq_slState _ (by decide) s1, ?_, fun x h1 h2 => ?_⟩
        · dsimp only [st2, slState, stepStraightLine]
          have h42 : s1 (-42) = BitVec.ofNat W vp :=
            (hs1_p (-42) (by omega) (by decide)).trans
              ((hs0_p (-42) (by omega) (by decide)).trans hm4_42)
          simp only [(by decide : (-42 : Int) ≠ -50), ↓reduceIte, ha2, h42]
        · dsimp only [st2, slState, stepStraightLine]
          simp only [ha2, h1, h2, ↓reduceIte]
      have ha3 : (s2 (-24) - s2 (-37)).toInt = -100 - 3 * (D_pow : Int) - (addr : Int) := by
        have h24 := hSetup_m4.rHeap 3 (by omega)
        rw [show (-(21 + ((3 : ℕ) : Int)) : Int) = -24 by omega,
            show (((3 : ℕ) : Int)) = 3 from rfl] at h24
        rw [hs2_p (-24) (by omega) (by decide), hs1_p (-24) (by omega) (by decide),
            hs0_p (-24) (by omega) (by decide),
            hs2_p (-37) (by omega) (by decide), hs1_p (-37) (by omega) (by decide),
            hs0_p (-37) (by omega) (by decide), h24, hm4_37]
        exact yates_addr_toInt (D_pow := D_pow) (by omega) haddr_lt_D (by omega)
      obtain ⟨s3, hrun3, hs3_val, hs3_p⟩ : ∃ s3, runStraightLine st3 s2 = some s3 ∧
          s3 (-100 - 3 * (D_pow : Int) - (addr : Int)) = BitVec.ofNat W vm ∧
          ∀ x : Int, x ≠ -100 - 3 * (D_pow : Int) - (addr : Int) → x ≠ -50 → s3 x = s2 x := by
        refine ⟨slState st3 s2, runStraightLine_eq_slState _ (by decide) s2, ?_, fun x h1 h2 => ?_⟩
        · dsimp only [st3, slState, stepStraightLine]
          have h43 : s2 (-43) = BitVec.ofNat W vm :=
            (hs2_p (-43) (by omega) (by decide)).trans
              ((hs1_p (-43) (by omega) (by decide)).trans
                ((hs0_p (-43) (by omega) (by decide)).trans hm4_43))
          simp only [(by decide : (-43 : Int) ≠ -50), ↓reduceIte, ha3, h43]
        · dsimp only [st3, slState, stepStraightLine]
          simp only [ha3, h1, h2, ↓reduceIte]
      have hs3_pres : ∀ x : Int, x ≠ -50 →
          x ≠ -100 - (addr : Int) →
          x ≠ -100 - (D_pow : Int) - (addr : Int) →
          x ≠ -100 - 2 * (D_pow : Int) - (addr : Int) →
          x ≠ -100 - 3 * (D_pow : Int) - (addr : Int) →
          s3 x = m4 x := fun x h50 h0 h1 h2 h3 => by
        rw [hs3_p x h3 h50, hs2_p x h2 h50, hs1_p x h1 h50, hs0_p x h0 h50]
      refine RelocProg.runs_seq (Mid := fun x => x = s0)
        (RelocProg.runs_sl st0 m4 s0 hrun0 rfl) ?_
      intro y0 hy0; subst y0
      refine RelocProg.runs_seq (Mid := fun x => x = s1)
        (RelocProg.runs_sl st1 s0 s1 hrun1 rfl) ?_
      intro y1 hy1; subst y1
      refine RelocProg.runs_seq (Mid := fun x => x = s2)
        (RelocProg.runs_sl st2 s1 s2 hrun2 rfl) ?_
      intro y2 hy2; subst y2
      refine RelocProg.runs_sl st3 s2 s3 hrun3 ?_
      have hs3_reg : ∀ r : Int, -33 ≤ r → r ≤ -1 → s3 r = m4 r := fun r h1 h2 =>
        hs3_pres r (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨(hs3_reg (-31) (by omega) (by omega)).trans
          ((hm4_p (-31) (by decide)).trans ((hm3_m (-31) (by decide)).trans (hm31_Q hQ))),
        (hs3_reg (-2) (by omega) (by omega)).trans hSetup_m4.rOne,
        (hs3_reg (-8) (by omega) (by omega)).trans (by rw [hSetup_m4.rNblk, BitVec.ofInt_natCast]),
        fun _ => by simp,
        by simp only [(by decide : (-30 : Int) ≠ -36), (by decide : (-30 : Int) ≠ -31), ↓reduceIte]
           exact (hs3_reg (-30) (by omega) (by omega)).trans
             ((hm4_p (-30) (by decide)).trans ((hm3_m (-30) (by decide)).trans hm30_Q)),
        ?_, ?_⟩
      · intro off hoff
        have hstepQ : ∀ (v1 v2 : BitVec W) (x : Int), x ≠ -36 → x ≠ -31 →
            (if x = -36 then v1 else if x = -31 then v2 else s3 x) = s3 x :=
          fun _ _ _ h1 h2 => by simp only [h1, h2, ↓reduceIte]
        dsimp only
        rw [hstepQ _ _ (-100 - (off : Int)) (by omega) (by omega),
            hstepQ _ _ (-100 - (D_pow : Int) - (off : Int)) (by omega) (by omega),
            hstepQ _ _ (-100 - 2 * (D_pow : Int) - (off : Int)) (by omega) (by omega),
            hstepQ _ _ (-100 - 3 * (D_pow : Int) - (off : Int)) (by omega) (by omega)]
        by_cases hoff_eq : off = addr
        · rw [hoff_eq]
          have hs3_0 : s3 (-100 - (addr : Int)) = BitVec.ofNat W up := by
            rw [hs3_p _ (by omega) (by omega), hs2_p _ (by omega) (by omega),
                hs1_p _ (by omega) (by omega), hs0_val]
          have hs3_1 : s3 (-100 - (D_pow : Int) - (addr : Int)) = BitVec.ofNat W um := by
            rw [hs3_p _ (by omega) (by omega), hs2_p _ (by omega) (by omega), hs1_val]
          have hs3_2 : s3 (-100 - 2 * (D_pow : Int) - (addr : Int)) = BitVec.ofNat W vp := by
            rw [hs3_p _ (by omega) (by omega), hs2_val]
          have hs3_3 : s3 (-100 - 3 * (D_pow : Int) - (addr : Int)) = BitVec.ofNat W vm := hs3_val
          refine ⟨fun P hP' Q hQ' _ hPQ => ?_, fun hnot => ?_⟩
          · rcases interleaveDigits_inj hK₀ k hP' hQ' hP hQ hPQ with ⟨rfl, rfl⟩
            exact ⟨⟨up, um, hs3_0, hs3_1, hdpU⟩, ⟨vp, vm, hs3_2, hs3_3, hdpV⟩⟩
          · exact (hnot ⟨P_blk, hP, Q_blk, hQ, Or.inr ⟨rfl, Nat.lt_succ_self Q_blk⟩, rfl⟩).elim
        · have hs3_same0 : s3 (-100 - (off : Int)) = m (-100 - (off : Int)) :=
            (hs3_pres _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hm4_m _ (not_mem_phase4AllScratch (Or.inl (by omega))))
          have hs3_same1 : s3 (-100 - (D_pow : Int) - (off : Int)) = m (-100 - (D_pow : Int) - (off : Int)) :=
            (hs3_pres _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hm4_m _ (not_mem_phase4AllScratch (Or.inl (by omega))))
          have hs3_same2 : s3 (-100 - 2 * (D_pow : Int) - (off : Int)) = m (-100 - 2 * (D_pow : Int) - (off : Int)) :=
            (hs3_pres _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hm4_m _ (not_mem_phase4AllScratch (Or.inl (by omega))))
          have hs3_same3 : s3 (-100 - 3 * (D_pow : Int) - (off : Int)) = m (-100 - 3 * (D_pow : Int) - (off : Int)) :=
            (hs3_pres _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hm4_m _ (not_mem_phase4AllScratch (Or.inl (by omega))))
          rw [hs3_same0, hs3_same1, hs3_same2, hs3_same3]
          refine ⟨fun P hP' Q hQ' hv hPQ => ?_, fun hnot => ?_⟩
          · have hv_prev : vis P_blk Q_blk P Q := by
              dsimp [vis] at hv ⊢
              rcases hv with hlt | ⟨rfl, hq_lt⟩
              · exact Or.inl hlt
              · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq_lt) with hq' | rfl
                · exact Or.inr ⟨rfl, hq'⟩
                · exact (hoff_eq hPQ.symm).elim
            exact (hHeap_Q off hoff).1 P hP' Q hQ' hv_prev hPQ
          · apply (hHeap_Q off hoff).2
            rintro ⟨P, hP', Q, hQ', hv, hPQ⟩
            apply hnot ⟨P, hP', Q, hQ', ?_, hPQ⟩
            dsimp [vis] at hv ⊢; omega
      · intro a ha hdisj
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        have h31 : a ≠ -31 := fun h => ha (by subst h; decide)
        have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
        have hd0 := hdisj addr (by omega)
        have hd1 := hdisj (D_pow + addr) (by omega)
        have hd2 := hdisj (2 * D_pow + addr) (by omega)
        have hd3 := hdisj (3 * D_pow + addr) (by omega)
        simp only [h36, h31, ↓reduceIte]
        rw [hs3_pres a h50 (by omega) (by omega) (by omega) (by omega), hm4_m a ha]
        exact hpres_Q a ha hdisj
    · refine ⟨fun _ => by simp, ?_, ?_, ?_⟩
      · simp only [(by decide : (-30 : Int) ≠ -31), ↓reduceIte]; exact hm30_P hP
      · intro off hoff
        have h31 : ∀ x : Int, x ≠ -31 →
            (if x = -31 then BitVec.ofInt W 0 else m_P x) = m_P x :=
          fun _ h => by simp only [h, ↓reduceIte]
        dsimp only
        rw [h31 (-100 - (off : Int)) (by omega),
            h31 (-100 - (D_pow : Int) - (off : Int)) (by omega),
            h31 (-100 - 2 * (D_pow : Int) - (off : Int)) (by omega),
            h31 (-100 - 3 * (D_pow : Int) - (off : Int)) (by omega)]
        exact hHeap_P off hoff
      · intro a ha hdisj
        dsimp only
        simp only [show a ≠ -31 from fun h => ha (by subst h; decide), ↓reduceIte]
        exact hpres_P a ha hdisj
  · refine ⟨fun _ => by simp, ?_, ?_⟩
    · intro off hoff
      have h30 : ∀ x : Int, x ≠ -30 →
          (if x = -30 then BitVec.ofInt W 0 else m₀ x) = m₀ x :=
        fun _ h => by simp only [h, ↓reduceIte]
      dsimp only
      rw [h30 (-100 - (off : Int)) (by omega),
          h30 (-100 - (D_pow : Int) - (off : Int)) (by omega),
          h30 (-100 - 2 * (D_pow : Int) - (off : Int)) (by omega),
          h30 (-100 - 3 * (D_pow : Int) - (off : Int)) (by omega)]
      refine ⟨fun P _ Q _ hv => by dsimp [vis] at hv; omega, fun _ => ?_⟩
      refine ⟨hZeroHeap off (by omega), ?_, ?_, ?_⟩
      · rw [show -100 - (D_pow : Int) - (off : Int) = -100 - ((D_pow + off : ℕ) : Int) by push_cast; ring]
        exact hZeroHeap _ (by omega)
      · rw [show -100 - 2 * (D_pow : Int) - (off : Int) = -100 - ((2 * D_pow + off : ℕ) : Int) by push_cast; ring]
        exact hZeroHeap _ (by omega)
      · rw [show -100 - 3 * (D_pow : Int) - (off : Int) = -100 - ((3 * D_pow + off : ℕ) : Int) by push_cast; ring]
        exact hZeroHeap _ (by omega)
    · intro a ha _
      have h30 : a ≠ -30 := fun h => ha (by subst h; decide)
      simp [h30]

/-! ### Phase 8: Target-slot extraction, exact `scale^k` division, and output matrix writeback -/

lemma paddedBlockSum_eq_matMul {n K₀ k B : ℕ} (hK₀ : 0 < K₀) (hB : 0 < B)
    (hcover : n ≤ K₀ ^ k * B)
    (A B_mat : Fin n → Fin n → ℤ) {row col : ℕ} (hrow : row < n) (hcol : col < n) :
    let I_blk := row / B
    let r : Fin B := ⟨row % B, Nat.mod_lt row hB⟩
    let K_blk := col / B
    let c : Fin B := ⟨col % B, Nat.mod_lt col hB⟩
    (∑ Q_blk ∈ Finset.range (K₀ ^ k), ∑ l₀ : Fin B,
      blockGridAt A K₀ k B (interleaveDigits K₀ k I_blk Q_blk) r l₀ *
      blockGridAt B_mat K₀ k B (interleaveDigits K₀ k Q_blk K_blk) l₀ c) =
    ∑ l : Fin n, A ⟨row, hrow⟩ l * B_mat l ⟨col, hcol⟩ := by
  intro I_blk r K_blk c
  have hI : I_blk < K₀ ^ k :=
    (Nat.div_lt_iff_lt_mul hB).mpr (lt_of_lt_of_le hrow hcover)
  have hK : K_blk < K₀ ^ k :=
    (Nat.div_lt_iff_lt_mul hB).mpr (lt_of_lt_of_le hcol hcover)
  have hIr : I_blk * B + r.1 = row := Nat.div_add_mod' row B
  have hKc : K_blk * B + c.1 = col := Nat.div_add_mod' col B
  have hrw :
      (∑ Q_blk ∈ Finset.range (K₀ ^ k), ∑ l₀ : Fin B,
        blockGridAt A K₀ k B (interleaveDigits K₀ k I_blk Q_blk) r l₀ *
        blockGridAt B_mat K₀ k B (interleaveDigits K₀ k Q_blk K_blk) l₀ c) =
      ∑ Q_blk ∈ Finset.range (K₀ ^ k), ∑ l₀ : Fin B,
        paddedMatEntry A B I_blk Q_blk r l₀ * paddedMatEntry B_mat B Q_blk K_blk l₀ c := by
    refine Finset.sum_congr rfl fun Q_blk hQ => ?_
    rw [Finset.mem_range] at hQ
    refine Finset.sum_congr rfl fun l₀ _ => ?_
    rw [blockGridAt_interleave (B := B) hK₀ A hI hQ,
        blockGridAt_interleave (B := B) hK₀ B_mat hQ hK]
  rw [hrw, ← Finset.sum_product']
  let S_all : Finset (ℕ × Fin B) := Finset.range (K₀ ^ k) ×ˢ Finset.univ
  rw [show (Finset.range (K₀ ^ k) ×ˢ (Finset.univ : Finset (Fin B))) = S_all from rfl,
      ← Finset.sum_filter_add_sum_filter_not S_all (fun p : ℕ × Fin B => p.1 * B + p.2.1 < n)]
  have hzero :
      (∑ x ∈ S_all.filter (fun p : ℕ × Fin B => ¬ (p.1 * B + p.2.1 < n)),
        paddedMatEntry A B I_blk x.1 r x.2 * paddedMatEntry B_mat B x.1 K_blk x.2 c) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hnot : ¬ (x.1 * B + x.2.1 < n) := (Finset.mem_filter.mp hx).2
    have hA0 : paddedMatEntry A B I_blk x.1 r x.2 = 0 := by
      unfold paddedMatEntry; simp [hnot]
    rw [hA0, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij'
    (fun p hp => (⟨p.1 * B + p.2.1, (Finset.mem_filter.mp hp).2⟩ : Fin n))
    (fun l _ => (l.1 / B, (⟨l.1 % B, Nat.mod_lt l.1 hB⟩ : Fin B)))
    (fun _ _ => Finset.mem_univ _)
    (fun l _ => by
      dsimp only [S_all]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, and_true]
      exact ⟨(Nat.div_lt_iff_lt_mul hB).mpr (lt_of_lt_of_le l.2 hcover),
        by rw [Nat.div_add_mod' l.1 B]; exact l.2⟩)
    (fun p hp => by
      rcases p with ⟨Q, l₀⟩
      dsimp only
      have hd : (Q * B + l₀.1) / B = Q := by
        rw [Nat.mul_comm Q B, Nat.mul_add_div hB, Nat.div_eq_of_lt l₀.2, add_zero]
      have hm : (Q * B + l₀.1) % B = l₀.1 := by
        rw [Nat.mul_comm Q B, Nat.mul_add_mod, Nat.mod_eq_of_lt l₀.2]
      exact Prod.ext hd (Fin.ext hm))
    (fun l _ => Fin.ext (Nat.div_add_mod' l.1 B))
    (fun p hp => by
      have hlt : p.1 * B + p.2.1 < n := (Finset.mem_filter.mp hp).2
      have hA_eq : paddedMatEntry A B I_blk p.1 r p.2 = A ⟨row, hrow⟩ ⟨p.1 * B + p.2.1, hlt⟩ := by
        unfold paddedMatEntry
        have hcond : I_blk * B + r.1 < n ∧ p.1 * B + p.2.1 < n := ⟨by rw [hIr]; exact hrow, hlt⟩
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        have hfin : (⟨I_blk * B + r.1, hcond.1⟩ : Fin n) = ⟨row, hrow⟩ := Fin.ext hIr
        rw [hfin]
      have hB_eq : paddedMatEntry B_mat B p.1 K_blk p.2 c =
          B_mat ⟨p.1 * B + p.2.1, hlt⟩ ⟨col, hcol⟩ := by
        unfold paddedMatEntry
        have hcond : p.1 * B + p.2.1 < n ∧ K_blk * B + c.1 < n := ⟨hlt, by rw [hKc]; exact hcol⟩
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        have hfin : (⟨K_blk * B + c.1, hcond.2⟩ : Fin n) = ⟨col, hcol⟩ := Fin.ext hKc
        rw [hfin]
      rw [hA_eq, hB_eq])

/-- Inner `(row, col)` body of Phase 8: maps `(row, col)` to `(I_blk, r)` and `(K_blk, c)` via
`.udiv`, computes `addr = interleaveDigits K₀ k I_blk K_blk`, extracts target slot `(r, c)` from
`(Zp[addr], Zm[addr])`, divides the signed integer by `scale ^ k`, and writes `mem[1 + 2 n² + idx]`. -/
def phase8CellProg (K₀ : ℕ) : RelocProg :=
  let divRem : List StdInstr :=
    [.udiv (-48) (-30) (-6), .mul (-50) (-48) (-6), .sub (-32) (-30) (-50),
     .udiv (-49) (-31) (-6), .mul (-50) (-49) (-6), .sub (-33) (-31) (-50)]
  let ldZp : List StdInstr := [.sub (-50) (-25) (-47), .load (-40) (-50)]
  let ldZm : List StdInstr := [.sub (-50) (-26) (-47), .load (-41) (-50)]
  let shExt : List StdInstr :=
    [.mul (-46) (-33) (-6), .add (-46) (-46) (-32), .mul (-46) (-46) (-19),
     .add (-46) (-46) (-38), .mul (-46) (-46) (-13),
     .shr (-40) (-40) (-46), .bitAnd (-40) (-40) (-14),
     .shr (-41) (-41) (-46), .bitAnd (-41) (-41) (-14)]
  let divSign : RelocProg :=
    RelocProg.ifLt (-40) (-41) (-36) (-3)
      (RelocProg.sl [.sub (-50) (-41) (-40), .udiv (-50) (-50) (-12), .sub (-51) (-1) (-50)])
      (RelocProg.sl [.sub (-50) (-40) (-41), .udiv (-51) (-50) (-12)])
  let addrOut : List StdInstr :=
    [.mul (-50) (-30) (-4), .add (-50) (-50) (-31), .add (-50) (-18) (-50)]
  let doStore : List StdInstr := [.store (-50) (-51)]
  (RelocProg.sl divRem).seq
    ((interleaveProg K₀).seq
      ((RelocProg.sl ldZp).seq
        ((RelocProg.sl ldZm).seq
          ((RelocProg.sl shExt).seq
            (divSign.seq
              ((RelocProg.sl addrOut).seq (RelocProg.sl doStore)))))))

/-- Phase 8: unpacks all `n × n` entries of `A * B` into `mem[1 + 2 n² .. 3 n²]`. -/
def phase8UnpackProg (K₀ : ℕ) : RelocProg :=
  (RelocProg.sl [.sub (-38) (-6) (-2)]).seq
    (RelocProg.forLoop (-30) (-2) (-4) (-36)
      (RelocProg.forLoop (-31) (-2) (-4) (-36) (phase8CellProg K₀)))

private def phase8CellScratch : Finset Int :=
  {-32, -33, -34, -36, -40, -41, -46, -47, -48, -49, -50, -51, -52, -53, -54, -55, -56}

private lemma not_mem_phase8CellScratch {a : Int} (ha : a ≤ -100 ∨ -31 ≤ a) :
    a ∉ phase8CellScratch := by
  intro h
  simp only [phase8CellScratch, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private lemma mem_phase8CellScratch_of_interleave {a : Int} (h : a ∈ interleaveScratch) :
    a ∈ phase8CellScratch := by
  revert a; decide
private lemma runs_phase8CellProg {W n K₀ r₀ scale B k S M_7 : ℕ}
    (hK₀ : 0 < K₀) (hB_pos : 0 < B) (hscale_pos : 0 < scale)
    (hcover : n ≤ K₀ ^ k * B)
    (hKW : K₀ * K₀ < 2 ^ W)
    (hkW : 2 * (k + 2) ≤ 2 ^ W)
    (hBW : B < 2 ^ W)
    (hpackW : B * B * (2 * B - 1) * S ≤ W)
    (hW_mem : 2 * (1 + 3 * (n * n) + 4) ≤ 2 ^ W)
    (hDW : 2 * (100 + 8 * ((max (K₀ * K₀) (max r₀ 2)) ^ k) + 4) ≤ 2 ^ W)
    (hM7_S : M_7 < 2 ^ S)
    (hM7_W : 2 * (M_7 + 4) ≤ 2 ^ W)
    (hscale_W : scale ^ k < 2 ^ W)
    {Z_dec : ℕ → Fin B → Fin B → ℤ} {entry : ℤ}
    {row col : ℕ} (hrow : row < n) (hcol : col < n)
    (hZ_ident :
      Z_dec (interleaveDigits K₀ k (row / B) (col / B))
        ⟨row % B, Nat.mod_lt row hB_pos⟩ ⟨col % B, Nat.mod_lt col hB_pos⟩ =
      ((scale : ℤ) ^ k) * entry)
    (m₀ : Int → BitVec W)
    (hSetup : SetupRegs W n K₀ r₀ scale B k S m₀)
    (hm30 : m₀ (-30) = BitVec.ofNat W row)
    (hm31 : m₀ (-31) = BitVec.ofNat W col)
    (hm38 : m₀ (-38) = BitVec.ofNat W (B - 1))
    (hZ_heap : ∀ addr < (K₀ * K₀) ^ k,
      ∃ zp zm : ℕ,
        m₀ (-100 - 4 * (((max (K₀ * K₀) (max r₀ 2)) ^ k : ℕ) : Int) - (addr : Int)) =
          BitVec.ofNat W zp ∧
        m₀ (-100 - 5 * (((max (K₀ * K₀) (max r₀ 2)) ^ k : ℕ) : Int) - (addr : Int)) =
          BitVec.ofNat W zm ∧
        DualPacked (packTarget (2 ^ S) B B) M_7 zp zm (Z_dec addr)) :
    let outAddr : Int := ((1 + 2 * (n * n) + (row * n + col) : ℕ) : Int)
    RelocRunsWithin (phase8CellProg K₀) (38 + 17 * k) m₀ fun m' =>
      m' outAddr = BitVec.ofInt W entry ∧
      ∀ a : Int, a ∉ phase8CellScratch → a ≠ outAddr → m' a = m₀ a := by
  intro outAddr
  unfold phase8CellProg
  let D_pow := (max (K₀ * K₀) (max r₀ 2)) ^ k
  have hM_le_D : (K₀ * K₀) ^ k ≤ D_pow := Nat.pow_le_pow_left (le_max_left _ _) k
  have hNblk_le_D : K₀ ^ k ≤ D_pow :=
    le_trans (Nat.pow_le_pow_left (Nat.le_mul_self K₀) k) hM_le_D
  have hn_lt_W : n < 2 ^ W := by
    have : n ≤ n * n := Nat.le_mul_self n
    omega
  have hneg_toInt : (BitVec.ofInt W (-1)).toInt < 0 := by
    rw [toInt_ofInt_of_two_mul_le (by simp; omega)]; omega
  let I_blk := row / B
  let r := row % B
  let K_blk := col / B
  let c := col % B
  have hI : I_blk < K₀ ^ k := (Nat.div_lt_iff_lt_mul hB_pos).mpr (lt_of_lt_of_le hrow hcover)
  have hK : K_blk < K₀ ^ k := (Nat.div_lt_iff_lt_mul hB_pos).mpr (lt_of_lt_of_le hcol hcover)
  have hr : r < B := Nat.mod_lt row hB_pos
  have hc : c < B := Nat.mod_lt col hB_pos
  have hT : 6 + ((9 + 17 * k) + (2 + (2 + (9 + ((3 + max 3 2) + (3 + 1)))))) ≤ 38 + 17 * k := by
    have : max 3 2 = 3 := by decide
    rw [this]; omega
  apply RelocRunsWithin.mono hT (fun _ h => h)
  -- 1. `divRem` (opaque `m1` to avoid context scan overhead)
  let divRem : List StdInstr :=
    [.udiv (-48) (-30) (-6), .mul (-50) (-48) (-6), .sub (-32) (-30) (-50),
     .udiv (-49) (-31) (-6), .mul (-50) (-49) (-6), .sub (-33) (-31) (-50)]
  have hrow_lt_W : row < 2 ^ W := lt_trans hrow hn_lt_W
  have hcol_lt_W : col < 2 ^ W := lt_trans hcol hn_lt_W
  obtain ⟨m1, hrun1, hm1_48, hm1_32, hm1_49, hm1_33, hm1_p⟩ :
      ∃ m1, runStraightLine divRem m₀ = some m1 ∧
        m1 (-48) = BitVec.ofNat W I_blk ∧
        m1 (-32) = BitVec.ofNat W r ∧
        m1 (-49) = BitVec.ofNat W K_blk ∧
        m1 (-33) = BitVec.ofNat W c ∧
        ∀ a : Int, a ∉ ({-32, -33, -48, -49, -50} : Finset Int) → m1 a = m₀ a := by
    refine ⟨slState divRem m₀, runStraightLine_eq_slState _ (by decide) m₀,
      ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · dsimp only [divRem, slState, stepStraightLine]
      change BitVec.ofNat W ((m₀ (-30)).toNat / (m₀ (-6)).toNat) = _
      rw [hm30, hSetup.rB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrow_lt_W,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBW]
    · dsimp only [divRem, slState, stepStraightLine]
      change m₀ (-30) - BitVec.ofNat W ((m₀ (-30)).toNat / (m₀ (-6)).toNat) * m₀ (-6) = _
      rw [hm30, hSetup.rB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrow_lt_W,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBW, ← BitVec.ofNat_mul]
      have hsplit : BitVec.ofNat W row = BitVec.ofNat W (row / B * B) + BitVec.ofNat W r := by
        dsimp only [r]; rw [← BitVec.ofNat_add, Nat.div_add_mod']
      rw [hsplit, add_sub_cancel_left]
    · dsimp only [divRem, slState, stepStraightLine]
      change BitVec.ofNat W ((m₀ (-31)).toNat / (m₀ (-6)).toNat) = _
      rw [hm31, hSetup.rB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcol_lt_W,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBW]
    · dsimp only [divRem, slState, stepStraightLine]
      change m₀ (-31) - BitVec.ofNat W ((m₀ (-31)).toNat / (m₀ (-6)).toNat) * m₀ (-6) = _
      rw [hm31, hSetup.rB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcol_lt_W,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBW, ← BitVec.ofNat_mul]
      have hsplit : BitVec.ofNat W col = BitVec.ofNat W (col / B * B) + BitVec.ofNat W c := by
        dsimp only [c]; rw [← BitVec.ofNat_add, Nat.div_add_mod']
      rw [hsplit, add_sub_cancel_left]
    · have h32 : a ≠ -32 := fun h => ha (by subst h; decide)
      have h33 : a ≠ -33 := fun h => ha (by subst h; decide)
      have h48 : a ≠ -48 := fun h => ha (by subst h; decide)
      have h49 : a ≠ -49 := fun h => ha (by subst h; decide)
      have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
      dsimp only [divRem, slState, stepStraightLine]
      simp only [h33, h50, h49, h32, h48, ↓reduceIte]
  refine RelocProg.runs_seq (Mid := fun x => x = m1)
    (RelocProg.runs_sl divRem m₀ m1 hrun1 rfl) ?_
  intro x1 hx1; subst x1
  -- 2. `interleaveProg K₀`
  let addr := interleaveDigits K₀ k I_blk K_blk
  have haddr_lt_M : addr < (K₀ * K₀) ^ k := interleaveDigits_lt hK₀ k I_blk K_blk
  have haddr_lt_D : addr < D_pow := lt_of_lt_of_le haddr_lt_M hM_le_D
  refine RelocProg.runs_seq
    (runs_interleaveProg hK₀ (by omega) hKW (by omega) (by omega) (by omega) m1
      ((hm1_p (-1) (by decide)).trans hSetup.rZero)
      ((hm1_p (-2) (by decide)).trans hSetup.rOne)
      (by rw [hm1_p (-3) (by decide), hSetup.rNeg]; exact hneg_toInt)
      ((hm1_p (-7) (by decide)).trans hSetup.rk)
      hm1_48 hm1_49) ?_
  intro m2 ⟨hm2_47, hm2_p⟩
  have hm2_32 : m2 (-32) = BitVec.ofNat W r := (hm2_p (-32) (by decide)).trans hm1_32
  have hm2_33 : m2 (-33) = BitVec.ofNat W c := (hm2_p (-33) (by decide)).trans hm1_33
  have hm2_base : ∀ a : Int, a ∉ phase8CellScratch → m2 a = m₀ a := fun a ha =>
    (hm2_p a (fun h => ha (mem_phase8CellScratch_of_interleave h))).trans
      (hm1_p a (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
                   exact ha (by simp only [phase8CellScratch, Finset.mem_insert, Finset.mem_singleton]; omega)))
  -- 3. `ldZp` and `ldZm`
  rcases hZ_heap addr haddr_lt_M with ⟨zp, zm, hzp_mem, hzm_mem, hdpZ⟩
  let ldZp : List StdInstr := [.sub (-50) (-25) (-47), .load (-40) (-50)]
  let ldZm : List StdInstr := [.sub (-50) (-26) (-47), .load (-41) (-50)]
  have haZp : (m2 (-25) - m2 (-47)).toInt = -100 - 4 * (D_pow : Int) - (addr : Int) := by
    have h25 := hSetup.rHeap 4 (by decide)
    rw [show (-(21 + ((4 : ℕ) : Int)) : Int) = -25 by decide,
        show (((4 : ℕ) : Int)) = 4 from rfl] at h25
    rw [hm2_base (-25) (not_mem_phase8CellScratch (Or.inr (by decide))), h25, hm2_47]
    exact yates_addr_toInt (D_pow := D_pow) (by clear * -; omega) haddr_lt_D (by clear * - hDW; omega)
  obtain ⟨l0, hrun_l0, hl0_40, hl0_p⟩ : ∃ l0, runStraightLine ldZp m2 = some l0 ∧
      l0 (-40) = BitVec.ofNat W zp ∧
      ∀ a : Int, a ≠ -40 → a ≠ -50 → l0 a = m2 a := by
    refine ⟨slState ldZp m2, runStraightLine_eq_slState _ (by decide) m2, ?_, fun a h1 h2 => ?_⟩
    · have hne50 : -100 - 4 * (D_pow : Int) - (addr : Int) ≠ -50 := by clear * -; omega
      dsimp only [ldZp, slState, stepStraightLine]
      simp only [↓reduceIte]
      rw [haZp]
      simp only [hne50, ↓reduceIte]
      exact (hm2_base _ (not_mem_phase8CellScratch (Or.inl (by clear * -; omega)))).trans hzp_mem
    · dsimp only [ldZp, slState, stepStraightLine]
      simp only [h1, h2, ↓reduceIte]
  have haZm : (l0 (-26) - l0 (-47)).toInt = -100 - 5 * (D_pow : Int) - (addr : Int) := by
    have h26 := hSetup.rHeap 5 (by decide)
    rw [show (-(21 + ((5 : ℕ) : Int)) : Int) = -26 by decide,
        show (((5 : ℕ) : Int)) = 5 from rfl] at h26
    rw [hl0_p (-26) (by decide) (by decide),
        hm2_base (-26) (not_mem_phase8CellScratch (Or.inr (by decide))), h26,
        hl0_p (-47) (by decide) (by decide), hm2_47]
    exact yates_addr_toInt (D_pow := D_pow) (by clear * -; omega) haddr_lt_D (by clear * - hDW; omega)
  obtain ⟨l1, hrun_l1, hl1_41, hl1_p⟩ : ∃ l1, runStraightLine ldZm l0 = some l1 ∧
      l1 (-41) = BitVec.ofNat W zm ∧
      ∀ a : Int, a ≠ -41 → a ≠ -50 → l1 a = l0 a := by
    refine ⟨slState ldZm l0, runStraightLine_eq_slState _ (by decide) l0, ?_, fun a h1 h2 => ?_⟩
    · have hne50 : -100 - 5 * (D_pow : Int) - (addr : Int) ≠ -50 := by clear * -; omega
      dsimp only [ldZm, slState, stepStraightLine]
      simp only [↓reduceIte]
      rw [haZm]
      simp only [hne50, ↓reduceIte]
      rw [hl0_p _ (by clear * -; omega) (by clear * -; omega)]
      exact (hm2_base _ (not_mem_phase8CellScratch (Or.inl (by clear * -; omega)))).trans hzm_mem
    · dsimp only [ldZm, slState, stepStraightLine]
      simp only [h1, h2, ↓reduceIte]
  refine RelocProg.runs_seq (Mid := fun x => x = l0)
    (RelocProg.runs_sl ldZp m2 l0 hrun_l0 rfl) ?_
  intro y0 hy0; subst y0
  refine RelocProg.runs_seq (Mid := fun x => x = l1)
    (RelocProg.runs_sl ldZm l0 l1 hrun_l1 rfl) ?_
  intro y1 hy1; subst y1
  -- 4. `shExt` (opaque `m3`)
  rcases hdpZ with ⟨Zp, Zm, rfl, rfl, hbZ, hdZ⟩
  let r_fin : Fin B := ⟨r, hr⟩
  let c_fin : Fin B := ⟨c, hc⟩
  let shExt : List StdInstr :=
    [.mul (-46) (-33) (-6), .add (-46) (-46) (-32), .mul (-46) (-46) (-19),
     .add (-46) (-46) (-38), .mul (-46) (-46) (-13),
     .shr (-40) (-40) (-46), .bitAnd (-40) (-40) (-14),
     .shr (-41) (-41) (-46), .bitAnd (-41) (-41) (-14)]
  have hl1_base : ∀ a : Int, a ∉ phase8CellScratch → l1 a = m₀ a := fun a ha => by
    rw [hl1_p a (fun h => ha (by subst h; decide)) (fun h => ha (by subst h; decide)),
        hl0_p a (fun h => ha (by subst h; decide)) (fun h => ha (by subst h; decide))]
    exact hm2_base a ha
  have hsh_lt : targetSlot B B r_fin c_fin * S < 2 ^ W := by
    have hts : targetSlot B B r_fin c_fin < B * B * (2 * B - 1) := targetSlot_lt hB_pos r_fin c_fin
    have hle : targetSlot B B r_fin c_fin * S ≤ W :=
      le_trans (Nat.mul_le_mul_right S (le_of_lt hts)) hpackW
    exact lt_of_le_of_lt hle Nat.lt_two_pow_self
  have hl1_40 : l1 (-40) = BitVec.ofNat W (packTarget (2 ^ S) B B Zp) :=
    (hl1_p (-40) (by decide) (by decide)).trans hl0_40
  have hl1_32 : l1 (-32) = BitVec.ofNat W r :=
    (hl1_p (-32) (by decide) (by decide)).trans ((hl0_p (-32) (by decide) (by decide)).trans hm2_32)
  have hl1_33 : l1 (-33) = BitVec.ofNat W c :=
    (hl1_p (-33) (by decide) (by decide)).trans ((hl0_p (-33) (by decide) (by decide)).trans hm2_33)
  have hl1_38 : l1 (-38) = BitVec.ofNat W (B - 1) :=
    (hl1_base (-38) (by decide)).trans hm38
  have hsh_bv : (((l1 (-33) * l1 (-6) + l1 (-32)) * l1 (-19) + l1 (-38)) * l1 (-13)).toNat =
      targetSlot B B r_fin c_fin * S := by
    rw [hl1_33, hl1_base (-6) (by decide), hSetup.rB, hl1_32,
        hl1_base (-19) (by decide), hSetup.rTwoB1, hl1_38,
        hl1_base (-13) (by decide), hSetup.rS]
    simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    have hts_eq : ((c * B + r) * (2 * B - 1) + (B - 1)) * S = targetSlot B B r_fin c_fin * S := rfl
    rw [hts_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh_lt]
  obtain ⟨m3, hrun3, hm3_40, hm3_41, hm3_base⟩ :
      ∃ m3, runStraightLine shExt l1 = some m3 ∧
        m3 (-40) = BitVec.ofNat W (Zp r_fin c_fin) ∧
        m3 (-41) = BitVec.ofNat W (Zm r_fin c_fin) ∧
        ∀ a : Int, a ∉ phase8CellScratch → m3 a = m₀ a := by
    refine ⟨slState shExt l1, runStraightLine_eq_slState _ (by decide) l1, ?_, ?_, fun a ha => ?_⟩
    · dsimp only [shExt, slState, stepStraightLine]
      change ((l1 (-40) >>>
        ((((l1 (-33) * l1 (-6) + l1 (-32)) * l1 (-19) + l1 (-38)) * l1 (-13)).toNat)) &&& l1 (-14)) = _
      rw [hsh_bv, hl1_40, hl1_base (-14) (by decide), hSetup.rSlotMask]
      exact bitvec_extract_packTarget hB_pos hB_pos hpackW
        (fun i j => lt_of_le_of_lt (hbZ i j).1 hM7_S) r_fin c_fin
    · dsimp only [shExt, slState, stepStraightLine]
      change ((l1 (-41) >>>
        ((((l1 (-33) * l1 (-6) + l1 (-32)) * l1 (-19) + l1 (-38)) * l1 (-13)).toNat)) &&& l1 (-14)) = _
      rw [hsh_bv, hl1_41, hl1_base (-14) (by decide), hSetup.rSlotMask]
      exact bitvec_extract_packTarget hB_pos hB_pos hpackW
        (fun i j => lt_of_le_of_lt (hbZ i j).2 hM7_S) r_fin c_fin
    · have h1 : a ≠ -40 := fun h => ha (by subst h; decide)
      have h2 : a ≠ -41 := fun h => ha (by subst h; decide)
      have h3 : a ≠ -46 := fun h => ha (by subst h; decide)
      dsimp only [shExt, slState, stepStraightLine]
      simp only [h2, h1, h3, ↓reduceIte]
      exact hl1_base a ha
  refine RelocProg.runs_seq (Mid := fun x => x = m3)
    (RelocProg.runs_sl shExt l1 m3 hrun3 rfl) ?_
  intro x3 hx3; subst x3
  -- 5. `divSign`
  let zp_rc := Zp r_fin c_fin
  let zm_rc := Zm r_fin c_fin
  let S_k := scale ^ k
  have hSk_pos : 0 < S_k := Nat.pow_pos hscale_pos
  have hzp_le : zp_rc ≤ M_7 := (hbZ r_fin c_fin).1
  have hzm_le : zm_rc ≤ M_7 := (hbZ r_fin c_fin).2
  have hdiff_int : (zp_rc : ℤ) - (zm_rc : ℤ) = (S_k : ℤ) * entry := by
    have hd := (hdZ r_fin c_fin).symm.trans hZ_ident
    dsimp [zp_rc, zm_rc, S_k]; exact hd
  have hsub_40_41 : (m3 (-40) - m3 (-41)).toInt = (S_k : ℤ) * entry := by
    rw [hm3_40, hm3_41,
        ← BitVec.ofInt_natCast W zp_rc, ← BitVec.ofInt_natCast W zm_rc, ← bitvec_ofInt_sub]
    have hto : (BitVec.ofInt W ((zp_rc : ℤ) - (zm_rc : ℤ))).toInt = (zp_rc : ℤ) - (zm_rc : ℤ) := by
      apply toInt_ofInt_of_two_mul_le
      have h1 : ((zp_rc : ℤ) - (zm_rc : ℤ)).natAbs ≤ M_7 := by clear * - hzp_le hzm_le; omega
      clear * - h1 hM7_W; omega
    rw [hto, hdiff_int]
  refine RelocProg.runs_seq
    (Mid := fun m4 => m4 (-51) = BitVec.ofInt W entry ∧ ∀ a : Int, a ∉ phase8CellScratch → m4 a = m₀ a)
    (?_) ?_
  · by_cases hentry_neg : entry < 0
    · have hlt : (m3 (-40) - m3 (-41)).toInt < 0 := by
        rw [hsub_40_41]; exact Int.mul_neg_of_pos_of_neg (by exact_mod_cast hSk_pos) hentry_neg
      refine RelocProg.runs_ifLt_true (-40) (-41) (-36) (-3) _ _ hlt ?_
      let m_if : Int → BitVec W := fun x => if x = -36 then m3 (-40) - m3 (-41) else m3 x
      let br : List StdInstr :=
        [.sub (-50) (-41) (-40), .udiv (-50) (-50) (-12), .sub (-51) (-1) (-50)]
      let m4 := slState br m_if
      refine RelocProg.runs_sl br m_if m4 (runStraightLine_eq_slState _ (by decide) m_if) ?_
      have hzp_le_zm : zp_rc ≤ zm_rc := by
        have h1 : (zp_rc : ℤ) - (zm_rc : ℤ) < 0 := by
          rw [hdiff_int]; exact Int.mul_neg_of_pos_of_neg (by exact_mod_cast hSk_pos) hentry_neg
        clear * - h1; omega
      have hsub_nat : zm_rc - zp_rc = (-entry).toNat * S_k := by
        apply Nat.cast_injective (R := ℤ)
        push_cast [Nat.cast_sub hzp_le_zm]
        have h1 : ((-entry).toNat : ℤ) = -entry :=
          Int.toNat_of_nonneg (by clear * - hentry_neg; omega)
        rw [h1]; clear * - hdiff_int; linarith
      have hsub_lt_W : zm_rc - zp_rc < 2 ^ W := by clear * - hzm_le hM7_W; omega
      refine ⟨?_, fun a ha => ?_⟩
      · dsimp only [m4, br, slState, stepStraightLine, m_if]
        change m3 (-1) - BitVec.ofNat W (((m3 (-41) - m3 (-40)).toNat) / (m3 (-12)).toNat) = _
        have hbv_sub : m3 (-41) - m3 (-40) = BitVec.ofNat W (zm_rc - zp_rc) := by
          rw [hm3_41, hm3_40]
          change BitVec.ofNat W zm_rc - BitVec.ofNat W zp_rc = _
          conv_lhs => rw [← Nat.add_sub_of_le hzp_le_zm, BitVec.ofNat_add]
          exact add_sub_cancel_left _ _
        rw [hm3_base (-1) (not_mem_phase8CellScratch (Or.inr (by decide))), hSetup.rZero,
            hbv_sub, hm3_base (-12) (not_mem_phase8CellScratch (Or.inr (by decide))), hSetup.rScale,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt_W,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscale_W,
            hsub_nat, Nat.mul_div_cancel _ hSk_pos,
            ← BitVec.ofInt_natCast W (-entry).toNat, ← bitvec_ofInt_sub]
        congr 1
        have h1 : ((-entry).toNat : ℤ) = -entry :=
          Int.toNat_of_nonneg (by clear * - hentry_neg; omega)
        clear * - h1; omega
      · have h51 : a ≠ -51 := fun h => ha (by subst h; decide)
        have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        dsimp only [m4, br, slState, stepStraightLine, m_if]
        simp only [h51, h50, h36, ↓reduceIte]
        exact hm3_base a ha
    · have hentry_nn : 0 ≤ entry := by clear * - hentry_neg; omega
      have hnot : ¬ ((m3 (-40) - m3 (-41)).toInt < 0) := by
        rw [hsub_40_41]
        have h1 : (0 : ℤ) ≤ (S_k : ℤ) * entry := Int.mul_nonneg (by positivity) hentry_nn
        clear * - h1; omega
      refine RelocProg.runs_ifLt_false (-40) (-41) (-36) (-3) _ _ hnot ?_
      let m_if : Int → BitVec W := fun x => if x = -36 then m3 (-40) - m3 (-41) else m3 x
      let br : List StdInstr := [.sub (-50) (-40) (-41), .udiv (-51) (-50) (-12)]
      let m4 := slState br m_if
      refine RelocProg.runs_sl br m_if m4 (runStraightLine_eq_slState _ (by decide) m_if) ?_
      have hzm_le_zp : zm_rc ≤ zp_rc := by
        have h1 : (0 : ℤ) ≤ (zp_rc : ℤ) - (zm_rc : ℤ) := by
          rw [hdiff_int]; exact Int.mul_nonneg (by positivity) hentry_nn
        clear * - h1; omega
      have hsub_nat : zp_rc - zm_rc = entry.toNat * S_k := by
        apply Nat.cast_injective (R := ℤ)
        push_cast [Nat.cast_sub hzm_le_zp]
        have h1 : (entry.toNat : ℤ) = entry := Int.toNat_of_nonneg hentry_nn
        rw [h1]; clear * - hdiff_int; linarith
      have hsub_lt_W : zp_rc - zm_rc < 2 ^ W := by clear * - hzp_le hM7_W; omega
      refine ⟨by dsimp only [m4, br, slState, stepStraightLine, m_if]
                 simp only [(by decide : (-3 : Int) ≠ -51), (by decide : (-3 : Int) ≠ -50),
                   (by decide : (-3 : Int) ≠ -36), ↓reduceIte]
                 rw [hm3_base (-3) (not_mem_phase8CellScratch (Or.inr (by decide))), hSetup.rNeg]
                 exact hneg_toInt,
        ?_, fun a ha => ?_⟩
      · dsimp only [m4, br, slState, stepStraightLine, m_if]
        change BitVec.ofNat W (((m3 (-40) - m3 (-41)).toNat) / (m3 (-12)).toNat) = _
        have hbv_sub : m3 (-40) - m3 (-41) = BitVec.ofNat W (zp_rc - zm_rc) := by
          rw [hm3_40, hm3_41]
          change BitVec.ofNat W zp_rc - BitVec.ofNat W zm_rc = _
          conv_lhs => rw [← Nat.add_sub_of_le hzm_le_zp, BitVec.ofNat_add]
          exact add_sub_cancel_left _ _
        rw [hbv_sub, hm3_base (-12) (not_mem_phase8CellScratch (Or.inr (by decide))), hSetup.rScale,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt_W,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscale_W,
            hsub_nat, Nat.mul_div_cancel _ hSk_pos]
        have hentry_cast : (entry.toNat : ℤ) = entry := Int.toNat_of_nonneg hentry_nn
        exact (BitVec.ofInt_natCast W entry.toNat).symm.trans (congrArg (BitVec.ofInt W) hentry_cast)
      · have h51 : a ≠ -51 := fun h => ha (by subst h; decide)
        have h50 : a ≠ -50 := fun h => ha (by subst h; decide)
        have h36 : a ≠ -36 := fun h => ha (by subst h; decide)
        dsimp only [m4, br, slState, stepStraightLine, m_if]
        simp only [h51, h50, h36, ↓reduceIte]
        exact hm3_base a ha
  -- 6. `addrOut` and `doStore`
  intro m4 ⟨hm4_51, hm4_base⟩
  let addrOut : List StdInstr :=
    [.mul (-50) (-30) (-4), .add (-50) (-50) (-31), .add (-50) (-18) (-50)]
  let doStore : List StdInstr := [.store (-50) (-51)]
  obtain ⟨m5, hrun5, hm5_50, hm5_p⟩ : ∃ m5, runStraightLine addrOut m4 = some m5 ∧
      m5 (-50) = BitVec.ofNat W (1 + 2 * (n * n) + (row * n + col)) ∧
      ∀ a : Int, a ≠ -50 → m5 a = m4 a := by
    refine ⟨slState addrOut m4, runStraightLine_eq_slState _ (by decide) m4, ?_, fun a ha => ?_⟩
    · dsimp only [addrOut, slState, stepStraightLine]
      change m4 (-18) + (m4 (-30) * m4 (-4) + m4 (-31)) = _
      rw [hm4_base (-18) (not_mem_phase8CellScratch (Or.inr (by decide))), hSetup.rBaseOut,
          hm4_base (-30) (not_mem_phase8CellScratch (Or.inr (by decide))), hm30,
          hm4_base (-4) (not_mem_phase8CellScratch (Or.inr (by decide))), hSetup.rN,
          hm4_base (-31) (not_mem_phase8CellScratch (Or.inr (by decide))), hm31]
      simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    · dsimp only [addrOut, slState, stepStraightLine]; simp only [ha, ↓reduceIte]
  have hout_toInt : (m5 (-50)).toInt = outAddr := by
    have hrc_lt : row * n + col < n * n := by
      clear * - hrow hcol
      have : row + 1 ≤ n := hrow
      nlinarith
    rw [hm5_50, ← BitVec.ofInt_natCast W (1 + 2 * (n * n) + (row * n + col))]
    apply toInt_ofInt_of_two_mul_le
    rw [Int.natAbs_natCast]
    exact le_trans (Nat.mul_le_mul_left 2 (by clear * - hrc_lt; omega)) hW_mem
  obtain ⟨m6, hrun6, hm6_out, hm6_p⟩ : ∃ m6, runStraightLine doStore m5 = some m6 ∧
      m6 outAddr = BitVec.ofInt W entry ∧
      ∀ a : Int, a ≠ outAddr → m6 a = m5 a := by
    refine ⟨slState doStore m5, runStraightLine_eq_slState _ (by decide) m5, ?_, fun a ha => ?_⟩
    · dsimp only [doStore, slState, stepStraightLine]
      simp only [hout_toInt, ↓reduceIte]
      exact (hm5_p (-51) (by decide)).trans hm4_51
    · dsimp only [doStore, slState, stepStraightLine]
      simp only [hout_toInt, ha, ↓reduceIte]
  refine RelocProg.runs_seq (Mid := fun x => x = m5)
    (RelocProg.runs_sl addrOut m4 m5 hrun5 rfl) ?_
  intro x5 hx5; subst x5
  refine RelocProg.runs_sl doStore m5 m6 hrun6 ⟨hm6_out, fun a ha hne => ?_⟩
  rw [hm6_p a hne, hm5_p a (fun h => ha (by subst h; decide))]
  exact hm4_base a ha
lemma yatesRun_congr_lt_aux {d_out d_in : ℕ} (hd_out : 0 < d_out) (hd_in : 0 < d_in)
    (Φ : Fin d_out → Fin d_in → ℤ) :
    ∀ (s N_rem : ℕ) {F₁ F₂ : ℕ → ℤ},
      (∀ x < d_in ^ s * N_rem, F₁ x = F₂ x) →
      ∀ addr < d_out ^ s * N_rem,
        yatesRun d_out d_in hd_out Φ s F₁ addr = yatesRun d_out d_in hd_out Φ s F₂ addr
  | 0, N_rem, F₁, F₂, hF, addr, haddr => by
    simp only [pow_zero, one_mul] at hF haddr
    exact hF addr haddr
  | s + 1, N_rem, F₁, F₂, hF, addr, haddr => by
    simp only [yatesRun, yatesSingleStage]
    have hpow : 0 < d_out ^ s := Nat.pow_pos hd_out
    have hα : addr % (d_out ^ s) < d_out ^ s := Nat.mod_lt addr hpow
    have hq : addr / (d_out ^ s) < d_out * N_rem := by
      rw [Nat.div_lt_iff_lt_mul hpow]
      have : d_out * N_rem * d_out ^ s = d_out ^ (s + 1) * N_rem := by rw [pow_succ]; ring
      rwa [this]
    have hβ : (addr / (d_out ^ s)) / d_out < N_rem :=
      (Nat.div_lt_iff_lt_mul hd_out).mpr (by rwa [mul_comm])
    have hih : ∀ y < d_out ^ s * (d_in * N_rem),
        yatesRun d_out d_in hd_out Φ s F₁ y = yatesRun d_out d_in hd_out Φ s F₂ y :=
      yatesRun_congr_lt_aux hd_out hd_in Φ s (d_in * N_rem) fun x hx =>
        hF x (by have : d_in ^ s * (d_in * N_rem) = d_in ^ (s + 1) * N_rem := by
                   rw [pow_succ]; ring
                 rwa [← this])
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [hih]
    have hd1 : d₀.1 + 1 ≤ d_in := d₀.2
    have hβ1 : (addr / d_out ^ s) / d_out + 1 ≤ N_rem := hβ
    have hmul_le : d₀.1 + d_in * ((addr / d_out ^ s) / d_out) + 1 ≤ d_in * N_rem := by nlinarith
    have hstep := Nat.mul_le_mul_left (d_out ^ s) hmul_le
    nlinarith

lemma yatesRun_congr_lt {d_out d_in : ℕ} (hd_out : 0 < d_out) (hd_in : 0 < d_in)
    (Φ : Fin d_out → Fin d_in → ℤ) (k : ℕ) {F₁ F₂ : ℕ → ℤ}
    (hF : ∀ x < d_in ^ k, F₁ x = F₂ x) {addr : ℕ} (haddr : addr < d_out ^ k) :
    yatesRun d_out d_in hd_out Φ k F₁ addr = yatesRun d_out d_in hd_out Φ k F₂ addr :=
  yatesRun_congr_lt_aux hd_out hd_in Φ k 1 (by simpa using hF) addr (by simpa using haddr)

private def phase8AllScratch : Finset Int :=
  {-30, -31, -32, -33, -34, -36, -38, -40, -41, -46, -47, -48, -49,
   -50, -51, -52, -53, -54, -55, -56}

private lemma not_mem_phase8AllScratch {a : Int} (ha : a ≤ -100 ∨ -29 ≤ a) :
    a ∉ phase8AllScratch := by
  intro h
  simp only [phase8AllScratch, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private lemma mem_phase8AllScratch_of_cell {a : Int} (h : a ∈ phase8CellScratch) :
    a ∈ phase8AllScratch := by
  revert a; decide

/-- Full verification of Phase 8 (`phase8UnpackProg K₀`): extracts all `n²` matrix-product entries
into `mem[1 + 2 n² .. 3 n²]` in `O(n² * (k + 1))` steps. -/
theorem runs_phase8UnpackProg {W n K₀ r₀ scale B k S M_7 : ℕ}
    (hn : 0 < n) (hK₀ : 0 < K₀) (hB_pos : 0 < B) (hscale_pos : 0 < scale)
    (hcover : n ≤ K₀ ^ k * B)
    (hKW : K₀ * K₀ < 2 ^ W)
    (hkW : 2 * (k + 2) ≤ 2 ^ W)
    (hBW : B < 2 ^ W)
    (hpackW : B * B * (2 * B - 1) * S ≤ W)
    (hW_mem : 2 * (1 + 3 * (n * n) + 4) ≤ 2 ^ W)
    (hDW : 2 * (100 + 8 * ((max (K₀ * K₀) (max r₀ 2)) ^ k) + 4) ≤ 2 ^ W)
    (hM7_S : M_7 < 2 ^ S)
    (hM7_W : 2 * (M_7 + 4) ≤ 2 ^ W)
    (hscale_W : scale ^ k < 2 ^ W)
    (A B_mat : Fin n → Fin n → ℤ)
    {Z_dec : ℕ → Fin B → Fin B → ℤ}
    (hZ_all : ∀ (row col : ℕ) (hrow : row < n) (hcol : col < n),
      Z_dec (interleaveDigits K₀ k (row / B) (col / B))
        ⟨row % B, Nat.mod_lt row hB_pos⟩ ⟨col % B, Nat.mod_lt col hB_pos⟩ =
      ((scale : ℤ) ^ k) * ∑ l : Fin n, A ⟨row, hrow⟩ l * B_mat l ⟨col, hcol⟩)
    (m₀ : Int → BitVec W)
    (hSetup : SetupRegs W n K₀ r₀ scale B k S m₀)
    (hZ_heap : ∀ addr < (K₀ * K₀) ^ k,
      ∃ zp zm : ℕ,
        m₀ (-100 - 4 * (((max (K₀ * K₀) (max r₀ 2)) ^ k : ℕ) : Int) - (addr : Int)) =
          BitVec.ofNat W zp ∧
        m₀ (-100 - 5 * (((max (K₀ * K₀) (max r₀ 2)) ^ k : ℕ) : Int) - (addr : Int)) =
          BitVec.ofNat W zm ∧
        DualPacked (packTarget (2 ^ S) B B) M_7 zp zm (Z_dec addr)) :
    RelocRunsWithin (phase8UnpackProg K₀) (2 + n * (4 + n * (41 + 17 * k))) m₀ fun m' =>
      ∀ u v : Fin n,
        m' (((1 + 2 * (n * n) + (u.1 * n + v.1) : ℕ) : Int)) =
          BitVec.ofInt W (∑ l : Fin n, A u l * B_mat l v) := by
  unfold phase8UnpackProg
  let D_pow := (max (K₀ * K₀) (max r₀ 2)) ^ k
  have hnW : 2 * (n + 1) ≤ 2 ^ W := by
    have : n ≤ n * n := Nat.le_mul_self n
    omega
  let init38 : List StdInstr := [.sub (-38) (-6) (-2)]
  let m_i := slState init38 m₀
  have hmi_38 : m_i (-38) = BitVec.ofNat W (B - 1) := by
    dsimp only [m_i, init38, slState, stepStraightLine]
    change m₀ (-6) - m₀ (-2) = _
    rw [hSetup.rB, hSetup.rOne, ← BitVec.ofInt_natCast W B, ← bitvec_ofInt_sub]
    have : (B : Int) - 1 = ((B - 1 : ℕ) : Int) := by omega
    rw [this, BitVec.ofInt_natCast]
  have hmi_p : ∀ a : Int, a ≠ -38 → m_i a = m₀ a := fun a ha => by
    dsimp only [m_i, init38, slState, stepStraightLine]; simp only [ha, ↓reduceIte]
  let vis (rLim cLim r c : ℕ) : Prop := r < rLim ∨ (r = rLim ∧ c < cLim)
  let stateInv (rLim cLim : ℕ) (m : Int → BitVec W) : Prop :=
    m (-38) = BitVec.ofNat W (B - 1) ∧
    (∀ (r c : ℕ) (hr : r < n) (hc : c < n), vis rLim cLim r c →
      m (((1 + 2 * (n * n) + (r * n + c) : ℕ) : Int)) =
        BitVec.ofInt W (∑ l : Fin n, A ⟨r, hr⟩ l * B_mat l ⟨c, hc⟩)) ∧
    ∀ a : Int, a ≤ -1 → a ∉ phase8AllScratch → m a = m₀ a
  let InvRow : ℕ → (Int → BitVec W) → Prop := fun rLim m =>
    (rLim < n → m (-30) = BitVec.ofInt W (rLim : Int)) ∧
    stateInv rLim 0 m
  have hT : 1 + (1 + n * ((1 + n * ((38 + 17 * k) + 3)) + 3)) ≤
      2 + n * (4 + n * (41 + 17 * k)) := by nlinarith
  apply RelocRunsWithin.mono hT (fun _ h => h)
  refine RelocProg.runs_seq (Mid := fun x => x = m_i)
    (RelocProg.runs_sl init38 m₀ m_i (runStraightLine_eq_slState _ (by decide) m₀) rfl) ?_
  intro xi hxi; subst xi
  apply RelocRunsWithin.mono le_rfl (Post₁ := InvRow n)
    (fun m' ⟨_, _, hout, _⟩ u v => hout u.1 v.1 u.2 v.2 (Or.inl u.2))
  refine RelocProg.runs_forLoop (-30) (-2) (-4) (-36) _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hn hnW InvRow ?_ m_i ((hmi_p (-2) (by decide)).trans hSetup.rOne) ?_
  · intro row m_r hrow ⟨hm30_r, hm38_r, hout_r, hpres_r⟩
    let InvCol : ℕ → (Int → BitVec W) → Prop := fun cLim m =>
      (cLim < n → m (-31) = BitVec.ofInt W (cLim : Int)) ∧
      m (-30) = BitVec.ofInt W (row : Int) ∧
      stateInv row cLim m
    have hmr_2 : m_r (-2) = BitVec.ofInt W 1 :=
      (hpres_r (-2) (by omega) (by decide)).trans hSetup.rOne
    have hmr_4 : m_r (-4) = BitVec.ofInt W (n : Int) := by
      rw [hpres_r (-4) (by omega) (by decide), hSetup.rN, BitVec.ofInt_natCast]
    apply RelocRunsWithin.mono le_rfl (Post₁ := InvCol n)
      (fun m_e ⟨_, hm30_e, hm38_e, hout_e, hp_e⟩ => by
        refine ⟨hm30_e,
          (hp_e (-2) (by omega) (by decide)).trans hSetup.rOne,
          by rw [hp_e (-4) (by omega) (by decide), hSetup.rN, BitVec.ofInt_natCast],
          fun _ => by simp, ?_⟩
        refine ⟨by dsimp only; simp [hm38_e], ?_, ?_⟩
        · intro r c hr hc hv
          have hv' : vis row n r c := by dsimp [vis] at hv ⊢; omega
          set oa : Int := ((1 + 2 * (n * n) + (r * n + c) : ℕ) : Int)
          have hnn : 0 ≤ oa := Int.natCast_nonneg _
          dsimp only
          simp only [show oa ≠ -36 by omega, show oa ≠ -30 by omega, ↓reduceIte]
          exact hout_e r c hr hc hv'
        · intro a ha1 ha2
          dsimp only
          simp only [show a ≠ -36 from fun h => ha2 (by subst h; decide),
                     show a ≠ -30 from fun h => ha2 (by subst h; decide), ↓reduceIte]
          exact hp_e a ha1 ha2)
    refine RelocProg.runs_forLoop (-31) (-2) (-4) (-36) (phase8CellProg K₀)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hn hnW InvCol ?_ m_r hmr_2 ?_
    · intro col m hcol ⟨hm31_c, hm30_c, hm38_c, hout_c, hpres_c⟩
      have hSetup_m : SetupRegs W n K₀ r₀ scale B k S m :=
        hSetup.of_eq fun a _ h2 => hpres_c a h2 (not_mem_phase8AllScratch (Or.inr (by omega)))
      have hZ_heap_m : ∀ addr < (K₀ * K₀) ^ k,
          ∃ zp zm : ℕ,
            m (-100 - 4 * (D_pow : Int) - (addr : Int)) = BitVec.ofNat W zp ∧
            m (-100 - 5 * (D_pow : Int) - (addr : Int)) = BitVec.ofNat W zm ∧
            DualPacked (packTarget (2 ^ S) B B) M_7 zp zm (Z_dec addr) := fun addr haddr => by
        rw [hpres_c _ (by omega) (not_mem_phase8AllScratch (Or.inl (by omega))),
            hpres_c _ (by omega) (not_mem_phase8AllScratch (Or.inl (by omega)))]
        exact hZ_heap addr haddr
      refine (runs_phase8CellProg hK₀ hB_pos hscale_pos hcover hKW hkW hBW hpackW hW_mem hDW
        hM7_S hM7_W hscale_W hrow hcol (hZ_all row col hrow hcol) m hSetup_m
        (by rw [hm30_c, BitVec.ofInt_natCast])
        (by rw [hm31_c hcol, BitVec.ofInt_natCast])
        hm38_c hZ_heap_m).mono le_rfl ?_
      rintro m_b ⟨hout_b, hp_b⟩
      set curOut : Int := ((1 + 2 * (n * n) + (row * n + col) : ℕ) : Int)
      have hcur_nn : 0 ≤ curOut := Int.natCast_nonneg _
      have hm_b_neg : ∀ a : Int, a ≤ -1 → a ∉ phase8CellScratch → m_b a = m a :=
        fun a ha1 ha2 => hp_b a ha2 (by omega)
      refine ⟨(hm_b_neg (-31) (by omega) (by decide)).trans (hm31_c hcol),
        (hm_b_neg (-2) (by omega) (by decide)).trans hSetup_m.rOne,
        (hm_b_neg (-4) (by omega) (by decide)).trans (by rw [hSetup_m.rN, BitVec.ofInt_natCast]),
        fun _ => by simp,
        by dsimp only; simp [(hm_b_neg (-30) (by omega) (by decide)).trans hm30_c],
        ?_, ?_, ?_⟩
      · dsimp only
        simp only [(by decide : (-38 : Int) ≠ -36), (by decide : (-38 : Int) ≠ -31), ↓reduceIte]
        exact (hm_b_neg (-38) (by omega) (by decide)).trans hm38_c
      · intro r c hr hc hv
        set oa : Int := ((1 + 2 * (n * n) + (r * n + c) : ℕ) : Int)
        have hoa_nn : 0 ≤ oa := Int.natCast_nonneg _
        dsimp only
        simp only [show oa ≠ -36 by omega, show oa ≠ -31 by omega, ↓reduceIte]
        by_cases heq_rc : r = row ∧ c = col
        · rcases heq_rc with ⟨rfl, rfl⟩
          exact hout_b
        · have hoa_ne : oa ≠ curOut := by
            intro heq
            have hnat : r * n + c = row * n + col := by
              have h1 : 1 + 2 * (n * n) + (r * n + c) = 1 + 2 * (n * n) + (row * n + col) :=
                Int.ofNat.inj heq
              omega
            have hr_eq : r = row := by
              have hd1 : (r * n + c) / n = r := by
                rw [Nat.mul_comm r n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, add_zero]
              have hd2 : (row * n + col) / n = row := by
                rw [Nat.mul_comm row n, Nat.mul_add_div hn, Nat.div_eq_of_lt hcol, add_zero]
              rw [← hd1, hnat, hd2]
            subst hr_eq
            exact heq_rc ⟨rfl, by omega⟩
          rw [hp_b oa (not_mem_phase8CellScratch (Or.inr (by omega))) hoa_ne]
          have hv_prev : vis row col r c := by
            dsimp [vis] at hv ⊢
            rcases hv with hlt | ⟨rfl, hclt⟩
            · exact Or.inl hlt
            · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hclt) with hc' | rfl
              · exact Or.inr ⟨rfl, hc'⟩
              · exact (heq_rc ⟨rfl, rfl⟩).elim
          exact hout_c r c hr hc hv_prev
      · intro a ha1 ha2
        dsimp only
        simp only [show a ≠ -36 from fun h => ha2 (by subst h; decide),
                   show a ≠ -31 from fun h => ha2 (by subst h; decide), ↓reduceIte]
        exact (hm_b_neg a ha1 (fun h => ha2 (mem_phase8AllScratch_of_cell h))).trans
          (hpres_c a ha1 ha2)
    · refine ⟨fun _ => by simp, by dsimp only; simp [hm30_r hrow],
        by dsimp only; simp [hm38_r], ?_, ?_⟩
      · intro r c hr hc hv
        set oa : Int := ((1 + 2 * (n * n) + (r * n + c) : ℕ) : Int)
        have hoa_nn : 0 ≤ oa := Int.natCast_nonneg _
        dsimp only
        simp only [show oa ≠ -31 by omega, ↓reduceIte]
        exact hout_r r c hr hc hv
      · intro a ha1 ha2
        dsimp only
        simp only [show a ≠ -31 from fun h => ha2 (by subst h; decide), ↓reduceIte]
        exact hpres_r a ha1 ha2
  · refine ⟨fun _ => by simp, by dsimp only; simp [hmi_38],
      fun r c _ _ hv => by dsimp [vis] at hv; omega,
      fun a _ ha2 => ?_⟩
    dsimp only
    simp only [show a ≠ -30 from fun h => ha2 (by subst h; decide), ↓reduceIte]
    exact hmi_p a (fun h => ha2 (by subst h; decide))
/-! ### Full Program Assembly (`uniformWordCapacityMatMulProg`) & End-to-End Correctness -/

/-- Slot-width multiplier `c_S` ensuring zero carry/borrow across packing, Yates, and division. -/
def schemeSlotMult {K₀ r₀ : ℕ} (hK₀ : 0 < K₀)
    (S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀)) (κ : ℕ) : ℕ :=
  let Φ_U : Fin r₀ → Fin (K₀ * K₀) → ℤ := fun ρ d => S₀.u ρ (decodeDigitPair hK₀ d)
  let Φ_V : Fin r₀ → Fin (K₀ * K₀) → ℤ := fun ρ d => S₀.v ρ (decodeDigitPair hK₀ d)
  let Ψ_W : Fin (K₀ * K₀) → Fin r₀ → ℤ := fun d ρ => S₀.w ρ (decodeDigitPair hK₀ d)
  let N_max : ℕ := max S₀.scale (max (yatesNorm Φ_U) (max (yatesNorm Φ_V) (yatesNorm Ψ_W)))
  3 + 3 * (Nat.log2 N_max + 1) + 2 * κ

/-- Relocatable body (`n ≥ 1`) chaining Phases 1–8 for any fixed `ScaledIntMatMulScheme`. -/
def mainWordCapacityRelocProg (p_γ q_γ K₀ r₀ : ℕ) (hK₀ : 0 < K₀)
    (S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀)) (κ : ℕ) : RelocProg :=
  let Φ_U : Fin r₀ → Fin (K₀ * K₀) → ℤ := fun ρ d => S₀.u ρ (decodeDigitPair hK₀ d)
  let Φ_V : Fin r₀ → Fin (K₀ * K₀) → ℤ := fun ρ d => S₀.v ρ (decodeDigitPair hK₀ d)
  let Ψ_W : Fin (K₀ * K₀) → Fin r₀ → ℤ := fun d ρ => S₀.w ρ (decodeDigitPair hK₀ d)
  let c_S := schemeSlotMult hK₀ S₀ κ
  (phase1to3SetupProg p_γ q_γ K₀ r₀ S₀.scale c_S).seq
    ((phase4PackProg K₀).seq
      ((yatesProg r₀ (K₀ * K₀) Φ_U (-21) (-22) (-9)).seq
        ((yatesProg r₀ (K₀ * K₀) Φ_V (-23) (-24) (-9)).seq
          (phase6PointwiseMulProg.seq
            ((yatesProg (K₀ * K₀) r₀ Ψ_W (-25) (-26) (-10)).seq
              (phase8UnpackProg K₀))))))

/-- Single fixed uniform `List StdInstr` program (independent of `n` and `W`) solving signed
`IntMatMulProblem` via 3D Kronecker block packing and three `k`-stage Yates butterflies. -/
def uniformWordCapacityMatMulProg (p_γ q_γ K₀ r₀ : ℕ) (hK₀ : 0 < K₀)
    (S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀)) (κ : ℕ) : List StdInstr :=
  [.const (-1) 0, .const (-2) 1, .load (-4) (-1), .sub (-36) (-1) (-4), .bltz (-36) 6, .accept] ++
    (mainWordCapacityRelocProg p_γ q_γ K₀ r₀ hK₀ S₀ κ).build 6 ++
    [.accept]

/-- Word-length constant multiplier `b` for `uniformWordCapacityMatMulProg`. -/
def schemeWordMult (p_γ q_γ K₀ r₀ : ℕ) (hK₀ : 0 < K₀)
    (S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀)) (κ : ℕ) : ℕ :=
  let c_S := schemeSlotMult hK₀ S₀ κ
  let D₀ := max (K₀ * K₀) (max r₀ 2)
  max (2 * c_S + 8) (max (p_γ + 8) (max (3 * q_γ + 8) (8 * (Nat.log2 D₀ + 1) + 16)))

/-- Step-count bound `T(n)` for `uniformWordCapacityMatMulProg`. -/
def uniformWordCapacityTime (p_γ q_γ K₀ r₀ : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 6
  else
    let L := Nat.log2 n + 1
    let B := optBlockStep p_γ q_γ n n
    let k := optDepthStep K₀ B n L
    let D_pow := (max (K₀ * K₀) (max r₀ 2)) ^ k
    let N_blk := K₀ ^ k
    let T_blk := 26 + 17 * k + B * (4 + 39 * B)
    let T_cell_UV := (20 * (K₀ * K₀) + 12) * r₀
    let T_cell_W := (20 * r₀ + 12) * (K₀ * K₀)
    6 +
      (42 + p_γ + n * (3 * q_γ + 17) + 18 * L + 56 * D_pow + B * (4 + 10 * B)) +
      (1 + N_blk * (4 + N_blk * (T_blk + 3))) +
      (8 + k * (12 + D_pow * (T_cell_UV + 18))) +
      (8 + k * (12 + D_pow * (T_cell_UV + 18))) +
      (1 + 25 * (r₀ ^ k)) +
      (8 + k * (12 + D_pow * (T_cell_W + 18))) +
      (2 + n * (4 + n * (41 + 17 * k)))

private lemma scheme_rank_pos {K₀ r₀ : ℕ} (hK₀ : 0 < K₀)
    (S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀)) : 0 < r₀ := by
  by_contra h
  have hr0 : r₀ = 0 := by omega
  subst hr0
  let i0 : Fin K₀ := ⟨0, hK₀⟩
  have hid := S₀.ident i0 i0 i0 i0 i0 i0
  simp only [and_self, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty] at hid
  have hpos : (0 : ℤ) < (S₀.scale : ℤ) := by exact_mod_cast S₀.scale_pos
  omega

private lemma rowByRow_len_sq {n : ℕ} (M : Fin n → Fin n → Int) :
    (rowByRow M).length = n * n := by
  unfold rowByRow rowByRowRect
  have hg : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
      ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro F; rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
        ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
  exact hg n M

private lemma rowByRow_getElem_eq {n : ℕ} (M : Fin n → Fin n → Int) (u v : Fin n) :
    (rowByRow M)[u.1 * n + v.1]? = some (M u v) := by
  unfold rowByRow rowByRowRect
  have hg : ∀ {m : ℕ} (F : Fin m → Fin n → Int) (i : Fin m) (j : Fin n),
      ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => F a b).flatten)[i.1 * n + j.1]? =
        some (F i j) := by
    intro m; induction m with
    | zero => intro _ i _; exact i.elim0
    | succ m ih =>
      intro F i j; rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by simp [j.2])]; simp [j.2]
      · intro i'
        have hge : (List.ofFn fun b : Fin n => F 0 b).length ≤ i'.1 * n + n + j.1 := by
          simp; omega
        have hidx2 : (i'.succ).1 * n + j.1 = i'.1 * n + n + j.1 := by
          simp [Fin.val_succ, Nat.succ_mul]
        rw [hidx2, List.getElem?_append_right hge]
        have hsub : i'.1 * n + n + j.1 - (List.ofFn fun b : Fin n => F 0 b).length =
            i'.1 * n + j.1 := by simp; omega
        rw [hsub]; exact ih (fun a b => F a.succ b) i' j
  exact hg M u v

private lemma loadWords_matA {W n : ℕ} (A B_mat : Fin n → Fin n → Int) (u v : Fin n) :
    loadWords W ((n : Int) :: (rowByRow A ++ rowByRow B_mat))
        (((1 + (u.1 * n + v.1) : ℕ) : Int)) =
      BitVec.ofInt W (A u v) := by
  unfold loadWords
  have hnn : ¬ (((1 + (u.1 * n + v.1) : ℕ) : Int) < 0) := by omega
  simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
  have hidx : 1 + (u.1 * n + v.1) = (u.1 * n + v.1) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  have hlt : u.1 * n + v.1 < (rowByRow A).length := by
    rw [rowByRow_len_sq]; have := u.2; have := v.2; nlinarith
  rw [List.getElem?_append_left hlt, rowByRow_getElem_eq]; rfl

private lemma loadWords_matB {W n : ℕ} (A B_mat : Fin n → Fin n → Int) (u v : Fin n) :
    loadWords W ((n : Int) :: (rowByRow A ++ rowByRow B_mat))
        (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) =
      BitVec.ofInt W (B_mat u v) := by
  unfold loadWords
  have hnn : ¬ (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int) < 0) := by omega
  simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
  have hidx : 1 + n * n + (u.1 * n + v.1) = (n * n + (u.1 * n + v.1)) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [rowByRow_len_sq]; omega)]
  have hsub : n * n + (u.1 * n + v.1) - (rowByRow A).length = u.1 * n + v.1 := by
    rw [rowByRow_len_sq]; omega
  rw [hsub, rowByRow_getElem_eq]; rfl
private lemma two_mul_pow_add_const_le {e c W : ℕ} (hc : c ≤ 8) (hW : e + 5 ≤ W) :
    2 * (2 ^ e + c) ≤ 2 ^ W := by
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h2 : 2 * (2 ^ e + c) ≤ 18 * 2 ^ e := by omega
  have h3 : 18 * 2 ^ e ≤ 2 ^ 5 * 2 ^ e := Nat.mul_le_mul_right _ (by decide)
  rw [← pow_add, add_comm 5 e] at h3
  exact le_trans h2 (le_trans h3 (Nat.pow_le_pow_right (by decide) hW))

private lemma not_mem_yatesRegScratch {a : Int} (ha : a ≤ -100 ∨ -29 ≤ a) :
    a ∉ yatesRegScratch := by
  intro h
  simp only [yatesRegScratch, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private lemma not_mem_phase6Scratch {a : Int} (ha : a ≤ -100 ∨ -29 ≤ a) :
    a ∉ ({-30, -36, -40, -41, -42, -43, -44, -45, -50, -51, -52} : Finset Int) := by
  intro h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

private lemma mul_add_const_le_of_mul_le {a c L W : ℕ} (hL : 1 ≤ L)
    (hW : (a + c) * L ≤ W) : a * L + c ≤ W := by
  have hc : c ≤ c * L := Nat.le_mul_of_pos_right c hL
  rw [Nat.add_mul] at hW
  omega

/-- End-to-end execution of `mainWordCapacityRelocProg` (`n ≥ 1`) across Phases 1–8. -/
theorem runs_mainWordCapacityRelocProg {p_γ q_γ K₀ r₀ κ n W : ℕ}
    (hn : 0 < n) (hK₀_gt : 1 < K₀)
    (S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀))
    (A B_mat : Fin n → Fin n → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ n ^ κ)
    (hB : ∀ i j, (B_mat i j).natAbs ≤ n ^ κ)
    (hW_base : schemeWordMult p_γ q_γ K₀ r₀ (by omega) S₀ κ * (Nat.log2 n + 1) ≤ W)
    (hW_pack :
      (optBlockStep p_γ q_γ n n) ^ 3 *
        (2 * schemeSlotMult (by omega) S₀ κ + 8) * (Nat.log2 n + 1) ≤ W)
    (m₀ : Int → BitVec W)
    (hz : m₀ (-1) = BitVec.ofInt W 0)
    (ho : m₀ (-2) = BitVec.ofInt W 1)
    (hN : m₀ (-4) = BitVec.ofNat W n)
    (hMemA : ∀ u v : Fin n, m₀ (((1 + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (A u v))
    (hMemB : ∀ u v : Fin n,
      m₀ (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (B_mat u v)) :
    RelocRunsWithin (mainWordCapacityRelocProg p_γ q_γ K₀ r₀ (by omega) S₀ κ)
      (uniformWordCapacityTime p_γ q_γ K₀ r₀ n - 6) m₀ fun m' =>
      ∀ u v : Fin n,
        m' (((1 + 2 * (n * n) + (u.1 * n + v.1) : ℕ) : Int)) =
          BitVec.ofInt W (∑ l : Fin n, A u l * B_mat l v) := by
  have hK₀ : 0 < K₀ := by omega
  have hr₀ : 0 < r₀ := scheme_rank_pos hK₀ S₀
  have hM₀ : 0 < K₀ * K₀ := Nat.mul_pos hK₀ hK₀
  let L := Nat.log2 n + 1
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hn_lt_2L : n < 2 ^ L := Nat.lt_log2_self
  have hn_le_2L : n ≤ 2 ^ L := le_of_lt hn_lt_2L
  let B := optBlockStep p_γ q_γ n n
  have hB_spec := optBlockStep_spec (p_γ := p_γ) (q_γ := q_γ) hn n
  have hB_pos : 0 < B := hB_spec.1
  have hB_le_n : B ≤ n := by have := hB_spec.2.1; omega
  let k := optDepthStep K₀ B n L
  have hk_spec := optDepthStep_spec K₀ B n L
  have hk_le_L : k ≤ L := hk_spec.1
  have hcover : n ≤ K₀ ^ k * B := by
    rcases hk_spec.2.2 with hle | hkeq
    · exact hle
    · dsimp only [k]; rw [hkeq]
      calc n ≤ 2 ^ L := hn_le_2L
        _ ≤ K₀ ^ L := Nat.pow_le_pow_left hK₀_gt L
        _ = K₀ ^ L * 1 := (Nat.mul_one _).symm
        _ ≤ K₀ ^ L * B := Nat.mul_le_mul_left _ hB_pos
  have hNB_le : K₀ ^ k * B ≤ K₀ * n := by
    rcases Nat.eq_zero_or_pos k with hkz | hkp
    · rw [hkz, pow_zero, one_mul]
      calc B ≤ n := hB_le_n
        _ = 1 * n := (Nat.one_mul n).symm
        _ ≤ K₀ * n := Nat.mul_le_mul_right n hK₀
    · have hprev := hk_spec.2.1 hkp
      have hk1 : K₀ ^ k = K₀ * K₀ ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hkp), pow_succ']
      rw [hk1, Nat.mul_assoc]
      exact Nat.mul_le_mul_left K₀ (le_of_lt hprev)
  let Φ_U : Fin r₀ → Fin (K₀ * K₀) → ℤ := fun ρ d => S₀.u ρ (decodeDigitPair hK₀ d)
  let Φ_V : Fin r₀ → Fin (K₀ * K₀) → ℤ := fun ρ d => S₀.v ρ (decodeDigitPair hK₀ d)
  let Ψ_W : Fin (K₀ * K₀) → Fin r₀ → ℤ := fun d ρ => S₀.w ρ (decodeDigitPair hK₀ d)
  let N_max : ℕ := max S₀.scale (max (yatesNorm Φ_U) (max (yatesNorm Φ_V) (yatesNorm Ψ_W)))
  let n_log := Nat.log2 N_max + 1
  have hNmax_lt : N_max < 2 ^ n_log := Nat.lt_log2_self
  have hNmax_k : N_max ^ k ≤ 2 ^ (n_log * L) := by
    calc N_max ^ k ≤ (2 ^ n_log) ^ k := Nat.pow_le_pow_left (le_of_lt hNmax_lt) k
      _ ≤ (2 ^ n_log) ^ L := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hk_le_L
      _ = 2 ^ (n_log * L) := (pow_mul 2 n_log L).symm
  let c_S := schemeSlotMult hK₀ S₀ κ
  have hc_S_eq : c_S = 3 + 3 * n_log + 2 * κ := rfl
  let S := c_S * L + 4
  let D₀ := max (K₀ * K₀) (max r₀ 2)
  let D_pow := D₀ ^ k
  let d_log := Nat.log2 D₀ + 1
  have hD₀_lt : D₀ < 2 ^ d_log := Nat.lt_log2_self
  have hDpow_le : D_pow ≤ 2 ^ (d_log * L) := by
    calc D_pow ≤ (2 ^ d_log) ^ k := Nat.pow_le_pow_left (le_of_lt hD₀_lt) k
      _ ≤ (2 ^ d_log) ^ L := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hk_le_L
      _ = 2 ^ (d_log * L) := (pow_mul 2 d_log L).symm
  -- Word-length consequences of `hW_base` and `hW_pack`
  have hb_cS : (2 * c_S + 8) * L ≤ W :=
    le_trans (Nat.mul_le_mul_right L (le_max_left _ _)) hW_base
  have hb_p : (p_γ + 8) * L ≤ W :=
    le_trans (Nat.mul_le_mul_right L (le_trans (le_max_left _ _) (le_max_right _ _))) hW_base
  have hb_q : (3 * q_γ + 8) * L ≤ W :=
    le_trans (Nat.mul_le_mul_right L
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hW_base
  have hb_d : (8 * d_log + 16) * L ≤ W :=
    le_trans (Nat.mul_le_mul_right L
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hW_base
  have hSW : S + 2 ≤ W := by
    dsimp [S]
    have : c_S * L + 6 ≤ (c_S + 6) * L := mul_add_const_le_of_mul_le hL_pos le_rfl
    have : (c_S + 6) * L ≤ (2 * c_S + 8) * L := Nat.mul_le_mul_right L (by omega)
    omega
  have h2S_le_2W : 2 ^ S ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
  have hpackW : B * B * (2 * B - 1) * S ≤ W := by
    have h1 : B * B * (2 * B - 1) * S ≤ B ^ 3 * (2 * S) := by
      have : 2 * B - 1 ≤ 2 * B := by omega
      have hmul : B * B * (2 * B - 1) ≤ 2 * B ^ 3 := by
        calc B * B * (2 * B - 1) ≤ B * B * (2 * B) := Nat.mul_le_mul_left _ this
          _ = 2 * B ^ 3 := by ring
      calc B * B * (2 * B - 1) * S ≤ (2 * B ^ 3) * S := Nat.mul_le_mul_right S hmul
        _ = B ^ 3 * (2 * S) := by ring
    have h2 : 2 * S ≤ (2 * c_S + 8) * L := by
      dsimp [S]
      have : 2 * (c_S * L + 4) = (2 * c_S) * L + 8 := by ring
      rw [this]
      exact mul_add_const_le_of_mul_le hL_pos le_rfl
    exact le_trans h1 (le_trans (Nat.mul_le_mul_left (B ^ 3) h2)
      (by rw [← Nat.mul_assoc]; exact hW_pack))
  have hd1 : 1 ≤ d_log := by dsimp [d_log]; omega
  have hd_W : d_log * L + 8 ≤ W :=
    mul_add_const_le_of_mul_le hL_pos
      (le_trans (Nat.mul_le_mul_right L (by omega : d_log + 8 ≤ 8 * d_log + 16)) hb_d)
  have hdL_W : d_log + L + 7 ≤ W := by
    have h1 : L ≤ d_log * L := Nat.le_mul_of_pos_left L hd1
    have h2 : d_log ≤ d_log * L := Nat.le_mul_of_pos_right d_log hL_pos
    have h3 : (2 * d_log + 7) * L ≤ W :=
      le_trans (Nat.mul_le_mul_right L (by clear * -; omega)) hb_d
    have h4 : 2 * (d_log * L) + 7 ≤ W := by
      rw [← Nat.mul_assoc]; exact mul_add_const_le_of_mul_le hL_pos h3
    clear * - h1 h2 h4; omega
  have hDW : 2 * (100 + 8 * D_pow + 4) ≤ 2 ^ W := by
    have hD1 : 1 ≤ D_pow := Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < 2)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hlin : 2 * (100 + 8 * D_pow + 4) ≤ 2 ^ 8 * D_pow := by omega
    have hpow : 2 ^ 8 * D_pow ≤ 2 ^ (d_log * L + 8) := by
      calc 2 ^ 8 * D_pow ≤ 2 ^ 8 * 2 ^ (d_log * L) := Nat.mul_le_mul_left _ hDpow_le
        _ = 2 ^ (d_log * L + 8) := by rw [← pow_add, add_comm]
    exact le_trans hlin (le_trans hpow (Nat.pow_le_pow_right (by decide) hd_W))
  have hW_n : 2 * (max (2 * n) (K₀ * n) + n + 8) ≤ 2 ^ W := by
    have hK_le : K₀ ≤ 2 ^ d_log :=
      le_trans (Nat.le_mul_self K₀) (le_trans (le_max_left _ _) (le_of_lt hD₀_lt))
    have hmax_le : max (2 * n) (K₀ * n) ≤ 2 ^ (d_log + L) := by
      have h1 : 2 * n ≤ 2 ^ (1 + L) := by rw [pow_add, pow_one]; exact Nat.mul_le_mul_left 2 hn_le_2L
      have h2 : K₀ * n ≤ 2 ^ (d_log + L) := by
        rw [pow_add]; exact Nat.mul_le_mul hK_le hn_le_2L
      exact max_le (le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))) h2
    have hsum : max (2 * n) (K₀ * n) + n + 8 ≤ 2 ^ (d_log + L + 1) + 8 := by
      have : n ≤ 2 ^ (d_log + L) := le_trans hn_le_2L (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_succ]; omega
    exact le_trans (Nat.mul_le_mul_left 2 hsum)
      (two_mul_pow_add_const_le (le_refl 8) (by omega))
  have hW_p : 2 * (n ^ p_γ + 4) ≤ 2 ^ W := by
    have hp1 : n ^ p_γ ≤ 2 ^ (p_γ * L) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hn_le_2L p_γ
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hp1 4))
      (two_mul_pow_add_const_le (by decide)
        (mul_add_const_le_of_mul_le hL_pos
          (le_trans (Nat.mul_le_mul_right L (by omega : p_γ + 5 ≤ p_γ + 8)) hb_p)))
  have hW_q : 2 * (n ^ (3 * q_γ) + 4) ≤ 2 ^ W := by
    have hq1 : n ^ (3 * q_γ) ≤ 2 ^ (3 * q_γ * L) := by
      calc n ^ (3 * q_γ) ≤ (2 ^ L) ^ (3 * q_γ) := Nat.pow_le_pow_left hn_le_2L (3 * q_γ)
        _ = 2 ^ (L * (3 * q_γ)) := (pow_mul 2 L (3 * q_γ)).symm
        _ = 2 ^ (3 * q_γ * L) := by rw [Nat.mul_comm L]
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hq1 4))
      (two_mul_pow_add_const_le (by decide)
        (mul_add_const_le_of_mul_le hL_pos
          (le_trans (Nat.mul_le_mul_right L (by clear * -; omega : 3 * q_γ + 5 ≤ 3 * q_γ + 8)) hb_q)))
  have hW_val : 2 * (n ^ κ + 4) ≤ 2 ^ W := by
    have hv1 : n ^ κ ≤ 2 ^ (κ * L) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hn_le_2L κ
    have hc_ge : (κ + 5) * L ≤ W :=
      le_trans (Nat.mul_le_mul_right L (by rw [hc_S_eq]; omega)) hb_cS
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hv1 4))
      (two_mul_pow_add_const_le (by decide) (mul_add_const_le_of_mul_le hL_pos hc_ge))
  have hW_mem : 2 * (1 + 3 * (n * n) + 4) ≤ 2 ^ W := by
    have hn2 : n * n ≤ 2 ^ (2 * L) := by
      have : 2 * L = L + L := by omega
      rw [this, pow_add]; exact Nat.mul_le_mul hn_le_2L hn_le_2L
    have h1 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
    have h2 : 2 * (1 + 3 * (n * n) + 4) ≤ 16 * 2 ^ (2 * L) := by omega
    have h3 : 16 * 2 ^ (2 * L) = 2 ^ (2 * L + 4) := by
      have : (16 : ℕ) = 2 ^ 4 := by decide
      rw [this, ← pow_add, add_comm]
    rw [h3] at h2
    have hmem_ge : 2 * L + 4 ≤ W :=
      mul_add_const_le_of_mul_le hL_pos
        (le_trans (Nat.mul_le_mul_right L (by rw [hc_S_eq]; omega)) hb_cS)
    exact le_trans h2 (Nat.pow_le_pow_right (by decide) hmem_ge)
  have hW_coord : 2 * (K₀ ^ k * B + B + n + 4) ≤ 2 ^ W := by
    have hK_le : K₀ ≤ 2 ^ d_log :=
      le_trans (Nat.le_mul_self K₀) (le_trans (le_max_left _ _) (le_of_lt hD₀_lt))
    have h1 : K₀ ^ k * B ≤ 2 ^ (d_log + L) := by
      calc K₀ ^ k * B ≤ K₀ * n := hNB_le
        _ ≤ 2 ^ d_log * 2 ^ L := Nat.mul_le_mul hK_le hn_le_2L
        _ = 2 ^ (d_log + L) := (pow_add 2 d_log L).symm
    have h2 : B + n ≤ 2 * 2 ^ (d_log + L) := by
      have hn_le : n ≤ 2 ^ (d_log + L) :=
        le_trans hn_le_2L (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have h3 : K₀ ^ k * B + B + n + 4 ≤ 2 ^ (d_log + L + 2) + 4 := by
      rw [pow_succ, pow_succ]; omega
    exact le_trans (Nat.mul_le_mul_left 2 h3)
      (two_mul_pow_add_const_le (by decide) (by omega))
  have hKW : K₀ * K₀ < 2 ^ W := by
    have h1 : K₀ * K₀ ≤ D₀ := le_max_left _ _
    have hD_lt_W : D₀ < 2 ^ W :=
      lt_of_lt_of_le hD₀_lt (Nat.pow_le_pow_right (by decide) (by omega))
    exact lt_of_le_of_lt h1 hD_lt_W
  have hkW : 2 * (k + 2) ≤ 2 ^ W := by
    have : L ≤ n := by
      have : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
      have : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
      dsimp [L]; omega
    have : k ≤ n := le_trans hk_le_L this
    omega
  have hBW2 : 2 * (B + 2) ≤ 2 ^ W := by omega
  have hBW_lt : B < 2 ^ W := by omega
  have hW_d_yates : 2 * (max r₀ (K₀ * K₀) + 2) ≤ 2 ^ W := by
    have h1 : max r₀ (K₀ * K₀) ≤ D₀ :=
      max_le (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have h2 : D₀ < 2 ^ d_log := hD₀_lt
    exact le_trans (by omega : 2 * (max r₀ (K₀ * K₀) + 2) ≤ 2 * (2 ^ d_log + 2))
      (two_mul_pow_add_const_le (by decide) (by omega))
  have hW_d_yatesW : 2 * (max (K₀ * K₀) r₀ + 2) ≤ 2 ^ W := by
    rwa [max_comm]
  -- Slot magnitude bounds `M_U`, `M_V`, `M_6`, `M_7`, `scale ^ k`
  let M_U := (yatesNorm Φ_U) ^ k * n ^ κ
  let M_V := (yatesNorm Φ_V) ^ k * n ^ κ
  let M_6 := 2 * B * M_U * M_V
  let M_7 := (yatesNorm Ψ_W) ^ k * M_6
  have hnκ_le : n ^ κ ≤ 2 ^ (κ * L) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hn_le_2L κ
  have hMU_le : M_U ≤ 2 ^ ((n_log + κ) * L) := by
    have hU_le : yatesNorm Φ_U ≤ N_max := le_trans (le_max_left _ _) (le_max_right _ _)
    calc M_U ≤ N_max ^ k * n ^ κ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hU_le k)
      _ ≤ 2 ^ (n_log * L) * 2 ^ (κ * L) := Nat.mul_le_mul hNmax_k hnκ_le
      _ = 2 ^ ((n_log + κ) * L) := by rw [← pow_add]; congr 1; ring
  have hMV_le : M_V ≤ 2 ^ ((n_log + κ) * L) := by
    have hV_le : yatesNorm Φ_V ≤ N_max :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    calc M_V ≤ N_max ^ k * n ^ κ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hV_le k)
      _ ≤ 2 ^ (n_log * L) * 2 ^ (κ * L) := Nat.mul_le_mul hNmax_k hnκ_le
      _ = 2 ^ ((n_log + κ) * L) := by rw [← pow_add]; congr 1; ring
  have hR_p6 : B * (max M_U M_V) ^ 2 < 2 ^ S := by
    have hmax_UV : max M_U M_V ≤ 2 ^ ((n_log + κ) * L) := max_le hMU_le hMV_le
    have h1 : B * (max M_U M_V) ^ 2 ≤ 2 ^ (L + 2 * ((n_log + κ) * L)) := by
      calc B * (max M_U M_V) ^ 2
          ≤ 2 ^ L * (2 ^ ((n_log + κ) * L)) ^ 2 :=
            Nat.mul_le_mul (le_trans hB_le_n hn_le_2L) (Nat.pow_le_pow_left hmax_UV 2)
        _ = 2 ^ (L + 2 * ((n_log + κ) * L)) := by rw [← pow_mul, ← pow_add, mul_comm _ 2]
    have hlt_exp : L + 2 * ((n_log + κ) * L) < S := by
      dsimp [S]; rw [hc_S_eq]
      have : L + 2 * ((n_log + κ) * L) = (1 + 2 * n_log + 2 * κ) * L := by ring
      rw [this]
      have : (1 + 2 * n_log + 2 * κ) * L ≤ (3 + 3 * n_log + 2 * κ) * L :=
        Nat.mul_le_mul_right L (by omega)
      omega
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) hlt_exp)
  have hM7_pow : M_7 ≤ 2 ^ (1 + (1 + 3 * n_log + 2 * κ) * L) := by
    have hW_le : yatesNorm Ψ_W ≤ N_max :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hW_k : (yatesNorm Ψ_W) ^ k ≤ 2 ^ (n_log * L) :=
      le_trans (Nat.pow_le_pow_left hW_le k) hNmax_k
    have hM6_le : M_6 ≤ 2 * 2 ^ L * 2 ^ ((n_log + κ) * L) * 2 ^ ((n_log + κ) * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (le_trans hB_le_n hn_le_2L)) hMU_le) hMV_le
    calc M_7 ≤ 2 ^ (n_log * L) * (2 * 2 ^ L * 2 ^ ((n_log + κ) * L) * 2 ^ ((n_log + κ) * L)) :=
          Nat.mul_le_mul hW_k hM6_le
      _ = 2 ^ (1 + (1 + 3 * n_log + 2 * κ) * L) := by
          have h2 : (2 : ℕ) = 2 ^ 1 := rfl
          conv_lhs => rw [show 2 * 2 ^ L = 2 ^ 1 * 2 ^ L from rfl]
          simp only [← pow_add]
          congr 1; ring
  have hM7_exp_le : (1 + (1 + 3 * n_log + 2 * κ) * L) + 5 ≤ S := by
    dsimp [S]; rw [hc_S_eq]
    have h2L : 2 ≤ 2 * L := by omega
    have hsplit : (3 + 3 * n_log + 2 * κ) * L = (1 + 3 * n_log + 2 * κ) * L + 2 * L := by ring
    omega
  have hM7_S : M_7 < 2 ^ S :=
    lt_of_le_of_lt hM7_pow (Nat.pow_lt_pow_right (by decide) (by omega))
  have hM7_W : 2 * (M_7 + 4) ≤ 2 ^ W := by
    have h1 : 2 * (M_7 + 4) ≤ 2 * (2 ^ (1 + (1 + 3 * n_log + 2 * κ) * L) + 4) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add_right hM7_pow 4)
    exact le_trans h1 (le_trans (two_mul_pow_add_const_le (by decide) hM7_exp_le) h2S_le_2W)
  have hscale_W : S₀.scale ^ k < 2 ^ W := by
    have hs_le : S₀.scale ≤ N_max := le_max_left _ _
    have h1 : S₀.scale ^ k ≤ 2 ^ (n_log * L) :=
      le_trans (Nat.pow_le_pow_left hs_le k) hNmax_k
    have h2 : n_log * L < S := by
      dsimp [S]; rw [hc_S_eq]
      have : n_log * L ≤ (3 + 3 * n_log + 2 * κ) * L := Nat.mul_le_mul_right L (by omega)
      omega
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) h2) h2S_le_2W)
  -- Heap base address helpers (`j = 0 .. 7`)
  let hb (j : ℕ) : Int := -100 - (j : Int) * (D_pow : Int)
  have hhb_le : ∀ j : ℕ, hb j ≤ -100 := fun j => by
    dsimp only [hb]
    have hnn : (0 : Int) ≤ (j : Int) * (D_pow : Int) :=
      mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg D_pow)
    clear * - hnn; omega
  have hreg_ne_heap : ∀ (a : Int), -28 ≤ a → ∀ (j off : ℕ), a ≠ hb j - (off : Int) :=
    fun a ha j off => by
      have hj := hhb_le j
      clear * - ha hj; omega
  have hhb_W : ∀ j : ℕ, j < 8 → 2 * ((-hb j).natAbs + D_pow + 2) ≤ 2 ^ W := fun j hj => by
    have hnat : (-hb j).natAbs = 100 + j * D_pow := by
      have hpos : -hb j = ((100 + j * D_pow : ℕ) : Int) := by dsimp [hb]; push_cast; ring
      rw [hpos, Int.natAbs_natCast]
    rw [hnat]
    have hjm : (j + 1) * D_pow ≤ 8 * D_pow := Nat.mul_le_mul_right D_pow (by clear * - hj; omega)
    have hsum : 100 + j * D_pow + D_pow + 2 ≤ 100 + 8 * D_pow + 4 := by
      have heq : j * D_pow + D_pow = (j + 1) * D_pow := by ring
      clear * - hjm heq; omega
    clear * - hsum hDW; omega
  have hhb_disj : ∀ (j₁ j₂ : ℕ), j₁ ≠ j₂ →
      ∀ o₁ < D_pow, ∀ o₂ < D_pow, hb j₁ - (o₁ : Int) ≠ hb j₂ - (o₂ : Int) := by
    intro j₁ j₂ hne o₁ ho₁ o₂ ho₂ heq
    have h1 : j₁ * D_pow + o₁ = j₂ * D_pow + o₂ := by
      have : ((j₁ * D_pow + o₁ : ℕ) : Int) = ((j₂ * D_pow + o₂ : ℕ) : Int) := by
        dsimp [hb] at heq; push_cast; clear * - heq; linarith
      exact Int.ofNat.inj this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j₁ + 1) * D_pow ≤ j₂ * D_pow := Nat.mul_le_mul_right D_pow hlt
      rw [Nat.add_mul, Nat.one_mul] at hle
      clear * - h1 hle ho₁; omega
    · have hle : (j₂ + 1) * D_pow ≤ j₁ * D_pow := Nat.mul_le_mul_right D_pow hgt
      rw [Nat.add_mul, Nat.one_mul] at hle
      clear * - h1 hle ho₂; omega
  have hD_UV : (max r₀ (K₀ * K₀)) ^ k ≤ D_pow :=
    Nat.pow_le_pow_left
      (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) k
  have hD_W : (max (K₀ * K₀) r₀) ^ k ≤ D_pow := by rwa [max_comm]
  have hrpow_pos : 0 < r₀ ^ k := Nat.pow_pos hr₀
  have hrpow_le_D : r₀ ^ k ≤ D_pow :=
    Nat.pow_le_pow_left (le_trans (le_max_left _ _) (le_max_right _ _)) k
  -- Step budget decomposition
  unfold mainWordCapacityRelocProg
  have hT_total :
      (42 + p_γ + n * (3 * q_γ + 17) + 18 * L + 56 * D_pow + B * (4 + 10 * B)) +
      ((1 + (K₀ ^ k) * (4 + (K₀ ^ k) * ((26 + 17 * k + B * (4 + 39 * B)) + 3))) +
      ((8 + k * (12 + D_pow * (((20 * (K₀ * K₀) + 12) * r₀) + 18))) +
      ((8 + k * (12 + D_pow * (((20 * (K₀ * K₀) + 12) * r₀) + 18))) +
      ((1 + 25 * (r₀ ^ k)) +
      ((8 + k * (12 + D_pow * (((20 * r₀ + 12) * (K₀ * K₀)) + 18))) +
      (2 + n * (4 + n * (41 + 17 * k)))))))) ≤
      uniformWordCapacityTime p_γ q_γ K₀ r₀ n - 6 := by
    unfold uniformWordCapacityTime
    simp only [show n ≠ 0 by omega, ↓reduceIte]
    dsimp only [L, B, k, D_pow, D₀]
    omega
  apply RelocRunsWithin.mono hT_total (fun _ h => h)
  -- Phase 1–3
  refine RelocProg.runs_seq
    (runs_phase1to3SetupProg p_γ q_γ K₀ r₀ S₀.scale c_S hn hW_n hW_p hW_q hSW hpackW hDW
      m₀ hz ho hN) ?_
  intro m_s ⟨hSetup_s, hZero_s, hpres_s⟩
  have hMemA_s : ∀ u v : Fin n, m_s (((1 + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (A u v) :=
    fun u v => (hpres_s _ (Int.natCast_nonneg _)).trans (hMemA u v)
  have hMemB_s : ∀ u v : Fin n,
      m_s (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (B_mat u v) :=
    fun u v => (hpres_s _ (Int.natCast_nonneg _)).trans (hMemB u v)
  -- Phase 4
  refine RelocProg.runs_seq
    (runs_phase4PackProg hK₀ hB_pos hKW hkW hBW2 hpackW hW_coord hW_mem hW_val hDW
      A B_mat hA hB m_s hSetup_s hZero_s hMemA_s hMemB_s) ?_
  intro m_4 ⟨hSetup_4, hU_4, hV_4, hZero_4, _⟩
  have hneg_4 : (m_4 (-3)).toInt < 0 := by
    rw [hSetup_4.rNeg, toInt_ofInt_of_two_mul_le (by simp; omega)]; omega
  have hrHeap_eq : ∀ (m : Int → BitVec W), SetupRegs W n K₀ r₀ S₀.scale B k S m →
      ∀ j : ℕ, j < 8 → m (-(21 + (j : Int))) = BitVec.ofInt W (hb j) :=
    fun m hs j hj => hs.rHeap j hj
  -- Phase 5U (`yatesProg r₀ (K₀ * K₀) Φ_U (-21) (-22) (-9)`)
  have hU_4' : ∀ off < D_pow,
      ∃ up um : ℕ,
        m_4 (hb 0 - (off : Int)) = BitVec.ofNat W up ∧
        m_4 (hb 1 - (off : Int)) = BitVec.ofNat W um ∧
        DualPacked (packLeft (2 ^ S)) (n ^ κ) up um (blockGridAt A K₀ k B off) := by
    intro off hoff
    have h0 : hb 0 - (off : Int) = -100 - (off : Int) := by dsimp [hb]; ring
    have h1 : hb 1 - (off : Int) = -100 - (D_pow : Int) - (off : Int) := by dsimp [hb]; ring
    rw [h0, h1]; exact hU_4 off hoff
  refine RelocProg.runs_seq
    (runs_yatesProg hr₀ hM₀ hD_UV (packLeft_zero (2 ^ S) B B) (packLeft_add (2 ^ S))
      (fun c X => packLeft_smul (2 ^ S) c X) Φ_U (rBaseP := -21) (rBaseM := -22) (rInPow := -9)
      (by decide) (by decide) (by decide)
      (hhb_le 0) (hhb_le 1) (hhb_le 6) (hhb_le 7) hkW hW_d_yates
      (hhb_W 0 (by decide)) (hhb_W 1 (by decide)) (hhb_W 6 (by decide)) (hhb_W 7 (by decide))
      (hhb_disj 0 1 (by decide)) (hhb_disj 0 6 (by decide)) (hhb_disj 0 7 (by decide))
      (hhb_disj 1 6 (by decide)) (hhb_disj 1 7 (by decide)) (hhb_disj 6 7 (by decide))
      m_4 hSetup_4.rZero hSetup_4.rOne hneg_4 hSetup_4.rk hSetup_4.rMpow
      (by simpa using hrHeap_eq m_4 hSetup_4 0 (by decide))
      (by simpa using hrHeap_eq m_4 hSetup_4 1 (by decide))
      (by simpa using hrHeap_eq m_4 hSetup_4 6 (by decide))
      (by simpa using hrHeap_eq m_4 hSetup_4 7 (by decide)) hU_4') ?_
  intro m_5u ⟨hU_enc, hpres_5u⟩
  have hSetup_5u : SetupRegs W n K₀ r₀ S₀.scale B k S m_5u :=
    hSetup_4.of_eq fun a h1 _ => hpres_5u a (not_mem_yatesRegScratch (Or.inr (by clear * - h1; omega)))
      (fun off _ => ⟨hreg_ne_heap a h1 0 off, hreg_ne_heap a h1 1 off,
        hreg_ne_heap a h1 6 off, hreg_ne_heap a h1 7 off⟩)
  have hneg_5u : (m_5u (-3)).toInt < 0 := by
    rw [hSetup_5u.rNeg, toInt_ofInt_of_two_mul_le (by simp; clear * - hDW; omega)]; decide
  have hV_5u : ∀ off < D_pow,
      ∃ vp vm : ℕ,
        m_5u (hb 2 - (off : Int)) = BitVec.ofNat W vp ∧
        m_5u (hb 3 - (off : Int)) = BitVec.ofNat W vm ∧
        DualPacked (packRight (2 ^ S) B) (n ^ κ) vp vm (blockGridAt B_mat K₀ k B off) := by
    intro off hoff
    rw [hpres_5u (hb 2 - (off : Int))
          (not_mem_yatesRegScratch (Or.inl (by have h := hhb_le 2; clear * - h; omega)))
          (fun o2 ho2 => ⟨hhb_disj 2 0 (by decide) off hoff o2 ho2,
            hhb_disj 2 1 (by decide) off hoff o2 ho2,
            hhb_disj 2 6 (by decide) off hoff o2 ho2,
            hhb_disj 2 7 (by decide) off hoff o2 ho2⟩),
        hpres_5u (hb 3 - (off : Int))
          (not_mem_yatesRegScratch (Or.inl (by have h := hhb_le 3; clear * - h; omega)))
          (fun o2 ho2 => ⟨hhb_disj 3 0 (by decide) off hoff o2 ho2,
            hhb_disj 3 1 (by decide) off hoff o2 ho2,
            hhb_disj 3 6 (by decide) off hoff o2 ho2,
            hhb_disj 3 7 (by decide) off hoff o2 ho2⟩)]
    exact hV_4 off hoff
  -- Phase 5V (`yatesProg r₀ (K₀ * K₀) Φ_V (-23) (-24) (-9)`)
  refine RelocProg.runs_seq
    (runs_yatesProg hr₀ hM₀ hD_UV (packRight_zero (2 ^ S) B B B) (packRight_add (2 ^ S) B)
      (fun c Y => packRight_smul (2 ^ S) B c Y) Φ_V (rBaseP := -23) (rBaseM := -24) (rInPow := -9)
      (by decide) (by decide) (by decide)
      (hhb_le 2) (hhb_le 3) (hhb_le 6) (hhb_le 7) hkW hW_d_yates
      (hhb_W 2 (by decide)) (hhb_W 3 (by decide)) (hhb_W 6 (by decide)) (hhb_W 7 (by decide))
      (hhb_disj 2 3 (by decide)) (hhb_disj 2 6 (by decide)) (hhb_disj 2 7 (by decide))
      (hhb_disj 3 6 (by decide)) (hhb_disj 3 7 (by decide)) (hhb_disj 6 7 (by decide))
      m_5u hSetup_5u.rZero hSetup_5u.rOne hneg_5u hSetup_5u.rk hSetup_5u.rMpow
      (by simpa using hrHeap_eq m_5u hSetup_5u 2 (by decide))
      (by simpa using hrHeap_eq m_5u hSetup_5u 3 (by decide))
      (by simpa using hrHeap_eq m_5u hSetup_5u 6 (by decide))
      (by simpa using hrHeap_eq m_5u hSetup_5u 7 (by decide)) hV_5u) ?_
  intro m_5v ⟨hV_enc, hpres_5v⟩
  have hSetup_5v : SetupRegs W n K₀ r₀ S₀.scale B k S m_5v :=
    hSetup_5u.of_eq fun a h1 _ => hpres_5v a (not_mem_yatesRegScratch (Or.inr (by clear * - h1; omega)))
      (fun off _ => ⟨hreg_ne_heap a h1 2 off, hreg_ne_heap a h1 3 off,
        hreg_ne_heap a h1 6 off, hreg_ne_heap a h1 7 off⟩)
  have hU_5v : ∀ α < r₀ ^ k,
      ∃ up um : ℕ,
        m_5v (hb 0 - (α : Int)) = BitVec.ofNat W up ∧
        m_5v (hb 1 - (α : Int)) = BitVec.ofNat W um ∧
        DualPacked (packLeft (2 ^ S)) M_U up um
          (fun i j => yatesRun r₀ (K₀ * K₀) hr₀ Φ_U k
            (fun x => blockGridAt A K₀ k B x i j) α) := by
    intro α hα
    have hαD : α < D_pow := lt_of_lt_of_le hα hrpow_le_D
    rw [hpres_5v (hb 0 - (α : Int))
          (not_mem_yatesRegScratch (Or.inl (by have h := hhb_le 0; clear * - h; omega)))
          (fun o2 ho2 => ⟨hhb_disj 0 2 (by decide) α hαD o2 ho2,
            hhb_disj 0 3 (by decide) α hαD o2 ho2,
            hhb_disj 0 6 (by decide) α hαD o2 ho2,
            hhb_disj 0 7 (by decide) α hαD o2 ho2⟩),
        hpres_5v (hb 1 - (α : Int))
          (not_mem_yatesRegScratch (Or.inl (by have h := hhb_le 1; clear * - h; omega)))
          (fun o2 ho2 => ⟨hhb_disj 1 2 (by decide) α hαD o2 ho2,
            hhb_disj 1 3 (by decide) α hαD o2 ho2,
            hhb_disj 1 6 (by decide) α hαD o2 ho2,
            hhb_disj 1 7 (by decide) α hαD o2 ho2⟩)]
    exact hU_enc α hα
  -- Phase 6 (`phase6PointwiseMulProg`)
  refine RelocProg.runs_seq
    (runs_phase6PointwiseMulProg hB_pos (by dsimp [S]; clear * -; omega) hrpow_pos hrpow_le_D
      hR_p6 hpackW (hhb_le 0) (hhb_le 1) (hhb_le 2) (hhb_le 3) (hhb_le 4) (hhb_le 5)
      (hhb_W 0 (by decide)) (hhb_W 1 (by decide)) (hhb_W 2 (by decide))
      (hhb_W 3 (by decide)) (hhb_W 4 (by decide)) (hhb_W 5 (by decide))
      (fun o₁ h₁ o₂ h₂ => ⟨hhb_disj 4 0 (by decide) o₁ h₁ o₂ h₂,
        hhb_disj 4 1 (by decide) o₁ h₁ o₂ h₂, hhb_disj 4 2 (by decide) o₁ h₁ o₂ h₂,
        hhb_disj 4 3 (by decide) o₁ h₁ o₂ h₂⟩)
      (fun o₁ h₁ o₂ h₂ => ⟨hhb_disj 5 0 (by decide) o₁ h₁ o₂ h₂,
        hhb_disj 5 1 (by decide) o₁ h₁ o₂ h₂, hhb_disj 5 2 (by decide) o₁ h₁ o₂ h₂,
        hhb_disj 5 3 (by decide) o₁ h₁ o₂ h₂⟩)
      (hhb_disj 4 5 (by decide))
      m_5v hSetup_5v.rOne (by rw [hSetup_5v.rRpow, BitVec.ofInt_natCast]) hSetup_5v.rTargetMask
      (by simpa using hrHeap_eq m_5v hSetup_5v 0 (by decide))
      (by simpa using hrHeap_eq m_5v hSetup_5v 1 (by decide))
      (by simpa using hrHeap_eq m_5v hSetup_5v 2 (by decide))
      (by simpa using hrHeap_eq m_5v hSetup_5v 3 (by decide))
      (by simpa using hrHeap_eq m_5v hSetup_5v 4 (by decide))
      (by simpa using hrHeap_eq m_5v hSetup_5v 5 (by decide))
      hU_5v hV_enc) ?_
  intro m_6 ⟨hZ_6, hpres_6⟩
  have hSetup_6 : SetupRegs W n K₀ r₀ S₀.scale B k S m_6 :=
    hSetup_5v.of_eq fun a h1 _ => hpres_6 a (not_mem_phase6Scratch (Or.inr (by clear * - h1; omega)))
      (fun off _ => ⟨hreg_ne_heap a h1 4 off, hreg_ne_heap a h1 5 off⟩)
  have hneg_6 : (m_6 (-3)).toInt < 0 := by
    rw [hSetup_6.rNeg, toInt_ofInt_of_two_mul_le (by simp; clear * - hDW; omega)]; decide
  let U_fn : ℕ → Fin B → Fin B → ℤ := fun α i j =>
    yatesRun r₀ (K₀ * K₀) hr₀ Φ_U k (fun x => blockGridAt A K₀ k B x i j) α
  let V_fn : ℕ → Fin B → Fin B → ℤ := fun α i j =>
    yatesRun r₀ (K₀ * K₀) hr₀ Φ_V k (fun x => blockGridAt B_mat K₀ k B x i j) α
  let Z_raw : ℕ → Fin B → Fin B → ℤ := fun off =>
    if off < r₀ ^ k then (fun i j => ∑ l : Fin B, U_fn off i l * V_fn off l j)
    else (fun _ _ => 0)
  have hZ_6_all : ∀ off < D_pow,
      ∃ zp zm : ℕ,
        m_6 (hb 4 - (off : Int)) = BitVec.ofNat W zp ∧
        m_6 (hb 5 - (off : Int)) = BitVec.ofNat W zm ∧
        DualPacked (packTarget (2 ^ S) B B) M_6 zp zm (Z_raw off) := by
    intro off hoff
    dsimp only [Z_raw]
    by_cases hlt_r : off < r₀ ^ k
    · simp only [hlt_r, ↓reduceIte]
      exact hZ_6 off hlt_r
    · simp only [hlt_r, ↓reduceIte]
      have hz4 : m_6 (hb 4 - (off : Int)) = BitVec.ofNat W 0 := by
        rw [hpres_6 _ (not_mem_phase6Scratch (Or.inl (by have h := hhb_le 4; clear * - h; omega)))
              (fun α hα => ⟨by intro heq; have : off = α := by clear * - heq; omega
                               exact hlt_r (this ▸ hα),
                hhb_disj 4 5 (by decide) off hoff α (lt_of_lt_of_le hα hrpow_le_D)⟩),
            hpres_5v _ (not_mem_yatesRegScratch (Or.inl (by have h := hhb_le 4; clear * - h; omega)))
              (fun o2 ho2 => ⟨hhb_disj 4 2 (by decide) off hoff o2 ho2,
                hhb_disj 4 3 (by decide) off hoff o2 ho2,
                hhb_disj 4 6 (by decide) off hoff o2 ho2,
                hhb_disj 4 7 (by decide) off hoff o2 ho2⟩),
            hpres_5u _ (not_mem_yatesRegScratch (Or.inl (by have h := hhb_le 4; clear * - h; omega)))
              (fun o2 ho2 => ⟨hhb_disj 4 0 (by decide) off hoff o2 ho2,
                hhb_disj 4 1 (by decide) off hoff o2 ho2,
                hhb_disj 4 6 (by decide) off hoff o2 ho2,
                hhb_disj 4 7 (by decide) off hoff o2 ho2⟩)]
        have heq4 : hb 4 - (off : Int) = -100 - ((4 * D_pow + off : ℕ) : Int) := by
          dsimp [hb]; push_cast; ring
        rw [heq4]; exact hZero_4 (4 * D_pow + off)
          (Nat.le_add_right (4 * D_pow) off)
          (by change 4 * D_pow + off < 8 * D_pow; clear * - hoff; omega)
      have hz5 : m_6 (hb 5 - (off : Int)) = BitVec.ofNat W 0 := by
        rw [hpres_6 _ (not_mem_phase6Scratch (Or.inl (by have h := hhb_le 5; clear * - h; omega)))
              (fun α hα => ⟨hhb_disj 5 4 (by decide) off hoff α (lt_of_lt_of_le hα hrpow_le_D),
                by intro heq; have : off = α := by clear * - heq; omega
                   exact hlt_r (this ▸ hα)⟩),
            hpres_5v _ (not_mem_yatesRegScratch (Or.inl (by have h := hhb_le 5; clear * - h; omega)))
              (fun o2 ho2 => ⟨hhb_disj 5 2 (by decide) off hoff o2 ho2,
                hhb_disj 5 3 (by decide) off hoff o2 ho2,
                hhb_disj 5 6 (by decide) off hoff o2 ho2,
                hhb_disj 5 7 (by decide) off hoff o2 ho2⟩),
            hpres_5u _ (not_mem_yatesRegScratch (Or.inl (by have h := hhb_le 5; clear * - h; omega)))
              (fun o2 ho2 => ⟨hhb_disj 5 0 (by decide) off hoff o2 ho2,
                hhb_disj 5 1 (by decide) off hoff o2 ho2,
                hhb_disj 5 6 (by decide) off hoff o2 ho2,
                hhb_disj 5 7 (by decide) off hoff o2 ho2⟩)]
        have heq5 : hb 5 - (off : Int) = -100 - ((5 * D_pow + off : ℕ) : Int) := by
          dsimp [hb]; push_cast; ring
        rw [heq5]; exact hZero_4 (5 * D_pow + off)
          (by change 4 * D_pow ≤ 5 * D_pow + off; clear * - hoff; omega)
          (by change 5 * D_pow + off < 8 * D_pow; clear * - hoff; omega)
      exact ⟨0, 0, hz4, hz5,
        dualPacked_mono (Nat.zero_le _) (dualPacked_zero _ (packTarget_zero _ _ _ _))⟩
  -- Phase 7Z (`yatesProg (K₀ * K₀) r₀ Ψ_W (-25) (-26) (-10)`)
  refine RelocProg.runs_seq
    (runs_yatesProg hM₀ hr₀ hD_W (packTarget_zero (2 ^ S) B B B) (packTarget_add (2 ^ S) B B)
      (fun c Z => packTarget_smul (2 ^ S) B B c Z) Ψ_W (rBaseP := -25) (rBaseM := -26) (rInPow := -10)
      (by decide) (by decide) (by decide)
      (hhb_le 4) (hhb_le 5) (hhb_le 6) (hhb_le 7) hkW hW_d_yatesW
      (hhb_W 4 (by decide)) (hhb_W 5 (by decide)) (hhb_W 6 (by decide)) (hhb_W 7 (by decide))
      (hhb_disj 4 5 (by decide)) (hhb_disj 4 6 (by decide)) (hhb_disj 4 7 (by decide))
      (hhb_disj 5 6 (by decide)) (hhb_disj 5 7 (by decide)) (hhb_disj 6 7 (by decide))
      m_6 hSetup_6.rZero hSetup_6.rOne hneg_6 hSetup_6.rk hSetup_6.rRpow
      (by simpa using hrHeap_eq m_6 hSetup_6 4 (by decide))
      (by simpa using hrHeap_eq m_6 hSetup_6 5 (by decide))
      (by simpa using hrHeap_eq m_6 hSetup_6 6 (by decide))
      (by simpa using hrHeap_eq m_6 hSetup_6 7 (by decide)) hZ_6_all) ?_
  intro m_7 ⟨hZ_dec, hpres_7⟩
  have hSetup_7 : SetupRegs W n K₀ r₀ S₀.scale B k S m_7 :=
    hSetup_6.of_eq fun a h1 _ => hpres_7 a (not_mem_yatesRegScratch (Or.inr (by clear * - h1; omega)))
      (fun off _ => ⟨hreg_ne_heap a h1 4 off, hreg_ne_heap a h1 5 off,
        hreg_ne_heap a h1 6 off, hreg_ne_heap a h1 7 off⟩)
  -- Phase 8 (`phase8UnpackProg K₀`)
  let Z_dec_fn : ℕ → Fin B → Fin B → ℤ := fun addr i j =>
    yatesRun (K₀ * K₀) r₀ hM₀ Ψ_W k (fun x => Z_raw x i j) addr
  have hZ_ident_all : ∀ (row col : ℕ) (hrow : row < n) (hcol : col < n),
      Z_dec_fn (interleaveDigits K₀ k (row / B) (col / B))
        ⟨row % B, Nat.mod_lt row hB_pos⟩ ⟨col % B, Nat.mod_lt col hB_pos⟩ =
      ((S₀.scale : ℤ) ^ k) * ∑ l : Fin n, A ⟨row, hrow⟩ l * B_mat l ⟨col, hcol⟩ := by
    intro row col hrow hcol
    let I_blk := row / B
    let K_blk := col / B
    let r_fin : Fin B := ⟨row % B, Nat.mod_lt row hB_pos⟩
    let c_fin : Fin B := ⟨col % B, Nat.mod_lt col hB_pos⟩
    have hI : I_blk < K₀ ^ k := (Nat.div_lt_iff_lt_mul hB_pos).mpr (lt_of_lt_of_le hrow hcover)
    have hK : K_blk < K₀ ^ k := (Nat.div_lt_iff_lt_mul hB_pos).mpr (lt_of_lt_of_le hcol hcover)
    have haddr_lt : interleaveDigits K₀ k I_blk K_blk < (K₀ * K₀) ^ k :=
      interleaveDigits_lt hK₀ k I_blk K_blk
    dsimp only [Z_dec_fn]
    rw [yatesRun_congr_lt hM₀ hr₀ Ψ_W k
      (F₂ := fun α => ∑ l : Fin B, U_fn α r_fin l * V_fn α l c_fin)
      (fun α hα => by dsimp only [Z_raw]; simp only [hα, ↓reduceIte]; rfl) haddr_lt]
    rw [scaledScheme_yates_block_matmul_ident hK₀ hr₀ S₀ k
      (blockGridAt A K₀ k B) (blockGridAt B_mat K₀ k B) hI hK r_fin c_fin]
    congr 1
    exact paddedBlockSum_eq_matMul hK₀ hB_pos hcover A B_mat hrow hcol
  have hZ_heap_7 : ∀ addr < (K₀ * K₀) ^ k,
      ∃ zp zm : ℕ,
        m_7 (-100 - 4 * (D_pow : Int) - (addr : Int)) = BitVec.ofNat W zp ∧
        m_7 (-100 - 5 * (D_pow : Int) - (addr : Int)) = BitVec.ofNat W zm ∧
        DualPacked (packTarget (2 ^ S) B B) M_7 zp zm (Z_dec_fn addr) := by
    intro addr haddr
    exact hZ_dec addr haddr
  exact runs_phase8UnpackProg hn hK₀ hB_pos S₀.scale_pos hcover hKW hkW hBW_lt hpackW
    hW_mem hDW hM7_S hM7_W hscale_W A B_mat hZ_ident_all m_7 hSetup_7 hZ_heap_7

/-- **End-to-End Uniform Executable `StdInstr` Solver Theorem for Fixed `(p_γ, q_γ, S₀, κ)`**:
Solves `IntMatMulProblem` for **all** `n : ℕ` and **all** `W : ℕ` (including `n = 0, W = 0`)
within `uniformWordCapacityTime p_γ q_γ K₀ r₀ n` steps whenever `n ≥ 1` satisfies the base and
3D-packing word-capacity inequalities. -/
theorem uniformWordCapacityMatMulProg_solves {p_γ q_γ K₀ r₀ κ n W : ℕ}
    (hK₀_gt : 1 < K₀)
    (S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀))
    (A B_mat : Fin n → Fin n → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ n ^ κ)
    (hB : ∀ i j, (B_mat i j).natAbs ≤ n ^ κ)
    (hW_base : n ≥ 1 → schemeWordMult p_γ q_γ K₀ r₀ (by omega) S₀ κ * (Nat.log2 n + 1) ≤ W)
    (hW_pack : n ≥ 1 →
      (optBlockStep p_γ q_γ n n) ^ 3 *
        (2 * schemeSlotMult (by omega) S₀ κ + 8) * (Nat.log2 n + 1) ≤ W) :
    IntMatMulProblem.SolvedByStd (A, B_mat)
      (uniformWordCapacityMatMulProg p_γ q_γ K₀ r₀ (by omega) S₀ κ) W
      (uniformWordCapacityTime p_γ q_γ K₀ r₀ n) := by
  let P₀ : List StdInstr :=
    [.const (-1) 0, .const (-2) 1, .load (-4) (-1), .sub (-36) (-1) (-4), .bltz (-36) 6, .accept]
  let R := mainWordCapacityRelocProg p_γ q_γ K₀ r₀ (by omega) S₀ κ
  let P := uniformWordCapacityMatMulProg p_γ q_γ K₀ r₀ (by omega) S₀ κ
  have hP_def : P = P₀ ++ R.build 6 ++ [StdInstr.accept] := rfl
  let m_init := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B_mat))
  have hm_init_0 : m_init 0 = BitVec.ofNat W n := by
    dsimp [m_init, loadWords]; simp [BitVec.ofInt_natCast]
  let pre4 : List StdInstr :=
    [.const (-1) 0, .const (-2) 1, .load (-4) (-1), .sub (-36) (-1) (-4)]
  let m_pre := slState pre4 m_init
  have hP_pre : P = [] ++ pre4 ++ ([StdInstr.bltz (-36) 6, StdInstr.accept] ++
      R.build 6 ++ [StdInstr.accept]) := by
    simp [hP_def, P₀, pre4]
  have hstep_pre : ∀ t_rem : ℕ,
      execStd P (4 + t_rem) 0 m_init = execStd P t_rem 4 m_pre := fun t_rem => by
    have hex := execStd_straightLine_block [] pre4
      ([StdInstr.bltz (-36) 6, StdInstr.accept] ++ R.build 6 ++ [StdInstr.accept])
      t_rem m_init m_pre (runStraightLine_eq_slState _ (by decide) m_init)
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at hex
    rw [hP_pre]; exact hex
  have hm_pre_1 : m_pre (-1) = BitVec.ofInt W 0 := by
    dsimp [m_pre, pre4, slState, stepStraightLine]
  have hm_pre_2 : m_pre (-2) = BitVec.ofInt W 1 := by
    dsimp [m_pre, pre4, slState, stepStraightLine]
  have hm_pre_4 : m_pre (-4) = BitVec.ofNat W n := by
    dsimp [m_pre, pre4, slState, stepStraightLine]
    simp [hm_init_0]
  have hm_pre_36 : m_pre (-36) = BitVec.ofInt W 0 - BitVec.ofNat W n := by
    dsimp [m_pre, pre4, slState, stepStraightLine]
    simp [hm_init_0]
  have hm_pre_nn : ∀ a : Int, 0 ≤ a → m_pre a = m_init a := fun a ha => by
    dsimp [m_pre, pre4, slState, stepStraightLine]
    simp [show a ≠ -36 by omega, show a ≠ -4 by omega,
          show a ≠ -2 by omega, show a ≠ -1 by omega]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0` (valid even at `W = 0`!)
    have h36_zero : (m_pre (-36)).toInt = 0 := by
      rw [hm_pre_36]; simp
    have hex6 : execStd P 6 0 m_init = some (true, m_pre) := by
      rw [show (6 : ℕ) = 4 + 2 from rfl, hstep_pre 2]
      have hget4 : P.getD 4 .reject = .bltz (-36) 6 := rfl
      have hget5 : P.getD 5 .reject = .accept := rfl
      conv_lhs => unfold execStd
      rw [hget4]; dsimp only
      rw [h36_zero]; simp only [lt_self_iff_false, ↓reduceIte]
      conv_lhs => unfold execStd
      rw [hget5]
    have htime0 : uniformWordCapacityTime p_γ q_γ K₀ r₀ 0 = 6 := rfl
    rw [htime0]
    exact ⟨true, m_pre, hex6, ⟨fun _ => trivial, fun _ => rfl⟩, fun i => i.elim0⟩
  · -- `n ≥ 1`
    have hW_b := hW_base hn
    have hW_p := hW_pack hn
    have hn_two_W : 2 * (n + 2) ≤ 2 ^ W := by
      have hL1 : 1 ≤ Nat.log2 n + 1 := by omega
      have hn_lt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
      have hc_le : (2 * schemeSlotMult (by omega) S₀ κ + 8) * (Nat.log2 n + 1) ≤ W :=
        le_trans (Nat.mul_le_mul_right _ (le_max_left _ _)) hW_b
      have hW_ge : (Nat.log2 n + 1) + 5 ≤ W := by
        have : 8 ≤ 2 * schemeSlotMult (by omega) S₀ κ + 8 := by omega
        nlinarith
      exact le_trans (by omega : 2 * (n + 2) ≤ 2 * (2 ^ (Nat.log2 n + 1) + 2))
        (two_mul_pow_add_const_le (by decide) hW_ge)
    have h36_neg : (m_pre (-36)).toInt < 0 := by
      rw [hm_pre_36, ← BitVec.ofInt_natCast W n, ← bitvec_ofInt_sub, zero_sub,
          toInt_ofInt_of_two_mul_le (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega)]
      omega
    have hMemA : ∀ u v : Fin n, m_pre (((1 + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (A u v) :=
      fun u v => (hm_pre_nn _ (Int.natCast_nonneg _)).trans (loadWords_matA A B_mat u v)
    have hMemB : ∀ u v : Fin n,
        m_pre (((1 + n * n + (u.1 * n + v.1) : ℕ) : Int)) = BitVec.ofInt W (B_mat u v) :=
      fun u v => (hm_pre_nn _ (Int.natCast_nonneg _)).trans (loadWords_matB A B_mat u v)
    have hruns := runs_mainWordCapacityRelocProg hn hK₀_gt S₀ A B_mat hA hB hW_b hW_p
      m_pre hm_pre_1 hm_pre_2 hm_pre_4 hMemA hMemB
    rcases hruns P₀ [StdInstr.accept] with ⟨t_act, m_done, ht_act, hout_done, hex_R⟩
    have hP₀_len : P₀.length = 6 := rfl
    rw [hP₀_len, ← hP_def] at hex_R
    have hex_acc : execStd P 1 (6 + R.len) m_done = some (true, m_done) := by
      have hget : P.getD (6 + R.len) .reject = .accept := by
        rw [hP_def, List.append_assoc]
        have hlen1 : (P₀ ++ R.build 6).length = 6 + R.len := by
          rw [List.length_append, hP₀_len, R.len_build]
        rw [← hlen1]
        simp [List.getD_eq_getElem?_getD]
      conv_lhs => unfold execStd
      rw [hget]
    have hex_full : execStd P (4 + ((t_act + 1) + 1)) 0 m_init = some (true, m_done) := by
      rw [hstep_pre ((t_act + 1) + 1)]
      have hget4 : P.getD 4 .reject = .bltz (-36) 6 := rfl
      conv_lhs => unfold execStd
      rw [hget4]; dsimp only
      simp only [h36_neg, ↓reduceIte]
      rw [hex_R 1, hex_acc]
    have hT_ge6 : 6 ≤ uniformWordCapacityTime p_γ q_γ K₀ r₀ n := by
      unfold uniformWordCapacityTime
      simp only [show n ≠ 0 by omega, ↓reduceIte]; omega
    have ht_le : 4 + ((t_act + 1) + 1) ≤ uniformWordCapacityTime p_γ q_γ K₀ r₀ n := by omega
    refine ⟨true, m_done, execStd_mono P ht_le 0 m_init hex_full,
      ⟨fun _ => trivial, fun _ => rfl⟩, ?_⟩
    intro i j
    have hlen_in : (IntMatMulProblem.input (A, B_mat)).length = 2 * (n * n) := by
      dsimp [IntMatMulProblem]
      rw [List.length_append, rowByRow_len_sq, rowByRow_len_sq]; ring
    dsimp only
    rw [hlen_in, hout_done i j]
    apply toInt_ofInt_of_two_mul_le
    set s_abs : ℕ := (∑ k_idx : Fin n, A i k_idx * B_mat k_idx j).natAbs
    have hsum_abs : s_abs ≤ n * (n ^ κ) ^ 2 := by
      have htri : ∀ (s : Finset (Fin n)),
          (∑ k_idx ∈ s, A i k_idx * B_mat k_idx j).natAbs ≤
            ∑ k_idx ∈ s, (A i k_idx * B_mat k_idx j).natAbs := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      calc s_abs
          ≤ ∑ k_idx : Fin n, (A i k_idx * B_mat k_idx j).natAbs := htri Finset.univ
        _ ≤ ∑ _k_idx : Fin n, (n ^ κ) ^ 2 := Finset.sum_le_sum fun k_idx _ => by
            rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul (hA i k_idx) (hB k_idx j)
        _ = n * (n ^ κ) ^ 2 := by simp
    let L := Nat.log2 n + 1
    have hn_le_2L : n ≤ 2 ^ L := le_of_lt Nat.lt_log2_self
    have hprod_le : n * (n ^ κ) ^ 2 ≤ 2 ^ ((2 * κ + 1) * L) := by
      have hnκ : n ^ κ ≤ 2 ^ (κ * L) := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hn_le_2L κ
      calc n * (n ^ κ) ^ 2
          ≤ 2 ^ L * (2 ^ (κ * L)) ^ 2 :=
            Nat.mul_le_mul hn_le_2L (Nat.pow_le_pow_left hnκ 2)
        _ = 2 ^ ((2 * κ + 1) * L) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
    have hc_le : (2 * schemeSlotMult (by omega) S₀ κ + 8) * L ≤ W :=
      le_trans (Nat.mul_le_mul_right L (le_max_left _ _)) hW_b
    have hW_exp : (2 * κ + 1) * L + 5 ≤ W := by
      have hsm_ge : 3 + 2 * κ ≤ schemeSlotMult (by omega) S₀ κ := by
        dsimp only [schemeSlotMult]; omega
      have hL1 : 1 ≤ L := by dsimp [L]; omega
      nlinarith
    have hle2 : 2 * (s_abs + 1) ≤ 2 * (2 ^ ((2 * κ + 1) * L) + 1) := by
      have : s_abs ≤ 2 ^ ((2 * κ + 1) * L) := le_trans hsum_abs hprod_le
      omega
    exact le_trans hle2 (two_mul_pow_add_const_le (by decide) hW_exp)


/-! ## Section 4: Asymptotic Word-Length Phase Transition & Cube-Root Word-Length `O(n^{2+ε})` -/

/-- Reindex a square `ScaledIntMatMulScheme I₀ I₀ R₀` along an equivalence `e : I₀' ≃ I₀`. -/
def ScaledIntMatMulScheme.reindexSquare {I₀ I₀' R₀ : Type*}
    [Fintype I₀] [DecidableEq I₀] [Fintype I₀'] [DecidableEq I₀'] [Fintype R₀]
    (e : I₀' ≃ I₀) (S : ScaledIntMatMulScheme I₀ I₀ R₀) :
    ScaledIntMatMulScheme I₀' I₀' R₀ where
  scale := S.scale
  scale_pos := S.scale_pos
  u r pq := S.u r (e pq.1, e pq.2)
  v r qp := S.v r (e qp.1, e qp.2)
  w r ik := S.w r (e ik.1, e ik.2)
  ident i k p₀ p₁ q₀ q₁ := by
    simpa only [e.injective.eq_iff] using S.ident (e i) (e k) (e p₀) (e p₁) (e q₀) (e q₁)

private lemma log2_add_one_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_log : ℝ, 1 ≤ C_log ∧
      ∀ n : ℕ, 2 ≤ n → ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ C_log * (n : ℝ) ^ δ := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hden : (0 : ℝ) < δ * Real.log 2 := mul_pos hδ hlog2
  refine ⟨(δ * Real.log 2)⁻¹ + 1, by
    have : (0 : ℝ) ≤ (δ * Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt hden)
    linarith, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_le : (2 : ℝ) ^ Nat.log2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega)
  have hlog_le : (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_le
  have hexp : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    have h1 : δ * Real.log (n : ℝ) + 1 ≤ (n : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) δ]
      exact Real.add_one_le_exp (δ * Real.log (n : ℝ))
    linarith
  have hmul_le : (δ * Real.log 2) * (Nat.log2 n : ℝ) ≤ (n : ℝ) ^ δ := by
    calc (δ * Real.log 2) * (Nat.log2 n : ℝ)
        = δ * ((Nat.log2 n : ℝ) * Real.log 2) := by ring
      _ ≤ δ * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hδ)
      _ ≤ (n : ℝ) ^ δ := hexp
  have hnat_le : (Nat.log2 n : ℝ) ≤ (δ * Real.log 2)⁻¹ * (n : ℝ) ^ δ := by
    have h1 := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr (le_of_lt hden))
    rwa [inv_mul_cancel_left₀ (ne_of_gt hden)] at h1
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn_ge1 (le_of_lt hδ)
  push_cast
  nlinarith

private lemma optBlockStep_cube_le_ceil {p_γ q_γ n : ℕ} {γ : ℝ}
    (hn : 0 < n) (hq : 1 ≤ q_γ)
    (hγ₀_le : (p_γ : ℝ) / (q_γ : ℝ) ≤ γ) :
    (optBlockStep p_γ q_γ n n) ^ 3 ≤ Nat.ceil ((n : ℝ) ^ γ) := by
  let B := optBlockStep p_γ q_γ n n
  have hspec := optBlockStep_spec (p_γ := p_γ) (q_γ := q_γ) hn n
  have hpow : (B ^ 3) ^ q_γ ≤ n ^ p_γ := by
    rw [← pow_mul]; exact hspec.2.2.1
  have hpow_real : (((B ^ 3 : ℕ) : ℝ)) ^ (q_γ : ℝ) ≤ (n : ℝ) ^ (p_γ : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hpow
  have hq_pos : (0 : ℝ) < (q_γ : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_real (inv_nonneg.mpr (le_of_lt hq_pos))
  rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (ne_of_gt hq_pos), Real.rpow_one,
      ← Real.rpow_mul (by positivity), ← div_eq_mul_inv] at hrpow
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle_γ : ((B ^ 3 : ℕ) : ℝ) ≤ (Nat.ceil ((n : ℝ) ^ γ) : ℝ) :=
    le_trans hrpow (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hγ₀_le) (Nat.le_ceil _))
  exact Nat.cast_le.mp hle_γ

private lemma optBlockStep_lower_rpow {p_γ q_γ n : ℕ}
    (hn : 0 < n) (hq : 1 ≤ q_γ) (hpq : p_γ ≤ q_γ) :
    (n : ℝ) ^ (((p_γ : ℝ) / (q_γ : ℝ)) / 3) ≤ 2 * (optBlockStep p_γ q_γ n n : ℝ) := by
  let B := optBlockStep p_γ q_γ n n
  have hspec := optBlockStep_spec (p_γ := p_γ) (q_γ := q_γ) hn n
  have hB1 : 1 ≤ B := hspec.1
  have hBn : B ≤ n := by have := hspec.2.1; omega
  have hq_pos : (0 : ℝ) < (q_γ : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases Nat.lt_or_eq_of_le hBn with hlt | heq
  · have hgt : n ^ p_γ ≤ (2 * B) ^ (3 * q_γ) := by
      have h1 := le_of_lt (hspec.2.2.2 (B + 1) (by omega) (by omega))
      exact le_trans h1 (Nat.pow_le_pow_left (by omega : B + 1 ≤ 2 * B) (3 * q_γ))
    have hreal : (n : ℝ) ^ (p_γ : ℝ) ≤ (2 * (B : ℝ)) ^ ((3 * q_γ : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast hgt
    have h3q_pos : (0 : ℝ) < ((3 * q_γ : ℕ) : ℝ) := by positivity
    have hr := Real.rpow_le_rpow (by positivity) hreal (inv_nonneg.mpr (le_of_lt h3q_pos))
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (ne_of_gt h3q_pos), Real.rpow_one] at hr
    have hexp_eq : (p_γ : ℝ) * (((3 * q_γ : ℕ) : ℝ))⁻¹ = ((p_γ : ℝ) / (q_γ : ℝ)) / 3 := by
      push_cast; field_simp
    rwa [hexp_eq] at hr
  · have hexp_le : ((p_γ : ℝ) / (q_γ : ℝ)) / 3 ≤ 1 := by
      have : (p_γ : ℝ) ≤ (q_γ : ℝ) := by exact_mod_cast hpq
      have : (p_γ : ℝ) / (q_γ : ℝ) ≤ 1 := (div_le_one hq_pos).mpr this
      linarith
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := by positivity
    calc (n : ℝ) ^ (((p_γ : ℝ) / (q_γ : ℝ)) / 3)
        ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
      _ = (B : ℝ) := by rw [Real.rpow_one, heq]
      _ ≤ 2 * (B : ℝ) := by linarith

private lemma dpow_le_rpow {p_γ q_γ K₀ r₀ n : ℕ} {δ : ℝ}
    (hn : 2 ≤ n) (hK₀_gt : 1 < K₀) (hδ : 0 < δ)
    (hq : 1 ≤ q_γ) (hpq : p_γ ≤ q_γ)
    (hr₀_le : (r₀ : ℝ) ≤ (K₀ : ℝ) ^ ((9 : ℝ) / 4 + δ)) :
    let B := optBlockStep p_γ q_γ n n
    let k := optDepthStep K₀ B n (Nat.log2 n + 1)
    let D₀ := max (K₀ * K₀) (max r₀ 2)
    let γ₀ := (p_γ : ℝ) / (q_γ : ℝ)
    ((D₀ ^ k : ℕ) : ℝ) ≤
      (2 * (K₀ : ℝ)) ^ ((9 : ℝ) / 4 + δ) * (n : ℝ) ^ ((9 / 4 - 3 / 4 * γ₀) + δ) := by
  intro B k D₀ γ₀
  let e : ℝ := (9 : ℝ) / 4 + δ
  have he_pos : 0 < e := by dsimp [e]; linarith
  have hK_ge1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ K₀)
  have h2K_ge1 : (1 : ℝ) ≤ 2 * (K₀ : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hγ₀_nn : 0 ≤ γ₀ := by dsimp [γ₀]; positivity
  have hγ₀_le1 : γ₀ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hpq)
  have hD₀_le : (D₀ : ℝ) ≤ (K₀ : ℝ) ^ e := by
    have h1 : ((K₀ * K₀ : ℕ) : ℝ) ≤ (K₀ : ℝ) ^ e := by
      have heq : ((K₀ * K₀ : ℕ) : ℝ) = (K₀ : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hK_ge1 (by dsimp [e]; linarith)
    have h2 : ((2 : ℕ) : ℝ) ≤ (K₀ : ℝ) ^ e := by
      calc ((2 : ℕ) : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀_gt
        _ = (K₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (K₀ : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hK_ge1 (by dsimp [e]; linarith)
    dsimp [D₀]
    rw [Nat.cast_max, Nat.cast_max]
    exact max_le h1 (max_le hr₀_le h2)
  rcases Nat.eq_zero_or_pos k with hkz | hkp
  · rw [hkz, pow_zero, Nat.cast_one]
    have hc1 : (1 : ℝ) ≤ (2 * (K₀ : ℝ)) ^ e := Real.one_le_rpow h2K_ge1 (le_of_lt he_pos)
    have hc2 : (1 : ℝ) ≤ (n : ℝ) ^ ((9 / 4 - 3 / 4 * γ₀) + δ) :=
      Real.one_le_rpow hn_ge1 (by linarith)
    nlinarith
  · have hprev : K₀ ^ (k - 1) * B ≤ n :=
      le_of_lt ((optDepthStep_spec K₀ B n (Nat.log2 n + 1)).2.1 hkp)
    have hprev_r : (K₀ : ℝ) ^ (k - 1) * (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hprev
    have hB_low := optBlockStep_lower_rpow (by omega : 0 < n) hq hpq
    have hKk_mul :
        ((K₀ ^ k : ℕ) : ℝ) * (n : ℝ) ^ (γ₀ / 3) ≤
          (2 * (K₀ : ℝ) * (n : ℝ) ^ (1 - γ₀ / 3)) * (n : ℝ) ^ (γ₀ / 3) := by
      have hk_split : ((K₀ ^ k : ℕ) : ℝ) = (K₀ : ℝ) * (K₀ : ℝ) ^ (k - 1) := by
        push_cast
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hkp), pow_succ']
      calc ((K₀ ^ k : ℕ) : ℝ) * (n : ℝ) ^ (γ₀ / 3)
          ≤ ((K₀ ^ k : ℕ) : ℝ) * (2 * (B : ℝ)) :=
            mul_le_mul_of_nonneg_left hB_low (by positivity)
        _ = 2 * (K₀ : ℝ) * ((K₀ : ℝ) ^ (k - 1) * (B : ℝ)) := by rw [hk_split]; ring
        _ ≤ 2 * (K₀ : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hprev_r (by positivity)
        _ = (2 * (K₀ : ℝ) * (n : ℝ) ^ (1 - γ₀ / 3)) * (n : ℝ) ^ (γ₀ / 3) := by
            rw [mul_assoc (2 * (K₀ : ℝ)), ← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    have hKk_le : ((K₀ ^ k : ℕ) : ℝ) ≤ 2 * (K₀ : ℝ) * (n : ℝ) ^ (1 - γ₀ / 3) :=
      le_of_mul_le_mul_right hKk_mul (Real.rpow_pos_of_pos hn_pos _)
    have hDk_le : ((D₀ ^ k : ℕ) : ℝ) ≤ (((K₀ ^ k : ℕ) : ℝ)) ^ e := by
      calc ((D₀ ^ k : ℕ) : ℝ)
          = (D₀ : ℝ) ^ k := by push_cast; rfl
        _ ≤ ((K₀ : ℝ) ^ e) ^ k := pow_le_pow_left₀ (by positivity) hD₀_le k
        _ = ((K₀ : ℝ) ^ e) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
        _ = (K₀ : ℝ) ^ (e * (k : ℝ)) := (Real.rpow_mul (by positivity) e (k : ℝ)).symm
        _ = ((K₀ : ℝ) ^ (k : ℝ)) ^ e := by rw [mul_comm, Real.rpow_mul (by positivity)]
        _ = (((K₀ ^ k : ℕ) : ℝ)) ^ e := by rw [Real.rpow_natCast]; push_cast; rfl
    calc ((D₀ ^ k : ℕ) : ℝ)
        ≤ (((K₀ ^ k : ℕ) : ℝ)) ^ e := hDk_le
      _ ≤ (2 * (K₀ : ℝ) * (n : ℝ) ^ (1 - γ₀ / 3)) ^ e :=
          Real.rpow_le_rpow (by positivity) hKk_le (le_of_lt he_pos)
      _ = (2 * (K₀ : ℝ)) ^ e * (n : ℝ) ^ ((1 - γ₀ / 3) * e) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
      _ ≤ (2 * (K₀ : ℝ)) ^ e * (n : ℝ) ^ ((9 / 4 - 3 / 4 * γ₀) + δ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_)
            (by positivity)
          dsimp [e]; nlinarith

private lemma bigO_uniformWordCapacityTime {p_γ q_γ K₀ r₀ : ℕ} {δ : ℝ} {r : Rat}
    (hK₀_gt : 1 < K₀) (hδ : 0 < δ)
    (hq : 1 ≤ q_γ) (hpq : p_γ ≤ q_γ)
    (hr₀_le : (r₀ : ℝ) ≤ (K₀ : ℝ) ^ ((9 : ℝ) / 4 + δ))
    (hr_gt : max 2 (9 / 4 - 3 / 4 * ((p_γ : ℝ) / (q_γ : ℝ))) + 2 * δ ≤ (r : ℝ)) :
    BigO (uniformWordCapacityTime p_γ q_γ K₀ r₀) r := by
  rcases log2_add_one_le_rpow hδ with ⟨C_log, hC_log1, hC_log⟩
  let γ₀ := (p_γ : ℝ) / (q_γ : ℝ)
  let e := (9 : ℝ) / 4 + δ
  let μ := max (2 : ℝ) (9 / 4 - 3 / 4 * γ₀) + 2 * δ
  let C_D : ℝ := (2 * (K₀ : ℝ)) ^ e
  have hCD_pos : 1 ≤ C_D :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * K₀)) (by dsimp [e]; positivity)
  let T_c1 := (20 * (K₀ * K₀) + 12) * r₀ + 18
  let T_c2 := (20 * r₀ + 12) * (K₀ * K₀) + 18
  let C_tot : ℝ :=
    (100 + (p_γ : ℝ) + (3 * (q_γ : ℝ) + 17) + 18 * C_log + 56 * C_D + 14) +
    (1 + 4 * C_D + C_D * (29 + 17 * C_log) + 43 * (K₀ : ℝ) ^ 2) +
    3 * (8 + 12 * C_log + C_log * C_D * ((T_c1 : ℝ) + (T_c2 : ℝ))) +
    (1 + 25 * C_D) +
    (2 + 4 + 41 + 17 * C_log)
  have hCtot_pos : 1 ≤ C_tot := by
    have h1 : (0 : ℝ) ≤ (p_γ : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (q_γ : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ C_log := by linarith
    have h4 : (0 : ℝ) ≤ C_D := by linarith
    have h5 : (0 : ℝ) ≤ C_D * (29 + 17 * C_log) := by positivity
    have h6 : (0 : ℝ) ≤ (K₀ : ℝ) ^ 2 := by positivity
    have h7 : (0 : ℝ) ≤ C_log * C_D * ((T_c1 : ℝ) + (T_c2 : ℝ)) := by positivity
    dsimp only [C_tot]
    linarith
  have hT_bound : ∀ n : ℕ, 2 ≤ n →
      (uniformWordCapacityTime p_γ q_γ K₀ r₀ n : ℝ) ≤ C_tot * (n : ℝ) ^ (r : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    let L := Nat.log2 n + 1
    let B := optBlockStep p_γ q_γ n n
    let k := optDepthStep K₀ B n L
    let D₀ := max (K₀ * K₀) (max r₀ 2)
    let D_pow := D₀ ^ k
    let N_blk := K₀ ^ k
    have hB_spec := optBlockStep_spec (p_γ := p_γ) (q_γ := q_γ) (n := n) (by omega) n
    have hB_pos : 1 ≤ B := hB_spec.1
    have hB_le_n : B ≤ n := by have := hB_spec.2.1; omega
    have hk_spec := optDepthStep_spec K₀ B n L
    have hk_le_L : k ≤ L := hk_spec.1
    have hNB_le : N_blk * B ≤ K₀ * n := by
      rcases Nat.eq_zero_or_pos k with hkz | hkp
      · dsimp [N_blk]; rw [hkz, pow_zero, one_mul]
        exact le_trans hB_le_n (Nat.le_mul_of_pos_left n (by omega))
      · have hprev := le_of_lt (hk_spec.2.1 hkp)
        dsimp [N_blk]
        have hk1 : K₀ ^ k = K₀ * K₀ ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hkp), pow_succ']
        rw [hk1, Nat.mul_assoc]; exact Nat.mul_le_mul_left K₀ hprev
    have hN2_le_D : N_blk * N_blk ≤ D_pow := by
      have : N_blk * N_blk = (K₀ * K₀) ^ k := by dsimp [N_blk]; rw [Nat.mul_pow]
      rw [this]; exact Nat.pow_le_pow_left (le_max_left _ _) k
    have hN_le_D : N_blk ≤ D_pow :=
      le_trans (Nat.le_mul_self N_blk) hN2_le_D
    have hrpow_le_D : r₀ ^ k ≤ D_pow :=
      Nat.pow_le_pow_left (le_trans (le_max_left _ _) (le_max_right _ _)) k
    -- Bound each term by `(n : ℝ) ^ μ`
    have hμ_ge2 : (2 : ℝ) ≤ μ := by
      have : (2 : ℝ) ≤ max (2 : ℝ) (9 / 4 - 3 / 4 * γ₀) := le_max_left _ _
      dsimp [μ]; linarith
    have hμ_ge2d : 2 + δ ≤ μ := by
      have : (2 : ℝ) ≤ max (2 : ℝ) (9 / 4 - 3 / 4 * γ₀) := le_max_left _ _
      dsimp [μ]; linarith
    have hμ_ge_D : (9 / 4 - 3 / 4 * γ₀) + δ ≤ μ := by
      have : 9 / 4 - 3 / 4 * γ₀ ≤ max (2 : ℝ) (9 / 4 - 3 / 4 * γ₀) := le_max_right _ _
      dsimp [μ]; linarith
    have hμ_ge_Dd : (9 / 4 - 3 / 4 * γ₀) + 2 * δ ≤ μ := by
      have : 9 / 4 - 3 / 4 * γ₀ ≤ max (2 : ℝ) (9 / 4 - 3 / 4 * γ₀) := le_max_right _ _
      dsimp [μ]; linarith
    have hnμ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ μ := Real.one_le_rpow hn_ge1 (by linarith)
    have hn_le_nμ : (n : ℝ) ≤ (n : ℝ) ^ μ := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ μ := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hn2_le_nμ : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ μ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by exact_mod_cast hμ_ge2)
    have hL_r : (L : ℝ) ≤ C_log * (n : ℝ) ^ δ := hC_log n hn
    have hk_r : (k : ℝ) ≤ C_log * (n : ℝ) ^ δ :=
      le_trans (by exact_mod_cast hk_le_L) hL_r
    have hL_le_nμ : (L : ℝ) ≤ C_log * (n : ℝ) ^ μ :=
      le_trans hL_r (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by positivity))
    have hD_raw : (D_pow : ℝ) ≤ C_D * (n : ℝ) ^ ((9 / 4 - 3 / 4 * γ₀) + δ) :=
      dpow_le_rpow hn hK₀_gt hδ hq hpq hr₀_le
    have hD_le_nμ : (D_pow : ℝ) ≤ C_D * (n : ℝ) ^ μ :=
      le_trans hD_raw (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 hμ_ge_D) (by positivity))
    have hkD_le_nμ : (k : ℝ) * (D_pow : ℝ) ≤ (C_log * C_D) * (n : ℝ) ^ μ := by
      calc (k : ℝ) * (D_pow : ℝ)
          ≤ (C_log * (n : ℝ) ^ δ) * (C_D * (n : ℝ) ^ ((9 / 4 - 3 / 4 * γ₀) + δ)) :=
            mul_le_mul hk_r hD_raw (by positivity) (by positivity)
        _ = (C_log * C_D) * ((n : ℝ) ^ δ * (n : ℝ) ^ ((9 / 4 - 3 / 4 * γ₀) + δ)) := by ring
        _ = (C_log * C_D) * (n : ℝ) ^ ((9 / 4 - 3 / 4 * γ₀) + 2 * δ) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
        _ ≤ (C_log * C_D) * (n : ℝ) ^ μ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 hμ_ge_Dd) (by positivity)
    have hn2k_le_nμ : (n : ℝ) ^ (2 : ℕ) * (k : ℝ) ≤ C_log * (n : ℝ) ^ μ := by
      calc (n : ℝ) ^ (2 : ℕ) * (k : ℝ)
          ≤ (n : ℝ) ^ (2 : ℝ) * (C_log * (n : ℝ) ^ δ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_left hk_r (by positivity)
        _ = C_log * (n : ℝ) ^ (2 + δ) := by
            rw [mul_left_comm, ← Real.rpow_add hn_pos]
        _ ≤ C_log * (n : ℝ) ^ μ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 hμ_ge2d) (by positivity)
    -- Sum of integer parts before casting
    have hnat_time :
        uniformWordCapacityTime p_γ q_γ K₀ r₀ n ≤
          (100 + p_γ + (3 * q_γ + 17) * n + 18 * L + 56 * D_pow + 14 * (n * n)) +
          (1 + 4 * D_pow + D_pow * (29 + 17 * k) + 43 * (K₀ * n) * (K₀ * n)) +
          3 * (8 + 12 * k + k * D_pow * (T_c1 + T_c2)) +
          (1 + 25 * D_pow) +
          (2 + 4 * n + 41 * (n * n) + 17 * (n * n) * k) := by
      have hdef : uniformWordCapacityTime p_γ q_γ K₀ r₀ n =
          (48 + p_γ + n * (3 * q_γ + 17) + 18 * L + 56 * D_pow + B * (4 + 10 * B)) +
          (1 + N_blk * (4 + N_blk * (26 + 17 * k + B * (4 + 39 * B) + 3))) +
          2 * (8 + k * (12 + D_pow * T_c1)) +
          (1 + 25 * (r₀ ^ k)) +
          (8 + k * (12 + D_pow * T_c2)) +
          (2 + n * (4 + n * (41 + 17 * k))) := by
        unfold uniformWordCapacityTime
        simp only [show n ≠ 0 by omega, ↓reduceIte]
        dsimp only [L, B, k, D_pow, D₀, N_blk, T_c1, T_c2]
        ring
      rw [hdef]
      have hB2 : B * (4 + 10 * B) ≤ 14 * (n * n) := by
        have h1 : B * (4 + 10 * B) ≤ B * (14 * B) :=
          Nat.mul_le_mul_left B (by clear * - hB_pos; omega)
        have h2 : B * (14 * B) = 14 * (B * B) := by ring
        rw [h2] at h1
        exact le_trans h1 (Nat.mul_le_mul_left 14 (Nat.mul_le_mul hB_le_n hB_le_n))
      have hP4 : N_blk * (4 + N_blk * (26 + 17 * k + B * (4 + 39 * B) + 3)) ≤
          4 * D_pow + D_pow * (29 + 17 * k) + 43 * (K₀ * n) * (K₀ * n) := by
        have hexp_p4 : N_blk * (4 + N_blk * (26 + 17 * k + B * (4 + 39 * B) + 3)) =
            4 * N_blk + (N_blk * N_blk) * (29 + 17 * k) +
              N_blk * (N_blk * (B * (4 + 39 * B))) := by ring
        rw [hexp_p4]
        have h1 : 4 * N_blk ≤ 4 * D_pow := Nat.mul_le_mul_left 4 hN_le_D
        have h3 : (N_blk * N_blk) * (29 + 17 * k) ≤ D_pow * (29 + 17 * k) :=
          Nat.mul_le_mul_right _ hN2_le_D
        have h4 : B * (4 + 39 * B) ≤ 43 * B * B := by
          have : B * (4 + 39 * B) ≤ B * (43 * B) := Nat.mul_le_mul_left B (by clear * - hB_pos; omega)
          have heq : B * (43 * B) = 43 * B * B := by ring
          rwa [heq] at this
        have h5 : N_blk * (N_blk * (B * (4 + 39 * B))) ≤ 43 * (N_blk * B) * (N_blk * B) := by
          calc N_blk * (N_blk * (B * (4 + 39 * B)))
              ≤ N_blk * (N_blk * (43 * B * B)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
            _ = 43 * (N_blk * B) * (N_blk * B) := by ring
        have h6 : 43 * (N_blk * B) * (N_blk * B) ≤ 43 * (K₀ * n) * (K₀ * n) := by
          have hsq := Nat.mul_le_mul hNB_le hNB_le
          have he1 : 43 * (N_blk * B) * (N_blk * B) = 43 * ((N_blk * B) * (N_blk * B)) := by ring
          have he2 : 43 * (K₀ * n) * (K₀ * n) = 43 * ((K₀ * n) * (K₀ * n)) := by ring
          rw [he1, he2]; exact Nat.mul_le_mul_left 43 hsq
        clear * - h1 h3 h5 h6; omega
      have hrk : 25 * (r₀ ^ k) ≤ 25 * D_pow := Nat.mul_le_mul_left 25 hrpow_le_D
      have hY1 : k * (12 + D_pow * T_c1) ≤ 12 * k + k * D_pow * (T_c1 + T_c2) := by
        have heq : k * (12 + D_pow * T_c1) = 12 * k + (k * D_pow) * T_c1 := by ring
        rw [heq]
        have hle : (k * D_pow) * T_c1 ≤ (k * D_pow) * (T_c1 + T_c2) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        clear * - hle; omega
      have hY2 : k * (12 + D_pow * T_c2) ≤ 12 * k + k * D_pow * (T_c1 + T_c2) := by
        have heq : k * (12 + D_pow * T_c2) = 12 * k + (k * D_pow) * T_c2 := by ring
        rw [heq]
        have hle : (k * D_pow) * T_c2 ≤ (k * D_pow) * (T_c1 + T_c2) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        clear * - hle; omega
      have hP8 : n * (4 + n * (41 + 17 * k)) = 4 * n + 41 * (n * n) + 17 * (n * n) * k := by ring
      have hP1 : n * (3 * q_γ + 17) = (3 * q_γ + 17) * n := Nat.mul_comm _ _
      rw [hP8, hP1]
      clear * - hB2 hP4 hrk hY1 hY2; omega
    have hcast_time :
        (uniformWordCapacityTime p_γ q_γ K₀ r₀ n : ℝ) ≤ C_tot * (n : ℝ) ^ μ := by
      have h1 : (uniformWordCapacityTime p_γ q_γ K₀ r₀ n : ℝ) ≤
          ((100 + p_γ + (3 * q_γ + 17) * n + 18 * L + 56 * D_pow + 14 * (n * n)) +
           (1 + 4 * D_pow + D_pow * (29 + 17 * k) + 43 * (K₀ * n) * (K₀ * n)) +
           3 * (8 + 12 * k + k * D_pow * (T_c1 + T_c2)) +
           (1 + 25 * D_pow) +
           (2 + 4 * n + 41 * (n * n) + 17 * (n * n) * k) : ℝ) := by
        exact_mod_cast hnat_time
      have hk_le_nμ : (k : ℝ) ≤ C_log * (n : ℝ) ^ μ :=
        le_trans (by exact_mod_cast hk_le_L) hL_le_nμ
      have hDk_29 : (D_pow : ℝ) * (29 + 17 * (k : ℝ)) ≤
          (C_D * (29 + 17 * C_log)) * (n : ℝ) ^ μ := by
        have heq1 : (D_pow : ℝ) * (29 + 17 * (k : ℝ)) =
            29 * (D_pow : ℝ) + 17 * ((k : ℝ) * (D_pow : ℝ)) := by ring
        have heq2 : (C_D * (29 + 17 * C_log)) * (n : ℝ) ^ μ =
            29 * (C_D * (n : ℝ) ^ μ) + 17 * ((C_log * C_D) * (n : ℝ) ^ μ) := by ring
        rw [heq1, heq2]
        linarith [hD_le_nμ, hkD_le_nμ]
      have hKn2 : 43 * ((K₀ : ℝ) * (n : ℝ)) * ((K₀ : ℝ) * (n : ℝ)) ≤
          (43 * (K₀ : ℝ) ^ 2) * (n : ℝ) ^ μ := by
        have : 43 * ((K₀ : ℝ) * (n : ℝ)) * ((K₀ : ℝ) * (n : ℝ)) =
            (43 * (K₀ : ℝ) ^ 2) * ((n : ℝ) ^ (2 : ℕ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hn2_le_nμ (by positivity)
      have hn_mul_n : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ μ := by
        simpa [sq] using hn2_le_nμ
      have hTc_nn : (0 : ℝ) ≤ (T_c1 : ℝ) + (T_c2 : ℝ) := by positivity
      have hkDTc : (k : ℝ) * (D_pow : ℝ) * ((T_c1 : ℝ) + (T_c2 : ℝ)) ≤
          (C_log * C_D * ((T_c1 : ℝ) + (T_c2 : ℝ))) * (n : ℝ) ^ μ := by
        calc (k : ℝ) * (D_pow : ℝ) * ((T_c1 : ℝ) + (T_c2 : ℝ))
            ≤ ((C_log * C_D) * (n : ℝ) ^ μ) * ((T_c1 : ℝ) + (T_c2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hkD_le_nμ hTc_nn
          _ = (C_log * C_D * ((T_c1 : ℝ) + (T_c2 : ℝ))) * (n : ℝ) ^ μ := by ring
      have hn2k' : 17 * ((n : ℝ) * (n : ℝ)) * (k : ℝ) ≤ (17 * C_log) * (n : ℝ) ^ μ := by
        have : 17 * ((n : ℝ) * (n : ℝ)) * (k : ℝ) = 17 * ((n : ℝ) ^ (2 : ℕ) * (k : ℝ)) := by ring
        rw [this]; linarith
      have hp_nn : (0 : ℝ) ≤ (p_γ : ℝ) := by positivity
      have hq_nn : (0 : ℝ) ≤ 3 * (q_γ : ℝ) + 17 := by positivity
      have hqn_le : (3 * (q_γ : ℝ) + 17) * (n : ℝ) ≤ (3 * (q_γ : ℝ) + 17) * (n : ℝ) ^ μ :=
        mul_le_mul_of_nonneg_left hn_le_nμ hq_nn
      dsimp only [C_tot]
      linarith [mul_le_mul_of_nonneg_left hnμ_ge1 hp_nn, hnμ_ge1, hn_le_nμ, hL_le_nμ,
        hD_le_nμ, hn_mul_n, hDk_29, hKn2, hk_le_nμ, hkDTc, hn2k', hqn_le]
    exact le_trans hcast_time
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 hr_gt) (by positivity))
  -- Convert `(T n : ℝ) ≤ C_tot * (n : ℝ) ^ (r : ℝ)` into `BigO T r`
  refine ⟨Nat.ceil (C_tot ^ r.den), fun n hn => ?_⟩
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by
    have : (2 : ℝ) ≤ max 2 (9 / 4 - 3 / 4 * ((p_γ : ℝ) / (q_γ : ℝ))) := le_max_left _ _
    linarith
  have hr_num_nn : 0 ≤ r.num := by
    have hr_rat_pos : (0 : ℚ) < r := by exact_mod_cast hr_pos_real
    exact le_of_lt (Rat.num_pos.mpr hr_rat_pos)
  have hr_eq : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
    rw [Rat.cast_def]
    have hnum : (r.num : ℝ) = (r.num.toNat : ℝ) := by
      have := Int.toNat_of_nonneg hr_num_nn
      exact_mod_cast this.symm
    rw [hnum]
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hpow_T : ((uniformWordCapacityTime p_γ q_γ K₀ r₀ n ^ r.den : ℕ) : ℝ) ≤
      (Nat.ceil (C_tot ^ r.den) : ℝ) * ((n ^ r.num.toNat : ℕ) : ℝ) := by
    push_cast
    calc (uniformWordCapacityTime p_γ q_γ K₀ r₀ n : ℝ) ^ r.den
        ≤ (C_tot * (n : ℝ) ^ (r : ℝ)) ^ r.den :=
          pow_le_pow_left₀ (by positivity) (hT_bound n hn) r.den
      _ = C_tot ^ r.den * ((n : ℝ) ^ (r : ℝ)) ^ r.den := mul_pow _ _ _
      _ = C_tot ^ r.den * (n : ℝ) ^ r.num.toNat := by
          congr 1
          rw [← Real.rpow_natCast ((n : ℝ) ^ (r : ℝ)) r.den,
              ← Real.rpow_mul (by positivity), hr_eq,
              div_mul_cancel₀ _ (ne_of_gt hden_pos), Real.rpow_natCast]
      _ ≤ (Nat.ceil (C_tot ^ r.den) : ℝ) * (n : ℝ) ^ r.num.toNat :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  rw [← Nat.cast_mul] at hpow_T
  exact Nat.cast_le.mp hpow_T

/-- **Uniform Executable Sub-Linear Word-Length Matrix-Multiplication Phase-Transition Theorem**:
For every word-capacity exponent `0 ≤ γ ≤ 1` and every rational `r` with
`(r : ℝ) > max 2 (9 / 4 - 3 / 4 * γ)`, signed `n × n` integer matrix multiplication is uniformly
solved on the standard transdichotomous `StdInstr` Word RAM in `O(n^r)` time at word length
`W ≥ b * ⌈n^γ⌉ * (⌊log₂ n⌋ + 1)`. -/
theorem intMatMulProblem_solvedInTimeWordCapacityStd {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {r : Rat}
    (hr : max 2 (9 / 4 - 3 / 4 * γ) < (r : ℝ)) :
    IntMatMulProblem.SolvedInTimeWordCapacityStd γ r := by
  intro κ
  let δ : ℝ := ((r : ℝ) - max 2 (9 / 4 - 3 / 4 * γ)) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let q_γ : ℕ := Nat.ceil (1 / δ) + 1
  have hq_pos : 1 ≤ q_γ := by dsimp [q_γ]; omega
  have hq_real_pos : (0 : ℝ) < (q_γ : ℝ) := by positivity
  have hinv_q : 1 / (q_γ : ℝ) < δ := by
    have hgt : 1 / δ < (q_γ : ℝ) := by
      have : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      dsimp [q_γ]; push_cast; linarith
    rw [div_lt_iff₀ hq_real_pos]
    have h1 := (div_lt_iff₀ hδ).mp hgt
    linarith
  let p_γ : ℕ := Nat.floor (γ * (q_γ : ℝ))
  have hp_le_q : p_γ ≤ q_γ := by
    have hmul_le : γ * (q_γ : ℝ) ≤ (q_γ : ℝ) := by nlinarith
    exact Nat.floor_le_of_le hmul_le
  let γ₀ : ℝ := (p_γ : ℝ) / (q_γ : ℝ)
  have hγ₀_le_γ : γ₀ ≤ γ := by
    dsimp [γ₀]
    rw [div_le_iff₀ hq_real_pos]
    exact Nat.floor_le (by positivity)
  have hγ_sub : γ - γ₀ < δ := by
    have hlt_fl : γ * (q_γ : ℝ) < (p_γ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv : γ - γ₀ < 1 / (q_γ : ℝ) := by
      dsimp [γ₀]
      rw [lt_div_iff₀ hq_real_pos]
      have : (γ - (p_γ : ℝ) / (q_γ : ℝ)) * (q_γ : ℝ) = γ * (q_γ : ℝ) - (p_γ : ℝ) := by
        field_simp
      linarith
    exact lt_trans hdiv hinv_q
  have hr_γ₀ : max 2 (9 / 4 - 3 / 4 * γ₀) + 2 * δ ≤ (r : ℝ) := by
    have hmax_le : max (2 : ℝ) (9 / 4 - 3 / 4 * γ₀) ≤ max 2 (9 / 4 - 3 / 4 * γ) + δ := by
      refine max_le ?_ ?_
      · have : (2 : ℝ) ≤ max 2 (9 / 4 - 3 / 4 * γ) := le_max_left _ _
        linarith
      · have : 9 / 4 - 3 / 4 * γ ≤ max 2 (9 / 4 - 3 / 4 * γ) := le_max_right _ _
        linarith
    dsimp [δ] at hmax_le ⊢
    linarith
  -- Extract cleared-denominator `ScaledIntMatMulScheme` for `P = Q = 2` at `B' = 2 ^ (9 / 4 + δ)`
  let B' : ℝ := (2 : ℝ) ^ ((9 : ℝ) / 4 + δ)
  have hB'_gt :
      (2 : ℝ) ^ (2 * Real.logb 2 (2 : ℕ) +
        (2 * Real.logb 2 (2 : ℕ) - Real.logb 2 (2 : ℕ)) ^ 2 / (4 * Real.logb 2 (2 : ℕ))) < B' := by
    have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
    rw [hlog2]
    have hexp_eq : (2 * (1 : ℝ) + (2 * 1 - 1) ^ 2 / (4 * 1)) = (9 : ℝ) / 4 := by norm_num
    rw [hexp_eq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨m, r₀, hm_pos, hr₀_B', ⟨S_raw⟩⟩ :=
    exists_scaledIntMatMulScheme (by decide : 1 < 2) (by decide : 1 < 2) hB'_gt
  let K₀ : ℕ := 2 ^ m
  have hK₀_gt : 1 < K₀ := Nat.one_lt_two_pow (by omega)
  have hK₀_pos : 0 < K₀ := by omega
  have hr₀_le : (r₀ : ℝ) ≤ (K₀ : ℝ) ^ ((9 : ℝ) / 4 + δ) := by
    have hBm : B' ^ m = (K₀ : ℝ) ^ ((9 : ℝ) / 4 + δ) := by
      dsimp [B', K₀]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((9 : ℝ) / 4 + δ)) m,
          ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      push_cast; rfl
    rwa [← hBm]
  let e_fin : Fin K₀ ≃ (Fin m → Fin 2) :=
    Fintype.equivOfCardEq (by simp [K₀])
  let S₀ : ScaledIntMatMulScheme (Fin K₀) (Fin K₀) (Fin r₀) :=
    S_raw.reindexSquare e_fin
  let b : ℕ :=
    max (schemeWordMult p_γ q_γ K₀ r₀ hK₀_pos S₀ κ)
        (2 * schemeSlotMult hK₀_pos S₀ κ + 8)
  refine ⟨uniformWordCapacityMatMulProg p_γ q_γ K₀ r₀ hK₀_pos S₀ κ,
    b, uniformWordCapacityTime p_γ q_γ K₀ r₀,
    bigO_uniformWordCapacityTime hK₀_gt hδ hq_pos hp_le_q hr₀_le hr_γ₀, ?_⟩
  intro n ⟨A, B_mat⟩ hin W hW
  have hA : ∀ i j, (A i j).natAbs ≤ n ^ κ := fun i j => by
    apply hin (A i j)
    dsimp [IntMatMulProblem]
    apply List.mem_append_left
    unfold rowByRow rowByRowRect
    rw [List.mem_flatten]
    exact ⟨List.ofFn fun v => A i v, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  have hB : ∀ i j, (B_mat i j).natAbs ≤ n ^ κ := fun i j => by
    apply hin (B_mat i j)
    dsimp [IntMatMulProblem]
    apply List.mem_append_right
    unfold rowByRow rowByRowRect
    rw [List.mem_flatten]
    exact ⟨List.ofFn fun v => B_mat i v, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  refine uniformWordCapacityMatMulProg_solves hK₀_gt S₀ A B_mat hA hB (fun hn => ?_) (fun hn => ?_)
  · have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) ^ γ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ γ :=
        Real.one_le_rpow (by exact_mod_cast hn) hγ0
      have h2 : (1 : ℝ) ≤ (Nat.ceil ((n : ℝ) ^ γ) : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    have hb1 : schemeWordMult p_γ q_γ K₀ r₀ hK₀_pos S₀ κ ≤ b := le_max_left _ _
    calc schemeWordMult p_γ q_γ K₀ r₀ hK₀_pos S₀ κ * (Nat.log2 n + 1)
        ≤ (b * 1) * (Nat.log2 n + 1) :=
          Nat.mul_le_mul_right _ (by simpa using hb1)
      _ ≤ (b * Nat.ceil ((n : ℝ) ^ γ)) * (Nat.log2 n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b hceil_pos)
      _ ≤ W := hW
  · have hB3 : (optBlockStep p_γ q_γ n n) ^ 3 ≤ Nat.ceil ((n : ℝ) ^ γ) :=
      optBlockStep_cube_le_ceil hn hq_pos hγ₀_le_γ
    have hb2 : 2 * schemeSlotMult hK₀_pos S₀ κ + 8 ≤ b := le_max_right _ _
    calc (optBlockStep p_γ q_γ n n) ^ 3 * (2 * schemeSlotMult hK₀_pos S₀ κ + 8) * (Nat.log2 n + 1)
        ≤ (Nat.ceil ((n : ℝ) ^ γ) * b) * (Nat.log2 n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hB3 hb2)
      _ = b * Nat.ceil ((n : ℝ) ^ γ) * (Nat.log2 n + 1) := by ring
      _ ≤ W := hW

/-- **Uniform Executable Cube-Root Word-Length Near-Quadratic Matrix Multiplication**:
At cube-root word length `W = Θ(n^{1/3} log n)` (`γ = 1 / 3`), for every rational `ε > 0`, signed
`n × n` integer matrix multiplication is uniformly solved on the standard transdichotomous
`StdInstr` Word RAM in `O(n^{2 + ε})` time (`IntMatMulProblem.SolvedInTimeCubeRootWordStd (2 + ε)`). -/
theorem intMatMulProblem_solvedInTimeCubeRootWordStd {ε : Rat} (hε : 0 < ε) :
    IntMatMulProblem.SolvedInTimeCubeRootWordStd (2 + ε) := by
  apply intMatMulProblem_solvedInTimeWordCapacityStd (by norm_num) (by norm_num)
  have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hmax : max (2 : ℝ) (9 / 4 - 3 / 4 * ((1 : ℝ) / 3)) = 2 := by norm_num
  rw [hmax]
  push_cast
  linarith

end TruthMines.BitLevelMatrixMultiplication
