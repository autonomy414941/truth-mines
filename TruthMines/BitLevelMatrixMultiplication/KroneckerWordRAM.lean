import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import TruthMines.Core.ComputationalModels.WordRAM
import TruthMines.BitLevelMatrixMultiplication.TriRectangularRank
import TruthMines.TetrahedronCircuitExponent.RectangularMatMul

/-!
# Carry-Free 3D Kronecker Word-RAM Matrix Multiplication, Monomial Sumset Lower Bound, and Integer Block Schemes

This module establishes the Word-RAM and Kronecker-packing side of bit-level matrix multiplication,
grounded directly on `TruthMines.Core.ComputationalModels.WordRAM` (`Int → BitVec W` signed-address
memory semantics):

1. **Carry-Free 3D Mixed-Radix Kronecker Block Multiplication (`kronecker3D_single_mul_extracts_matmul`,
   `kronecker3D_bitvec_extracts_matmul`)**:
   For arbitrary block dimensions `(B₁, B₂, B₃)` (`B₁, B₂, B₃ > 0`), entry bound `M` (`X_{i,k} ≤ M`,
   `Y_{k,j} ≤ M`), and radix `R > B₂ * M²`, a single integer (or `W`-bit `BitVec W` at
   `W ≥ B₁ * B₃ * (2 B₂ - 1) * S`, `R = 2^S`) multiplication `packLeft R X * packRight R Y`
   computes all `B₁ * B₃` inner products `(X · Y)_{i, j}` simultaneously without carry pollution.

2. **Quadratic-Time `O(n²)` Word-RAM Matrix Multiplication on `IntMatMulProblem`
   (`intMatMul_solvedByStd_quadratic`)**:
   Constructs an explicit concrete `List StdInstr` program `quadraticPackedMatMulProg n hn S` of
   `9 n² + 4 n + 4` instructions solving `IntMatMulProblem` on `W`-bit words for all `n ≥ 1` and
   all nonnegative `b`-bit integer matrices `A, B` at **linear** word length
   `W ≥ (2 n - 1) * S + 1 = Θ(n (b + log n))`, demonstrating unconditionally that the formal
   arithmetic circuit lower bound `Ω(n^{9/4})` fails in the linear-word transdichotomous Word RAM
   (`ω_RAM = 2 < 9 / 4`).

3. **Sharp Monomial Kronecker Sumset Lower Bound (`kronecker_monomial_degree_ge_product`)**:
   Every single-product monomial Kronecker substitution `X_{i,k} ↦ X_{i,k} Z^{α(i,k)}`,
   `Y_{k,j} ↦ Y_{k,j} Z^{β(k,j)}` whose formal polynomial product over *any* nontrivial semiring
   (including `𝔽₂[Z]`) isolates `∑_k X_{i,k} Y_{k,j}` at exponent `γ(i, j)` must satisfy
   `∃ i k k' j, B₁ * B₂ * B₃ - 1 ≤ α i k + β k' j` (matching our `B₁ * B₃ * (2 B₂ - 1) - 1` upper
   bound within factor `2`).

4. **Cleared-Denominator Integer Bilinear Schemes & Unsigned-Difference Packed Block Algebra
   (`ScaledIntMatMulScheme`, `exists_scaledIntMatMulScheme`, `packedDiffBlockMul_ident`)**:
   Clearing rational denominators of `exists_bilinearMatMulScheme ℚ` produces exact integer scaled
   bilinear matrix-multiplication schemes over `ℤ` reaching exponent `9 / 4 + ε` (and general
   rectangular bounds), and combining them with `(X⁺, X⁻)` unsigned-difference 3D-packed word
   arithmetic yields borrow-free integer block evaluation matching the Schur–Maclaurin cube-root
   word-length threshold `γ_* = 1 / 3` (`TriRectangularRank.schur_maclaurin_triRect_balance`).
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical
open TruthMines.Core.ComputationalModels.WordRAM
open TruthMines.TetrahedronCircuitExponent

/-! ## Section 1: Base-`R` digit extraction and carry-free 3D Kronecker block multiplication -/

/-- Any base-`R` expansion of length `T` with digits `< R` (`0 < R`) is strictly less than `R ^ T`. -/
lemma radix_sum_lt {R : ℕ} (hR : 0 < R) :
    ∀ {T : ℕ} (D : Fin T → ℕ), (∀ t : Fin T, D t < R) →
      (∑ t : Fin T, D t * R ^ t.1) < R ^ T
  | 0, _, _ => by simp
  | T + 1, D, hD => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := radix_sum_lt hR (fun i : Fin T => D i.castSucc) (fun i => hD i.castSucc)
    have hlast : D (Fin.last T) ≤ R - 1 := Nat.le_sub_one_of_lt (hD (Fin.last T))
    have hmul : D (Fin.last T) * R ^ T ≤ (R - 1) * R ^ T := Nat.mul_le_mul_right _ hlast
    have hpow : R ^ T + (R - 1) * R ^ T = R ^ (T + 1) := by
      calc
        R ^ T + (R - 1) * R ^ T = (1 + (R - 1)) * R ^ T := by ring
        _ = R * R ^ T := by rw [Nat.add_sub_of_le hR]
        _ = R ^ (T + 1) := by rw [pow_succ, mul_comm]
    omega

/-- Exact base-`R` digit extraction when every digit satisfies `D t < R`. -/
theorem radix_extract {R : ℕ} (hR : 0 < R) :
    ∀ {T : ℕ} (D : Fin T → ℕ), (∀ t : Fin T, D t < R) →
      ∀ t₀ : Fin T, ((∑ t : Fin T, D t * R ^ t.1) / R ^ t₀.1) % R = D t₀
  | 0, _, _, t₀ => t₀.elim0
  | T + 1, D, hD, t₀ => by
    rw [Fin.sum_univ_castSucc]
    let S_T := ∑ i : Fin T, D i.castSucc * R ^ i.1
    have hST : S_T < R ^ T :=
      radix_sum_lt hR (fun i : Fin T => D i.castSucc) (fun i => hD i.castSucc)
    refine Fin.lastCases ?_ ?_ t₀
    · change ((S_T + D (Fin.last T) * R ^ T) / R ^ T) % R = D (Fin.last T)
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hR), Nat.div_eq_of_lt hST, zero_add]
      exact Nat.mod_eq_of_lt (hD (Fin.last T))
    · intro i
      change ((S_T + D (Fin.last T) * R ^ T) / R ^ i.1) % R = D i.castSucc
      have hi : i.1 + 1 ≤ T := i.2
      have hsplit : R ^ T = R * R ^ (T - (i.1 + 1)) * R ^ i.1 := by
        calc
          R ^ T = R ^ ((T - (i.1 + 1)) + (i.1 + 1)) := by rw [Nat.sub_add_cancel hi]
          _ = R ^ (T - (i.1 + 1)) * (R ^ i.1 * R) := by rw [pow_add, pow_succ]
          _ = R * R ^ (T - (i.1 + 1)) * R ^ i.1 := by ring
      have hrw : D (Fin.last T) * R ^ T =
          (D (Fin.last T) * R ^ (T - (i.1 + 1)) * R) * R ^ i.1 := by
        rw [hsplit]
        ring
      rw [hrw, Nat.add_mul_div_right _ _ (Nat.pow_pos hR)]
      have hmod : (S_T / R ^ i.1 + D (Fin.last T) * R ^ (T - (i.1 + 1)) * R) % R =
          (S_T / R ^ i.1) % R := Nat.add_mul_mod_self_right _ _ _
      rw [hmod]
      exact radix_extract hR (fun j : Fin T => D j.castSucc) (fun j => hD j.castSucc) i

/-- Left slot index for `X_{i, k}` in 3D mixed-radix Kronecker block packing. -/
def leftSlot (B₂ : ℕ) {B₁ : ℕ} (i : Fin B₁) (k : Fin B₂) : ℕ :=
  i.1 * (2 * B₂ - 1) + k.1

/-- Right slot index for `Y_{k, j}` in 3D mixed-radix Kronecker block packing. -/
def rightSlot (B₁ B₂ : ℕ) {B₃ : ℕ} (k : Fin B₂) (j : Fin B₃) : ℕ :=
  j.1 * B₁ * (2 * B₂ - 1) + (B₂ - 1 - k.1)

/-- Target output slot index where `(X · Y)_{i, j}` coalesces in `packLeft R X * packRight R B₁ Y`. -/
def targetSlot (B₁ B₂ : ℕ) {B₃ : ℕ} (i : Fin B₁) (j : Fin B₃) : ℕ :=
  (j.1 * B₁ + i.1) * (2 * B₂ - 1) + (B₂ - 1)

/-- Mixed-radix packing of left block `X : Fin B₁ → Fin B₂ → ℕ`. -/
def packLeft (R : ℕ) {B₁ B₂ : ℕ} (X : Fin B₁ → Fin B₂ → ℕ) : ℕ :=
  ∑ i : Fin B₁, ∑ k : Fin B₂, X i k * R ^ leftSlot B₂ i k

/-- Mixed-radix packing of right block `Y : Fin B₂ → Fin B₃ → ℕ` with stride parameter `B₁`. -/
def packRight (R B₁ : ℕ) {B₂ B₃ : ℕ} (Y : Fin B₂ → Fin B₃ → ℕ) : ℕ :=
  ∑ k : Fin B₂, ∑ j : Fin B₃, Y k j * R ^ rightSlot B₁ B₂ k j

lemma leftSlot_add_rightSlot_lt {B₁ B₂ B₃ : ℕ}
    (i : Fin B₁) (k k' : Fin B₂) (j : Fin B₃) :
    leftSlot B₂ i k + rightSlot B₁ B₂ k' j < B₁ * B₃ * (2 * B₂ - 1) := by
  have hi : i.1 + 1 ≤ B₁ := i.2
  have hj : j.1 + 1 ≤ B₃ := j.2
  have hk : k.1 < B₂ := k.2
  have hk' : k'.1 < B₂ := k'.2
  have h1 : j.1 * B₁ + i.1 + 1 ≤ B₃ * B₁ := by nlinarith
  have h2 : leftSlot B₂ i k + rightSlot B₁ B₂ k' j =
      (j.1 * B₁ + i.1) * (2 * B₂ - 1) + (k.1 + (B₂ - 1 - k'.1)) := by
    unfold leftSlot rightSlot
    ring
  have h3 : k.1 + (B₂ - 1 - k'.1) < 2 * B₂ - 1 := by omega
  nlinarith

lemma targetSlot_lt {B₁ B₂ B₃ : ℕ} (hB₂ : 0 < B₂) (i : Fin B₁) (j : Fin B₃) :
    targetSlot B₁ B₂ i j < B₁ * B₃ * (2 * B₂ - 1) := by
  have hi : i.1 + 1 ≤ B₁ := i.2
  have hj : j.1 + 1 ≤ B₃ := j.2
  have h1 : j.1 * B₁ + i.1 + 1 ≤ B₃ * B₁ := by nlinarith
  have h2 : B₂ - 1 < 2 * B₂ - 1 := by omega
  unfold targetSlot
  nlinarith

lemma leftSlot_add_rightSlot_inj_given_k {B₁ B₂ B₃ : ℕ}
    (k : Fin B₂) {p₁ p₂ : Fin B₁ × Fin B₂ × Fin B₃}
    (heq : leftSlot B₂ p₁.1 k + rightSlot B₁ B₂ p₁.2.1 p₁.2.2 =
      leftSlot B₂ p₂.1 k + rightSlot B₁ B₂ p₂.2.1 p₂.2.2) :
    p₁ = p₂ := by
  rcases p₁ with ⟨i₁, k₁, j₁⟩
  rcases p₂ with ⟨i₂, k₂, j₂⟩
  dsimp only at heq
  have hrew : ∀ (i : Fin B₁) (k' : Fin B₂) (j : Fin B₃),
      leftSlot B₂ i k + rightSlot B₁ B₂ k' j =
        (j.1 * B₁ + i.1) * (2 * B₂ - 1) + (k.1 + (B₂ - 1 - k'.1)) := fun i k' j => by
    unfold leftSlot rightSlot; ring
  rw [hrew, hrew] at heq
  have hk : k.1 < B₂ := k.2
  have hk₁ : k₁.1 < B₂ := k₁.2
  have hk₂ : k₂.1 < B₂ := k₂.2
  have hi₁ : i₁.1 < B₁ := i₁.2
  have hi₂ : i₂.1 < B₁ := i₂.2
  have hrem₁ : k.1 + (B₂ - 1 - k₁.1) < 2 * B₂ - 1 := by omega
  have hrem₂ : k.1 + (B₂ - 1 - k₂.1) < 2 * B₂ - 1 := by omega
  have hq : j₁.1 * B₁ + i₁.1 = j₂.1 * B₁ + i₂.1 := by
    have := congrArg (· / (2 * B₂ - 1)) heq
    rwa [Nat.add_comm ((j₁.1 * B₁ + i₁.1) * _), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hrem₁, zero_add,
      Nat.add_comm ((j₂.1 * B₁ + i₂.1) * _), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hrem₂, zero_add] at this
  rw [hq] at heq
  have hk_eq : k₁.1 = k₂.1 := by omega
  have hj_eq : j₁.1 = j₂.1 := by
    have := congrArg (· / B₁) hq
    rwa [Nat.add_comm (j₁.1 * B₁), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hi₁, zero_add,
      Nat.add_comm (j₂.1 * B₁), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hi₂, zero_add] at this
  have hi_eq : i₁.1 = i₂.1 := by nlinarith
  exact Prod.ext (Fin.ext hi_eq) (Prod.ext (Fin.ext hk_eq) (Fin.ext hj_eq))

lemma leftSlot_add_rightSlot_eq_targetSlot_iff {B₁ B₂ B₃ : ℕ}
    (i i₀ : Fin B₁) (k k' : Fin B₂) (j j₀ : Fin B₃) :
    leftSlot B₂ i k + rightSlot B₁ B₂ k' j = targetSlot B₁ B₂ i₀ j₀ ↔
      i = i₀ ∧ j = j₀ ∧ k' = k := by
  constructor
  · intro heq
    have hrhs : targetSlot B₁ B₂ i₀ j₀ = leftSlot B₂ i₀ k + rightSlot B₁ B₂ k j₀ := by
      have hk : k.1 < B₂ := k.2
      unfold targetSlot leftSlot rightSlot
      have hsub : k.1 + (B₂ - 1 - k.1) = B₂ - 1 := by omega
      linarith
    have hinj := leftSlot_add_rightSlot_inj_given_k k
      (p₁ := (i, k', j)) (p₂ := (i₀, k, j₀)) (heq.trans hrhs)
    rcases Prod.mk.inj hinj with ⟨hi, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hk', hj⟩
    exact ⟨hi, hj, hk'⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hk : k'.1 < B₂ := k'.2
    unfold targetSlot leftSlot rightSlot
    have hsub : k'.1 + (B₂ - 1 - k'.1) = B₂ - 1 := by omega
    linarith

/-- Digit `t` of the mixed-radix convolution `packLeft R X * packRight R B₁ Y`. -/
def convDigit {B₁ B₂ B₃ : ℕ} (X : Fin B₁ → Fin B₂ → ℕ) (Y : Fin B₂ → Fin B₃ → ℕ)
    (t : Fin (B₁ * B₃ * (2 * B₂ - 1))) : ℕ :=
  ∑ k : Fin B₂, ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
    if leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
      X p.1 k * Y p.2.1 p.2.2
    else 0

lemma packLeft_mul_packRight_eq_radix_sum (R : ℕ) {B₁ B₂ B₃ : ℕ}
    (X : Fin B₁ → Fin B₂ → ℕ) (Y : Fin B₂ → Fin B₃ → ℕ) :
    packLeft R X * packRight R B₁ Y =
      ∑ t : Fin (B₁ * B₃ * (2 * B₂ - 1)), convDigit X Y t * R ^ t.1 := by
  unfold packLeft packRight convDigit
  have hflat :
      (∑ i : Fin B₁, ∑ k : Fin B₂, X i k * R ^ leftSlot B₂ i k) *
        (∑ k' : Fin B₂, ∑ j : Fin B₃, Y k' j * R ^ rightSlot B₁ B₂ k' j) =
      ∑ k : Fin B₂, ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
        (X p.1 k * Y p.2.1 p.2.2) * R ^ (leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmid :
        (∑ i : Fin B₁, (X i k * R ^ leftSlot B₂ i k) *
          ∑ k' : Fin B₂, ∑ j : Fin B₃, Y k' j * R ^ rightSlot B₁ B₂ k' j) =
        ∑ i : Fin B₁, ∑ k' : Fin B₂, ∑ j : Fin B₃,
          (X i k * Y k' j) * R ^ (leftSlot B₂ i k + rightSlot B₁ B₂ k' j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    rw [hmid]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fintype.sum_prod_type _
  rw [hflat]
  trans (∑ t : Fin (B₁ * B₃ * (2 * B₂ - 1)), ∑ k : Fin B₂, ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
    (if leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
      X p.1 k * Y p.2.1 p.2.2 else 0) * R ^ t.1)
  · trans (∑ k : Fin B₂, ∑ t : Fin (B₁ * B₃ * (2 * B₂ - 1)), ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
      (if leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
        X p.1 k * Y p.2.1 p.2.2 else 0) * R ^ t.1)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      let tₚ : Fin (B₁ * B₃ * (2 * B₂ - 1)) :=
        ⟨leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2,
          leftSlot_add_rightSlot_lt p.1 k p.2.1 p.2.2⟩
      rw [Finset.sum_eq_single tₚ]
      · simp [tₚ]
      · intro t _ hne
        have hval : leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 ≠ t.1 := fun h =>
          hne (Fin.ext h.symm)
        simp [hval]
      · intro habs
        exact (habs (Finset.mem_univ _)).elim
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm

lemma convDigit_le {B₁ B₂ B₃ M : ℕ}
    {X : Fin B₁ → Fin B₂ → ℕ} {Y : Fin B₂ → Fin B₃ → ℕ}
    (hX : ∀ i k, X i k ≤ M) (hY : ∀ k j, Y k j ≤ M)
    (t : Fin (B₁ * B₃ * (2 * B₂ - 1))) :
    convDigit X Y t ≤ B₂ * M ^ 2 := by
  unfold convDigit
  have hinner : ∀ k : Fin B₂,
      (∑ p : Fin B₁ × Fin B₂ × Fin B₃,
        if leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
          X p.1 k * Y p.2.1 p.2.2
        else 0) ≤ M ^ 2 := by
    intro k
    by_cases hex : ∃ p : Fin B₁ × Fin B₂ × Fin B₃,
        leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 = t.1
    · rcases hex with ⟨p₀, hp₀⟩
      rw [Finset.sum_eq_single p₀]
      · simp only [hp₀, ↓reduceIte, sq]
        exact Nat.mul_le_mul (hX p₀.1 k) (hY p₀.2.1 p₀.2.2)
      · intro p _ hne
        have hval : leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 ≠ t.1 := fun h =>
          hne (leftSlot_add_rightSlot_inj_given_k k (h.trans hp₀.symm))
        simp [hval]
      · intro habs
        exact (habs (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro p _
        have hval : leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 ≠ t.1 := fun h =>
          hex ⟨p, h⟩
        simp [hval]
  calc
    (∑ k : Fin B₂, ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
      if leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
        X p.1 k * Y p.2.1 p.2.2
      else 0) ≤ ∑ _k : Fin B₂, M ^ 2 := Finset.sum_le_sum fun k _ => hinner k
    _ = B₂ * M ^ 2 := by simp

lemma convDigit_targetSlot {B₁ B₂ B₃ : ℕ} (hB₂ : 0 < B₂)
    (X : Fin B₁ → Fin B₂ → ℕ) (Y : Fin B₂ → Fin B₃ → ℕ)
    (i₀ : Fin B₁) (j₀ : Fin B₃) :
    convDigit X Y ⟨targetSlot B₁ B₂ i₀ j₀, targetSlot_lt hB₂ i₀ j₀⟩ =
      ∑ k : Fin B₂, X i₀ k * Y k j₀ := by
  unfold convDigit
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (i₀, k, j₀)]
  · have hhit : leftSlot B₂ i₀ k + rightSlot B₁ B₂ k j₀ = targetSlot B₁ B₂ i₀ j₀ :=
      (leftSlot_add_rightSlot_eq_targetSlot_iff i₀ i₀ k k j₀ j₀).mpr ⟨rfl, rfl, rfl⟩
    simp [hhit]
  · intro p _ hne
    have hmiss : leftSlot B₂ p.1 k + rightSlot B₁ B₂ p.2.1 p.2.2 ≠ targetSlot B₁ B₂ i₀ j₀ := by
      intro h
      rcases (leftSlot_add_rightSlot_eq_targetSlot_iff p.1 i₀ k p.2.1 p.2.2 j₀).mp h with
        ⟨hi, hj, hk'⟩
      exact hne (Prod.ext hi (Prod.ext hk' hj))
    simp [hmiss]
  · intro habs
    exact (habs (Finset.mem_univ _)).elim

/-- **Carry-Free 3D Mixed-Radix Kronecker Block Multiplication**:
Whenever `X_{i, k} ≤ M`, `Y_{k, j} ≤ M`, `B₂ > 0`, and `B₂ * M² < R`, one integer multiplication
`packLeft R X * packRight R B₁ Y` stays below `R ^ (B₁ * B₃ * (2 * B₂ - 1))` and extracts every entry
`(X · Y)_{i₀, j₀}` exactly at `targetSlot B₁ B₂ i₀ j₀`. -/
theorem kronecker3D_single_mul_extracts_matmul {B₁ B₂ B₃ M R : ℕ}
    (hB₂ : 0 < B₂) (hR : B₂ * M ^ 2 < R)
    {X : Fin B₁ → Fin B₂ → ℕ} {Y : Fin B₂ → Fin B₃ → ℕ}
    (hX : ∀ i k, X i k ≤ M) (hY : ∀ k j, Y k j ≤ M) :
    packLeft R X * packRight R B₁ Y < R ^ (B₁ * B₃ * (2 * B₂ - 1)) ∧
      ∀ (i₀ : Fin B₁) (j₀ : Fin B₃),
        ((packLeft R X * packRight R B₁ Y) / R ^ targetSlot B₁ B₂ i₀ j₀) % R =
          ∑ k : Fin B₂, X i₀ k * Y k j₀ := by
  have hR_pos : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hR
  have hD : ∀ t : Fin (B₁ * B₃ * (2 * B₂ - 1)), convDigit X Y t < R :=
    fun t => lt_of_le_of_lt (convDigit_le hX hY t) hR
  rw [packLeft_mul_packRight_eq_radix_sum]
  refine ⟨radix_sum_lt hR_pos _ hD, fun i₀ j₀ => ?_⟩
  let t₀ : Fin (B₁ * B₃ * (2 * B₂ - 1)) := ⟨targetSlot B₁ B₂ i₀ j₀, targetSlot_lt hB₂ i₀ j₀⟩
  change ((∑ t, convDigit X Y t * R ^ t.1) / R ^ t₀.1) % R = _
  rw [radix_extract hR_pos _ hD t₀]
  exact convDigit_targetSlot hB₂ X Y i₀ j₀

/-- **`BitVec W` Word-RAM Carry-Free 3D Block Extraction**:
At radix `R = 2 ^ S` (`B₂ * M² < 2 ^ S`) and word length `W ≥ B₁ * B₃ * (2 * B₂ - 1) * S`,
a single `W`-bit unsigned multiplication followed by logical right shift `>>>` and bitwise mask
`&&& (2^S - 1)` extracts every entry `(X · Y)_{i₀, j₀}` with zero modular wraparound. -/
theorem kronecker3D_bitvec_extracts_matmul {B₁ B₂ B₃ M S W : ℕ}
    (hB₂ : 0 < B₂) (hS : B₂ * M ^ 2 < 2 ^ S)
    (hW : B₁ * B₃ * (2 * B₂ - 1) * S ≤ W)
    {X : Fin B₁ → Fin B₂ → ℕ} {Y : Fin B₂ → Fin B₃ → ℕ}
    (hX : ∀ i k, X i k ≤ M) (hY : ∀ k j, Y k j ≤ M)
    (i₀ : Fin B₁) (j₀ : Fin B₃) :
    (((BitVec.ofNat W (packLeft (2 ^ S) X) * BitVec.ofNat W (packRight (2 ^ S) B₁ Y)) >>>
        (targetSlot B₁ B₂ i₀ j₀ * S)) &&&
      BitVec.ofNat W (2 ^ S - 1)).toNat =
      ∑ k : Fin B₂, X i₀ k * Y k j₀ := by
  obtain ⟨hprod_lt, hextract⟩ :=
    kronecker3D_single_mul_extracts_matmul hB₂ hS hX hY
  have hpow_le : (2 ^ S) ^ (B₁ * B₃ * (2 * B₂ - 1)) ≤ 2 ^ W := by
    rw [← pow_mul, mul_comm S]
    exact Nat.pow_le_pow_right (by omega) hW
  have hprod_W : packLeft (2 ^ S) X * packRight (2 ^ S) B₁ Y < 2 ^ W :=
    lt_of_lt_of_le hprod_lt hpow_le
  have hmask_W : 2 ^ S - 1 < 2 ^ W := by
    by_cases hT : B₁ * B₃ * (2 * B₂ - 1) = 0
    · rcases Nat.eq_zero_or_pos B₁ with rfl | hB₁
      · exact i₀.elim0
      · rcases Nat.eq_zero_or_pos B₃ with rfl | hB₃
        · exact j₀.elim0
        · have : 0 < B₁ * B₃ * (2 * B₂ - 1) :=
            Nat.mul_pos (Nat.mul_pos hB₁ hB₃) (by omega)
          omega
    · have hSW : S ≤ W := by nlinarith [Nat.pos_of_ne_zero hT]
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos S) one_pos)
        (Nat.pow_le_pow_right (by omega) hSW)
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hmul_mod :
      ((packLeft (2 ^ S) X % 2 ^ W) * (packRight (2 ^ S) B₁ Y % 2 ^ W)) % 2 ^ W =
        packLeft (2 ^ S) X * packRight (2 ^ S) B₁ Y := by
    rw [← Nat.mul_mod, Nat.mod_eq_of_lt hprod_W]
  rw [hmul_mod, Nat.mod_eq_of_lt hmask_W, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod, mul_comm (targetSlot B₁ B₂ i₀ j₀) S, pow_mul]
  exact hextract i₀ j₀

/-! ## Section 2: Explicit `O(n²)` Word-RAM Matrix Multiplier on `IntMatMulProblem` -/

private def regRadix : Int := -1
private def regMask : Int := -2
private def regShift : Int := -3
private def regTmp : Int := -4
private def regPow : Int := -5
private def regRow {n : ℕ} (i : Fin n) : Int := - (10 + (i.1 : Int))
private def regCol (n : ℕ) (j : Fin n) : Int := - (10 + (n : Int) + (j.1 : Int))

private def cellA (n : ℕ) (i k : Fin n) : Int := ((1 + (i.1 * n + k.1) : ℕ) : Int)
private def cellB (n : ℕ) (k j : Fin n) : Int := ((1 + n * n + (k.1 * n + j.1) : ℕ) : Int)
private def cellOut (n : ℕ) (i j : Fin n) : Int := ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)

/-- Emit `3 m + 2` straight-line instructions computing `∑ t : Fin m, mem[addrs t] * regRadix ^ t.1`
into `dst` (with `dst < -9` disjoint from scratch registers `-1 .. -5` and nonnegative cells). -/
def emitRadixPack : {m : ℕ} → (dst : Int) → (Fin m → Int) → List StdInstr
  | 0, dst, _ => [.const dst 0, .const regPow 1]
  | m + 1, dst, addrs =>
    emitRadixPack dst (fun t : Fin m => addrs t.castSucc) ++
      [.mul regTmp (addrs (Fin.last m)) regPow,
       .add dst dst regTmp,
       .mul regPow regPow regRadix]

lemma length_emitRadixPack {m : ℕ} (dst : Int) (addrs : Fin m → Int) :
    (emitRadixPack dst addrs).length = 3 * m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [emitRadixPack, ih]
    omega

private lemma runStraightLine_emitRadixPack {W : ℕ} (R : ℕ) :
    ∀ {m : ℕ} (dst : Int) (addrs : Fin m → Int) (mem : Int → BitVec W)
      (_hdst_lt : dst ≤ -10) (_haddrs_nn : ∀ t, 0 ≤ addrs t)
      (_hradix : mem regRadix = BitVec.ofNat W R),
      ∃ mem' : Int → BitVec W,
        runStraightLine (emitRadixPack dst addrs) mem = some mem' ∧
        mem' dst = BitVec.ofNat W (∑ t : Fin m, (mem (addrs t)).toNat * R ^ t.1) ∧
        mem' regPow = BitVec.ofNat W (R ^ m) ∧
        (∀ c : Int, c ≠ dst → c ≠ regPow → c ≠ regTmp → mem' c = mem c)
  | 0, dst, _, mem, hdst_lt, _, _ => by
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · have : dst ≠ regPow := by unfold regPow; omega
      simp [this]
    · simp
    · intro c hc₁ hc₂ _
      simp [hc₁, hc₂]
  | m + 1, dst, addrs, mem, hdst_lt, haddrs_nn, hradix => by
    obtain ⟨mem₁, hrun₁, hdst₁, hpow₁, hpres₁⟩ :=
      runStraightLine_emitRadixPack R dst (fun t : Fin m => addrs t.castSucc) mem
        hdst_lt (fun t => haddrs_nn t.castSucc) hradix
    have hrad₁ : mem₁ regRadix = BitVec.ofNat W R := by
      rw [hpres₁ regRadix (by unfold regRadix; omega) (by unfold regRadix regPow; decide)
        (by unfold regRadix regTmp; decide), hradix]
    have haddr_last : mem₁ (addrs (Fin.last m)) = mem (addrs (Fin.last m)) := by
      have hnn := haddrs_nn (Fin.last m)
      exact hpres₁ _ (by omega) (by unfold regPow; omega) (by unfold regTmp; omega)
    simp only [emitRadixPack, runStraightLine_append, hrun₁, Option.bind_some]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · have hne1 : dst ≠ regPow := by unfold regPow; omega
      have hne2 : dst ≠ regTmp := by unfold regTmp; omega
      dsimp [runStraightLine, stepStraightLine]
      simp only [hne1, hne2, ↓reduceIte, hdst₁, hpow₁, haddr_last]
      rw [Fin.sum_univ_castSucc, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rfl
    · have hne1 : regPow ≠ dst := by unfold regPow; omega
      have hne2 : regPow ≠ regTmp := by unfold regPow regTmp; decide
      have hne4 : regRadix ≠ dst := by unfold regRadix; omega
      have hne5 : regRadix ≠ regTmp := by unfold regRadix regTmp; decide
      dsimp [runStraightLine, stepStraightLine]
      simp only [hne1, hne2, hne4, hne5, ↓reduceIte, hpow₁, hrad₁, pow_succ, BitVec.ofNat_mul]
    · intro c hc₁ hc₂ hc₃
      dsimp [runStraightLine, stepStraightLine]
      simp only [hc₁, hc₂, hc₃, ↓reduceIte]
      exact hpres₁ c hc₁ hc₂ hc₃

/-- Emit row-packing instructions for rows `0 .. m - 1` of an `n × n` matrix `A`. -/
def emitPackAllRows (n : ℕ) : (m : ℕ) → (hm : m ≤ n) → List StdInstr
  | 0, _ => []
  | m + 1, hm =>
    emitPackAllRows n m (Nat.le_of_succ_le hm) ++
      emitRadixPack (regRow (⟨m, hm⟩ : Fin n)) (fun k : Fin n => cellA n ⟨m, hm⟩ k)

/-- Emit reversed column-packing instructions for columns `0 .. m - 1` of an `n × n` matrix `B`. -/
def emitPackAllCols (n : ℕ) (hn : 0 < n) : (m : ℕ) → (hm : m ≤ n) → List StdInstr
  | 0, _ => []
  | m + 1, hm =>
    emitPackAllCols n hn m (Nat.le_of_succ_le hm) ++
      emitRadixPack (regCol n (⟨m, hm⟩ : Fin n))
        (fun u : Fin n => cellB n ⟨n - 1 - u.1, by omega⟩ ⟨m, hm⟩)

/-- Emit `3` extraction instructions per entry `(i, j)` for the first `t` entries (`t ≤ n * n`). -/
def emitExtractEntries (n : ℕ) (hn : 0 < n) : (t : ℕ) → (ht : t ≤ n * n) → List StdInstr
  | 0, _ => []
  | t + 1, ht =>
    let i : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
    let j : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
    emitExtractEntries n hn t (Nat.le_of_succ_le ht) ++
      [.mul regTmp (regRow i) (regCol n j),
       .shr regTmp regTmp regShift,
       .bitAnd (cellOut n i j) regTmp regMask]

/-- Complete `9 n² + 4 n + 4`-step standard transdichotomous Word-RAM program computing exact
`n × n` integer matrix multiplication at linear word length `W = Θ(n (b + log n))`. -/
def quadraticPackedMatMulProg (n : ℕ) (hn : 0 < n) (S : ℕ) : List StdInstr :=
  [.const regRadix (2 ^ S),
   .const regMask (2 ^ S - 1),
   .const regShift ((n - 1) * S)] ++
  emitPackAllRows n n le_rfl ++
  emitPackAllCols n hn n le_rfl ++
  emitExtractEntries n hn (n * n) le_rfl ++
  [.accept]

theorem length_quadraticPackedMatMulProg (n : ℕ) (hn : 0 < n) (S : ℕ) :
    (quadraticPackedMatMulProg n hn S).length = 9 * n ^ 2 + 4 * n + 4 := by
  have hrows : ∀ (m : ℕ) (hm : m ≤ n), (emitPackAllRows n m hm).length = m * (3 * n + 2) := by
    intro m hm
    induction m with
    | zero => simp [emitPackAllRows]
    | succ m ih =>
      simp [emitPackAllRows, ih (Nat.le_of_succ_le hm), length_emitRadixPack]
      ring
  have hcols : ∀ (m : ℕ) (hm : m ≤ n), (emitPackAllCols n hn m hm).length = m * (3 * n + 2) := by
    intro m hm
    induction m with
    | zero => simp [emitPackAllCols]
    | succ m ih =>
      simp [emitPackAllCols, ih (Nat.le_of_succ_le hm), length_emitRadixPack]
      ring
  have hexts : ∀ (t : ℕ) (ht : t ≤ n * n), (emitExtractEntries n hn t ht).length = 3 * t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp [emitExtractEntries, ih (Nat.le_of_succ_le ht)]
      ring
  simp only [quadraticPackedMatMulProg, List.length_append, hrows n le_rfl, hcols n le_rfl,
    hexts (n * n) le_rfl, List.length_cons, List.length_nil]
  ring

private lemma getElem?_flatten_ofFn_rect {m n : ℕ} (F : Fin m → Fin n → Int)
    (i : Fin m) (k : Fin n) :
    ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten)[i.1 * n + k.1]? =
      some (F i k) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem?_append_left (by simp [k.2])]
      simp [k.2]
    · intro u
      have hge : (List.ofFn fun v : Fin n => F 0 v).length ≤ u.1 * n + n + k.1 := by
        simp; omega
      have hidx : (u.succ).1 * n + k.1 = u.1 * n + n + k.1 := by
        simp [Fin.val_succ, Nat.succ_mul]
      rw [hidx, List.getElem?_append_right hge]
      have hsub : u.1 * n + n + k.1 - (List.ofFn fun v : Fin n => F 0 v).length =
          u.1 * n + k.1 := by simp; omega
      rw [hsub]
      exact ih (fun a b => F a.succ b) u

private lemma length_rowByRow {n : ℕ} (M : Fin n → Fin n → Int) :
    (rowByRow M).length = n * n := by
  unfold rowByRow rowByRowRect
  have hgen : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
      ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro F
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
        ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
  exact hgen n M

private lemma getElem?_rowByRow {n : ℕ} (M : Fin n → Fin n → Int) (i k : Fin n) :
    (rowByRow M)[i.1 * n + k.1]? = some (M i k) :=
  getElem?_flatten_ofFn_rect M i k

private lemma loadWords_cellA {W n : ℕ} (A B : Fin n → Fin n → Int) (i k : Fin n) :
    loadWords W ((n : Int) :: (rowByRow A ++ rowByRow B)) (cellA n i k) =
      BitVec.ofInt W (A i k) := by
  unfold loadWords cellA
  have hnn : ¬ (((1 + (i.1 * n + k.1) : ℕ) : Int) < 0) := by omega
  simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
  have hidx : 1 + (i.1 * n + k.1) = (i.1 * n + k.1) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  have hlt : i.1 * n + k.1 < (rowByRow A).length := by
    rw [length_rowByRow]
    have hi : i.1 + 1 ≤ n := i.2
    have hk : k.1 < n := k.2
    nlinarith
  rw [List.getElem?_append_left hlt, getElem?_rowByRow A i k]
  rfl

private lemma loadWords_cellB {W n : ℕ} (A B : Fin n → Fin n → Int) (k j : Fin n) :
    loadWords W ((n : Int) :: (rowByRow A ++ rowByRow B)) (cellB n k j) =
      BitVec.ofInt W (B k j) := by
  unfold loadWords cellB
  have hnn : ¬ (((1 + n * n + (k.1 * n + j.1) : ℕ) : Int) < 0) := by omega
  simp only [hnn, ↓reduceIte, Int.toNat_natCast]
  have hidx : 1 + n * n + (k.1 * n + j.1) = (n * n + (k.1 * n + j.1)) + 1 := by omega
  rw [hidx]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  have hge : (rowByRow A).length ≤ n * n + (k.1 * n + j.1) := by
    rw [length_rowByRow]; omega
  rw [List.getElem?_append_right hge]
  have hsub : n * n + (k.1 * n + j.1) - (rowByRow A).length = k.1 * n + j.1 := by
    rw [length_rowByRow]; omega
  rw [hsub, getElem?_rowByRow B k j]
  rfl

private lemma bitvec_ofInt_eq_ofNat_toNat (W : ℕ) {z : Int} (hz : 0 ≤ z) :
    BitVec.ofInt W z = BitVec.ofNat W z.toNat := by
  have hz_eq : ((z.toNat : ℕ) : Int) = z := Int.toNat_of_nonneg hz
  rw [← hz_eq]
  rfl

/-- **Quadratic-Time `O(n²)` Word-RAM Matrix Multiplication (`ω_RAM = 2 < 9 / 4`)**:
For every `n ≥ 1`, every nonnegative `M`-bounded integer matrix pair `A, B : Fin n → Fin n → Int`
(`0 ≤ A i k ≤ M`, `0 ≤ B k j ≤ M`), slot width `S` with `n * M² < 2 ^ S`, and linear word length
`W ≥ (2 n - 1) * S + 1`, the concrete program `quadraticPackedMatMulProg n hn S` solves
`IntMatMulProblem` on `W`-bit words in `9 n² + 4 n + 4 = O(n²)` unit-cost steps. -/
theorem intMatMul_solvedByStd_quadratic {n M S W : ℕ} (hn : 0 < n)
    (hS : n * M ^ 2 < 2 ^ S) (hW : (2 * n - 1) * S + 1 ≤ W)
    (A B : Fin n → Fin n → Int)
    (hA_nn : ∀ i k, 0 ≤ A i k) (hA_le : ∀ i k, (A i k).toNat ≤ M)
    (hB_nn : ∀ k j, 0 ≤ B k j) (hB_le : ∀ k j, (B k j).toNat ≤ M) :
    IntMatMulProblem.SolvedByStd (n := n) (A, B)
      (quadraticPackedMatMulProg n hn S) W (9 * n ^ 2 + 4 * n + 4) := by
  let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
  have hSW : S + 1 ≤ W := by
    have : 1 ≤ 2 * n - 1 := by omega
    nlinarith
  have hW_pos : 0 < W := by omega
  have h2W : 2 ^ S < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
  have hmaskW : 2 ^ S - 1 < 2 ^ W := lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos S) one_pos) h2W.le
  have hshiftW : (n - 1) * S < 2 ^ W := by
    have hle1 : (n - 1) * S < W := by
      have : n - 1 ≤ 2 * n - 1 := by omega
      nlinarith
    exact lt_trans hle1 Nat.lt_two_pow_self
  have hA_toNat_lt : ∀ i k, (A i k).toNat < 2 ^ W := fun i k => by
    have h1 : (A i k).toNat ≤ M := hA_le i k
    have h2 : M < 2 ^ S := by
      rcases Nat.eq_zero_or_pos M with rfl | hMp
      · positivity
      · have : M ≤ n * M ^ 2 := by
          have : 1 ≤ n * M := Nat.mul_pos hn hMp
          nlinarith
        omega
    exact lt_trans (lt_of_le_of_lt h1 h2) h2W
  have hB_toNat_lt : ∀ k j, (B k j).toNat < 2 ^ W := fun k j => by
    have h1 : (B k j).toNat ≤ M := hB_le k j
    have h2 : M < 2 ^ S := by
      rcases Nat.eq_zero_or_pos M with rfl | hMp
      · positivity
      · have : M ≤ n * M ^ 2 := by
          have : 1 ≤ n * M := Nat.mul_pos hn hMp
          nlinarith
        omega
    exact lt_trans (lt_of_le_of_lt h1 h2) h2W
  let initCode : List StdInstr :=
    [.const regRadix (2 ^ S), .const regMask (2 ^ S - 1), .const regShift ((n - 1) * S)]
  obtain ⟨m₁, hrun₁, hrad₁, hmask₁, hshift₁, hpres₁⟩ :
      ∃ m₁ : Int → BitVec W,
        runStraightLine initCode m₀ = some m₁ ∧
        m₁ regRadix = BitVec.ofNat W (2 ^ S) ∧
        m₁ regMask = BitVec.ofNat W (2 ^ S - 1) ∧
        m₁ regShift = BitVec.ofNat W ((n - 1) * S) ∧
        (∀ c : Int, 0 ≤ c → m₁ c = m₀ c) := by
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp [runStraightLine, stepStraightLine]
      have h1 : regRadix ≠ regMask := by unfold regRadix regMask; decide
      have h2 : regRadix ≠ regShift := by unfold regRadix regShift; decide
      simp [h1, h2]
    · dsimp [runStraightLine, stepStraightLine]
      have h1 : regMask ≠ regShift := by unfold regMask regShift; decide
      simp [h1]
    · dsimp [runStraightLine, stepStraightLine]
    · intro c hc
      dsimp [runStraightLine, stepStraightLine]
      have h1 : c ≠ regShift := by unfold regShift; omega
      have h2 : c ≠ regMask := by unfold regMask; omega
      have h3 : c ≠ regRadix := by unfold regRadix; omega
      simp [h1, h2, h3]
  have hrows : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ m₂ : Int → BitVec W,
        runStraightLine (emitPackAllRows n m hm) m₁ = some m₂ ∧
        m₂ regRadix = BitVec.ofNat W (2 ^ S) ∧
        m₂ regMask = BitVec.ofNat W (2 ^ S - 1) ∧
        m₂ regShift = BitVec.ofNat W ((n - 1) * S) ∧
        (∀ c : Int, 0 ≤ c → m₂ c = m₀ c) ∧
        (∀ (r : Fin n), r.1 < m →
          m₂ (regRow r) =
            BitVec.ofNat W (packLeft (2 ^ S) (fun (_ : Fin 1) (k : Fin n) => (A r k).toNat))) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨m₁, rfl, hrad₁, hmask₁, hshift₁, hpres₁, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    | succ m ih =>
      obtain ⟨m₂, hrun₂, hrad₂, hmask₂, hshift₂, hpres₂, hrow₂⟩ := ih (Nat.le_of_succ_le hm)
      let rcur : Fin n := ⟨m, hm⟩
      obtain ⟨m₃, hrun₃, hdst₃, _, hpres₃⟩ :=
        runStraightLine_emitRadixPack (2 ^ S) (regRow rcur) (fun k : Fin n => cellA n rcur k) m₂
          (by unfold regRow; omega) (fun k => by unfold cellA; omega) hrad₂
      simp only [emitPackAllRows, runStraightLine_append, hrun₂, Option.bind_some]
      refine ⟨m₃, hrun₃, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpres₃ regRadix (by unfold regRadix regRow; omega) (by unfold regRadix regPow; decide)
          (by unfold regRadix regTmp; decide), hrad₂]
      · rw [hpres₃ regMask (by unfold regMask regRow; omega) (by unfold regMask regPow; decide)
          (by unfold regMask regTmp; decide), hmask₂]
      · rw [hpres₃ regShift (by unfold regShift regRow; omega) (by unfold regShift regPow; decide)
          (by unfold regShift regTmp; decide), hshift₂]
      · intro c hc
        rw [hpres₃ c (by unfold regRow; omega) (by unfold regPow; omega) (by unfold regTmp; omega)]
        exact hpres₂ c hc
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · have hne : regRow r ≠ regRow rcur := by
            unfold regRow; dsimp [rcur]; omega
          rw [hpres₃ (regRow r) hne (by unfold regRow regPow; omega)
            (by unfold regRow regTmp; omega)]
          exact hrow₂ r hlt
        · have hr_eq : r = rcur := Fin.ext heq
          rw [hr_eq, hdst₃]
          congr 1
          unfold packLeft leftSlot
          have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := rfl
          rw [huniv1, Finset.sum_singleton]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcell : (m₂ (cellA n rcur k)).toNat = (A rcur k).toNat := by
            rw [hpres₂ (cellA n rcur k) (by unfold cellA; omega)]
            dsimp [m₀, IntMatMulProblem]
            rw [loadWords_cellA A B rcur k, bitvec_ofInt_eq_ofNat_toNat W (hA_nn rcur k),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hA_toNat_lt rcur k)]
          simp [hcell]
  obtain ⟨m₂, hrunRows, hrad₂, hmask₂, hshift₂, hpres₂, hrowAll⟩ := hrows n le_rfl
  have hcols : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ m₃ : Int → BitVec W,
        runStraightLine (emitPackAllCols n hn m hm) m₂ = some m₃ ∧
        m₃ regRadix = BitVec.ofNat W (2 ^ S) ∧
        m₃ regMask = BitVec.ofNat W (2 ^ S - 1) ∧
        m₃ regShift = BitVec.ofNat W ((n - 1) * S) ∧
        (∀ c : Int, 0 ≤ c → m₃ c = m₀ c) ∧
        (∀ r : Fin n,
          m₃ (regRow r) =
            BitVec.ofNat W (packLeft (2 ^ S) (fun (_ : Fin 1) (k : Fin n) => (A r k).toNat))) ∧
        (∀ (c : Fin n), c.1 < m →
          m₃ (regCol n c) =
            BitVec.ofNat W
              (packRight (2 ^ S) 1 (fun (k : Fin n) (_ : Fin 1) => (B k c).toNat))) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨m₂, rfl, hrad₂, hmask₂, hshift₂, hpres₂, fun r => hrowAll r r.2,
        fun _ hc => (Nat.not_lt_zero _ hc).elim⟩
    | succ m ih =>
      obtain ⟨m₃, hrun₃, hrad₃, hmask₃, hshift₃, hpres₃, hrow₃, hcol₃⟩ :=
        ih (Nat.le_of_succ_le hm)
      let ccur : Fin n := ⟨m, hm⟩
      obtain ⟨m₄, hrun₄, hdst₄, _, hpres₄⟩ :=
        runStraightLine_emitRadixPack (2 ^ S) (regCol n ccur)
          (fun u : Fin n => cellB n ⟨n - 1 - u.1, by omega⟩ ccur) m₃
          (by unfold regCol; omega) (fun u => by unfold cellB; omega) hrad₃
      simp only [emitPackAllCols, runStraightLine_append, hrun₃, Option.bind_some]
      refine ⟨m₄, hrun₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpres₄ regRadix (by unfold regRadix regCol; omega) (by unfold regRadix regPow; decide)
          (by unfold regRadix regTmp; decide), hrad₃]
      · rw [hpres₄ regMask (by unfold regMask regCol; omega) (by unfold regMask regPow; decide)
          (by unfold regMask regTmp; decide), hmask₃]
      · rw [hpres₄ regShift (by unfold regShift regCol; omega) (by unfold regShift regPow; decide)
          (by unfold regShift regTmp; decide), hshift₃]
      · intro c hc
        rw [hpres₄ c (by unfold regCol; omega) (by unfold regPow; omega) (by unfold regTmp; omega)]
        exact hpres₃ c hc
      · intro r
        have hne : regRow r ≠ regCol n ccur := by
          have hr_lt : r.1 < n := r.2
          unfold regRow regCol; omega
        rw [hpres₄ (regRow r) hne (by unfold regRow regPow; omega)
          (by unfold regRow regTmp; omega)]
        exact hrow₃ r
      · intro c hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
        · have hne : regCol n c ≠ regCol n ccur := by
            unfold regCol; dsimp [ccur]; omega
          rw [hpres₄ (regCol n c) hne (by unfold regCol regPow; omega)
            (by unfold regCol regTmp; omega)]
          exact hcol₃ c hlt
        · have hc_eq : c = ccur := Fin.ext heq
          rw [hc_eq, hdst₄]
          congr 1
          unfold packRight rightSlot
          have huniv : ∀ f : Fin 1 → ℕ, (∑ x : Fin 1, f x) = f 0 := fun f => by
            have : (Finset.univ : Finset (Fin 1)) = {0} := rfl
            rw [this, Finset.sum_singleton]
          simp_rw [huniv]
          let revEquiv : Fin n ≃ Fin n :=
            { toFun := fun u => ⟨n - 1 - u.1, by omega⟩
              invFun := fun k => ⟨n - 1 - k.1, by omega⟩
              left_inv := fun u => Fin.ext (by dsimp only; have := u.2; omega)
              right_inv := fun k => Fin.ext (by dsimp only; have := k.2; omega) }
          refine Fintype.sum_equiv revEquiv _ _ fun u => ?_
          have hcell : (m₃ (cellB n (revEquiv u) ccur)).toNat = (B (revEquiv u) ccur).toNat := by
            rw [hpres₃ _ (by unfold cellB; omega)]
            dsimp [m₀, IntMatMulProblem]
            rw [loadWords_cellB A B (revEquiv u) ccur,
              bitvec_ofInt_eq_ofNat_toNat W (hB_nn (revEquiv u) ccur),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hB_toNat_lt (revEquiv u) ccur)]
          have hexp : n - 1 - (revEquiv u).1 = u.1 := by dsimp [revEquiv]; have := u.2; omega
          change (m₃ (cellB n (revEquiv u) ccur)).toNat * (2 ^ S) ^ u.1 = _
          simp [hcell, hexp]
  obtain ⟨m₃, hrunCols, _, hmask₃, hshift₃, _, hrow₃, hcolAll⟩ := hcols n le_rfl
  have hexts : ∀ (t : ℕ) (ht : t ≤ n * n),
      ∃ m₄ : Int → BitVec W,
        runStraightLine (emitExtractEntries n hn t ht) m₃ = some m₄ ∧
        m₄ regMask = BitVec.ofNat W (2 ^ S - 1) ∧
        m₄ regShift = BitVec.ofNat W ((n - 1) * S) ∧
        (∀ r : Fin n,
          m₄ (regRow r) =
            BitVec.ofNat W (packLeft (2 ^ S) (fun (_ : Fin 1) (k : Fin n) => (A r k).toNat))) ∧
        (∀ c : Fin n,
          m₄ (regCol n c) =
            BitVec.ofNat W
              (packRight (2 ^ S) 1 (fun (k : Fin n) (_ : Fin 1) => (B k c).toNat))) ∧
        (∀ (i j : Fin n), i.1 * n + j.1 < t →
          m₄ (cellOut n i j) =
            BitVec.ofNat W (∑ k : Fin n, (A i k).toNat * (B k j).toNat)) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨m₃, rfl, hmask₃, hshift₃, hrow₃, fun c => hcolAll c c.2,
        fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      obtain ⟨m₄, hrun₄, hmask₄, hshift₄, hrow₄, hcol₄, hout₄⟩ := ih (Nat.le_of_succ_le ht)
      simp only [emitExtractEntries, runStraightLine_append, hrun₄, Option.bind_some]
      set i₀ : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
      set j₀ : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [runStraightLine, stepStraightLine]
        have h1 : regMask ≠ cellOut n i₀ j₀ := by unfold regMask cellOut; omega
        have h2 : regMask ≠ regTmp := by unfold regMask regTmp; decide
        simp only [h1, h2, ↓reduceIte, hmask₄]
      · dsimp [runStraightLine, stepStraightLine]
        have h1 : regShift ≠ cellOut n i₀ j₀ := by unfold regShift cellOut; omega
        have h2 : regShift ≠ regTmp := by unfold regShift regTmp; decide
        simp only [h1, h2, ↓reduceIte, hshift₄]
      · intro r
        dsimp [runStraightLine, stepStraightLine]
        have h1 : regRow r ≠ cellOut n i₀ j₀ := by unfold regRow cellOut; omega
        have h2 : regRow r ≠ regTmp := by unfold regRow regTmp; omega
        simp only [h1, h2, ↓reduceIte, hrow₄ r]
      · intro c
        dsimp [runStraightLine, stepStraightLine]
        have h1 : regCol n c ≠ cellOut n i₀ j₀ := by unfold regCol cellOut; omega
        have h2 : regCol n c ≠ regTmp := by unfold regCol regTmp; omega
        simp only [h1, h2, ↓reduceIte, hcol₄ c]
      · intro i j hij
        have ht_decomp : i₀.1 * n + j₀.1 = t := by
          have := Nat.div_add_mod t n
          change (t / n) * n + t % n = t
          nlinarith
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
        · have hne_out : cellOut n i j ≠ cellOut n i₀ j₀ := by
            unfold cellOut; omega
          have hne_tmp : cellOut n i j ≠ regTmp := by unfold cellOut regTmp; omega
          dsimp [runStraightLine, stepStraightLine]
          simp only [hne_out, hne_tmp, ↓reduceIte, hout₄ i j hlt]
        · have hi_eq : i = i₀ := Fin.ext (by
            have h1 := congrArg (· / n) (heq.trans ht_decomp.symm)
            rwa [Nat.add_comm (i.1 * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2,
              zero_add, Nat.add_comm (i₀.1 * n), Nat.add_mul_div_right _ _ hn,
              Nat.div_eq_of_lt j₀.2, zero_add] at h1)
          have hj_eq : j = j₀ := Fin.ext (by
            have hi_v : i.1 = i₀.1 := congrArg Fin.val hi_eq
            rw [hi_v, ← ht_decomp] at heq
            omega)
          rw [← hi_eq, ← hj_eq]
          dsimp [runStraightLine, stepStraightLine]
          have hsh_ne : regShift ≠ regTmp := by unfold regShift regTmp; decide
          have hmk_ne : regMask ≠ regTmp := by unfold regMask regTmp; decide
          simp only [hsh_ne, hmk_ne, ↓reduceIte, hrow₄ i, hcol₄ j,
            hshift₄, hmask₄]
          apply BitVec.eq_of_toNat_eq
          have hsh_toNat : (BitVec.ofNat W ((n - 1) * S)).toNat =
              targetSlot 1 n (0 : Fin 1) (0 : Fin 1) * S := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hshiftW]
            unfold targetSlot
            simp
          rw [hsh_toNat]
          have hex := kronecker3D_bitvec_extracts_matmul (B₁ := 1) (B₂ := n) (B₃ := 1)
            (M := M) (S := S) (W := W) hn hS (by simp; omega)
            (fun _ k => hA_le i k) (fun k _ => hB_le k j) 0 0
          have hsum_lt : (∑ k : Fin n, (A i k).toNat * (B k j).toNat) < 2 ^ W := by
            have hle : (∑ k : Fin n, (A i k).toNat * (B k j).toNat) ≤ n * M ^ 2 := by
              calc
                (∑ k : Fin n, (A i k).toNat * (B k j).toNat) ≤ ∑ _k : Fin n, M ^ 2 :=
                  Finset.sum_le_sum fun k _ => by rw [sq]; exact Nat.mul_le_mul (hA_le i k) (hB_le k j)
                _ = n * M ^ 2 := by simp
            exact lt_trans (lt_of_le_of_lt hle hS) h2W
          rw [hex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt]
  obtain ⟨m₄, hrunExts, _, _, _, _, houtAll⟩ := hexts (n * n) le_rfl
  let body :=
    initCode ++ emitPackAllRows n n le_rfl ++ emitPackAllCols n hn n le_rfl ++
      emitExtractEntries n hn (n * n) le_rfl
  have hrunBody : runStraightLine body m₀ = some m₄ := by
    dsimp [body]
    simp only [runStraightLine_append, hrun₁, Option.bind_some, hrunRows, hrunCols, hrunExts]
  have hprog_eq : quadraticPackedMatMulProg n hn S = body ++ [StdInstr.accept] := by
    simp [quadraticPackedMatMulProg, body, initCode, List.append_assoc]
  have hlen_eq : body.length + 1 = 9 * n ^ 2 + 4 * n + 4 := by
    have := length_quadraticPackedMatMulProg n hn S
    rw [hprog_eq, List.length_append, List.length_singleton] at this
    exact this
  refine ⟨true, m₄, ?_, ⟨fun _ => trivial, fun _ => rfl⟩, ?_⟩
  · rw [hprog_eq, ← hlen_eq]
    exact execStd_straightLine_accept body m₀ m₄ hrunBody
  · intro i j
    have hij_lt : i.1 * n + j.1 < n * n := by
      have hi : i.1 + 1 ≤ n := i.2
      have hj : j.1 < n := j.2
      nlinarith
    have hlen_in : (IntMatMulProblem.input (A, B)).length = 2 * n * n := by
      dsimp [IntMatMulProblem]
      rw [List.length_append, length_rowByRow, length_rowByRow]
      ring
    rw [hlen_in]
    change (m₄ (cellOut n i j)).toInt = ∑ k : Fin n, A i k * B k j
    rw [houtAll i j hij_lt]
    let val := ∑ k : Fin n, (A i k).toNat * (B k j).toNat
    have hval_S : val < 2 ^ S := by
      have hle : val ≤ n * M ^ 2 := by
        calc
          val ≤ ∑ _k : Fin n, M ^ 2 :=
            Finset.sum_le_sum fun k _ => by rw [sq]; exact Nat.mul_le_mul (hA_le i k) (hB_le k j)
          _ = n * M ^ 2 := by simp
      exact lt_of_le_of_lt hle hS
    have h2val : 2 * val < 2 ^ W := by
      have hSW' : S + 1 ≤ W := hSW
      have hpow : 2 * 2 ^ S ≤ 2 ^ W := by
        calc
          2 * 2 ^ S = 2 ^ (S + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hSW'
      omega
    have htoInt : (BitVec.ofNat W val).toInt = (val : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : val < 2 ^ W)]
      simp only [h2val, ↓reduceIte]
    rw [htoInt]
    dsimp [val]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.toNat_of_nonneg (hA_nn i k), Int.toNat_of_nonneg (hB_nn k j)]

/-! ## Section 3: Sharp Monomial Kronecker Sumset Lower Bound -/

/-- **Monomial Kronecker Sumset Lower Bound**:
For any positive dimensions `(B₁, B₂, B₃)` and any exponent maps `α : Fin B₁ → Fin B₂ → ℕ`,
`β : Fin B₂ → Fin B₃ → ℕ`, `γ : Fin B₁ → Fin B₃ → ℕ` such that:
1. every diagonal inner-product term lands on `γ`: `α i k + β k j = γ i j`, and
2. no off-target or cross term collides with `γ`:
   `α i k + β k' j = γ i₀ j₀ → i = i₀ ∧ j = j₀ ∧ k = k'`,
some exponent pair realizes `B₁ * B₂ * B₃ - 1 ≤ α i k + β k' j`. -/
theorem kronecker_monomial_degree_ge_product {B₁ B₂ B₃ : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃)
    (α : Fin B₁ → Fin B₂ → ℕ) (β : Fin B₂ → Fin B₃ → ℕ) (γ : Fin B₁ → Fin B₃ → ℕ)
    (hcoal : ∀ (i : Fin B₁) (k : Fin B₂) (j : Fin B₃), α i k + β k j = γ i j)
    (hnocoll : ∀ (i i₀ : Fin B₁) (k k' : Fin B₂) (j j₀ : Fin B₃),
      α i k + β k' j = γ i₀ j₀ → i = i₀ ∧ j = j₀ ∧ k = k') :
    ∃ (i : Fin B₁) (k k' : Fin B₂) (j : Fin B₃),
      B₁ * B₂ * B₃ - 1 ≤ α i k + β k' j := by
  let k₀ : Fin B₂ := ⟨0, hB₂⟩
  let j₀ : Fin B₃ := ⟨0, hB₃⟩
  let Φ : Fin B₁ × Fin B₂ × Fin B₃ → ℕ := fun p => α p.1 p.2.1 + β k₀ p.2.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨i₁, k₁, j₁⟩ ⟨i₂, k₂, j₂⟩ heq
    dsimp [Φ] at heq
    have hc1 : α i₁ k₀ + β k₀ j₁ = α i₁ k₂ + β k₂ j₁ :=
      (hcoal i₁ k₀ j₁).trans (hcoal i₁ k₂ j₁).symm
    have hc2 : α i₂ k₀ + β k₀ j₂ = γ i₂ j₂ := hcoal i₂ k₀ j₂
    have hc3 : (α i₁ k₂ + β k₂ j₀) + (α i₂ k₀ + β k₀ j₀) =
        (α i₁ k₀ + β k₀ j₀) + (α i₂ k₂ + β k₂ j₀) := by
      rw [hcoal i₁ k₂ j₀, hcoal i₂ k₀ j₀, hcoal i₁ k₀ j₀, hcoal i₂ k₂ j₀]
    have hc4 : α i₁ k₂ + α i₂ k₀ = α i₁ k₀ + α i₂ k₂ := by omega
    have hhit : α i₁ k₁ + β k₂ j₁ = γ i₂ j₂ := by omega
    rcases hnocoll i₁ i₂ k₁ k₂ j₁ j₂ hhit with ⟨rfl, rfl, rfl⟩
    rfl
  by_contra! hlt
  let Ψ : Fin B₁ × Fin B₂ × Fin B₃ → Fin (B₁ * B₂ * B₃ - 1) := fun p =>
    ⟨Φ p, hlt p.1 p.2.1 k₀ p.2.2⟩
  have hΨ_inj : Function.Injective Ψ := fun p q h => hΦ_inj (congrArg Fin.val h)
  have hcard := Fintype.card_le_of_injective Ψ hΨ_inj
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  rw [← Nat.mul_assoc] at hcard
  have hpos : 0 < B₁ * B₂ * B₃ := Nat.mul_pos (Nat.mul_pos hB₁ hB₂) hB₃
  omega

/-! ## Section 4: Cleared-Denominator Integer Bilinear Schemes & Unsigned-Difference Packing -/

/-- Exact integer scaled bilinear decomposition of `(I₀ × J₀) × (J₀ × I₀) → (I₀ × I₀)` matrix
multiplication over `ℤ` with positive integer scale `scale > 0`. -/
structure ScaledIntMatMulScheme (I₀ J₀ R₀ : Type*)
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀] where
  scale : ℕ
  scale_pos : 0 < scale
  u : R₀ → I₀ × J₀ → ℤ
  v : R₀ → J₀ × I₀ → ℤ
  w : R₀ → I₀ × I₀ → ℤ
  ident : ∀ (i k p₀ p₁ : I₀) (q₀ q₁ : J₀),
    (∑ r : R₀, u r (p₀, q₀) * v r (q₁, p₁) * w r (i, k)) =
      if p₀ = i ∧ q₀ = q₁ ∧ p₁ = k then (scale : ℤ) else 0

/-- Clear denominators of any rational `BilinearMatMulScheme ℚ` into an exact integer
`ScaledIntMatMulScheme` of identical rank `|R₀|`. -/
noncomputable def ScaledIntMatMulScheme.ofRatScheme {I₀ J₀ R₀ : Type*}
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    (S : BilinearMatMulScheme ℚ I₀ J₀ R₀) :
    ScaledIntMatMulScheme I₀ J₀ R₀ :=
  let du : ℕ := ∏ r : R₀, ∏ pq : I₀ × J₀, (S.u r pq).den
  let dv : ℕ := ∏ r : R₀, ∏ qp : J₀ × I₀, (S.v r qp).den
  let dw : ℕ := ∏ r : R₀, ∏ ik : I₀ × I₀, (S.w r ik).den
  have hdu_pos : 0 < du := Finset.prod_pos fun r _ => Finset.prod_pos fun pq _ => (S.u r pq).pos
  have hdv_pos : 0 < dv := Finset.prod_pos fun r _ => Finset.prod_pos fun qp _ => (S.v r qp).pos
  have hdw_pos : 0 < dw := Finset.prod_pos fun r _ => Finset.prod_pos fun ik _ => (S.w r ik).pos
  let U (r : R₀) (pq : I₀ × J₀) : ℤ :=
    (S.u r pq).num * Int.ofNat (du / (S.u r pq).den)
  let V (r : R₀) (qp : J₀ × I₀) : ℤ :=
    (S.v r qp).num * Int.ofNat (dv / (S.v r qp).den)
  let W (r : R₀) (ik : I₀ × I₀) : ℤ :=
    (S.w r ik).num * Int.ofNat (dw / (S.w r ik).den)
  { scale := du * dv * dw
    scale_pos := Nat.mul_pos (Nat.mul_pos hdu_pos hdv_pos) hdw_pos
    u := U
    v := V
    w := W
    ident := fun i k p₀ p₁ q₀ q₁ => by
      apply Int.cast_injective (α := ℚ)
      have hU : ∀ r pq, (U r pq : ℚ) = (du : ℚ) * S.u r pq := fun r pq => by
        have hdvd : (S.u r pq).den ∣ du :=
          dvd_trans
            (Finset.dvd_prod_of_mem (fun pq' : I₀ × J₀ => (S.u r pq').den) (Finset.mem_univ pq))
            (Finset.dvd_prod_of_mem (fun r' : R₀ => ∏ pq' : I₀ × J₀, (S.u r' pq').den)
              (Finset.mem_univ r))
        let qn : ℕ := du / (S.u r pq).den
        have hqn : (qn : ℚ) * ((S.u r pq).den : ℚ) = (du : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc
          (U r pq : ℚ) = ((S.u r pq).num : ℚ) * (qn : ℚ) := by
            change (((S.u r pq).num * (qn : ℤ) : ℤ) : ℚ) = _; push_cast; rfl
          _ = (S.u r pq * ((S.u r pq).den : ℚ)) * (qn : ℚ) := by
            rw [Rat.mul_den_eq_num]
          _ = ((qn : ℚ) * ((S.u r pq).den : ℚ)) * S.u r pq := by ring
          _ = (du : ℚ) * S.u r pq := by rw [hqn]
      have hV : ∀ r qp, (V r qp : ℚ) = (dv : ℚ) * S.v r qp := fun r qp => by
        have hdvd : (S.v r qp).den ∣ dv :=
          dvd_trans
            (Finset.dvd_prod_of_mem (fun qp' : J₀ × I₀ => (S.v r qp').den) (Finset.mem_univ qp))
            (Finset.dvd_prod_of_mem (fun r' : R₀ => ∏ qp' : J₀ × I₀, (S.v r' qp').den)
              (Finset.mem_univ r))
        let qn : ℕ := dv / (S.v r qp).den
        have hqn : (qn : ℚ) * ((S.v r qp).den : ℚ) = (dv : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc
          (V r qp : ℚ) = ((S.v r qp).num : ℚ) * (qn : ℚ) := by
            change (((S.v r qp).num * (qn : ℤ) : ℤ) : ℚ) = _; push_cast; rfl
          _ = (S.v r qp * ((S.v r qp).den : ℚ)) * (qn : ℚ) := by
            rw [Rat.mul_den_eq_num]
          _ = ((qn : ℚ) * ((S.v r qp).den : ℚ)) * S.v r qp := by ring
          _ = (dv : ℚ) * S.v r qp := by rw [hqn]
      have hW : ∀ r ik, (W r ik : ℚ) = (dw : ℚ) * S.w r ik := fun r ik => by
        have hdvd : (S.w r ik).den ∣ dw :=
          dvd_trans
            (Finset.dvd_prod_of_mem (fun ik' : I₀ × I₀ => (S.w r ik').den) (Finset.mem_univ ik))
            (Finset.dvd_prod_of_mem (fun r' : R₀ => ∏ ik' : I₀ × I₀, (S.w r' ik').den)
              (Finset.mem_univ r))
        let qn : ℕ := dw / (S.w r ik).den
        have hqn : (qn : ℚ) * ((S.w r ik).den : ℚ) = (dw : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc
          (W r ik : ℚ) = ((S.w r ik).num : ℚ) * (qn : ℚ) := by
            change (((S.w r ik).num * (qn : ℤ) : ℤ) : ℚ) = _; push_cast; rfl
          _ = (S.w r ik * ((S.w r ik).den : ℚ)) * (qn : ℚ) := by
            rw [Rat.mul_den_eq_num]
          _ = ((qn : ℚ) * ((S.w r ik).den : ℚ)) * S.w r ik := by ring
          _ = (dw : ℚ) * S.w r ik := by rw [hqn]
      push_cast
      have hsum :
          (∑ r : R₀, (U r (p₀, q₀) : ℚ) * (V r (q₁, p₁) : ℚ) * (W r (i, k) : ℚ)) =
            ((du : ℚ) * (dv : ℚ) * (dw : ℚ)) *
              ∑ r : R₀, S.u r (p₀, q₀) * S.v r (q₁, p₁) * S.w r (i, k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hU, hV, hW]
        ring
      rw [hsum, S.ident i k p₀ p₁ q₀ q₁]
      split_ifs <;> simp [mul_assoc] }

/-- **Existence of Cleared-Denominator Integer Bilinear Schemes at Exponent `9 / 4 + ε`**:
For every `P, Q > 1` and `B' > 2 ^ (2 * log₂ P + (2 * log₂ Q - log₂ P)² / (4 * log₂ Q))`
(in particular every `B' > P ^ (9 / 4)` when `P = Q`), there exist `m > 0`, `r ≤ B' ^ m`, and an
exact integer `ScaledIntMatMulScheme` of rank `r` over `ℤ`. -/
theorem exists_scaledIntMatMulScheme {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) {B' : ℝ}
    (hB' : (2 : ℝ) ^ (2 * Real.logb 2 P +
      (2 * Real.logb 2 Q - Real.logb 2 P) ^ 2 / (4 * Real.logb 2 Q)) < B') :
    ∃ (m r : ℕ), 0 < m ∧ (r : ℝ) ≤ B' ^ m ∧
      Nonempty (ScaledIntMatMulScheme (Fin m → Fin P) (Fin m → Fin Q) (Fin r)) := by
  obtain ⟨m, r, hm, hr, ⟨S⟩⟩ := exists_bilinearMatMulScheme ℚ hP hQ hB'
  exact ⟨m, r, hm, hr, ⟨ScaledIntMatMulScheme.ofRatScheme S⟩⟩

/-- Borrow-free `(X⁺, X⁻)` unsigned-difference identity reducing signed block matrix multiplication
`((X⁺ - X⁻) · (Y⁺ - Y⁻))_{i₀, j₀}` to four carry-free 3D Kronecker unsigned word extractions. -/
theorem packedDiffBlockMul_ident {B₁ B₂ B₃ M R : ℕ}
    (hB₂ : 0 < B₂) (hR : B₂ * M ^ 2 < R)
    {Xp Xm : Fin B₁ → Fin B₂ → ℕ} {Yp Ym : Fin B₂ → Fin B₃ → ℕ}
    (hXp : ∀ i k, Xp i k ≤ M) (hXm : ∀ i k, Xm i k ≤ M)
    (hYp : ∀ k j, Yp k j ≤ M) (hYm : ∀ k j, Ym k j ≤ M)
    (i₀ : Fin B₁) (j₀ : Fin B₃) :
    let t := targetSlot B₁ B₂ i₀ j₀
    ((((packLeft R Xp * packRight R B₁ Yp) / R ^ t) % R +
        ((packLeft R Xm * packRight R B₁ Ym) / R ^ t) % R : ℕ) : ℤ) -
      ((((packLeft R Xp * packRight R B₁ Ym) / R ^ t) % R +
          ((packLeft R Xm * packRight R B₁ Yp) / R ^ t) % R : ℕ) : ℤ) =
      ∑ k : Fin B₂, ((Xp i₀ k : ℤ) - (Xm i₀ k : ℤ)) * ((Yp k j₀ : ℤ) - (Ym k j₀ : ℤ)) := by
  intro t
  have h1 := (kronecker3D_single_mul_extracts_matmul hB₂ hR hXp hYp).2 i₀ j₀
  have h2 := (kronecker3D_single_mul_extracts_matmul hB₂ hR hXm hYm).2 i₀ j₀
  have h3 := (kronecker3D_single_mul_extracts_matmul hB₂ hR hXp hYm).2 i₀ j₀
  have h4 := (kronecker3D_single_mul_extracts_matmul hB₂ hR hXm hYp).2 i₀ j₀
  dsimp only [t]
  rw [h1, h2, h3, h4]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end TruthMines.BitLevelMatrixMultiplication
